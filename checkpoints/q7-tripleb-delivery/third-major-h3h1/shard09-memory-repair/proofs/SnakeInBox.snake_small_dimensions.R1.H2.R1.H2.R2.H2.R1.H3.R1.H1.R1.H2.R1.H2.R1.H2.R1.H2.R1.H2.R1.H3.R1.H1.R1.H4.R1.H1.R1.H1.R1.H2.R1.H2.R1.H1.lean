import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e638c69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea19431825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x109151) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10f1d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15e27c4780f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xcf597242)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2944682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x11718d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0x1ca1a432845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb355f2bc)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14e29451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e234467851)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15a2744680d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xde1a433827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb956b236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba15426845)) (.fork (leaf 0x1622a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x10a16f) (leaf 0x134838))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12689c)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39471865)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3182b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcd593242)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220430841) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x6604c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f88e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5)) (.fork (leaf 0x1422744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1121cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a631461883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x121812)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021e434859) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61d439833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b924c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de39c678af)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xba56d236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xda1a432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb255d2b8)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xce595242)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b1360)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6565234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x132834))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x13625449883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x112a23)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10e1ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c31827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10613d) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e634c59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239452865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc53827) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f63d479873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x122814)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10413f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0x128820))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ea1d432855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x133836))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0xea19422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e43a839) (leaf 0x138840))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0xe619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4e89b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x10c145) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x87)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdedb624c)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0xd219431845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x109159) (leaf 0xcdd94242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdc5b124a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x6704e)) (.fork (leaf 0x1be27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc658523e)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d9)) (.fork (leaf 0xe618c29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e2744d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1e234467891)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1a433847) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x85)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1181cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646a899)) (.fork (leaf 0x10416f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c631461883)) (.fork (leaf 0x103163) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x121892)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11f80e)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10a169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10e18d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43a83d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10d197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc78881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xf61ac3182b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x6d05a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0xf61cc3585b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3945686d)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc758723e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x3441ed83aa807328e416f8029148210fc21b8045007202c20e8c9d91481073e51b81e7033e094411341cd82be07ea0e5c46f08e202c20e4c4b3097e293a039c64100e618f20e3c8b91479071628683f70a05070e4948a408383239447480b2837f12ec52241bb946e1f740dd418d9d863b140c689df147906de26981b6837b238446f80b2837728dc35f860b0ff6060a0dccc9d196506de14b82fe836b28dc35f87ca8367230451e41b189422912069ceaf01a63ac20d7ce07070e38220d5c9c91626273a0d4ca3f07562b141d341a79bb237ba065ce43019639120d2cecf0349036e06d8ed8834b036c76b41a391f20f8c51d419d8c862b84322419b8c0e17020cbc3a9147d06561fb8a40832739fc2398e80831b3b0c2898ec48313264c25040db9da6036c76a41858b3e05fa0c1c7c516261f2a0c0c63d15e618fa0bfc7fb0c1618f20becac7075105ee03d8085016505e63878b050e2105de1d38a3e82eb18ac579862882e70eac51f417194621b9458286e282c7058c51e416f844e28da0b6c2af055202b20b5c4d509ae1c3a0b4c74713ba271a0b3c3f10a05057646b815c82cb0d0c1a280ac82c7029445e815d91b602ca0adc7131486100c26b84aa82b328d41028a930401029651e88b9014a22f20abc32f065602b20aaca3f056a04420a9cef51e09042e0858d4c82a3042c6a5414b821635220a3c10b1a8d05160858d4481cf039c630414381ce317a0a0c0e718b904fe0738c5a827b039c62c40f981f2314a09dc0f918a104e607c8c4e826f03e4626413581f2312a080c101186904ce0808c3282630404618412f820230ba096c101185904ae0058c24825303ec5e6412781f62f2a092c0fb1791048e07d8bc68243018c5d540f581ea2e6a08fc0f5173103de07b8b8c81fb03dc5c540eb96fa03f40758b6e823b03f45b5411b878628fa08cc285105a290208bc9dd0baa1dc208ac2ad0955044e44c8a3f07ae0e9a088c3b90751043e19d80ac821b196c32e8a50821735040008d42821330dc3468c38805328e416b802905bd041e51886eb15be1ba2082cba3174a040e2eb8a32814317ac0508a34820330a405d8c2a81f3311c62480f38d4628d40b18a4281e330dc5468c3881db318c63280e9831a1b0c51840e798aa031462b40e5982a304c5f38a8680cb2ff4081400b8016303c5fe80df001603bc07d8c0f00ca2ef45e68bdf001603ec0318c0f00ca30445fa8bf717ce2f6c5e581011775037e5e88a8317a501965fe8bb314ea2ed2005c10500ca03ec5e780ef178203e45d880f51742039c07280e901da03c406f800b1e063c04598400b80162cfa06fc0df169903c60788b5681db03b45b240e981d22dd2072c0e51709039e0798b9280cb03ec077806301ea03dc5f18be517a62f345de8bbf176a2eb45cd8b8d020e03ac0738b6d16de2da45ae806516b5041e5be8b790c71041607d80ef00c62fe45fd8be701fe2f7c5e68bbf02032eac5d18a6f174903fe5f38bd114fe2f4a07ec0fd16b202d45ad40fd81ce2d7207dcbc3017e2f12077c06301f22eba031c0fb01fa03bc07580e716fe2e045bc8b6d16de2da45ae806316b503f607b8b8e81f703d45ce40f981f203dc0798b9081f303d45cf40f7970e000c5c440f5972a02dc5cb40f381ca03bc5c140e581d203945b940e981da03a45b140ed81e203b45aa40f181e203cc7808eff165d03ce0058b3c81e3037c5a540ef81ca03ac5b840e581d203945b040e981da03a45a940ed81da03bc77f8efd165903be0058b3a81db037c5a440eb81ca039c5af40e581d203945a840e981d203ac77e8efb165503ae0058b3881d3037c5a340e781ca2d3c07380e91df23bdc59340e980162cd2073c0df1685039607280e71df63be459440e780162cda072cb4501bf28a45a0400b944a2cca004c00915ba002a06ec00915b6002a06dc00915b2002a069c00915ae002a065c009159a002a003c009154e002a002c00514c2001a062c00514be001a05fc00514ba001a001c00514b6001a000c00114b2000a05dc00114ae000a05bc00114aa000a05ac00114a6000a059ca2b144e2932058ca29144a292a057ca2714562922056ca251452291a055c85d000d02a642d8006814f216400340a590ae001a051c855000d027e4298006812721440034091909e001a046c84d000d022e35c800681131ad400340878d66001a042c6b1000d020e35480068103180c003407b8bfe001a03cc5fb000d01de2fb800680eb17d400340738be6001a038c5f1000d01be2dd800280db16dc003406b8b66001a034c5ad000d019e2d3800680cb15d400140638ae6000a030c0070ae2001202fc0070ade001202ec0070ada001202dc0070ad2001202cc0070ace001202bc0030aca000202ac0030ac20002029c0030aba0002028c0090ab2002a026c54f0011012e29b8008809314cc004404787d60022022c2a70009010e1528004807f09ac000403b84ce002201cc177000900de0a28000806b04f4000403181560012017c077000100ae0398000805301a4002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x36cc6e342eb9b663722174c1411b35042e688810a85cf344c08542e599ce33ea171cce719f90b8665d8cce8017002c65542df801632a216ecc03025903ae16e80eb17b10b765ea8bee80133b7400441439db6002209dcedd1dc104ce76d8ee0817302e4649411d81723242005c0b90016325207ac11d18f502e616e8133028604ec05c80f518850b7608e8c7e85b7047463e40099dbe002206dced101b50636760818c85b33afc0c6423f9d7a08fa118cebb047d034e74b80d284333a4c11841bf9d2208620a8ce3502a1052e719814a819738c406581bf1c79032e0658e48845f368c115c1451b1905066ae8140827f356c09f41399ab204e2114cd55026d051600381450456354c1148d62845708bc6b84145845635fa085cd23021504be690812e8247347c09140f19a36047a003c2d7028a001c68c80f11a51001e0038d3685af340c16acced0597335c162ccc1058732c415dcc9b027b321c09ac0ed18e904b660c810481db0644076813d026a30ec60b812c81db03b463341919802054e5ea8bea81fb2da407e412996ce03f2004c153001204a4775400980123bca0a9c153032204a4774419180123bc2069c0d31d5a064475140d381a63ada118c2311d560644750423181a63ad210cc2191d52064474f421981a63aca0a8c151037e39020a8c0cb1c99052e0a581bf1c7d052e0658e4a828f051c0df8e3a828f032c72341418282051c1148d6a828f08bc6bc41418456361a09fc13f028208a46b44141845e35da09fc22b1b0904e609c813f0452359a09fc22f1ae904e61158d82826f04dc09c82291ac904e61178d72826f08ac6c0410b821604dc0788d30826f001c69f412f82a204bc0788d2e825f001c69e41238296048c0788d2c8247001c69d411f828e047c0788d2a823f001c69c411d823a050405c8c3f027104760768c6a820b041409f8137025e30f2082c0ed18d103f60918219020a047c07e811d04610abe3478a328553102452142a79d4a049c75342779c5a046c715421794621c8410b420b816a082a0e8c275147a046413b81d111750a9605b819a85470ad451f40ff81fe2912150c37b14e60dd214fc62d15d218ca14eca330ede2bac3b64183830628da14cc45f14850a463b58a32851f1da4519428d8dda28c2145c35114790a264388a3a850f0ec451f4285875e28fa13fc7c3146d09f645d8a3c84e70004139427b917a28f213cc873147509c643a8a3a84df10dc520414981760522136c359147901f605b807c84d70b5c51c4269887e2902133c43b148109962518a4484c712945224261817619da101c2031469097e16f8a3884bb12ac522425b925a290212cc92f1481095e3718a3084ab1bac518424d8dca28c2125c9311481037606e8a14847b0bf451d422d8ece28ca098c927148104961168a3681ef1f2c51b40df8f8228da05cc131017230746098c150ca502e611e812517fa037c0928bfd047a02e407b8bef17aa048c10c8105023e03f4118811d16ce299c5b440df97ce2fb406f80f681732f4405c8bd2837b381c0de8e08835b28cc2ea89dd0d1a1d9a067c1ad1461032606780c9015909263eb85d50c5d091e64b87251931090e1fd80ac8483238c4738a50846308c45bd4125824a301a0c6c18d1d9108fe0c68ec6847b04946044105820a2e9a10cc219176d08ee0c3818f021d08e6519878f0ed508de6da83091b6d08d6674879319d508ce70388dd1c1107ce00280b081e3349c0788d24825733dc67c8ce919d633745528cd4824f135c521412185020d42080c3ad156e0e9a07fc4a91572128207dc8d911aa294207cc52903f503c63ff8a3704aa28d440240ef83ea07cc05640e7872a237451e406594820fdc25b843680c728cc3b78afd0ed5002e078823301ce03e407a8c450202049c090800b00c603bc07d8c251826309c5e880ff00ca2f4c60a8ba50c3501965d58bbf00ca2f4c60a8bb50c6d01965e68bbb17962f845fa8065181504860908bdb025603945f84127825603940938bf5181a002c613423381da31ba078cc83190208cc63880f118e508ce07a8c410276050c099c0ed18d903d60998233024a303407a812717ed08ce6118125180e2ff46108c151512304a092c0f517e62fc407f80f781d62f5a07ac0eb02422f72075c125046608d407a80f7046203aa11ac105175108ce10c8bb884632de42d08b76800f34cc0038d34845f35b40028d6e845728e46bd8d7d057228fa0dfce37034638e20c8ca39037e06445208e9b12fe3a720dfca311d36132474e41919d3606fc74e418d831a3b140ed8ec2831b063452041299dca037477340099dda0024777412782422f84094821901de2ef2090c12703220414090419184322eea076cc630322318c0768a370d9231920c8ca3118ca064452242299ac2290c14d8d5e83f707ec51a42279466276c112c68b0ecd08665d980a1176902fe05980bf0161085e2c386ec842b0004158827704e5084e2e7877084231db4519420b8c1216142c0420781e602843be81fa840b181c30480ae840339fc23c8e8083ff1c4c041806d016507f6520892d162a24ba0fcc7651465020e38780830e2507de18e831501610796401869b0e1d043e19b810e822b2914269811483c71fec31e41e18dce28c20efc0e90d9228da0edc9e714650756320807303a719340594045947e)) (q (ReplayFast.packedGroup 6 0x1c841bf43dd89aa290a1d3c3a7043103764f180dc85bb36d45608db6828f0b740a341db83b628ca1eccb0b03f10ae615c8a3885930354164412b99f204ac6698cdc838b0c9c29081c484171b0410543d1946a14a40e643cd99d20ebc675414f829e1a345184395878e3992157c5d1016504c652082af02610a0e1418a38823304640328a3885bf2774116414d829a11c4220414f829e0abc52041ed9b3e37046c582c483bb0b7c0f68a3483b3325c64c81d903ba02c20e9c64b03a50d8e51c8281096e09aa1acc64115da1912192c59f0c810c0e192829506290bde06280b285b728f44ee8394854f28f40d9827c825304a473c8303074e0d6207bc60b01ed09de094836281a704a406941bf84ee0bda0a3c2a704ee051a0c6c129037d032e13b80ca8213042416d40f186ba03c209cc35d027103f608480fd031a342a09fc35d027d0ba61ae82e8805b03f4084802c8173042405c400782120d7407e8006845f042407e822e82db042407e816c823f03f4084835d023e37420a2c0fd021205121e5c0fd021206346824135821203f409a40ed821203f4076412d821203f409640e5821203f4072413d821203f409e8cde85c3002c17042d982520b6210cc12904310bee15382fa85f30a9c17c414b84ee052a0a8c2771c5205421e4c2a71ca90f1e1538e56878b183c30880ae878702b4087829506e10ef61f78a428777077c518818b14890ede0cf81a101590ec60958cbd198d078651882170b0e1c840f043af8f3e1e6c059429b8536290a1d6c895112e02ba15bca31051a078657d81e0817f36d405f8db685630ac415b80ac8203040451f43ab982a194c60943a997a22f4c3064105947a377c0d7810481eb0c2c07a80ae874f3a247378e72849b28c42c287e504990e6e73f839b1d010e9607e810901da091c0dc43a38982062c1d0c26515a6098a16fc73d1465070e2418a4282fb28fc15a83c1023b05f40b940f59482276441481c28017042416f811d190a0e7c07a800a823b0474005439f83ae31c2153ca451c9e0aa47284109986e0a9c61b8c39073e0424519439f829e28c2153ca41055e30e2094c2a7148903f61cf80fd0b1204a21cfca31147204a402080fc86bb0d7451c427784ee28e207ac0f501710e761238c72873725e44bb80b2873302842f48374872f193c3288a50872b28f408c85d5038d06ce57481b2869f02a4051827c851f0d3c573828e872302cc2ca81d4871f135425642a58bc60a92147ca330f1a0a3a1a7ca330f1a1a241084085845a0214148429394661f941a74273852609ca1c5c38b079628e21c5c8ef14790e262f48180870f141428143858cae19545284383948a062c25c82648703147c281435b946e093c1ad437f8e3a02ca082cde701d737ec70740e581d60394082437d9b2636a21bccc970e6632621bbc68506e71f9408b436d9cfe25e474041d7992e075c64c43699c0e0e4c70443679cc239ca0e0cc970e5e3262040ccbf198d01de70381c11c1101c603b807104f501e6040807904f50d9633f80ae86c7290c737819305fa39dc743835884c319e4130436184c202ba043c08704210d7e0ef8a3080ff37fc709407d80fe01f21aecd4f050635421adc19902dd039e07380b086b30b6410c80db046204cc0d2814284af1a2c12b43578f1e02ca1aac6bd0d8202ba1a9ccc719b90d4618c8a44868f291426a8346869f1a14116434d8c8e2bbc320434b8c96178432143498baa1f943154347948a06640d843358fba0cd21a1c0b30156028c09841db93d2076c51e4341845a01e4108433f91122214528425994821304518868b12fe0962060c7d5036902f605e80c101590a0e08c828314790cd635f87cc8513049c26982888667067c0d0810e86631b3436580ae865f1b3c1324187830e02b2194c0a1013a18f2138c9870e461c4a048c28904e202440ff43218d8e1b1405740a784b2029c0e1428f8d120a3a18fca3d0ba60a44040827a863b12dc18c431b93b6271a18cc26515320972121c3f904850c5e05085e506e90c5613a827286270a5413941f183e207bc0564311881a102c056430f81a20f5c1d9430d8a1a140a090ca3d03b6276c5208a3d02ae0ee409041db83b6144c52042c9858e0b24056430b920e24240574119823228e2184ce131c2a06bc6fd8ddd1bcd0c1e25b8a4507de045214cca430a52057c14c43059cbe39c20a3ce531c5e051a16ece0b1c3d0b5e6f18dfc85ab378c6fb42cb9b763742162cd8f1b4908a66c78daa81e303c411442c399de341215dccef1a1508be09e8cd88457330c66c419b9986337a09ac135196500b60168c8e832331dc6474145805a322209bcc771911047e003822f1b79001e003822b1b4d001e0a2811f026e001c6ab4145828a364208fc191023e0b5c68e4191831a0b54683418d82da0b2c678416d827a0b1466d413d827a0b0c662413d826a0aec65a413581da04f464f40ed805a04d4645402d825a03b463c400f801e003405a804f02da00b205fc31d1102222c18a80be82a722742e480b70e9217940cd40eb81d60b72082c0eb180604140c88c1a825b03ac09681531809034e069818c85b3034c16c43039cfa3a32180ce7b1d190bfe73e8e8a85fb39ec74542fb9cb239aa17cce591cd10bde713815085eb380c70c42f39c0a385a178ce031c2d0bbe6ec8df085db) (q (ReplayFast.packedGroup 6 0xdec1cc81a30301051e03b8146841f08d466a420d99d233ac1e6820f041a07ca1acc1411ced08fe11f8a3e84ef36d46db841d04ed0b762ca835883db110416e81ec88ab36a41b8409987ae0262094ce131bce0fd46fd8151079204a2229cd0d025d102e51f839387ae034408781008627035c087831285ef0e4c17b403d947200f42054451994210f2189c0d504220ac61588312877b043c1de4273852e043c13983bc86e336fc22041b9826e06e215cc2b9147d026604c837081930f5c0648100889f06e46644433837208aa11fc3d701a204020d2c23f03490b2e21982ca889b36546d442f791d20bda225c323050d01c632580710c8d11266848088878f2f9c5fe83ab045d047608e8a3e849337a46fd83c70492383a222c2c50595102e51c83c104d5089651989e5044905ee674817b19d50c7e51b809d0e76102c0b7429394661f94149831f0165038e0b98ac701c50d2e12880d102dd015602a8a34867f36d419f8db684d3161c326829e84cf09a413381db06950a36518871d0d0a0a3221ac68b0199038664280e082e70e2c0cb40e1828a0382071c38b02e5033e07180ce81c306e41ce83a8819f038406742a58b960a920b1c1fb02c5071e41481c6823f14b428f89ce80d71fec08f406780ce01ac389441986460552208c10f02ed0f8e052807901650e1e28b838683cb167c0f24277910202ca023ca39071a293c12f8047076509260d78ddc846308c40d2412984920504094827708310ea621a83a907c50e9621a83a907490b2e20882ca81fb0ea421a80fc85df104417741a78822069a016c3a9005908be1d48435045d05b61d4843502d905161d4814487970ea421a83ca826b0ea421a813481db0ea407640e5875203920dcc435037104f621a83a902790b8621a82e0801710d40058cbb19a1036e12480da834b09240d244418822375221fc435197110f621a8cb6887710446eb426f80c609ba21cc19715020a1a1c8c0a500d10d5e1ed80d102ed0a763c6835684df0a4414e81db04dd0d2e0a7822c823f182c479834b0721001e21a84110752001c1658437023d0aee15d8088886f367c16e8da08493290c765852b1d9904ae671812a81170cc43fd87cc810f022c043417b8f26083c51a40698ec20924315806902f50d962c28364886b32b404e8cae876328d466a8ce107610e561ca8e76831f29041408064830f063c0c34433858a0b0e16180f0808316240208a308487090c1db826488630b540a3442f99d20834675441b882e098a181ca4507ee0c0a1fec3a917fa0eac076412d875204b20eeccc919ba106a04ec1dd07fa28da02ac09d00a910b61a18dac877b02b404d8370825b04b41d543b584220f4c212438d876a0ef217bc38d11ca0bda0fbcdb503ee36da215c08919e634220d9cdb5036636da214c429138908e608280ca810b08e40424031851600c41364123947a175421540898112048a078c08901e104be044812e85cf0224173410b8112042a003c089000d047e044811e885728f44ee81c688532c3c4e7439793a60e5a0f3c3d103ce28d204ac529012a0dd217bc2f70161036606c819687d728cc2ea83ea884f029c04580b2884b0ee419183b2810333dc095823501010aa61548a4487cf165c1f34423875e28ca210ca450982062c132441f992e1cd464c40838b3e1fec041441d9b6a222c6db441b99ea32f411544199cb6398220aca450d7e10541974417898628e2137c26f029f053c51943bf946617343a4822c86c3165c390871282c7058c51e42af94621c842c182b682c70abc0b141fb947a235c1df405584a207ea029c05300aa1af4340869b06c110562608a3086bb1d1c3a480ae8113345c0448d1481730d7405c8413191902e605c8ca48827325c64c8a9f190910466e6833d1b95103e51989db04590d86185836088130eec1978a3687fb1d1451943eb946627743f2874708110e2651f832307a60e220ebcc73032228c46508ca303ae321409b427b84f6046e08d8a38871328fc1558388810b021405943c79c1e38441198df305a90956518871d0d0e095219ec33d147d0efe41582a6877b0efc527438987720a1a18cc0c302f90bee202840704210b96479838885c70b941718ce919d6338466a8aa519a50be65228319022a0974093809082a3054417d413982a20be2091c12302710d7605c8ca685f70f1c17d4141878e399a09fc13f06ba05046ce43a3827e36621a1c13f1b2d052e712814a842303541f5408994661faa036ca33148228c4345897f06820954108806d01120d0a07ac0f514810c7e18f8a328243277409041199052046207bca370ff603da1a7ca4513260ef412e431d87462912147c28f1465096625b82588183030451b4303948a0ad418e42bf857e0ff2159c2b3080a0c0a105c599041506ce44081f711160bda054c0a3147a02a40d9834e87e70fcc19b829504290c1e1838a4481d3077407487b502dd06460848190881b20a446143d987b228d2205c2511469102633f822c880328cc2ea87e5044d0ffe25b826487fb101413943f59c46052a1f6c59f0e1d0fae06b80ac87d3162413543e78e421c521ecc25102b109863488260870307ac1c040cd94660f6411640c7818e033405641bf837e0be21f2cd8b1b250f8e07681350372075c64243c99c1e032e1e48e2101950f7e4b88e8086ff) (ReplayFast.packedGroup 6 0x43c16483c3040e0c5c132818907aa0f3c0bc804b14620724104806280db29145218a3f05f6034430c821d0442022404580010422028c52087fb04460aec51d859f106a01b414781d481471d0c519408b948a290c04582fb147d018e519874300c5022e51c8223148a05fc0ee8a3b04aa062413284851486022452082210c32130420a8a310fba28fc06887fb0b3e0fb413c807303fe03cc05580a3011604c40a4408b814602ac0448a410c3208440ec8001147a276412580a9137e26cc44b808a8263053c0988b2304b5095652181dd1476291415c82550512167a12ac22301fe28e20eeca39148a088c07f84d31485076606a80d7042206e613a81dc82ff290c51f8a45068e0ad451c406d94860f442cf80a102fd01ae52181d900d628fc5228347056a28e2035ca390546088c0ec80ff024e291412a8089148218643dc87bd0f621e9c5038a3f01a2118415a8a3104ca290c2698a3b00d623cc2cf883904e20d3413c81b900d90a8e0ec8a450c320a8c2108a310ff60cd43a18a328577291426982c1036109565218a3904aa0a8c522425583b202245208223090a0c7412a8a30841f101406341f3997a083a0ecca4514860bec51f41d7885e07cc1e64089811229141fc83fb042228fa044ca39011228fc15a8a448337143409d40898446020c51c4005874a32f4115812d03ae066c51982bb011205ec1e6800503b1020e1ff8a4480cf020c033430d891a0d7c0d8423f9b5206f61b8841d1b6d039e0bd80e682cf0ae408e413b8a3a059a094c32d0619046e52281bd146e28e4680823f17fa100444782e71b16039408480b900162f9c1d5802d08fa3334171813b0baa1f9451f82b5148637cc70e8895067a225c4e1873b06ba3ae466a83b10c121614229863306920d0c325811b02e60a1c17d83d31476367c6d68e8f068e0c741758c8518e2091c1aa828d01e211e413b8d95025108fe0de8a37067a08fc51c41bd8e861002077ca45096e11aa073c235079a28d4001842f016101360778502809306f400180e6807700ec024804d149d0f1615a83c4803f007c05f441d86e210744408db4884b032c0d78e0e8753291420381b08083010451c40e1825a03821d2c3a5075228c2064ca3f021e032213dc27b050609aa158c3d70849015e3b18056841f083c51941dd821e0ac2044c089026b04d40ee4479826a11e213fc27f146d0a361468a3082c30584522445b88b628da237c9cd163e271a06ec7ed01b9039e0738e0683af11bc0eb443f947e0ad421f401d803a00640ec401f8046007c0ec448d948a06c454b825c805312dc014448b896e097212ac7dd04a9103e52284b704850e5e519868b06ba1f9420741b993ae0e5a083c687020d038607081b889130ae424240e79c120da40734487947620e413c888104bd0fde0e980b30bc219120f1c5990c2e078a147ca3313b60a3a18aca3f056a055410882fb06290d5e51f82c106ad095651886bf04a9029e520868b13b6029a1a8ca45096e0fdc1a84485948a105c132435786ae28fa23ec451048e075a23dc18b0d9e28da204c40904c906e66428a3118e2091c0dc428d8fca0a3223cc1dd08910d0670880ca85bf0b7c519422794661d0c3ea8226807300c401c40878682021c0594081998e0ec46718080886b28cc3f2843483bb04b40848c8d08a2332409e81dd1465083e0b6820e857b335415e41d983b2091c518447788ee28fa1c5c6190186060a0c3c187098212b20b0c19904c503e651a816101f109861c5826081bb25f406e41638716058a23bc0bd032d11d62e9877088e71754112427f8fba09fa1e2c199095909fe1e2827e88e33a3c10c43df87be39fa237c191048e1142236c97f04b911ae1fb825c833732f4663819b146503360668a3288d333cc09742b1856202b2109c78f0425118e096846284df09bc5194127824e2912233cdc305dd04a645488a31bba38240944465858608d4519446383221142230c4611489115651d8da1046e1152230c2b50841036e15a84148013036c004426f8baa1f5c137420f8576083c04440638fae018a0a5ce0f0295117e1d18dac88bb38440a540cd8baa1f5c066419b833607720a1ca4502862b4c521429d8e6e0a743b84143946229140a18a330fae28e451f82b509821084197874301ed050e5188a45146e28e451f82b5063a290a099c1330285019e03380b288b71f5c07b445981ca04da223cdc3087110fe196843b87720982094cdad1b860bbc1788128883b0dc4220841d058a0f3416142e58b3e200c17241299b5210e41b88dff02510ebe7008e128723111c1334319875e07e202bca3d0ebe0e42029c0570ea2014a173ca3f063104fe173813e8217042c09f42e985ce0ba209dc10b05d1036e06d813a8267036c09942ef88760bba21ec43b1bd910e621d8dea817302e421f412f9a1e04ba20ccca308790a4e052829282b7105c0ad40698ebe01a21dac2ab0769090e1218a448193032451f40fd81fa28fa18fc743063d0f2e20c8a3e87330e6451f4261887228fa124c6bd04c10416124810481e3116407840dd91da037215ec3cb01e1077615e81dc81fb0cb4088408981fa022222cccbd079503ae075814a83af075c21e44419b8211021ccc339047d0af61078cf284831fd412042738a520a5c1e98273057a0ef2142ca3f06460ee414242a18542)))) (q (q (ReplayFast.packedGroup 6 0x33540218a34803f362c00f403f842a00fc1c840659b26019200fc01f047e0de4219401f9b1628e46d4823f06e2007c2194027889e009a034c22902ed01960ee81fe808732f41a9804280a328fc191843a8093335466e8a3508d204bc0798047997a10ca021c1d701e610aa01ec2b507720c3a01dc1a51d1e063201cca3d00f211d201bc89513b21032019c0a500e202ca018cc85037a051412a402f888a10bc0bd81f68057039c165402980923982013ccdd03ad00367038e0906d2111447481b2800728e400182810506290c000833908060ad451e80df01060a1451940039486000c0068a43056a100c00080270076020a013c003147a066c521400d946e28f4286832d07720a2c081826d006212dc15a840304be00a401c8043016205341138a3080070ad45218403000628c40a1848c8007290c20182b5000614341968001010605541968027080606ec28e804c8007037c01984b7056a290c2018a3b0002020c0ef800d00560ad452184030106077c0198001005e00cc5218403001a037c1a282b50106077c51987d700061fe404440038e9e28cc3eb8195096e09bc3c685d513ba0ad40b98123014a0f8c414800304ce072c047807d0c1601a2017c3b7030e1f743fb860b030500ae51b828f076e067c0c58211068a28c41a78173005600bc0ed813a805f20940878a330e7617543f280848057048c519400d856a020c06f80010a0213d401b803b146e00f4006802f005628cc0b98121024603340a78118807b020c01d8a37030e1f7427a809d044206b4032403b83ea0eda019c2b51486100c51d8a35060603bc04181df054200cc09881df099613440938a350a3e12dc15a8403000204a451e80df02860ce42818387031214240dd83b701aa05cc0238051048a00ec51987e5147a17543a1803d04de0a4c0e480568077049401d809b02b100f65198743032900ce0008a43146a100c15a808305420ad41e084b704d600cc0f88a33007a28c40ef813b09e611dc0cf8a370ff61f54044819685430ce45218403056a020c0008281147a28cc06f8283050b077c15a812302e60a1414dca370e86116a147c199071d00e651c8a41147a14341dc803885130b0c07980f0850b03541db427f855203fc1ee8a44817b28fc05e817c83bf077c23d8a30836b06d451b42799cfe25d474041059be6041213bc277147208dc51d41f783ee28e2138c46704b607ca03ac12d00ea31ca0f7c1ef147d06f664281bc83ff111c0ff825b886e36a20e2c1eb0389095e1f784d3055a122a12ac44f073a06420c7c14f0d162904286818e825b04b42288419082601ea0ebccbd146610ac0eb823519aa10ca024c0cb0092383a125cbfd075605120f7c3d305560a120dac7dd036902a60f780a8845702e41d84221946617544f2843481cb03942288419082611620dec1bd191a106403a8c7308b108765188c71048e118a104c191089e091c63940a185c20282085c00b01720b8c1d8810a805b06f401641ff9b8a10e20fecdc5087907ce6e282ee83db370c21e408b8746022a0eec3a31b5d07661a1808a825f33d409741d799ea112205cc0b91999002e05c800a83730e941154191874a3322096c12d03210426096810881cb03940c84015802a06e209ac13503e5015e3b0805683ab11cc51940a3814628fa009c013147d04c60f5813080c71354031419b864e066a0b5c89702d502ae02d80aa839b0aa41a38a4281430b8c050410b88a6042a050c0a1021507263d78360837b039408440f382f6007420f81d681bf06f407989c31376182c3fd8a43148a100c51f8a39056a130407c832f01bd019e2658066837b03cc5218a3f146e03e451c41959466175416f40f381e628c41f540f39462270c51f8b1d112e225419e8a4514720ad40ca82e7040a06f42008173148203540798a42832b28c44e189bb112e225451b832104fd05b60b68194837b28cc3f285d506920d94116419d9b3e36a451d81bd0222362201cca41147228f4140832d0071065623282bc8313076c4ec81950a05061e5188143030d05fe51b833108b502260448619030504ee19c813a822311540f683708027004c0068157022105e6201850282ef0dc42208437058905ae3a982a4826f068c1434131813a116c519410f86c22bfc1f340f9948a0ad418e40f3875a02d451f83f3081d038620b84b70982290451887e504ad02ae0308422808b28fc1608044815328d428f81cc81470f5c19b817680eb3214123807481430204229409f884e07f2049c0e10455024620d8a44811b28c42c282b681170bac17684371b5901ee096813680eb32342284073867a0d5a037c37b06ea0a840d18329146901b603a807b0339019e1228253149d00a60148a3880c7049c26983ed1475012e51f8a4514860bec03181271486291451f806d05f6088c15d8a3b0096018c26a833101a218643fd859f00e6190406b808b05360224520822100de03cc03380910126023404f82b9091202840a4810f01460cc43fd8089148218645918a390842076451882a70fba26fc4d987cc8147092c4ec8a3d062a28e2050c1311481018e111806280df0cc411182fb057628ec2cf87fb02d6018e07f8a38809728fc06882231486291417d82bb14760614050859f0ff6035406b808b053601ac0448a41044208742f1806f146a03e40ac83d10a52) (q (ReplayFast.packedGroup 6 0x31c4077812b05d20ff451882471d1e367c09d8ddd1be639bc51c82b5013602743a1873b1a0228d466a8047004e051421680891b26069c0908e1d001a014c642409b9486014403f8a310baa1f9434589dd0ecd014e0e58346801b0eac5fe8df314722f9c11780f1047e379c04d8dfb002e00341e44039827601445218a39052e134c1568053146a14a403f8a310d16046c51f83d3024a031c154840505f60ef407180b50342048c01c882906b900e63f289dd0baa045c01c8162818f134c1568a3f024a0f4c15d811503420ccc13982d3050d014e51c82ad09a627742ea873b02d603cc03f8a3f14621f943458053024a045c109804f05520bec0b181a103d9013e518868b061a11b412680f4801f0ab426983e1076e049413180c7015a013c00782d1036d04ee5218a390276290451984b707de04f4521813b14820fbc51c8a3f056a06940cf8082827b28dc0dd87d70c161fec51f8a31056a060a09dca33148628e409d8a4300a2276451c82b3147e07d41dc80f9056a2b4c08e8a31034a035406b87e50d1602ec0cf840f090a05c42c283bf01e904ee51b81bb053628fc51886cf056a04de260810280ff28e407c8a3e80a3291451e807f1472014203fca3d148628e403f8a45147e012c15a81bb14621304058c10314661b3c14d407f947e377c5f3810903ee01d405c8bfd075600c4095800b1a02114c09f813b028a069c6cf8a4300fe29040c98e5d190a062451b8a3d035e37cc7378a39026e335400e80891d1e03e45188c71027a091c0588de6826f290c51c807f14820fcc51e8323077204ec51d859f146e200c52284b707de0ad40818409026e067c0c082110bbe059c17c413b948601fc52080f3147101fe51f8e8f17ce04240fb807501722ff41d580310256002c6808453027e321451b8a3d035e377c6f98e6f148628e407c8a3118e2091c23c808b034e0bc40e08a3b1b3e28cc044807f1b16364c09d8a3d14720ee451b8a45056a0c8c06c8a4301f207dc0e08a331b1634045f3810900ea02e45fe83ab006204ac2298c851462091c63884791b3e117c51d8137035e37cc6ef800b027e022c0d382f11d1e39bc39d8e1d03ea06940f38150827733541e3823f1c3a04ea0f3cad3033e020c72d41c1948a134c0f8401d99aa337451a8027085628cc00e81c10419064651f8a35049e290c26a83cb034a0ad417d81e703220dac14c41f7946e290c51c8a3d148a13540faca45147e0ad409281a483e3291415682b3024a0ed20f7c051148906961e582b3042105366cf814c829710b40d2814a832b291426a819907de03fa0b1ca45147203fc1f782b505f6038c04881750b0e027a0acca3901f228fa0a8c3ab17fa28c434587e51bbe28f44ed8be7042606540b1839b03dd021604e8224801b0034042413b8472005e1fa8151002e056409d41ef828201fe6f981af00fd06c60f789c4827b0bc409e418387060cbc0c1416f946e04940b7820f036107be59189ca80530cac15f4009837206f40df83f5072a0c04014800882770fd40a88359027507b651f83d30821058e6388a3100ca111c0b1847883af2f9c17283fd004d072e51b82fb06b5072610580ae82f3141c28a817881d737cc0d780ea82b3056472d41c385ae10920dec1af075d06e60d782f282c70de413b4045808a062c0b141a59be6364c04780651b5205041b8807f06d207da0cdc60b0fba09a20cac64d05b906461dc844a831b387411b81ed0286379c0f78ddc831728fc16080d107b606a20c4cbe70495061e52280da81930fcc064417b8776040a092c19f0751044605180c8802f3984092817b022204cc1d38016807b0c8c01e404b947e0c8c025413188660e740dc412987ea05441e4835902520c040c981111cb604cc014813082ff362c003417b860239ba0acc193148503f651f82b501f9053e0d780e480eb042403a412987ea0544094835902223a1c0988132829b117c0a6407780ee01fa0a5cd93011e026c0a0413d9bf60ebc0a58139027900260888008829b0f9413840299cde290c7438e891cfe3a041b68e73090600a20a1c2f3075e04e40a1400982620022072c2f3075e0502016c0e5073e00b209dc301027505166c581d882870bf41fa8111072a00247438130828306fc1fa813d85fa0e5409dc1111d0e04cc098c219002d04be1828e848253050417f4125828239e2090cdff05e904666ff8e148017002c17141119d720b6200bceb90461005600b80148087010c519410d869628da082c0ef0279040e1d08a44815302a451a40f384ae2912077c12d032102fe1f784d5017d00b60168450805712044bb81c3005503360a9817e81970064222404b947e055415a83b9026e012a051ca3f058e028a024c469046a012205fc4b7078901f61ef8279021a01f2058c0f1004501460288a3e813737cc18480611bfd023e6f982f505e237fc0d78ddd00c901860f6825b03f9017e1ef827914a1016e66a8d9f147637cc01384331b2608fc6d481fd1bfe0c22011cd951b520442002c00502690086011802103ed016602c805b04ed006e02f806104ed006600c801b03ed001620f80048113362c0324085820a032a03ece7f1d020f7c1cd89750709014615a805080f305dc6f3402799aa009a023c44f008d007e6c9801e805702fc015404799aa3374023812e80e310ac07981d68087) (ReplayFast.packedGroup 6 0x69c6cf8a371cde03e4638816d0046379c70e814e803f386c0a78d8b003e379a00bca3f148a28f4519800f146e00345218a39056a005c72d802507de011200bcd0117ce04245fe83ab005a02e465e808108a6003c6ef800d147600dc1728c850312010c0448a3d1472367c1238a43146e03e4638816d0046379c5198d8b014205140d38cd502623a3c70e8016800f0eac5fe8a3917ce0c742048c7103c205b400380cb041901160cf8082802f06f40dc8e6f002e290a01bc01d148628fc014ca33147228dc0ca8a4113b61a2c522819909aa03fc13f87e501f20ad40b081cb0122096404e80a7010e161c0b840279bba379c1d780e500aa04a2012ca4507de28e425b82810d161f9451d859f11e603e41dc82b506c60d3c041840907d2121c0128217051a055c06c83f6802f053c00b802b038500760078a3b001a0b9451a400f948628e400780f31481003e0078a35146e00345218a39148a03cc15684d3063a28c400e825100e628cc4ed868b0fca009c20083eb0baa0efc04e804f03f205bc20281df076e085c04b83d901560112013ca37148a00740c58a3c803b28fc1d58be7147228dc5218a45055a0c74638812d17fa0ff41048d01001e04241158453021628c4269812501e6396c7478cd5146a00347378e1d004e08cc44789d9005237740fd8247003a022c0d38a33197a10041f58153013a013c6c581cb1b26019464282f301e201a46f3807101ca001c73f8e810902039a014ca39146e2914156831d1462134c09280f3002600a41db80ad012202d451983eb0d16054c07a4027947228dc52181c11479004e51f80d50025003e5218a39001e03cc520400f947228dc5218a45055a0c7400782211461003e51f8a3d147228dc0e08a42801328fc5198a37148628e40078a41148a0ad425b8103033e06841c98be7021228e4521800d00a601d405c8a3701f228c41238c71190a01ec227812b00163404229813f001e29040798145148a0ad425b81030342067c51d83ef0812367c74781931cba00241198e6f17fa0b940eb83ab19aa053422f80f1045e36540ce8061004237746f38e1d0285008651d859f11e628c43f2834f0baa28e41dc828102ae121c1f48175051a05cc0e9860d053d006e13d827c801f00242ea800d111e28dc51c807f146a026451887e5010a291400780d1039e04340d08110801f026451c8a43001a00240078a3b00a6362c447807f18e22f9c642807b025a34045188247004e364c084822b08a6042c0a2814d1b3e10b452282b5146e3a3c66a82331cde2ff41e383ab01e208fc03082f3006e396c25b8103033e01c422280210036039c65e817e806f026451c8a43001a00240078a3b00a6362c447807f18e22f9c642807b025a34045188247004e364c084822b08a6367c2168cd5078e08fc03083ab17fa03c40a9810b028a053451b8a451d1e1a2c3f280dd1c3a277473780370552241c484830b06aa023c157808d049a1c7448b848902ba0a9c0cf81a4806f167c47985d5111e08cc214816913e627b446888c503021fd419f84451bd2050c03e805f0c8a23ac01b820480e338746f483af02520b5c0d28ddc801f28dc5218a3900e2003c522407194720aac04c8009001a290c0a98a4501e6134c03882a91212013a038c00d001208cc51c82371a022f9c084888f00fe0264638812d021608ac2298a311b16076451a83fd19aa0eac5fe80ef19ba01c46c981dd08ce290c51b815300a6091c64280f100d2291426982ab01e6396c74785d50fca02144ee8e6f063605a408f804f05f6063473f8e81040225dc221847f01360914129838d0239026e518868b0fca28dc074820303c20c6204cca37148603e451c4009801228fa047c1530391002651c8a3d146e002401e8a4480ff27ec39d81b0801328f451b8a43147200240e08a3a805309d40144077867a0552029ca45056a28dc05f8347039a29044ed846f013a1cec0e58a34801328cc51e8be717fa0eac0168a391bbe340451b8a430212014c51a8cd50456042c2298a451d1e070407c82b5028a28c463881a707fa03bc66e8071011200245228a37032100266428247078e03c46ca819d1bce002425b8103033e0692004cd9f001a28f40d78ddf1cde290c51c8a411cb6362c70e80090286015601582d680a70b94006c00d148901462c28348805739fc740836d005500b60168074801b28e400681bb1462130451b8a43147e0ad405840398536036c51f400d82760144521800d147e28e41eb80d101f228c40298a39056a0344071811301f20f5c0808333020612dc51980391481014e51985d513ba1f940298a410d1604043b38333063d014e51a8529056a12dc1f783f3020609741db833303d2026422b8054809328e407c8a310441003e068835701460cec007403993b228c451c85d50e761f9434580a504260dcc1bf878d07c6161c10b80e102f500360068a3280630ad4269812507a60aec08a8333059e0b3418983b2801b28fc51c800d1482290c0798d9f1d1e0fbc25b81931cba01442ea83ab17fa04ec6ee8df31cde2f9c08482b501f20fcc05f8265146231c410e8c850062067c12387e507fa02e40958211020a362c00580e300920ba40ec8175034e161c09a8089011e38740a58141018a01da006ca3f1486014401c8a3b00fe362c5f38109043a02e400583ab17fa))) (q (ReplayFast.packedGroup 6 0x23cc00083f703be0174146871d007e01040ad841712fa25ec00d88070065007e52080f301060fcc001819f07d608441028042803b0ad451d84d3052e0f4c018823c80332914003800f1486100c51c82b5006e28c43f28a3d0baa037c51a80c70032183407181750b0e0114520800307d6081200cca391486003c51a8a45000e100c06382b5006e28c451e80491472290c0078a35148a001c20180c7056a28f42ea80371462006404183f30006067c1cb821101c6014200cca39148a001c15a8a3d0baa00dc51880df003e291451c8a43001e28d40038403018e28ec000819f1bba003401b8a31147a362c5f3810907562ff401680b9076231c40768247008e335415a8347190a04d4032800b05d207646f980251c3a396c0df80231b3e0ce411785d501be39bc11183130422340416d829503a203c400e88ed003211146fd82d5023211741a0839506ce0c040178029026600ec741812f06da051a00fc0e300a2007c1cb40499482020c1f98003033e06841f5840f042202dc02140458c12181c51e89dd0baa1a2c185801f040a0d741b9824907c5010e0718051015d000601b8a310d162914003800f1486100c51a81eb14720ad43f28a3d0baa037c24281710b0a00f4021803714621f943458a45000e290c2018a39056a12140b88585147a17541088001072d010e071801f072d00f63f280bb02be052407a8749035900de51f8a331472290c5228007056a1304201803702b2290a01bca37065e0a6a00cc59f1486001c0078a350a3e28e46da8db70032016444482f7012a01bc0d988070481004606b80d5062200441b780a9042100ce3fa80fa80471f94134401d801e335451a800d07562ff45f38a3118e20a2401b40179b16008a007ca3f002e001c522800f147203f406b82b50026007452084b714860acc121401d801e28e41dc8007065a291415a82870346005c07e80d70c1a004c00688031486100c28e83890566013451d8a33076e076c1928421090a28c43f2868b086a18840b84017948a001c5218403146e1d3c01e8a32801f28fc51e801d146617544ee873b000e290c52083f101be003451c8a45096e0ad40218803007a0454210825d0106102451d80031462049c0cf81a10b3e005c3f281e5021e05940078205006608440b9404394720ad45208351000d00fe518837f020e02ca00ec01d146e1d3c0038a43147e29142018a33007b28e451b818708b500de6c5844d00f100be744847080533a3c069402783e60482012c1a70241008e0bb81fc802b05dc6f4401180220052010c13f028900360038a39001a10fc522401f947a27940e3401d947a290c0038a45080628e41108a3108c228fa006ca39000e00341cc8a36801b28cc5228a3f000e28f451c8339056a182c3a189dd01be0032007c03f148100363eb8a3d0baa0a44116826100ad001e51980070fae1d0c5218a39148a28fc15a801d1472291451f82b5001a290c00783ef0106067c0d080c8801f003c51e80071472291451f82b514860c74518874308022902007ca3903de003600387d70e8600345218a39001e28d43fd8a4500420c1c1f784b7147623cc0c2801f003a020c197825d043e086c0318529040d00860038a45001a1f5c3a18a431472290451f82b5003a0c740358a3103aa0f2c51e401f856a28fa00eca450c1628e43fd81b501ee1b3c09b8a30801f00345218a39003e003400389fb0e86276c00780cd001a001c51f89db0bd227ec0a987d7148628e407c801d148a28fc15a806b00ee06a40d581a303c60c2a00eca31147a1a2c44785d50336007200fca41060e0b9451d401d83f60a72007c89b120e06aa003ca33147e001c51b8a43147203440078a45056a12dc081819f0342044200bc73b0f1a0dda007ca37000e034451c8017148a073c007831f0342102a007c00f148228c42008a45000e28e451b803d1479005e5208a37000e03445218a39146a291415a8049056228f2007ca37148628e407c8a3e8013367c078802f02fd001e51f8007146228dc52180f91471001e51f8d0117ce04245fe83ab005a02e465e808108a6003c6cf8a33002e362c216800d046602840a2801d147628dc7378a4314722914747815900520ad46388c8507fa0b94123804302da05346c9802300c2007c0068017046634045f3810917fa0eac01680b9197a0204229800f0142051451d8a43003a00a41728a3702b231c41fe8043029a28cc6c58d931b3e10b451c8c85048e05b4011806105e6335452282b51d1e1f947378009096e0fbc0418007033e01c2004c009001a005c0078a3b148600740148a331c3a1f944ee85d50d1607e420089b5046634045f3810917fa0eac01680b9197a020422980a1028a0b9451b815918e20ff4021814d1b16364c6cf842d14723214123816d004601841798cd5045e3a3c52288f31cde396c0138a39056a0ee419181a501b2101c0cf826900da121404f401f948239740c984b707de020c204819f034200846ee8de71c3a039200bcbe717fa0eac01681090172340465e80a1001e020422981451466367c51d800d1cde290c51e8ddf034e3a3c01b8c8505ca062466a80430112005c5208e5d0326007c5218017148228e451e81931cba34045f3810917fa0eac01680b9197a0204229800f1bbe003451d803705ca32140c480430112091c74780a1028a) (q (ReplayFast.packedGroup 4 0x1e0018a37148a28e451886bf0faa28fc0018a370ff60e2c0be4005948a000c51b8a43147e28e415a83c10ff6001451884c10206077c14d4005947e000c51b86bf0faa0e2c0cb4003947e2914061817d1471000651980010006290c0038a45080628e401c4001948a0004001804b1471000e51f80031486001c5228403147228dc0078a3500020ad419683810a160ee407e8287146a07ac196817903ea00441e78066800728fc7378a45000e003c51a8a43000228cc51b81c51482100c51c84611b1634045f38109001a0eac5fe802d01720ec422981c11b3e10b463880ed197a28c4123805b1cb637cc66a82b5068e32140498289003a00141be8017001600840138139001200540758395060237ec3f2818f035e0acc0f58e1d002606941e483b7000612146ef81710b0a00f2000ca33147e00dc51880010375000e1b3802f005204cc01d8e83025e00ac21840018032054c51c8a45056a00dc5188007147a290c201801f148a001c51c82b5006e28c43f28a3d0baa037c000860d01c605d42c38044800328f400380df003227740fd800d1472290c5228403003a23cc2cf82b5006e28c43f285d5004600041fb84b701e6000c38e8409011a0e5a000c00d147a00dc5188023000e037c00c89dd03f6290c522840314720ad41a385d50b3e) (ReplayFast.packedGroup 1 0xa330002000c51b87fb148a001c51f800504760cdc51c82b509821d0c0be80bd04ca186401a80c1019d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400400100000008000a000000004000000008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400400100000008000a000000004000000008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400400100000008000a000000004000000008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 122, 157, 159, 175, 204, 218, 230, 234, 243] 0x804400400100000008000a000000004000000008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
