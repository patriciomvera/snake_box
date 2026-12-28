import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc4d82302)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x123896)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xdb5af24a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c828)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc8589310)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x85)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x11518f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a839) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x122894)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc738e3)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xdd5b3364)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc53837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19226444809) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xed5d3254)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xce595242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xdc5b1360)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbf57723a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13224444809) (leaf 0xf4de2258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da394718a5)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x4f01e)) (.fork (leaf 0x1722d452895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xf0dda256)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c336)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b724c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f23c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc53897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15623445883) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f88e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba24c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x12a8a4)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10a163) (leaf 0xcd593242)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb035e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x6a054)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xf3de0258)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10c16d) (leaf 0xd85a9248)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd159b244)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12689c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e88c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109145) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x104a07) (leaf 0xee5d5254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c48821) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xcf597242)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c456831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc05792f0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19224444809) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12581a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e821) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd2d9e33a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb824c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x17e2dc53837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe05b9370)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd45a1246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x121892)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb024a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5d03a)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12c8a8)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120810)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b23542c855)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x10216d) (leaf 0xd7da8248)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd0d9a244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14a864))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc758723e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568ab) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x102a03) (leaf 0xeddd4254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b448831) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbfd782ee)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x15224444809) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a839) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd259d338)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x143856))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdf5b736c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc357f2fc)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc658523e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xe0dba372)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb5d64234)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xecdd2254)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10f1fb)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b124a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x72064)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xf45e1258)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e639c71863)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd8daa248)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc53837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x13623445883) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c145) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124818)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5)) (.fork (leaf 0x1e62dc59833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xee5d53a8)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6589b)) (.fork (leaf 0x11018f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x122814)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x15226444809) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12589a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x123816)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d88b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11a804)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb836e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276c2c9874102020e2a0fec1fd13c50dce1b989e483f307e44f14393872627aa1eac9d7108612dc273425984be09640b243d182e60e2c3708772810b021423889e4879f27740a7836104990986133826087931fac08987f0837306dc0d681b5037227840b289830c0a00042b4816c876f1bac3f54201840228ec0fe43b58fe62a7c3f843a7874e1af21d9c91f076306244ee43a78c5e0e86316838a871b1dbc54e877287171dfc3bc8172821f043c0b6888913cd0e2627589d6870b0c541c1c3ad071d0e061d7898713c10dfe3fd837e85270a4c14a816486e70dcc3e8837f8ffe05ca1bec4ef13ad0986130816486f725c41cb43798db223b445543758f2e1e6c0b6437393ca1f3408c87d085170e842ef428785160a1c0b240e180fe03821b8c26304ad0dbe148828f02c90dae7498ea2849f093c66c4335849e335a199c24f19a90cc61278cd28653093c66841cf839e2fb2192c1cf17d50c8e0e78be88627073c5f34311839e2f9210ec21d17bd0c3e10e8bdc861b08745ed430b843a2f62184c21d17ad08ae1158bc0860f08ac5df430584562ef2180c22b17750b061158bb8857b002c5d842a3847e2d6214cc23f16ad0a0e11f8b54850308fc5a9427d84522cda119c233164d09ee1198b24846b08d458c4241846a2c5a0f9cb09048207cc57d426984822bda0a0c9cf0281017e4e9805e84af0b7c16642558a5214ac4fb425393ce1b5c47688ac84a31b5c4768704849f33340008cce849b061c4ee415393a605440a9424b80fe01e2122c9db0b3629942cc4239965e2cc4116c46f13bd08ae5da817f176d08765e98bd502a327740a8856b13c107b65e18a2f1789073e5f0818317c5032625c80c913c5071e5d08b9f16e628ac5ba40ef971203ba005c00b17362e240e5800b047a08fc5cd81c716922d645b5800b047e08a45cd81c7173a2e045c18b7316ea2d9c5ab8245168d072e5ae8a2716bd071e5c48b3f14322d02005c24b039e08fc5ad823d169a08e459e8233165a08b40e581ed043a08ac0e3800b1d423a7c55e400b80162b2a0e3c1c715b108ae1158ae2843b087457841ed83da2c020e5c1cb162108b61168b1e839f08fc11e8229046608d45b78b7116be2d645a48b4b16822ce45938b19049a07cc0e78af915f62bd4574807515cd09365848b050a01092e11f823d04522e145c38b7316ea090c5b58b591696091659b8b2f142a2cc2121cb7516e62d745108b5e84830904572817b15cd09060e78ae8847f2d3c0c08b50847b08a411c8b3a845308f411f822903e6073c5858b0d160a2be457d8af515d201cc573423f846a2c6a11ec233165108e611c8235045a2c7211cc233165508d65898003162908ce590817d164508b60e58229161d072e0f681cb15fd07b610e81ed15dd0876115821d15c108ae115822d1d3e3a7455d422d80162b22115c1c715ad08a60e581f315f9072e0f681cb15d907b610e81ed15bd087610e82291d3a3a6c55c422980162b1a10ec1c715a907ce0e581cf15d5072e0f681cb15b907b60f681f31d363a6455b41f380162b120f6c1c715a5073e0e58adb039e07b474b8e95156507b60058ac0839f071c56741cb8396073c74c8e971569073e0058ac283972b440e3c9d31599002e4e78abe80130024531800a83870024530800a8383002452f800a8377002452e800a8323002452a800a800f0024520800a800b00145038006830700145028006830300145018006800700145008006800300044ff800282ff00044fe800282fb00044fd800282f700044fc800282e727544e889f282e3274c4e789f082db27444ea89ee82cb273c4e989ec82c7002c4e3800882bf26dc005415d936a002a0adc9b3001505664d8800a827f26ac005413b9312002a09cc921001504de440800a826b21fc00541278e06001a092c701000d048e37f800682431bf400341198df6001a08bc6f9000d045637b800682271bd400341118de6001a087c6c700050436362800282171afc00141098d6e002a083c6b5001504162bf8006820715f400341018af6001a07fc579000d03ee2bb800681f315c400340f78ade001a07ac56d000d03ce2a5800281e3151c00140ed8a86000a075c4a1000d03a624f800681c7127400340dd8936001a06dc499000d036624b800681af125400340d58926001a069c491000d029e2298002814b113c00140a3888a001a050c443000d027e2208006813b10fc003409b887a001a04cc43b000d025e21c8006812b10dc0034093886a001a048c433000d023e2038002811b1004001408187fe000a03bc3fb000501d61fb800280e70fd40014071800e0fcc002406f800e0fc4002406d800e0fbc002406b800e0fb40024069800e0fac0024067800e0fa4002406580060f94000406380060f8c000405d80060f84000405780060f7c000404f80060f74000404d879e0022025c371001101261898008808b095c002404384aa001201dc253000900e61218008806f09040044035847e0022018c23d001100be0ae8004805b04ec000402b814e0012014c0770001009e0378000804b01a4002402380ce0012010c0630009007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801d000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x37e06f89d681cf039c4eb403382f600ca0c5c18b13b90d0e1a189e8867b0cf44f44341868227a219fc33f13d115360bf854c83bb07744f041df83be27822e1c8ad13cd170645789e68b3316644ed45938b26276a2cdc59b13b516562ca89da8b7b22c44f345b5838626ba004c0091379161e33b89e288b3177c4ef441f914e279a1c8c39113d507fe0ff89e2840308044f143db82fa1162182c67913c50a0e33789e2846b00241ed41cb93ce244426f84a4808f011c20f89da81630c140588ba917562e845cf81c7039602c45d48b9f174214820e5c9d7023e2e245c78b79046a02f65ae80bd16bd02c62c382831712072c1418b890b6a161c058823516f62d84140853b047209ec120856f04d22bcc5058af48b6b0a0c5c4858713ae2dd45bc80b10469072e5b98b79039608d2058cb5d01622d7a2d6c2210405169e6c784751b2105e60bc89da84d709ac13881648183031406081648b2f275c342846d071116464ee8149049910c64eb841b0861163e4ee81450326063a2c6c8690e121dca1dcc00907720f6a2c5c9e9068629241a0456f8ade2c1a141c2831725152e2a58e668b13152c732458785062e5211cc239166514ee29d8b428aff277c235857d93be185c2f142859a7a0a1469f457b98ea186c63b457993be18542ad85e68aef363c4008d908aeb00140b845739966089465845719906321463a8c7718d228f4630453f9a7a1e0469f44f38c0a2782266c2cb143e0b52204c36106750e0e1c5853f02e506360c689dc86770d0c521833a85fb1e7415ec38313d50ad616c82f505a90a661b3834484fb104c39f42258d56278c11289e10d5d090e4f1820708a507ee4f1820703f608fe0db81b502c908f617d82fd0457122428542298132028439e421d856a20044f241ed82f610220e7c9df0bce2a142f140ef8ab2177a068c9e10ace1854304400b83da15c40e7821d04662f44115829904fa002c114823d047e2ec45cf8bb316ba090c0778b5f16ba2e845cf8b2f1662034426689d681df2cdc5a580ef16be2e845a084f281df2d645a38b5716da2e040778b9684fb09f45b382bd038e2df214cc2bd038e0a645c08b9900162eca2b8cbef17f107b66068c0b0ae22fec0f68bfc8ae308cc5e6830f064a0c1e5f78bf684670c1c2b88283173208cc14c8b828ae32ebc1418b9317122eb45d08a2d173d0a0e1198b7f16fa090c11ac1f316c508ce0f9827d16d107ce14185710ae608cc11a856f03e515ce11c8b348ae314ec5a2456f960610a4582456d997e001c660456b99f2001467d45579a0e1c3468445519b8e21d46e4454f93ce38e44898e368a97279c73184df1cc1152674181c31d090a8e74580091d190a6613e8b6d054614ec11e8b4884fb0a642a4823904f9152629d8b4684732cbc4ef8b31047202144eb454799d61bbc67641db83b627822a2c5610bbd14ee59f848b168114d65cf8ba10a7614d40b945439a6e352c6a68d3d1a7e34c45258d2883131d543a688e4830f1c4442184110e7d00be4ee8187005e06222a0c84308361c3c39f453f8daa1d1a29ec84f109227da29bc4eb073114ce30b8615071514ae3c1852a8a6317944ef452b8f1205ca294c9e7024a045c455450782a2122c30181da8a03277c07c80f50bc113fe4f388ad153222ba27ec4ef0c5e0f9a27bc7cb13c913d62ee89de89df18cc31b838a89db31d463b863b13bd07860f089e089d7137c4f34395872a27aa271c59713b5137e4b789de89bb143c06984db8a3605ca26cc347069627d226ac6ed0fe9134e27689d689a302cc05b8164899f0c8418f816489930d241a689f481a7143c069850a89731f344f244a59152279a093c7f5024e1faa250c5370a7227da24fc8ef11d623a447681730a6214cc4fb449d9c3623c470e449b93d20d0c523833c8933278c1138200892f216c43389f683d331d40f48c76892b35943e08d66892714f429f89f68923169c2d689f6891f1c3c0b6448d8d1619c223ac811101605ca1b4c9dd07660da4239ca31031511c61c5874088df30a461f445f94d614521afc9e9062a0d7c22644578faa279222ac9e9062a10061b0844c87c3275c20083e109c9114e0fd89e288a3237c54e88e2884310844ed444f8aae1532226c33b13d1112e72581bb1c99112651b81fa824f035c093444793c6087c1f6444590ca0ed2167c2cf149a0b2a221cd611aed11066ea81911bad10de7368436887f1b6c4f3443d862a0e3a21dca4f072d10e630789e087f70fec73b443787f639d221ac8eb11d227da219c4ab09d110c64eb868b095213a2217c6150c1d10b63af87530e8110ae36e89e68817102c4ed440181ba1002210c10101f6164a200c40102e50fe61fc89da8807100c4eb440b820603fc2c944078aba05ca202c85910860b32201c3df07d60f92200c3dd02461cf21eec0dd07b90ffe4ee836707610ff639f8aa10e790fee73881c11ce50fe607a80f70b250fde07c817287eb142c53c850c87cb0f944eb43f393ae1a2c25484e687e312c427343ef90c61fca1f6c9e3035a07e21efc84307bd063e0c789dc87d71a4c4ef43e981c603ec0b943e78ef61df44fb43e589ce29e427243e381d205ca1f0c0e9071605cc08c873c87bf214442c89e505120b321eec11902e5049e093817283c731d40f18c7687b31db4550876a87ab275c34583d487af) (ReplayFast.packedGroup 6 0x275c428841b0e9f275c236869309cd1d361b3844c8e97028404e85d481b7116406d85308e93275c28c846707111cee4f386b30d851ade4f3834f13b6158448a85c0839b1adc4f041c9839207341264737816a02e40b247358d061bcc33d4723923e0cfa38dc83b108e10d2382c91f06ce1daa381c9e70b821acc04c8701813e164a37fc1b303621a0209dc5670bf500960d68024826704ec4fb4131826604c44fa46fd85062a242e946fb882207b237cc6a10d5210d237bc0d30a1e028435946f588aa2772379c5850b0605b2378c41303d91b760a585ca8d97130c4eb86850a32119c42183888d93279c4b686db0bad113e2c1844e8d8f275c2348519071110be4f08567085d1b160b9838b0dc61dd2361c9e70b7a170436b86c18abe05ca090c5c10242129235fc839108210d235ec55f0bc11aee443888902d91ae636885d88d6f11f430b86b588722a1c2f74231910e08c2012c0bb0d19008e011802501cd1ace47688ef02e5179e36885e6845b08b44eb447393ba11cc1d846b184c602e434442318da6179a10dc21b046227d2357c03d017200ca355c38f0d3b06cc0d881648cfb1a8433e85d2863b05242e5431b863a0c6c0b246958326065c0b8468d843e081c10144df89be279a344c03f006512ee25d83da85e70bcc42989e48d0309cc13a81648c4b1b9c2ec46219bf23842198cde91b7a0cc230fcd951b5118766b58d848c1f35ac6bf460d9a863562305cd191a5915b668c8d328aaf15b42ab460998f63242303cc7b192d18161e58c648c03313c63245ff989e31aa188c311187d08ee11d8c1a8ae7300460d456f847630522b5cc011829151e2a3861d1b01151e2a3860f1ad9151e194860d1ab50ca618585731a890c2e13d856b1a5d09ee2a3827b06160ca467145478a8e346a13dc54f04f6182c654454f8a9218246494549879a181c63e43cd8796181463343cb8796180462843cb862217fc6204311858215bc61542c184760c4460b424b82fa00441b7824a84770c241608c0280f305f4059807f035601e20a1c23b0285055e1e6815686a70f2c1a942138796084a0f9c1f30c4909060f98b8f0482153c5d3430983e60c242a48b908a97187c2a5444b8896188233fc61f0c4119e670c8e288cef386471346759c2e389a339cdf11c0d19c66f88e048cdf36cc19a466d9b1a368a334cd8b1b4519966c68da08cc7362c6d0465d9ac235e2323cd631aed191669c8d4e8c7f34ec6a7463d9a76354231dc3231a49093e64e824e8c6f327c127463398e6321a316cc71190d18ae6398c888c53311c62d400b801630da313c00b186918965c7830883e718940f98b648c4b2d845bd42a39cf60a8a192ce7905450c3e73d8e7e860f39e473f40b18162307a134c0b11839002e058800b184108ce1348c04816318941838325061e02c41198bce8c4b09a4604462384d2301a151ce7d05450fee73783fa8a97397c2a546219cba152a2c4ce590b11112e71a844a8c3f38cc225453b9c6214ea2a8ce2f0a750cd66e283348667370c19944419b8211042a88dce888311046ee461d9ad2183e6ab860d9a8215ce695856b8a8e345a191cce906450c4e6738312861b3394186455799c20c2a2a3c3290aae15ac66f854719dd15ae2b58cfc8aaf155c685424f995e093a180ccad06010a0665582808adb329c13d43298c160ca42b68ca50ae632d22b6c56d1985182e647860998f2181e6318605989a180661e85ff984e15be609831185822ffa184cba504810b062a7856f06220c245e38ba3058115be5f78bf08a9f2e342a4cb6116ed08e657a823886d72bcc11c42a386d60a8c2a48e8885470a8c748436b86d6153c2a48e868a9f0a8c747444b889639242a78e3e8897112c729453b8a76391c2a78e3c8a77112c7284335866a15446e9433588823782199c3330aa23742199c4411bbd0cc619885511b990cc62208dda86470c8c198854719ed0cc62b58d048647155c689431386260c8c2a38cf4864715ac68143138aae3442186c30d0626151c67943138ad63402186c5571a1d0c2e185830d0a8e33c2186c56b19fd0c2e2ab8d0c849f093c185857319790c2e2b68cca86030cd4180857319750c062b68cc885030ccc140857319710a062b68cc684f70cc413d8573196d09ee2b68cc484d309a419180b117960c32134cbef17e90906120831306160c045e4424197de2fca11cc2810a7608e413d824104d215ba2b1c56313bd17f644589e689ab390448f8e42874f001c1d343af875e135209ec17f029204f22f3c0010e261ba436444a190ea204c16840a982fa02a40458078889f05fc227449f91d223ac250849e84a300141284385870a27aa19dc33b13d113a64eb84e914de0df22f2c9df0bce29c42f24397872e27aa1c7c38f13d50e661cc89ea8bf718344f045f98c1227822f1c5e313bd17862f089de8be7179c4ef45ef8c1627822efc60713c1177600386bc8b3b16744ed42a5854a27922ecc0010d9106ee0dd89248baf22ac4f341c1838226421e9c0050e09070e0e183d281cb03944eb44e789ce275a272c4e513ad175627489d68ba719d44f144a38ce2278a0c0c181094517463e989e48b9f1f3c4f242478002091a2e6c7d113c906460c888828b9705fc09e42a7854e2792154c2a913c90ab615689e485570aac4f24581830616022e4c17d00f1))) (q (ReplayFast.packedGroup 6 0x1c44247494980b627724a3c68713b925162d984870f1924de25884610b6624da072c0e513ad250e54584f49283278462f857b127f31a463f48c393b6106c461493d81961a0208fc9d716ea047a3dfc8fd0f7d24ee0f481e313e924e63d487ad02d924de3d6848707b515c6642857118be31a249ac1ff143a07e2499c9d70d2624c20f6c40f03d924c64eb884308361752497cc750c7231da496cd9d1c4636bc7098333125723f4700468786ce09322dac687121a16d2494c68308b1158e4f38563083d249e43187ea854f27941568a13054d12364f186f30919248602e804f1242278a492c6a509e5246648c89e692471a144ef422d8d0a11b42734085810a08b2490c6830de6128a483c90713b924662eb8a830b79245e37585d8922727740c58a0d0319242e38786b8920f0144117824c87ab275c20d83d4920b158c4f348cf87760dc2424c53f1a8d16de25e8758835f16dc0d789e0905f278c1e180bb1091136e28c84da823b143c53985128237046c08e89f48f6f276c4f38561122a165208fc1c70612047c5c4466f850e1f1225fc4bf0b0a109c37841cb93ce1b440e54031807200c41d8414793ba051c0c9818a819302bc06389d701920c1226ac84d10ae27da1b5c9e709aa385433c88cf0f6d08ce1b58c1113ba276c5fe882104663064616462389aa1eda2a5c4d50a950bce179866e866320bc179833088830bcc220455786d6188a13dc7fd0aad08e61b587fd047209ec699430d8ffa0c322a4c36b0472152464b43138ffa0c4a31dc7fd0c7509a61b5826892070dac119423b84720dac11d40b186d602c2185c36b0ffa08e4185460586d608e430243cd86d608e41e6454784721ff41b58546865308e41b587fd065235622b7c23906d615ba2a7c36b0472153a480c23906d61524648431186d608e418842c186d608e4160430986d608e418441c786d608e40e343cb86d608e41e58c6a8c53002c314467f89aa19fa225c4d5089514ee26a853a8aa313542a84673905e19ca338c82f0ce10cce1798332866b0bcc6da833491ff20bc6f648fd905e37ba47dc4af096605b247cc8570b6905360a685ca91ef15c46248c528c7318e431a817291eb277c2d788f38c2e073a2e7c1730d661b8c47040e7923e1132072c0e7141203920d5c6e9035517362e78a950b9923c61b0814b04990116022817089c7276c2ce8a8309c5239e4f483670899021604289de8a432e842908b9e817b2d745af80bd095a275a46cc9e311ab087c0ff48cf893a388a463c9db081e230e3498594917708e41b58c11062122d619e8a57067d22c64318836915f27a41a78340915b053c0c648ab850a34c468a8d1c912f0fec2c48437112d177e2ef8a8b09e522a622886ed086a247446d48a78e0e1c2c0b645b78b6e277a451c68313bd225636984a48c4f21c443182ce80170dac31388a3181e227444a800a914709a4005489d90422fea417cde30bfa37921b5cbc313ce158c5e24239847220bc4eb841d06d50bce6dc8db705e6226e42c89d6912f3a041514895846602c2449c4bd09060f6a448c0bb0f89047e5d0811f173d223e17182d6911b12f4260816c8223048c08887ec890312044f0488b807a00ca442c095013e143203ac07500e6142a441c5110126142a440c9e702e61b0c36b81250e8d1d9e4eb851b082e1d9c3c9ca6d0ba911f64f0847d0f2521fe28e851f13ed1d9e3b389d68d7b21d453686bc90fb05cc21284dc90f7146423e851090f3279c4ef806900da157c36181050a6121de4eb869308360f9235ec9df0c2a1af243ac9df0c2a157c29846999226279a347c68f0d320f9a433c41d0065218634d81fc81f7116407d85e280830104019485f89120fd242dc6e902d91496292852313ed21264f1820703f91f061c587c102e51fd61c581730dae1d1a044c4890c2101e6045807880f7022403d47cd93c6087c0fc40d78fd61f343fa80d702e5211624487ea906b05fc0b641a5984606946124833982215aa120cd831b3107ce1c58774838f07cc0e38240825f081c09789de905f0dac02382389053308c2d18c249043308c0cd8c24903b312c6294819844e07f2367c5ef01f213ca0d5c6cf0bb106a60d481ab02c9086610c81fc8edf1dbc54d8770900b10943b7480193c6081c0fe47fd99b610ac66e42f39b6e0bcc6dc47f98fea035c3f547f798ea18d463b47e58c261f923f4c55f11de107a09dc9e10c2a04ea097c56113b504ae5d08b9f025604bc0b840ff81fe14c2370c6e10fed1f9630c89f68fc3361c6ce407b80f617223eac9e904da1d823e9c9e3044e07e23e8c0590d5d1f3e04c80910a191f3637087f502461dd21f6c22107d91f2e1c581730dc21dd23e2c2e305991f0636b87428137165404d859a8f7f38043dece131c451ee617d84cc843b08740b847b78cfe15441fd8589060e10dc19247b58ac2164a3d9c61702e51ec61688a4505991eae6298c688f4f16ac2c947a58e822a543a147a193d20d8422643e389121fc41e483e30a211e661ce83988f27185c2f7479188d61f5a240c617090217ba3c7c9d7082e1d043a580a114da134a3c6c46107b51e2625280ff0b791e0628a8a750a1d1dde36d873f013a1d1a3b3c4170a36134a3b1c51908fe144225cc9e50db625b425c47618e9a27a23adc41b12221cfa3acc48507b51d561ac83448ea3) (q (ReplayFast.packedGroup 6 0x27fe3b88a6b0ee927e620b8172842f081410b81fe934f109c37d49538f0e05ca10cc9e3040a08622c4c6ed10de12244c18990886f162421b464793fe2804323436b94020daa05ec9f9017a254a45dc9f9017a22ea311ca010c4518364ff860c847327e405e89a70471152605e89f90a9119764ff865c888727fc221423b817a08ea185c0bd13f20c2a302c0bd13f218121e6c0bd13f20f322a3c9ff13f202f44d385468adf02f42b7454f817a27e42a74901817a27e44804311817a27e418841c7817a071a237c9f908dd0f2e4fc80bd079518a64fc8628801727e40058c4718b90fee50083fa886f280421b4a2b93fe3572513c9f9188928964fc8c42944727fc6af44b990a212e2510c6a509b6287e22f8510943721bc21287ca943321bc27ec4270ed50e8627e83a107cd285e4f5839914720e4250ac9851321284e25484db09e10dce07d8372941f0b3451282d4941b216427347b38c2a1eca505c0c105952826254886f0ec621f2194c9f913fe02f4185860d0c3e0ca244bca010896225a003c00713e9158e36b8562940f32046258600940b27e405e856f08de22741884a038c02181e30382808c3f187c6944a019cd2261473549ff9aa627fc6a9879d1aa927fe4f2828d1aa927f6637857093f7277c3bc877f0716119c1f4c3e90209186e11281f10ba50fde034807101ea277c34284590a62119c1fb41058712299c1be40ff820a03fa2f1c61b03ce27821f4c45907d2178a4fccc39035e30ea4f9c9e9069e0cf247bc9e118c231b447b49f181760b9c16649ef9256384a38ac7130e2a05b24f6c06f00d61acc4f3493193ce23b42de469190fe1a4449846098c1209ea4ecc9e30442256c0fc49d598ea079463b49d393c6088406381f885a70b4c52482d091230efc44849d18fde2a9c3f649cf8d320cfa4d6c16d12721762184c84310b20b52160c0bd17121484160411f817a0c2408f499398aa31a44d641af835e264c4f149cd810a0e224e5c69b1a6927264f2885108da13da4e3c2e3015e0b424e2c5b90b7605b24e1c9e9077a238a184c3090a412706208871110861d12471c34f067d0b964708a9f11c50b6e16d82e4937f12d437d4837850231fc64a47d58afa1f52140c9a7050109ee4d3827a8603269c1804637934e18da127c9a7049d0c2e4d3830a8653269c19446798956210c41b436b9c120c8c709836b0cf237f43118df5093a388a4dec9e3043e07e24ddc0c500aa00ca4d8c39d073e06620e1c39f0385075e4f183bd136107460eb81d10499219e02c88668f7f106c4ed46479a3a34dc2a1863d1abe191c6b986631b0e0bcc6ce867512f61efc311481d990615c42bd881c93730e041d688dc8c7318e44ef49b79306121c4c849b58d3213fa4d9c9e9069e0cf24d8c9e311b228743e649af984616ac612478b9a7a1e2c69f49ad9902312430049ab8d32107a4a5c09b1296166a3e1c7c3083d236e46d8aad11b926a600281728a73275c29c841709c9269e651820f194102c60588c111831269625986fa93470eec3e2c2890f8926864f385610db6267e20f899b955a12924ccc8ef13ca1acc23483728a5b149c296817280871b9c213816c807700ec02182aa81c3275c0b2873701c116fe04180df00560aaa21ec5af0b7e27844f583ad05120eec21e499593ce175c54b85c0932716fc4ef4199833206544fa446388c60f6a4c8c7eb154a1fb24c4c87110c60b5247ecbfd0ae6276c6168c2f1042303c2b5444993c602ec10389e3089207f237cc25b0df11ff64c0800887db0fb44f1457f8afe1f5607d81728eb715dc6cc42e585ca27d237cc2df05a91bde368875a8c6727a41e187d48c5718cc3158c7518ee31b46308a3d18bd05761de84cf071d03662ea80d909cd04ce0ae81328ce71be437b467193ce10d44fb89670bad0cd619a8672861b0cd4338428185020c32134c269186102c60588c328ce723f4339432391fa380a189c3130ffa0c8c69349718626348a34dc3131a410cce6d883328d2f032c4b8420f8d2e277c34d820f13ad1a5e4ed869713bd25be034896e8f6f21444c4420b869e1eda0d5c707035504be103820b025e165235ec6bd13bd2186342886092ab12a4350851d0a1d00961df8024880310044f4467d8cfa278a25dc5bb08ca12ea2f3c8870bcd1a26133868886f30de44f3424b801a092a49ac05512a916de3d685b68dbb24d44f1431986321b722e6c5cd13c911e62d9845d08f20f6a37ec6fd13c51e7e2dc85550b06153223bc5bb08ee117425d42318f3e08c2275c3c109d60e524c7c1af0cc207e22b9c5570ae5177e11286a504010d562ef89e08287050c1aa4317862e0c640b2498d93d6133c1c8498b840a13224c4c46d12f9261e20b8744848f133c123497d8db625b43eb497b9b5e0cca4bcc96d0e7525be4b789e692ef1e6c24283b492e701640194971819a05924b7c6b30abe175a4b5c5590a99258e47686e511bd25864f583bf0729257e11281f89287277c4a1845892bb0bec16b495b817e030c0b249598db61d6a4abc41b13ad0bce179867092ab02ac445495385820c442378821181d0ae615c857713c923fe6cc844191fe36b422049519846069c612494f93ae0e2453284d2929b171c2e2816c9297040c0b942b99b1e0ae46c8401d803a006c09589d70a41187e69e8a4b1a7d0cc630f8330891f) (ReplayFast.packedGroup 6 0x25b4384883d0db6218c376879116392c8648488e90b792c7e13189f2963b288c3ba856707152c6e4b68699069e1fa41f24ad1867a27cc568495d815e257258cc9711a6929de6cd8332815306cc054486b88da1a1407d420d841a070a3c8c7ff0f211ff64ce886b0ff910e653b843895a71aec485816c8ba303044ae446988d21742249cba109262e7a568c6990e8d061e34c834f030d1f5e23487ff0fad2ace1798ad08b63110c5138ad28453275c20b822909a5135e4f1817b140208fc55944b58ab22652258c46d12da20f436d84b5096205b42ac85b101de178426b85330e892c5e0b686bb0ab2129258ac5ff15852c4e0d8838496231b4c48b4b0f8b5e1ecc2f4454d8aa61532192c2630196033426789b2860f0c1c192457f8afe079a586c5690e292c2e0b6820f0b6203ba2d6c95b0b592afe4ad8abe961325045394b07974214b45cf4b0593ae2144208822c865b0cb4193838e94b329641c84b0384b62572520c9df0b721a145204b01838e15aa57fcd3515fb352c5134afb9af6183a57cc28905be283a515c08b0b91235646a89e282632e840988b9e8f172a4c515878b0c1624bc3044af7877627a257acd15134d288e4c186ed11b51e963b780910f49269e2b6853f152518de1d089fe88c712bc23145bf93ae16fc4f244a78e16129c4d343138c6e0c4a127c24f062518ee31b863a87f7093c31d430f87f60c3a183c3fb060d1976511865c95e7288c6ba4a27944635ca134c269144d02c60588a268603326c1804a25985e28920bcc17913ad0fa61f489d693f727ec4eb415d82ba27aa54cca9913c513a627489d68bb3221c2ec46258f2e1892500ca0113ad2b1e47189e8887f0d3c34c843f07f925be036896e837b06bc0de4211841e08423d1cac713c516ce3d185b289df222427744b989722792578c10513ad26fe38889be8c37131430d44bf8e1612fa478c8f113b92bbe2e288890ad2113a02fc42900bd0506482814095970a4c1c7427b959609ea46ec15111b9271e14489c695db28645324aeb907a22c255bc569124904ae5d08b9f156e04aa574c41706fd2b9e14482e30f612b964eb8851045a10444e2492593c212244924ae3811602142e44ae191de15941724191893e064421a4adf93ae127c3598469020903be07789de95bb1a94504436b9cae0daa480c90104f52b6e6458a7295b331fc3034ac39586264a1b5cd891b3a25ec19a836b0882366436ccd7b1b0515261bf86b30db205ca12bc28904ad0a062a48280845b08b44eb4ad78d66239256ac9e10ad216c42fc487b8912260c43d851111061acc17288e50ace1b9426d45f78bee17c40e7463193c20d5428585690a2b02040b644dd89b6145426e44ed98ea31dc276863095a7198c6c382f31b3a2b464bd8acf9c12279c6f9849d0f792b361bf87b68ba31ffc2e8446f88de17fa222c06d08892b2e62489008df30a2437c49d393c60efc4e94ac98f6617e24e9c1ad13a51b6637286d907a509061208332846708cc51248fd91fa2892515cd4914552b1e25486a515312b1648285e095872ae463f432993ba3044410832894a712e452987b69583363c6cc4abf844e080a55ec1cd027605ca55dc87f02092ae62bd8c60956f00142964ab593c61b7410080b7047d0456371811511c92ace1078452817b2dcc4eb8bfd13b62e2429080bc956323b437188e4955f1b0427f41e780e201ac03785ce83cb31d463b892f03ce07942ba4205840a080a277c5b109dd254e69e8d3f0f16254a555c4250239290e52184e691272ff44ed89dd182220844494849909228aa554c9e30176090a553c03d13ad2a7e6988a92822b049408a4a9d99320c0254cc5af0d0a174a22fc87d09b6117a54acc2d144916ce23285b29527351c515425584aa1aca449c56b08dd16ce2d9889287cb21441f24a918ace23bc2af8a8f8c2a160253dcd4b0cc6288c1798d730cea361c53d4a8d88de3152545c46f0c012a2668f8d309507351c5158d6e95031acc4704a0798aa281a53dc92d0c4529d6002853494e324ac72b8a70940f317c4a08c69140d29ce64a82808c0b2dcc4eb8b890a421812538ce131c46154444b4a6f8d2e080a2a7c54f04f51ef633a892b0f7a188a1f2c38b07c91a2620b874089df15a44b540ab80aa02ac34443a189de0e82536c97511c929a6039816c94cb05b425dc4850975298e17489f494c3182c3064a5f8b6216cc0b6444580ce0dfc23f84448b9b1ffc2e64a5d8db222ca2a2c9df12da15122f1cc750bc631da52bc86f09121442274c4150a3613a252ac21f13c1291651c8a448e9710943a5876c94a3278c06387d28c6318c44fb4a4f8db613da231c5c708c529364ba89f69497089436e4a478ac2250a51fc1af035a128a2bfca87147d02664ef846d020a139c04c857e948b28fc43e4a4381320e22520c46d01df25b40774463890e118a312c6d30c4912e623684b890e7038c0b9400990e6002251fc06b00de28c243ec87b10f928f6035887c947301a40368a30946f279c36c89308bb31b4c37485d8822b04544ff4a3382a2063a28aca750a2928c635988e508a21b8c517c56702e5253e35984508dab159c22843e58f4a105c1c1411390a2277c23683e5082e03ec1f489fb0daa27fc08987d682f3253c269841d02f1085e10b89e2945b278c102821503fd280625a841109cd)))) (q (q (ReplayFast.packedGroup 6 0x9660b2825912e52ae62ab89dd1822306455c4b4198a623dc637881c948f277c3498a46967f067c4ee4b3d8596133425689d6958721c443282d0806b10a401a43cb823e155c60c8a9518aa0f2c56189de9677388c59cc551112d167e20d89110b3d2576171895c87b716ec1ed4b3793d20d8418a858a966b27a41ad8b3386920cfa598c35b067d261e3bf8986965f1c343a242c5879a0b12480cc6112012cb648f89fe96570bfc17b81989653059434089ba945f28bc308489b8d021e822d9cd150b65225e2258897086e0f14183471188f60f6a175c2eb11351ba637486b8834b308c61289dd034a1c42593c19700a611ca50ac6ed14292c96376886f0ed52c8e43882fb0ec517962f289e68b9b24442e644e593ae214420d84e495d71c2457543b985f20eac1dc4035806a0932568c22515a12c76173829312b900264bf800887c7220c1f14b1b864227e258ac14502e12c4639b82cc88cb11942a24b0f905226bc0b9455d93ce157447784fe960b1bcc04d4aff88d62c3a57bc22f0b212bb64438b1092b321444ac49a193ce277c2f2c96d1341166e24489e08203277c2ad859b02021792203c9e70d66170451b840695d3231c0b64035806a062a4d0c9e712222682572c3c3067d14362898a7d0a1926ae428841b07f91c460cf8170833b06744fa427d8e2209f24cdc99b135529961ba8a6495a305441264ab990662ade44e8a94955338ac2a84aa5874a13623dcc26d0f712a6e4f3855d11de170a543c55d09b5298624287ea84ab23a4475825494a725b458b4a398d0627142514a3198a624fc5394a0b869e0a62419c57310662892115c6a5045527e61b3844c93930bec50549b79892314c58a89de92871a1425b84a2913331fc18043c5878a27a2445c11f0f462dd243ec8e5150e2382435c9e113062ada400c69b15fd1fc64eb84170a3617523f7c9d709662c1235ac6b513c107ee38489e10b5e07ea3ebc4170ba91ede55289c8889309d4224473f9a961972302c6050d8f18242bd89de8c17278c05d88008bb327842c445cd8db61cfa2d9cd290a7e29822b8c2dd05ee0b422a1cc5312810c3e4f4826313650a8e18782a289631fc454d87ee813302644f3444984e612c21b5c6751ade188c6c4892c845321ac4ef40bd8e1a0cf204ccaf713d202644ee8e2b017a27a44ee809915ee08a42d941858fae1aca089c86f10f502f61b083670bfa06ac19c8321063e1b6c48f89df12da25bc05e89df06720c8418f836113b60d9c48f8737030a173205ec9d710a211b43db80bd1616290434288fb15d2139a05ec9df13ae12e4428896d06420c7c2fe86db13c202f40608af9059e21c437687d7144620bc4db836a817b14fc6948bfd120602c46248c5713b620845b9811f0ae62a546298c6f0ae2002c31589df12820c0418986450bfa27842bd8c5f13ae294c6c784b9051225b46f98321063e369405e81130c02278c64686070c121a5c4b88d1f119e150c6988d150cba2a4c3058af30c1a19946b882f31b1236744bd8acf1cad0dae2b488a68453276c58f8d151c560d841b388211b4a1b6c48f8bfd13be31244b6822913b611242e6422993ae2dcc428846d0f6e047c60888930ff615cc54a8c530bfe2b0c1b589d314821a142ec870d0e0e1c2c19e88fb138a1a6411483e88bb3275c4ef868514821edc3fd846d10a225b436d85d90d8e23ec57283e886d715dc29f8d29120602c40058c4918ae18ac08f8573152a314c63785710c761914180869b1a6a352c32e8d7b0cc6277c5c485890b9a14846308c8d12020a0468f89a70c162bcc3068d7106d51b1e3bf86c6905f260c51c8a3107161b1e3b780910e891736376886f09760f6421284270d7606ac0b68ae106fe0ed423f85cc8bc303ac2f045cd871615222d9c9e10b11165e383870b162d12c64f1823f1551044e4eb88510356277c25486850ece2b9411686c70e761c8408941f392da07ca162c60715720a020f9c46b0b9902664f489dd0132277c48f83670db625b42fe896f03e5026604c89e913ba2bdc4ed89df096211244b683670bce1c2441e86db123e218c37687910eea165c3bf838b058a1bfc359838f1372159457641f38e1220f443186ed0f2207ca0fdc8690d4a073426b4185905e07ec0c2888a89af0e2c26b86c48b2f0cf456886990fd20e2a26bc425071912c64f4891f13ba0d9c1b089df163a278224cc7e50a610f961868d6f04822b3a0c3cd99066502664f489dd13b620f436d8af713ae277c4b687b7013212ac0c385fd063e0c844b78b0b045a105c1bf418793ae12ac3db846d12da179c384883d0db6061c342822d15ca105c07d837e830f275c25589e3088e087c0d682c903fe0cf410786c7163502664eb89df0f6e25b44f489dd06c220f436d891f15ee27840c385fd063e0c844b7857f013212dc2cb822d01d227e204cc57f13ae11b44b6883d13c61a5c2558899035e0264107886109320894434887c830f27844eb89df08da25b44f489dd06c2179c384883d123e2bdc4ed8b1f0962061c34285af045a23d407d8943082e05cc2d983e4830f179c38489d7163e12c44b686db13c6135c0da81b70d020cf40c3847916352c2e4f18697088d22664eb8453041e136c57845b3913215fa26bc9d708da25b441e86db0b66061c13982c909ae2c2c2294187867a1a640c38b16963b) (q (ReplayFast.packedGroup 6 0x13d20f0c7ad14c1077e50c86ba83b72f4c4ee81f5063a248c4828149002a003c4f586ed13d2279c0fb81f1018e21bc253886f063a248c0a486ed0b1224144f388ef00e201a40ed8a150916078431c8be513bd076e4f5890500e201a41c781db03be0a5c161848b0c722d4c3f987c309e9129e4f282890d56277c5f084a70caa19841fb853111b618d45ec83f5091621d40f044a793ce23bc25386bb13292f9623684f481131a940444be393d60eb421d454d8aca15325f0c461009e01944e2868517a627ac5ab80fa97bf066c2d189da973f05b42478b9e97bb363c1588d9097b72fec0b78bfc86db1b5c0b9423586da08d25ecc429123e09325ebc5bd150a170a5eac4cf13d52f4e06680cb13d2133c4f54b618d321cea4eacb6112d516c66a585b087e7106c1f9457593aa15d44974bd188ce2bc25e7c91f0685230e4ed86f300bf24442b088c2804327740a485910042017a5e6c42911e129d600e882914ea06920d0c1a113e92f2e37588de97931184273442d93b6160c216483388c216da303c41b0b290a0645d8c490c02047c41989b713be181c14085e3125e00140d243e38ace0f8a5e3c25d13ba0d9c2264bc58942277a5e1c6ed12fe247447245c7890a278435289830b8e1b3a5e0c911083d281660889dd13ae2dcc2908a04977f277c3418464977b013c02b8bbb8e2a218c3b5450f81ea143a355c9850d5627aa5dcca970e81143e07c853081a7034c28780a102e52cee2b08b868f0f34c454987871a7d29e670986771675266e5c480ab16e504e63b581390ee52456437822a8083099c02040cf8176033c3a844e593ae1d44349846d14f21392378c91513350ee6027848f0de10d8e11183630771292e5938a4b06a92a3e4f4826b0ec1156e2ad8a8e830311ac0c04bb780aa27721cbc9eb130a260c1cb81ad13c107ee4f081fb0d4a04ea5dac9e904d611325d9c0b7007e25ca5d8c36f175d28464ee818d1422063a1dbc48913060eda5d7c58913c92eb60d6854393be31242a146e782da1b9c4d64bab8b4e000c10e4ba98b7a1a6419f467990d21c2433c4ba78d32247c1a14ba589020e2a5d1c69909352e864c2843a973f24e458948f988ce23e2501c9e118be15ec5014acd86ea2b3247cc9df039e0e844b4890d11f1021e03e80870b912e7613a893493e3098c4f84b9b8e1a11525ccc699166d2e5e54b8744972b162c5c9c35b06ca27d247ac9df08ce23d25c8c77f07192e3e1908292900b1dfc4024b5785120eec4074ab393d209b41af42f193420bc44ed478b9be636243368b551565188e6b78d890cda0bcc33a8b570c45166e112821f0b36142a3c3ca930f161e1c69e4b8d82a2251a5c5c44114b32bec6cd4a5593ba05442b38a5504991bc62c286f089e727ac52c8394829f05440a784f2970f276c379859492cb2594475899491cf27a413888e6970b27a41b0831506852e0e47189a113b52e06144895c96ff098c47141478852051a5adc46115e122b64ee8361115909161228746969706c40d9826a8df71c2c37d4b2180de01b458348bf917e22dc1ec4b1f87160e3251ac0eb0d6509fe438827f07b109a61348c230162240c5fe8bfb146a30921a8c69906a100ae01589d68b2f165c4f3405380a62772162c2c513bd2c7612d8b1c962f2c5c4f3428186220a02082c10513ad0f2e17d88710dda0f62188c311079528a61888b4a820304044ed49f993f227a2192ca2906492c6e4f5828907760e3a00cc7090e1a006416546e9910e1ba2589c887122d2b9657289e895ef2c6c4f44aeb95ee2772505c79515d5250e4a189e291c7238c4f442f184ba282a106c2f104192be659089e68fd31fa44f348af962627aa234c46913c907ce0f989e48fa32c7c4f4443b93d610ec1c745fb85222d6a25dc8af13d110e64f084390bf509be13787d088c71e6c23144a18f3612ea1c4c2eb0941087610e8d8e803f0eec1318af880330eec4f440178032005c0d2401b803e006c0d241798712083c0bc471187ce125c1c6445b88b61c422a9c1af09be0e4229bc55313290e061c0853696fb121435d4b7b93be2714407845896f306bc1c0838e908b260c4224b778306169a5b8c70d16a52dbe48f876c9473278c3798a3896db1a044d14b6b80de144a28ac0f10a292da617082d903311cbe397838b0e56036259fc42b054908766c882b9043915f66118c2510522cfc095451389b605cc23f85128aab15f44ef442d93b61554461404589661bec208842c80572794171807f16ce0394154802b00892d9e4f282e300fe0a9258ac76702e509165338742832b06540d182448afb119c2be405388e606340298b1480430634010824c96cb1a142ea8389082e2d8e23386b296c305441264aa587562a925afc9e3047e256c3e94b5d93d20c8419d4247848e05925adc07f01511ff6352891d0ff92d664f087e50b5e1ad25abce231c2624ac4bd8b558db2367a232c46513bd245648a89e696a71a6419e480f89be285a403c807101e27da5a8c381071d245e3688916969f02ec5734b4d93ae210c3b34b4b879629ca451c085114611625a4c08505490ede43283b6915f0d9c12e88ae968f1ddc0b94b4580fe03925a1c18b02a211cc593c9e10d4a0d524d9c9dd06ce2c9a07fc0db01fe05ca176c9dd06ce016c57b412993d20ef44d9408393ae020c176812901bd) (ReplayFast.packedGroup 6 0xf0454c4015801e00540df489584e609d40df48358e1a2c7a187c985061d1b7e4f483bb08991a261c586890fe900b64ed802d0dbe00344ee82330c86224c0e3811f17122dcc49a868113d1207634d86451a6a110c53d480790d624e23e1c9e70dae23b4360478b93c231840d68c49191628c2396c9870efe105c5dc46df93d20c7c11981be8a87278c6468bad14e506fe11f8adb0d3a150a0decc191529055e1268c8b14e60714017824d0392054c0de8157037d07164f08c61038a1b7a38fca9d06022eb464546df98ea24fa360cbd713cd191e0db81b312822b6a321c9df189226dc5398a03035a322a320c9eb05122582319c91f0899173e0d688d4820703dc081845088671bb448e876c8447275c26d8432842b085411189f48b63267c4f3458193ce221c44a445793ca1e5422b45638dbe1b344d6454998da320a291cd290a7e2a7a271c9eb035a2f8a253c0cd01960c6a20fc04f13be1a144e284610abe11621a9c55f0b9d0cae23386c10a610c9e13689e8858f0b1c4f4431d899e1d82163c4cf0c650a06033828083ef345434d81f6858711b4278406180c22772140c069147909564c28abc83e307c44f4420b89b6053a0fbcdf31a5214fc69a86450b6107d6396877483e30d9c12e88e2831b097456341638bfa247c19388e4829717f40a8832b11bd03d6359887c81d7058c291825481af05140c98a1081a72f7c2c0408f8d16277c4e2856108c2116203bcbdf031901860a5818d02c2172a026c149063a05840c64021818e0082021c425172100864ee804313c22f4c0fb81f500421e8416182bc804327ac0668021009a0a2414989e502fe2f14453404d97a607dc4ee863300421c34073833d16e21bb44f3849d1c12010c4f081f51af6395c06b8da51712071c2ab80b1001602ec4eb852116e62ae462c862b11ee21bc7158c6101ea37cc2628391071e137c02686330722137c1c786ed10de279c1ec842501d623b42b1404d863a1a5c000804d13ce18cc376898513ae21bc4f487d113b6034c34580eb1562222403086ed10de02340b684850fd602944ef871f10ed01863b682c7011e01dc10589de809b345455083d90c76304450284251326169c075830100de23b436b869b0a92107c6b3864713be0a042b08bfc8043010c4f08bd303ee07d405d89d713ba18cc06689e901ea279c0f880210dda27ac437891f0e0a28643ba8425058e10ec1c789e505260a5c576837f12ee20d2010c33b089a0d0c161893d0722052418e8021009a06340b0806100960d4c1a842c790de26140758ab116fa0442075c9850dda21bc0b98a0908fe193c32087ed01d603740e740d797a6277431980f513ce07dc0fa84c5058e0b24384844d0f42247c592842501ae0e3a069c42501a61db432a8641013a028c27140d380d61094069876c81af1bb450c8865130a053406b8ab111ca1ebc49c81730722277c2dc8559094e137c32080fe8c0f137c1c844a788fe1444074c0e90fd9053e3428bd0824b049412240079b1e36441588007100d010e2538983018e1a940a789e50176275c23180f513ce13140218643111215a44b144a7898a07dc5e980c7122a032c0f889e9179a226c4ee430f82a20764492414f894e2f4c0fb81f503e213145d0830f018e24544ee86a5091210a40a7824d06c227a22f7c6d10489171636b82448a9f181c4ed430f97a6277431988f113ce1f0c4448887018e131448a842702da03d425381f503ee2f4c5d085c50d4a12242f78a5701c6254c6948b89038e2ae462f8c1104d23164636881d001618ac4ee8925119238ac72b89eb0a42118c6b3814d1b4a02ec1448b73140a0e444ef8c49140e280c26f857b08c20c044b88a47062618fc69a89db17fa110c6a5830f1042289c68a854f0f16347445648f18176275a456c9a71add1fce4a48b8c8f871f0c2e281f503ee2f4c5d084a703e21314063892502a2190c372887d17b224523e1c9e711da190a367c0970ee9190e07a80bb018e2b744eb463593d209b41af43c9891221941e445c790ca21122e2c5c7018e07d40fb8bd317c61714372843b03b22e844f381f1098a277c3428915084e2f6455888db0d7611842fb45c78176275a2e2c0f5098a02ec06389d709b61a9452b445f8d0a23d2021c48913ca245422f886f084e010c3fd83750fe5129e2d789de872f278435284890d9d03d64f480f513c2279c0f884c5018e24542148427094e17144a680010d2e23c42b38396894f278424486a513061b3a1cbc9e111de171c4c186bb179605b207ac0f50176275a0edc91f06ce0536444839681eb03d40a689e709be277447781da872f218c37681e10d761c5450c41db93ce1bb45e981f703ea27ac1cb839105122794066863305860a4c073817f178a239445381de81eb05345e980f513ce076c35d8427094e21bc37689dd0c660f620a6cbd303ee07d40f889dd0f4227a4456836117be0d0c34c80cb0d020534482892302c214064ed841b0b25076e25381f717a603344f586ed13ce23bc0fa88e503b6261456544a783ee2f4c07389e903b624f207ac1db019a2f4c0fb81f501ea26141c7829313d503d65e981f710de12144f4817d0d02039c37689e711b603d425387eb0c86029428044a782fa076c4f586ed13d22f4c4f381f703ea03341498681071e21bc0738485130a236c3f580f9014a))) (q (ReplayFast.packedGroup 6 0x23364f489eb077617f43d089dc87330e644ef84df0ac224a2406c1e10d7517e645d88f683830704406880902e5138e4f489eb077625dc4f588d111a6233446588870bfa138c4cf89e511a22334437899089c7278c4ef89a713ca138c4f0844d0c6a1c344ff8a190a66297c2fc49a790de26424cfc9e913d6234c466828913be2c9c1c286ff0bfa25dc22649938ad62a2a2b8c4130ae1261e3d681be92ef27a41b089dc8d73229c35c42878836210c3a04079850e01e24b8cc691131071e0e38a2518222c023dbc4b913c91e962b98a8d0f4a2fea25cc6db12da1edc25c42658c520992127c8b3117618ac47b824e92cb22244ea423b8d8e08ea4b0cd4d144d255e6a68af28cbb353432e460d9a962bca185c30b0c1901464b8805092a725c469b469b8d360142180cc81060125366408a7284d309a462b494984d23162005c269001502c60588c56917702c462c48b38162002a2ffc8bb0bfd180645d86008ae722ec62a411f823e15ca2abc11f0aad071e0e38572809b01344ee46f196ca275a373c9111165158e2b1816c857b1bc44f341ab802606aa0d4c2bd13d5003600681a8811f013c04743118e2a1b9a162c311058911265248448924324844f14947899e27aa473c8e713c900460db80108a6f222429b435986b227a2343c68713b9222e44589dc883f019420f418d831a27a22e7c5cf13c5053e0a789d68b6b25a42da494196fe27a22cdc2270b35097e12f8bb2927f25944f343b980ae0ee2192c32513d1134e26989d686bb0d744f5454d911215320f0c86503c109fe48f827e8dd31c1c374493d8f2e2bb231cc0690c7122ce2b086b30db625b445949358e1e24c63d48b1291631c244584921896624822b8c9db0d062cea132c62b04c9093e54e824e84cb15c4127403f807e09944dd46c7838e155a2f1c6c7190515264f08c5f0af615222bac5e3002e26bc2ba46c798c231b21e6c3cd0d8d249e6948d31109124060b584728bbb1f942ee4303923a08de1f389f712361dd211ac237060608d2363c6c7120124961df8b4e91fb0e2c5cb86888eb718743ad449787ce125c3ba48f593ce25ac2ac88c10b8123c606a86b28dfb089410f86fc81d703ac21a48e792da293a46fc9e906c2238a2c0c9e712da1602323c64713d5161e2c38a7f060923166b3861d14b106ae4eb8737168904364438625021a06aa456c6ed02fe24144ef88ad0e1a231434c83bb04da2f3c2f2858b01320dd450c48c593be25b436d85b0915b277c4b689050db616c41dd8b528d9f1b3c3b5489b93ae106c06c489393c216bc35281cc85bb0b744ab47a5904227723a6c77f0f4916f61dd831507350c5e3a689e88023004c00883bf14dd0a965d385bc852b24443e040278e1a09b41c5889b071a09d44568317052a1c34136838b1136224c45680270d92277a013c70d04da098c1c58893113622b44ca89e713ba292401382a50b861a645c289ea862f0c5c4628a49174e094c0b98424918b1bb43ba4295852a27aa152c4df085622945b382a513ae0bac344402789be009c27948ad8e1a09b41c5838d084a05cc4f388ad07162774386826d1136279c36b89310d3229245c289ea915b2a144ef489b91a2232c3ba4893918a22f43ba453791de14da1a2c26307760d12445c05b07fd1e4e4f483bb0fa108b64eb84b70459134e3c984d290d3279c2ac86c88f6b276c02e804f1222104c5c347b1930a10ea1e3c307078e0a8a36fc699069e279c4ed86930f6918e603886388cdf277402d8946835306a45154647862a2f8a321c31f1391002648e86a9133a002231fc92b14f10d661ac8b328c7b02644f2403d89a20594135803d12e515c65a08a9c89771a0c3428aa713b50e4e17587b086bb0e5452d839286af27a40f88a5b09750af634e82bc85d30d5c1ae89f481af035c4ee41e993ae276c2a78a87086107165bb821c837f1bb4493415785c62c42028c63d0c7e187c69a4015802a2e240e388fd1126190a016cc491681005600a8b75023e23f44498642802b071411986431126047c5b980150a862774028802d13b606bc0f48157046600544ef8c4918a6191c34089e882af24d40df8bb10026277c44589df0d0a12a447886a502ae2d4c384884313ce23d43448875101e0e040fd41e98466190c449811f16e6014400a89dd13b6277c44581e9112a27a20f4c0af126a19bc5d741c593ba08cc01689e9077600544738923002606fa0abc9e904c2226a028c92513be08cc3c585e313c206b46458a7313be31240d881b3115a276c4ee8233112608bc3c58c53023e07145b98051035a06cc0d889dd1892314c117805b02ae0d9c4f4405180a224d402a870d02ae063c48f81970aea1094592405193c206c40f4886913c2277c4ee82330f1600b4174842900a215d42b8870d0efe0e322b8c8df0dbd0ba64ed88ad13c206b40d981b113be27746458a73189208cc62981c50f1608bc0ab818f032e15d421288de83d30a4c0f486ff13d107a64f089dd04661e2c0f481e3005a02bc4f486df0776283c2b882e9172524961198642924727a41b38bb491e3247c36f48df923e1c24592456b823e15aa456c8ad13bd145e244886f0a2d22b645689e9077611544ee48ad915a278437f89e8915b22b444589dd13d21154119889491170f0451d888a915b23f44498642913727a41a78129067a) (q (ReplayFast.packedGroup 6 0x359c2878bab11ed1bc64f58289142e1f4423880451b4a38ac1cf8b570dda395c34284a30de209cc13a86ff16722c6c568850f07560d6c19582d310e22cb436786c50d5223e2378cda508e21f447158b35089a0b341b2832a8d6301cc1ba448d950221e2195c2d905420a6c49d8d671b1e22640fb40119822002c28486c71832234c4a4862b0bf2345431d8225085227842c789eb123e1d4c3af8ba707662f3c0738591048a065c0b386810db608740088d67191623da022cb570dda089434288630e120cac38488430dda247c5d3804501ce25942c889390d0205f4569432b8eea1b3c3bc848d02b6265c1d0832b039d123625b86ed0d0a250c51f80250f6227ec1fb88da88e309b452f429984da0a62218c8e911d60a2418f832102ae1bc426a86a081ab03544f284b913cd035606a89ea88172a4c4ab41e7909a1dec3a0410790b20b8c23840d58d0a0354328854f13cd035634289db13ce24442b08a7d1be61d7432980810b062b2c6d28655191627a472b8e2b03ce34a460885090a7e35ec3638c1911a6089421485e51ace03544ed89e70ac2244420d840b0842123423085f281ab169c3b289e70eba194c04089db0b062b2c4f482890852098c46784f908621ac405a84cf0c66041c06a47659a2a0654352475d8d0a153c4f3442d93b6106c342870d0e120cf4507869910b20b8c2168b028bd3118445345a38e560e243ba41e793d61d943b489db08360894342842913d209b44d0836713ca12a414481e713b612a434289e70a9e194c04085831595079e48589e71222158422686f50b2629f41ff8ad10bfa0c7c2d18a7b03ce055c10545cd908601cc5dc89c08b87279c36d8a52893f042424f458186fe25bc55c87e88aeb1b0426f8b3e8abb1cdc57344a3898a008425144b18ea61da455d430198c231a4576830087cb2a4c6ce83e4880f0b7c12d85d087332c6445542dd906e15d44a642db9a3a170a15eca8d14ea15ca14bc42714c906865ab85c1024203fa0cacc110016252431583fb0c8a110c33182f313c217e41e78a9d1c12272c24e892c8267363c6c881c5056e0ac40d0410b951a29e2083c9db0ac227a4131868506760cf45a9836506b629f4083868513b6158453e82970dda0894214846d12da1e6c3cb8581073217a4379844f11122bbc0a889e1031e0e9447881950eba262417582db12b217344eb82dd14c5041e4f286a5084e27845ab82bd0216041c04786ba820f2d5c09080ff0d6d035620489db0ac227a41318685067a2d4c53e80d51112221c47d8ae90f1a121206ac6ed0ac2098c06a82df0512262459940d58ac22794236896d136a157420385e911d226641bf810701aa212c42a84b102660ed22c0c5810f362ba259dc56914452ba64ed86f315d1049e45b812695af1fe456b4991801a021422c81cf133e23c6478899094b7024c52d4b398dda288c46d86ab13c12cce589880f070227843fc80f49627170409080fe94fb0254048859294330d9c5c145098a122e2224fc8e911d6127c26a85b4924f182468f89268f0f359c4a68d1d0b861e1c3114921800229922e1c953143112364f389110ac2248424686bb0b8510c64f389db0ac229f435086a90d0a153c48887b5086229bc32a8857109a28e435d84350b871b442e14b039792229a579cc6118d2278444c83010aea2bb66248a8a8c47359c311454f8a9e276a56dc5fd101d10264f4831508112b2e49c8a348a9f15842a74ac79216248a161c09301220b0a496c67515fa24b22cfc5610b3d23de72b88f7153a07da55dcd3f1a5220023ebc0930fad0a1e4888286957317f45d14aa78abe265252dc09106f927ce13089f286a7279c23384610d661aec1a989948bdb1abc34e43418e46296c1a045eb8bd617b254fc0fb09e2038c47e45ed8bda1ecc37188da92d722244b5444f9112113a54ccc8d0042322a543c9271add2a0620f86ba94f70c5454089e692c30a2416f8b0291572bf44558960925b361c4968b3894f331a44a6463f9b0e19946ce82f312f618fa539c3a9074627d23adc61d0eb6367c199830d0c7d29be3428b5a94c315246258b4094bf27a41b3844c921727a41368af685871a14161445f88be277a375c16d12721bac4854a5d9782279a52cc84315e2134c208893908c22b4a527c9e7110e175a1f5c9e3077e26da1f0c9d708360fac1f04a49898a0b32007c00f0d3a04f2105c20b13ad28f6437884488e3226c2384a35908622c2462c6090aea09ea0fcc2250d4a07e2173c26305ce28c2347c9df0d1e23e23adc75b118928c61dd8b109457268413789da9033278c056881889e7137c2794a27877627521a2c34f0689289639f861f0cb9286657e89610c3f187c69847c99aca1f246b34a07841e1a0c2294a0593ce15844b4890f0b61156e35981730b46156a501c56113cd153e4ed89110a9d27564f4868108a9047e08f8a25182215aa4dbc9e3018e089c0fc494d9892277c41b894d0af6318454549ad84c627a24cfc4df072926464c28977146a1fb2478c8f112ef26141d688e48203040406d81730d662972017c9dd00b6089c0174929971214842b748d3952a22740e348cd85c62332468cabb13ad2336175887691972a2c44e86008cdf121c35d44fd93ba089c33744e3809e1c5427e41df89c627a446888cb119a1c34136848503bd15c64ed89110ae1) (ReplayFast.packedGroup 6 0x17e454e8e5718c2192c1128429108628d45658863084603bc0788d290c8a110c33180fb1a2a17344e5877915fa24bc6c38d9d061a2b3c1998d991b0635bc5498d311a3a20dc6348c4918a502366d2808d13d627a44f383bb01c611c2046c08d021207dc5d5821d11de065c0c7815111b623842fe87b082131bb41dd828904c60b7c4c481f501f7279c1dd832b0f2503c63ab83570b9903be3768d91038a169c3ed819711de063c1d988dc81db057c52640d598d20b72008c9eb00220eec4f4401193d627a4112842900220f3c4f086a48023004435240458d32170c08689e680230114328801110a20b0c04089e712da03ca008ce2b008a195464585090d8e304460c88d30bf22a7411280d5085227842c7824f18c21bb44f486510ca6208429f8d7b129227946b380110bfa279c72b80ed0b0603c45fe8b01151a31a44a68051088603ec6f98e2b0852247c3b483b3128234a40cb8d15043a12c468e866301dd03ee57082e511b62eac0af849f01f6057c47586ed10c6210c38488b10b6a1f6c08487570d420642084c7750d9e1a3c36240fb88623694071826311ed03b64f2801113d2279c2fe8d671c56089406a8045085227842c786551916142460886c71832234c12786ed010219443298d7b12922b2c6d280e3011a03b402286510102194c56589e913ce0c8418f82890dda035413182df05ce262427c8a6f114e07d419540ed91ee363c6c88bab043a2044034819701d903ce5208229159903be6c38d3107c903b65198a7a811b38ac48f83b31282065c10e88f6802327946b38e2b044a0354022842913c2163c4f486551916020432886531af61a143e8847113ce2d5c0088da510861c2456580ed01e614dc4ca80db011900464f3850918221b1c60c88d3049e252447b8011175601a407d850f06a50236359841711f9011602289e50972279a022c225085227a402283cf13c21a92022c6a513ce03544f489eb1cae20846bd8c11001614243638c1911a6252431582250d0a10a44f085f90b1e0114715808d1b4a038c0778263067234541d889650c76065c0cd821d0b3e2ff45808a8d060207dc6b3810d052d03be06a89eb13d2279c022808d01c634a46d28e2b06420c7c2fe82891be614243638c111832234c2fc8c61093a382472b88210a7e35ec00589490c561a140ab8b7301de042468a863b0c8a123429f80d513d627a44f38045011a038c6948c11001614243638c1911a6252431585f90212345431d86451cae0a246d28321063e055c5b98e2b1be6318424e8e0910421a140a786570cb6322c54e89cb0e7e056a0a7c7071822002c28486c71832234c4a4862b0bf2042468a863b1af6035472b89e913ce27ac14489e1085201140468da501c603bc190831f02ae38ac2fe82250b1e1bb434284a307be053c51f86a909f210c453785d511ca25dc4538721133e23d2246c48d0cae196c6458a9d13961cfc0ad448d93d61bb434284a30c4e0f7c3ba85b50ef61aa43508237086a29b20adc52109f215bc5788a8d08da31a45768786829f196447d8c8b0a9a29045d58d6711ed04266bd80d51cae27a44f389eb051227842148045011a369407180ef06420c7c0ab8b731a5238ac2fe8df30a121b1c6088c1911a617e4630849d0dda3824410853f044a1a1421288cf098a00842518c8b02b6148427c8a9d049e15bc2188af10c8a2a34470846d18d205446b3894d1892063c2218b191516065c57e81e5124e188a077ce2b044a10a44f0858f0a121b1c6088c1911a617e4410800b129218ac48f87530ebe0ecc3918941139e065c0b78d15048a08745fe863b0db62c046b38a8d060207da071c5fd044a10a43b48687095209b40a882e50d5213e4218408d93d227ac02283210bfa279c1128429011a0ce4340896502fa109c375408d885203544f589e913ce1bb44f08289008a12dc43188430e1217f418f80ef0656089434280e30e1210a448f875312ca173404640e38d9e1dd43bc877d01c6056c4cb882b07422b5c4c28975092e073c084846714f605cc1fb8565133e17b452c40e3808a17f44f580d513ce03bc43187090dda1dd43bc86cf108612dc4f08685128622c42138025127215340b98467029e038c0e7432b8bfa1a14131834f0e461b3c3ba87790e621ccc39486c111de1acc2338a1281df1c244f380d513d227ac11284290eae0d5c1b385cd12ca02363758832808b089406a89e9085227842c789eb051214243638c111832234c2fc8c6113ce35ec00589490c561a145ab8c4918a631a471587d11a2a18ec23880451b4a0044281842901aa27ac4f489e713c20a2450b85091af6395c3e88471008a3694608800b0d8e306446989490c5617e468a863b1c5631846248c5318d20e7c5ab82250b1e1a14386808d0e0e2dc459a844d06ca0cac1668021191612345d588f71ace11b407782968a071bc432b865b1916140c139827516720544568850f031e2eac0cd88f70b3e359c236885101de073c54f86b10131140e32d8c8b0cae35ec06a8e2b0fa211c46d280111822002c28486c71832234c4a4862b0bf2345431d8c6113d60a244f08a171892314c634839f16ae0894214858f0dda395c3428b3516a611341b2832b13121b3c3ba8503084e1de43ae848d02e606c45d589fb01b623dc58885591242359a3aec6ed1af62c6c3d88a1511b6))))) (q (q (q (ReplayFast.packedGroup 6 0x7c0f3807913ce279408484a900221f0c504828913d21a14064831f0642030414f40c980221f0c504822f13d203bc00f82890d0a10a45ab8a17073a0e7c083816f141e1c341398275167201f459582d3138e03244fd85ef0a29079e4f08983090205cc20b842303ce1d7c1fb41e793c2260c240838b0d1209140f388570da205b42b484390c2622a21fbcb3b114d0afe4ed88c30ac2072a14fc20b0dfe1a042fd808b0b92021452d8af110e6073a105c0c105121a140ab83df0fae05cc105416f90b20b8c3eb816e820f0e7c1ce822f0512247c1b480e70b222cac13986810dfe0304169808b053e1722077c9e9003e0a2437686850852276c461841b0ac21c1c36881cb020e29f41228a17141e1d4c19c86ff049a0544077418f851227a41b3826d12160aa44e789c90f862822084c4a913ce23bc608800b1ace01e46d289e50512063c4f480110abe265415f831f06a6053c4888bfd120608cc45d862b13b604243af8ae1114d042626f8e571c561bb429f868502120e0443e88e505ca25dc0fa835d1b2206b43ed83d3860a1ba428a43819822002c5fe8903046622ec31589db00d210a448f83690c92065c54881c503e904264a0891f02110d4e4f089830275053e4f488ef0d821b444618c11001601a472b87f71c561bb429f8429029e247c1b48649032e2a440e28c610c5a0cac4a081f486571a142cf414f91de157c57088e505ca05b40a7817b0d390afe1448b57070204ea0c7c8ef00d21bb44f480110d0a10a43b484a906ce09b40c782e5057e273c18286c10da21452180ce09093a35ec36388b3117618ac1fd86450886198c17986750ae627f454e89cb15fa361c6ce897b1256384c71188970a76387c7078dfd088236646c18d6f152634c468e8c1114510afe0368a5514f50aa618f8a5e831f27a41b3826d089905be3e183e908ce1cea07dc06f041501f62148151031d01e603c85b9091e279c49889c5084d01e6421801113ce27a4376870910c6193c461816f13ce193c46187090dda00444f489e513d612dc34280790bfa1aec55687d116ae02042e685870ea606b40128b1b13f6143c4dc407993ce193c46188630e121bb400889e913ca27ac14484b70d0a01e4136827304ea01f448f83390eea2ce45ab851507ee27ec012858680fb210c4f38709002227a403c82630e5a27ac37f82bf059209d44f2864f11861bb43428289096e10a4239830117aa109c375855901e203ec50480050ef21b5c47683d30d2a175c405807d09be0aa2180c9e913d62d5c2c5835302ce156430186eb0102161a0b7c9e11306120409d838b02b6250439685cd0d661aec4c1864b0dd5056e48f83670ee903ee04585fb09f627342e440f191de159429b815f08a101e64f2801113ce27a432788c310c61c24376868513d6210c25b80f101f619440b7891f0eea1de418086ed10c61c243ba8843096e00444f4864f118627ac07d872d0d0a08bc19586ed10c61c243ba89eb06420c7c14484b70d0a05ec0408bd50b0e056c03c855f150a27ea195c6eb0ab22b841c5846705160cac0d6864111e2073a195c5d3133a265c1d081ce860328242138ae10dd505be42189e70e1210a425b8863002227a44f286ed0c9e230c4f5868501e203ec3968d151a5237cc608800b104214fc7158e571af6359c19f847302de065c0b38bfd0466071430189031176322c2c385d30c560fec040882b0c8a1bac180832b0886156454e866313962bf46c38d9d061a2b3c1998d991b0635bc5498d311a3a0054085848d160226145c48505037d194642187090e5a27a45ab8b5303421cec2ac8467039e1bac0398a9e81e327a432788c30e120a2442180110ed203c41b383570dd6273c3968ae10f861fd4504895d0d95193e3d486e88c9b1c3c3d489168c9715a42284509920622ec31581f59a523454608882113c2279c24e8df31af638245fe8233120617e4284863b191607dc0d680210d1a07d4046459f8de6167a324c429033611ca308c06900da1cea301c1ad040505be214816f08e5042e630810a8bdb159c30843b5876a0ebc28345e38ae6227454645d5915a04f22a6c6c70bf2023441089db17f615cc57945098bf2093c54e881c8a07260c4f3887b08a2247c2b389cf1412046436044b182c60cfa251c9e712da1b4c48c4115822a28220ccc9b103320e941ca449f877e008412b448d93d60a2427583528863143c06d817287cb28644f443dd838e047c5c485fb16e50f3e0e3899b023d0d4e06d8b608407087c010820286570c040f285e286031bb44c187eb0ff2180c4a741f596e615aa0c8c08d0af622620adc9e7004206b41de86ed10c612dc342867b132203bc0ad8427104a24e43ba854d14120454294815f930a267a0adc9e70dda218c3428ad7130a23041ae899f0a0e175c1fb828b07ba0fba0a7c9851182267c2e040ef91b626143d8899f0bfa036c53d40e3803620a45d5408d951a0c02008c429044a00442d789e113d20f3c00885b90b76023445389e7127a0a5a046c2250d0a004432485af13c227ac4f489e513ce153c214858f1c560eec6b385bb0b72229c2848c110d8e3064469864f1916093c2fc8a9d1cae06bc4a48d7b0dda02343768d7b0022192432685af13d627a44f38e2b0d0a153c6f983bb1ace14fc2dd85b9114e142460886c71832234c3278c8b049e) (q (ReplayFast.packedGroup 6 0x5840b581670632038201ac9e906c20c545c2834d06922e8421e84290d4a12241878425072e00d40a3847d168605cc539819702d6059c002808302e106564b686db0f1220f43ca87770f2222020c8c26d12b9063e13a86ae82df10a448f824c829f1af4344413587f205ca022c079029e04d425984af008a2e1209ac14f002201e42048851058605bc03c89e9062a0d8409a86ff089904d603c89e9029e04d421e84b913cd04d603c89e9062a053c17e83ad06f62144161846d0d0a04d41b9416f93c216bc4c18353090211545c2870d0d320e0a0a7c14f002227842d7898309020d4c03c89e908aa009c535414f93ca04d603c828913d20d8418a844d04e609d40d44115902a1d12084c4cf0d021aba03cc07913ce04345208296820f279c444886881ef10a40a8818a81df15fc3e186990e45032623c816c818b11bc4a640bd88c2230a047c73b0f8609544cf408790860e4a03cc9eb00f20eec4f4407993d601e425780110b76279c4f486ed08c205f46bd8d670d0a021c4f08c5f06a615ec49b8983090e30446d284811cae0d54005838b0c5a023c5c48a2114d6109436388ed04a2202c2d38c1911a622ec2a4809313b62ff44108b01151a31a40c88313012a17f426782750a05025671584710fa207da049ce571c5627941448d671222158446687c305160ab42fe88c907222b1c3ba871f017a0c4c13b81f6811f021c4f0801100f216ec24386b50c32184c1a9898309020e2c2578e57128a24dc4f289e71c560a244f486ed08c205f46bd8685003e024c43887d9138e094404740938fda032441080c5012a133c0778093082e296c27882e310ae2134507870d06061b3a077c9e5003e34544f0857b18be3044005862d0716369414486ed1ace169c0b986d701de1dd43868b71141e21641718b7307c2155c5fe82330ad622ec546854918d218ec0c881f681df1d7c5d3824481931a144ed841b1222158453e8173052a1f0c2fe842c811f296c0b9408793ca01e44f384af002216ec4f486ed0a7e11840be8685085203244f2807913ce38ac25785bb13d214fc230806502fa359c3428429045e03bc72b80c5099e2d5c04384710fa23124047841f0c522ff40f38903016218ac07b88430f5a1c24431845b0e5a1b1207bcda503ea17dc51140ef851212bc2dd89e908c21a144ed841b1222158453e828b01de10840e740ef942e17f418f83210f8604540b987ad08b503265c4883314d610943ac84851b4a1d8c28886b30a3a03bc06486b305121bb42af828b142e17f42678995178609d4357896912ce23441f38909123606ec07b8a7a8193169c504838b04a21f6c06485fd099e058c3e18275139d032641086c71166304460c88d3117618ac4f28e571c5601946bd8d6716ae11c43e88d151892023c5a08c5317fa07d431d8b010af603240fb40ef93d20a2434289db12221584280828b142e17f418f84cf064226545e187c304ea055c4b4896711a2168450440c988de2262062c275173a26ec062841d07be139a04ac327011711c44858642810f247c0738aeb0d0101e64f589e700f21aec21340798952359c03c8da513ce27941448087012a1bb400880ef1ace01e46d289e713ca0a2404380950b72229c2d789e1035e37cc71586ed0a7e27a46bd801f045e03246948107063e0c84060810903ce022c72b85af0a7e3044005813512222ff41198508826b304400585af13c2247c32487530b72229c72b8c610a7e1f0c12286d1138a0cac21181f5125e18b2045c08b00d601bc3bc825115621f7c3e541099a2a395c2d789e113ca0a246b386850852276c5fd88c30a9e24442b086f71206198453e84051916169c34083dd0329041e03c89e713d2279414480c9010e16bc4f0822f003e359c6d280951cae06bc71586ed0a7e10a45bc8391057e312431481e7020e236c03e8c11033609a431581f50ac2072c19540ef9412109c3e188ed0ef209444e28909121a2f0c40486e910fe1f7450f408b81820a24342820b0d0217ec04585c9010a2bc426d40c984da242c15489c8812b395c2d789e1035e38ac376853f13d2157c47789950aa6267c18f898512ee058c3b4814f1222276c4a08380810f279c04386bb084d021e2548109010e00444f0898309020e2c4f380c9121a242437680ef010e279c06489e1021200444c18481071627a4486890913ca01e40c786ed0d0a007c04a842502e61acc07a825112c62f0c0a5880317b22d6411387dd07a503be504811314ae1224128891d026a2d6204ac90d152e242434c86ed174e02f43ba887d01ea20bc42e886d11d6024c04a85dd09a9021e25489e70192243448481090dda004434280ef02de279c4f480ef06420c7c064891113b61a6400889e500f204240c78e2b051214fc6d28d670852007c060811500d600142d3829f06d21c8c34a86ff010e1a0214fcbfd120622cc11988bb0c56276c2bf8e5703e905be50488ed0ef209445e1880910fe287c3ee87e30dd22ac44b1814b0a2a05bc5ec41e78852163c5d5416f843e0c1208ac0c105121a1414f40ef93ce03244888bfd120622cc4f489db0d3200444f280790212063c71582890dda14fc6d28d670d0a10a45ab8b53174e02f43e8827304ea2ce4355811511ca08cc117889f1176163c3158bab0a6217c40fa8e56819304244f2807913ce27a400887c31412) (ReplayFast.packedGroup 6 0x216a069c9e904ba0f92064c9e906ce276c2b0868313c2224c2d786a51306122457786b3157a1ad419d89110bfa048436085db0d9a16dc5348b86816b12c419e40a58f26058c4a04097927212244c183b7079203243d98a2e81230d8418a8344804727a42128023021a02444eb8023014a02d4069842913ae02940c78023016a0a244eb82e310de043437686db12da109c25082970d762c5c0bf85590a6e041c486837906fe1acc23f8097063e133c0ab81ab0e1a14b44d3818112fe22dc31b40978f621fb2048c9db0d0615843da89c5177e276c2b086830f6a2714488896d0de61aec080408f8122025c36d83671342276c0478a2b08e209b418f8321171e1cdc1738393139e1cf2047c6db107a023a069c10d0dda1b6c4b6842709420a5c35d8b170ab214dc0838af9121a24fc1bf86b308d611fc27b871d0e5627fc48e85250a7a18bc0c040b586ce28ac13680d314562b9c05a84cf08e1034e23886db12da17f418f8321171e25bc5d48a3106fe1acc429846b11cd0296011896d0db620f43ca87910d6608c40838296812b1aec373408f812e024404781f10e79023e0f88b2f139d00d641e84568057137c2d8887501b60db2011c9e513ae00ac0478023014a2dd42ab8821006a008c4f289d7051200ac0708c1118322a5445d808f0dda247c4f287b111b635ec212802519160d941ad8da50512359c72b843b07220e94624839f1682099454e80d3012902964ed86831222158453e87b505120384376886f0ac2244434180a481e30e941cd40e1863e0c8419c815681a7363c6c881330562086c03e402396ea034c5fd89db0d0624442b08c110ad6155c459811f117618ac53e808f005636944eb89e505c60a246b380350852038418f832105ce157458886810e6e395c68a807f0bf6092c6bd8e2b08e62e240e880230bf2071431d81f7011a15f42a640e193b6158434187b5122229f44f2886f0dda15844888683014b2d5c3d882890b621b444e28b7b03421aec24280a50fd5034e0478429005600d45ba8557116620846088c19152a22ec3158473032e064c10e89d7004a322c0c78da513ca0a246b38d7b01c20c7c19084cf05ce157439b824b1a2a07441fd80d281c311cc4eb89e5031e0382069ce2b11ed023e01a89e11822260c4f282890dda2dd42ab88b30af6317c31685af005636946b3842511261a941cb86b3157a169c36b808f13b62ff4119882101e215ac45d8a8d02c61524634879311320c4c06940f193c21a942d78983072e2af42d38b750aae304460c88b30af6317c3168d671042250454a8d151176152431d8c4918a631a444c80d2811f224c35989110ac2023c52e80ef8bfa181a069ce2b1af6395c0fb809504da17f4077402b81a626744cb8823005600d40a3882b14fe27944eb842902be1c24376815b0efa247c1b386cf13ae063c07886ed0e12275c17187b112ea0c7c19084cf092e1cdc0d585fb049614bc350848b143d03c648f81db15ad00ae0a3803501a620ac2f3882313ae10a42138425138a057c37689e50512275c0c7812b08e60b240708193032e17f4267817d00f6092c01586eb0d2a122c26f80f10ab200141f7817301ba17820afc9db0ac2244434185e7084e271421286ed13ca0b8c144815f0bfa03fc3e184df133e066c4c286eb0ff203c40b9415f8f622d5c4068b12828f034c41589e10dda171a09ec983090e261a095c9d705c6063c2268473067e0c7c190814681a700d44eb80d30256109c48f813d13ca193c4e281e50852063c012864f138a1c2443186ed02b61dec48f82890986002433e815f03ce17f4267897702fa267c0dd41e7923e1bb43d881db11c907964ed856112221a0c38488630dda056c3be891f0d9e27943278289098600240f385fd01fe25a44b3899f092e26140f081e483cf1ec40ed81a083cb1a8439a41bb896a05b20afc6bf0b6a10d209ec9e10b5e260c0fd40c992720322095c9d7006a034c4f2864f0dda0a242148427084a130c4e281a902be11cc5ba85571822306469489e51be6395c715853f0512359c24e8e091166275c410818f1282064c0cb8025152a34540f2821d191622ec31583fb0c8a110c09581d1037610ec18f8321128e1cdc125412b98c217e454e89cb15fa199407085fd064204240be85fb02da28e45c48d7b01e22ff46c38c4902560c2c162813d0eb5057e4ed86fd0b2209340a8844f127205b40be84770d021acc22685fd0296057c07f413d9a3a2a1a070c9d705c611342c5827302ce05840b5813d01c106ee0e981d9049906a600484c313c2201c3528489130622c40fd88411072246c5ac40d393ca0a241b3826d084e109418b89cf0bfa034c047c9e1112616bc352808e833711dc2db8173010a2cfc54d414782ce05ac07040d392162794261826d06ce10a419f844d0bfa19343e189c501a609b4144831f0e6e223c17c82f506ce0d340cc847281a7276c07f86830ac21bf453e8473049a054422786eb127211dc2db81730d66176c06940838d322e1201ac0350db627a41b08b850d320c54226870d12da077c25286250ab20a5a01ac9e5051213cc4f4843d062a0d844eb842903be03fc5c2844d031e00d4139808313c103fe4ed86831222158453e8995024203fa01ac9e9062a0d844eb8429170a11340c78273010627a418a80350875020e23989d705c6))) (q (ReplayFast.packedGroup 6 0x395c0628da5011d053e3e88073815604344ed85610d061ed44e2891100e502ae06f89e5029e04b405581e513d502ae4f280af01be276c34185610f6a02ac0d785bb138a27ac35d864d039617ec14487c504ea2632055c9eb0156276c48885610d06053c09689e505c602bc06f85fb05120644141886f0dda1c143b9876b04361dec48e8255063e0c842678b2916da2edc02380ff08e6164c24883a117be259c47581c084ab27944ed89110ac21a0c5ab85b10e4e1c9429880db07ad07965ce82e3045e17ec14484cf03220a0c43786ed0ed61c1412a40ab93d627940a7812d0156037c2fd84cf03ca007a0a7c14f13d50a7623381ce829f27940a74297841a244a12ac0e7179e1bfc0268680829f0a2406f85fb13aa22ba01dc5af0d061584488814f0a6200ec299838c81bf037c1dd89ea82b71c2c1e8838b02b507ce3ff846b03e6239c3ce839284a309b400c8b8f14bd07ee51582f106422c7206fc9e103f61622048c6db0dda02bc4b681df062a02445cd8b9904a21dac1e5874d10c6271c06f81f30ffe11ac3ce838911cd07ee4f089e5052e09b414e86a503f60a5c31a89ea83f704b44f581fb04a90a761368b8113d50a5e4f289e10b5e260c4f5802310de0a5c4f085af13d6008c4f2828905c621bc141838d048e1a9214bc1ef122a224c1cb84c5106a268a141c70d0e12283a12ac2e305121f1416a84c50479094645e82a4848f27844c18353174908de4b38969046d08d64f0898306a61204013414f948e13840a7415f80de2bfa022c15f0eb5008e022802281af089406b423190c61c2458f41478a46051a0c5c18b07620544116c22506a9086e3bf8a7d0ee508364ed84190f4d082e4ed84190e0107ee43281ee83ef15d42e041f5836217520f7c4c3045507064ba81c083db28143384137826e14ac23f850c811f35ec04741e58dda218c19d87090e09074605185928353109428d85168337278462f857b12e1065e4eb883f0459060e1d5823482ef279c3598aa7071505c63b68aa30ee105a634c8342829f117c0a7404180aa01020adc40d0e8504c62c281ec825b01e401d412b8dc61de4128407388ca2c14039400f8642003a08dcd151a5214fc400411587421632088cd1d0a450426392872b0d8103fe4cb819681f70d3410640e593ce1b6c4b689cf03ce1fa45a340e18d4e0f9a06ac4350d81025e2ab8c19012e15bc2f180d4811709b404540df93ce25b451b86b3155d03260b686f303d902e602c84ce814b20a44d781e4812b275c254806d01f5024e306861f12ad023e028802d088618fa016cd29163200b203ec60900c7347c6988848809331dc31c8c748077008c4f5402d8a7e2bf2014c16900f9008e4f48029004600b45a58367036206cc0d789d70852248c4e785fd070e0ddc18f84cf02f628ac4f2815702120b8c39b80ff13b600cc5428683008e29f4326803b00c62e1a016c0230052109c21281b1036627a40d789d70852023c4f2802d0bfa0e1c1bb831f099e1bfc08482e30e6e055c01989db008e12ec2b089110b2a160c01dc9110f8624e40cd86ea805b10a40118029084a109c535808f13ca06c40d989e9035e275c04a8429004600a42128427182200b40478d6716ea155c62480b1035a322c60c809704ca34a429f8645088627945a0871f036206cc71589e9035e275c41080931a2a272c57e86ff16ae063c171828902560cf45a98b3506ca0d3405286830ac2228c0bb81750b62036c50b80df08561b5c0b9839d048e0aac2df8183007601240b8812d099102964f2828913ae0b8c68a8df30a7e359c24e8e09182234a462481ad19162dd45fe80151a3a34c45498d6f1b122d54336830d1cae285c3ad8acf073a16cc1998131079a2e24057811b1af603946c1829d158102564ed86830ac2244437f8b570512113429885b101b610ac36b81730842011c393871902b61bbc12380b90065024e4f989e8811f06c40d989e9035e275c03989db021206bc03989db0db625b44f486ff031e2d4c34e85b100021564532407392da1a0c2b08bbf01b60252016c9e90052008c0d881b3144d00a64f489d700e600a41b3826d121611344e785fd063e224c2ae89e5011e25e2014c0c913c215ec5ba85571822306404b88bb004600b44598c5f0c5a06041898a6b084e10940398da50d4a06bc24486ed10d6260c1a986b5164e2af42d380290b122782014cd671af61fb40888475023207446bd89e50512224c0d789e10d4a2af4359857b117600b46d288b318be18b44f4837104c6029401480e113b61a6434185610b62176c04940c993c2122453586a513d2008c0d78455112610bc0134097956e047a039c425004606bc4f489e1085206a41b3898309122c9c0a8824d03de1a94435886509862af4372807303e20322039c6d703ce1c3442280970222020403981150505079e22689cf0bfa1f0a0f2c9a9034903864f08723067a17f407041db93c215ec62f8a8d18d22b646248a8a835329ac213842513c21a9401181af0ffa224c3848489100e260c0d4835314361ad455e86e1132e246c40187e483a338ac72b81f68377345457a856d12ad06864f481b70639065e42085b4832711ec22e83da830322ec016871e82bf18242d9414788860b6c33282f306d504864bd8e570f79040623f89a681c315fc3d986a50b5e224c35a80f50906) (q (ReplayFast.packedGroup 6 0x2740e841c18ed6145446d412f922204bc2778413173d06f62bc81cf0c2e1f2a0a3c147021106ae15782b313e906a61068ac880fb071c62989e118be2c242bd860100f9062e33a818a81bb037426b41a18dda28f20afc89d037904ce56a8938800704c4179867502220c1c08485511c4627bc4bd87e10266000c0af419d82120c1a0ccc1311b060bcc09b81988047071c44e8022833319d44bd8a70832b12dc5654005800a279a090c6630fc20bcc090418b8222388c0c58306828f051c2a841919c460a8c0c5c5510211051e7118dfd028d05de694853f0c89057e6c78d91043a0adc158819c82b70c8c33b4157864638520a7c92b0ced051e4958e14826f36246cf41319b0e19a2096cd871b3d049e459862c8017002c3164115916618aa088ce570cfd043672b844a8213395c21b410185d60f1440f82d081f70cdc19c827f059d03ae27f81f681d317f453d40e580ce057a06fc4730315036e51d81a0819322e409340bf923e0d02032c0650d7102be51389e88157071c15e40a988e227a2027c04f0ae1015e02b84e2801b02fc0064091896604c203fc8b513d101ee02285fe80e714dc4f3405389960ee2023c3990059011608f8572807f240c62480b0807700fc11f40338d4a12a40d4402591f60322002c00513d1008e11d8a94803334540884005800a0eec4f5400593d600ec00285fd00321b6c4b6826d06ce273c25285591456128418f832105261cdc01189a103e2276a011c023091e0652011cae7072607cc2cb80e4803327ac6f980191a5200142bb896d007617f45c480df063e0c8418a8737025a1bb40118821004a1b6c645896f006600ec2fe8315000a25b436d896f025a1e5422282308067369401985fd12da1b6c4b786ed10de1c34048876b071a24743bf877b07160dfc235847f11ce143442780eb021100ce3e28d650bca14fc04787b717fa08cc72b891f16ea25040f38d15160e0c02011c0050bca276a002c9eb008a0d9c13689e505c600ec2fe801901be008c18f832105121cdc56182d701520bd417c803304de03ec267869d033201ec125848b0a1a142c1128a1100a60754002899f139e184426d852d035500ce00c89e505c601141368289015200ec18f83210e6e2b0c2ae802306ce17f406f89db0d06158407f893512220ee412989c500e6016401980470b262e1c2398bdf0f5a11dc055407393b6133c039817d0d52267439a407393b61584341831f13ca17f4267869d02fa01fc12586f303ee122c4a588e911d601ca055c20d02e501ce292850c808b011401189ea808b27ac6b38d290a7e00645c486c7116601cc4108c1118322a5445d862b01561bb4047891f11c6345401d80af17fa2c0454689fd0c761914221891d1c5637cc24e89e505c6037c012831f06420c541448c8b1c1202a40ab8a9d122a03fc2c6811b18c2042c1d08e571a3a31dc2918d6f1b1231243368a8b008902ae039801913ca00ec06f8091004627aa048c86f0dda023c48e89eb0e1a0e343bd804304e609d417185fd06421bfc26787370496122c28680ab12aa0242055c23702ee149c28c81aa80e702ac4ed803b003201cc057c9eb0dda023c48e84bf1222158434189e505c617f418f8321051202a40ab80ff0c9e163408a89c5015e07dc04285f2815f21bc47781370ce502ae01d801901be01cc4ed891110de1584376870d0d06086c4f5827304ea279417185fd06422e3c37f84cf0e6e092c03f848b03ee143445f80e90d6501ce01189ea8077037c039803b08e21bb4086886f0db612844b689eb03ea008c04787d1174e039c3f48b1704ea09cc0ad82930d56040201dc471007502a62618a48807700645c486c7116627ac4f280df0512285c62480b10c560e7403980251916008c07d8b571cae12746b388211a5214fc43786ed182238ac3e8808f1832345448e891b179e039c54a83fb06921c3437f8c53168219141c6804317c60e3c54e84430ef224bc1d58d7b023602a42918d1d018a20dc5808c6917fa00ec63040a99b0e19b47048df31ace27946b7862316aa360c6d2830d01fe2b3c0038186812314bc0d5408f90de0f62039c9db134227ac4f289db0d0615843da891101be2d5c01185b10da2271429880db011e1c34136886f008601cc1c6408f8c6611341b38b2510de1bb4550876c80e70f443938420806b21bc3b9401993d6037c05780ab12da01cc41086db004a322c00c8b9d171e0c5409684cf0bf6312424e85fd12de17945fe87b716ea00d46b2817d1cae3824437808f06ce0bec0fd82510f72273c0ca408f8dda14fc2f28bfd120602c408f8b41153a0994629849d1be620842bb896d1a520f643228c11123e15ac4e78e2b11c603142cb8d151a3a06540474035920602c408f8b41153a09946298d651cae37cc18a8e090aee1c3413689ad1a2a38ac437869b071a30443bf856b06fe031401a8d1d011f36940a3401981be01cc011808f173a02ac05786ed03ea039c14983cb099a00644318a5f0ed5023e0a7807301be009464580ab0db62e74410896d015e1c34136849d0046043437681f50122079434082931c121edc0be80a918922dd404285570162023c2f280aa811f2ff41198c5316822a740478169174e168c382863d0fb213da047c86f1be61fa42e18d150c52155c058862b07f635942bb815b182238ac3ff856b006a) (ReplayFast.packedGroup 6 0x2a7434d844318c2275c290849d1c12068c4ee8d151366208408582db0242071410e886f01ae0a020d1c9db17f6025c587827b1a3a068a0b3c4ad09521f3207bc07d13d20eec4f2828913ba0d9c13689df13ae1e8c3b0890b03ce0c7c5858697095216bc04a86a5010e1d9c0b9898309121ecc2f6407d93d227944f3826d0776277c03e89e913ca03dc4ef407d93b6158448889dd06ce242c22681e713c2260c18f89d713b6106c349826d05120eec3d184890d2e021c0fc840306aa119c0a8856709fa088c0b9813510e201f207bc3bb156609b414489d713ba0d9c054890b067e079c18f89dd06ce27844c1826d0f46122434b81f906aa05442b384fd039a114c0b380f710be1374438886516790736254807909b9071e4eb846107e1017e02f89da837b0c6c5f141bb9c1212740cc41b98c3a2e2a09bc6d9026d06ae6bd8130807b199447f82f30079067e3f08187033d06a647786d4834f1f841868af5034d022e04589e8834f35bc12080dc834b09b415a84c90531068e4a98046828f275c2908b8916e6314c01189dc826b0c7c1908697028d012e4ed891113ae106c44d87f107fa1acc36b813508a1000e715833f1be6012c0014047893a382468a856d109206ec098812105e615dc02380dc833f0c3406e40479ace011a0c8c9e312b60fb20c7cb7317120434465418b93c61a5c4de417f93ae12a434584e882bf146c555415b8e1a1c24165412f85ee04ba070c69f01c1053e0a5824c828f09b41e182ce8287275c255869113ed05061f989d6827b02c408a413385ea04be16c82d6825b0bec06082ce8233031c4b0410d96e624a44eb40dd9c12062a031c0631add02ee0b9851308fe12b44af83f481731b6c48889aa814302841be40b7893a388a059c49d029d02b628c8af080eb098c12b40479ade25ec6c1812c807f308c6128951034a068c0d5403d829e37f40888157032100ee4f48347166100ae19886208017057c08f4005800a278c00581ad03ae27a2005c00b0b122782005c02b000a27a40de89e1130612244f183bd00162794492828d051e0a44023803b13c2278c1de827104d608fc0bf81f90fa600fa01dc9f9070e292c0fc87d3023100ae015800b000a278c4f2892513d206f44f080bb130612241b383bd10ca081c06e803d04861b7452580b70166166c0a884cf01ee126c5da81610b9500ae4ed800b000a278c4f2892513d206f44f080bb130612241de89e71222158401584bd0982037444686bb041e05fc2b48ad50f86292c3d981b703d6083454780b907fd00ae4f389db021a1584488800b000a278c4f2892513d206f44f080bb130612241b383bd10ca02b436e8a4b044a089c2cd81510ad200ec07b87ad127218c40bd80750b2a1664503819f034e02cc4a3898d09362ed41cf802b0b9500f64f483bd036a06dc547831f007902b64ed8561122200144f481bd13c2260c244800b06ce278c1de89e5124a06bc0da81b7151e09ac2fe831f099e079c268805901be02b44ed85611222278400289e3044e20643f9812e815b02b42ef8ad1025f083c0d441198ad200fa086c00b000a278c4f2892513d206f44f080bb130612241b383bd10ca097c5ae833b04ba0c7c26780db16be13440be8a4b03f2114c2b4812f111a18c2056c9e10912219405640dd93c2131c44685df0ad20d5205dc7a9076d02b644189e713c2260c24481cd157a1acc37286c102322742023c9e1091200144f18a1d015a002c49284c710ca0a34147803b044a2ad201fc9e1091221941db888d007727844c183e306a900ae1a881430281007629d810c801700144f189e9077a06f44f084890342260c01f801d13ce00144f481bd13c2278c24481a1007e04f443783bd0016081c05d882d0c16177c0f2859b037210a40c7400b800a27a40de89e113c612244c181af01a2068401f886f13b6002c3848043122200ec00289e9037a27842c4800b0912260c0d780d1007e1c2443780430dda1fb423a89db122215840d089e5051a083c01582a70856205c13e81330e8d00ee05d88170bbe07343fa401d8dba292c0f285691271002e00289e9037a27842c489e3077a06d44f281a1051a37cc2048e0905de06dc13089db0ac22fec24e8d671822312413485490af6317c0058c8d153a0c4c0bb84430912260c0d780d1007e1ea409e886f0dda1fb47158d291af61c2402189110b4e11d4331801d000a278c0da81b704c22fec4ed81bd077a071c08f83cf17122dd426780ad044e1a4c2a780e701b900762a180470fc20c3433a8111060e04242a88e2313de061c6c18d6f003a06bc4f289e300762064124820f00560a9a00ecb89160200745ba86930a9e00ac0e082ad04ee02fa01fc00513d206f44f0857b18be3044005898310de12242c489e503420a346b389e3077a38ac6948d7b191a36944f88891089209cc13a8d150e1a31245fd803f047e14fc02183fb0a9229445258645153a2e242b384430236071c2d3813118a61f84584897b00320cd46b78d8311fe279c24e815b022237cc0a38306837b278c0d681d68267278424481a1130614cc09940dd93c2260c244886f0086278c100898f041e06f406880dc833b29cc3cc410d821a067203ec8850f9e164a00ecc5f00c601f4304801d164207520f2c86f0982109c2cd41d5814a2a2a0c5c9ef093a062a0e8c1710397)))) (q (q (ReplayFast.packedGroup 6 0x272c39f800700a614fc6948d1516e6155c4ee8c11001622ec08a81690bf218ec3228c611892314c63489df007a27a44eb89e70f6e0a2471580610282059c024889913961cfc477855f00d201e4704849d0dda1a146f985fd06420c7c4ca8bc30d92259c4b4899f1ace26144bb811b1af6058c228814b1236159424981391b4a210c4318711032a25540bd8a0101822b8c0b2413993ba2dcc2ab8c110016314c6348199024235bc0e28019120e063c56c40078876203c1c88d7b075601cc4ca841f073e221c46186bb10421fbc4d285851ace2ff408d856b03562a2c56c80191ade06646c18da50266218c07f8bbb027224745e78349000d066e4eb84a911a1059e4eb8079012a059a0c2c609008d05a64ef8053007a27a44ee89830b5e05044eb806100f21bb44f387b705121a1422f816910ea2b6c0d44169871600d20b3c6ed071600d20a0c9d713be277401e805313d23044715806100f22dcc2ab800b117604544f387b7051237cc29f8d291a2a27842a4863b0c8a03946b3844301dd04ce6f9819f13cd03be4f089830b5e1a14099887501de06a2099c9e11c121274624845f18a6066c08d81ab04620e2c6d2838d05e603744bd81371ade00645848c8b00420e2439685a71af60482083c9e11306034433781a881cb279c4eb868510a21fbc4b6893d08c61cb40b681070ab20394359406193ce1a144ee87b705120c545cd81df166e0d84323843d09e62e6422a843b0f8618444f0855504e6009c1978add02e61a241c489130c36030418c8061120a0832025c9dd16e6155c608800b1892314a01ecdf313ce32344f180530a7e34a44ef8d1516e6155c4eb83bf007a276c5fd805f01721584488811f13ba30444f28d67117626dc0868289022a2e2405583fb0a4227f43228a9d0886046c0258447019603340de89e91c5605742678985101e21bc3768d7b189216c403d86d105ba00646b781bb1b4a1c2433c87ad0592039c0e0404b93ae279c02989db0172359c694853f1a2a2dcc2ab8bfb023e22ec08a83fb0c8a110c5c489df1822043405589fd153a046c0d589dd00be1a4c6f989e1161200646b78137061a38ac03e80dd12f63694437898309121bb44218709095619e449a87ad009618c40e085fd03f20b24073407d93d2277c4eb89e701722794144891109e61154523846710de077c3088026807b278c1df8df313ce3234029853f1a5234545b9855700fa27946b3828913d238ac62480b1021e00f409e89fd13a604d432383fb153a191408d844303562774608882111aa1f3408680c50196033400c815d099e35bc1d581371af60c340dd8d8301ba36940c382c917ba262c19e403d93c60efc03e8c49021e2dcc2ab80b11c56359c6f989e7191a014c29f8d2913be34544f08c5f0af6049c1fd8645088604cc4f189e91c5601f44f282891ace0efc4f3805313be13cc18a8b51065a077c22681690f8618444eb85350e1a279c24e8c8d16e6155c62480b10a922a7408d8d7b1a5214fc68a89e10af6317c09383fb0c8a110c6f981a110de1224021802713ba30443d985a708ce2944410810d031e2b543f08a471712051c05d846f15b218245fe8427003216cc2a389391ade187453b8da5007904ce2a48a9d023606ac58480191ade04dc18680dd13ba30445288821021a2a2c30485b30c3a2bec53b410f828e29444ee407d93c60efc6f989e7191a014c29f8d2913be34545b9855713ae02e45fe811f117604541fd864513d238ac2ec89d31712148402289fd153a272c39f87b70c8e2774608882102ce28a46248a0b1a3a0f346d28d7b008d014e029807d1342276a03ec05313ce1b6c4ef896d026601f43f789d70d0a0504428846d13d20eec3db82890952290c0c289df13ae014c236885100fa1a144f384a9148616d43f7879b0f2e0dd408789c510d2174c56f86a8830b25f40c2837f0abe25bc52785fd16f504ce02989e713be25b403e80210fde275c342814110a211b41df87b7051227a41368363095204d41ac8a4302661e5449a897d138a1fec1f4407d80fa014c4ef81a78bca276a03ec9e313ae014c42889df08da0efc03e879509562d344f3896d0db616044be407d93be05044f183bf13ae279c3db828913d209b409a8a2d06b201f20a0c0530bb103de1798d6f01ba04dc4bd407d86c609b414483bb056a04cc03e89f509920aec07b4133856a0b341708132826b0e741d2835c8267085410289f480fb09b414483bb056a04d41b1826d05120eec03e84c90eaa27d417080f78412070a078c3bb13c628b41b182890f9a032c06684cf034a01f61ce80f080a727a44f289e700fa0eec14489dd06ce09b44ef89d702ce242c02983630ec22b944e785fd063e2c2c34b80950406021c3b3873b0d66267c36083a50da20504099898a80a727744f483bb121638ac4eb807d02ce34545b985571822002c45d811501ee17e431d8c610a4227946f989e705120e141b3826d1ace277c4f18c8b012a01e454e869b139e079c22684430bfa0c7c6bd81a3169a24d4497873b0d66267c4c281d5171204343d28c6900a620dc4ed8bfd1a3a0b6c4d9882104f606ac0e281a68283275c4ed88c308c20502029c9d71086278c342841b00a6071c51c41d593ba08bc02d86ed029d068e6d289c901af30440868b891a2a2dcc2ab89dd001622ec08a85f90c76) (q (ReplayFast.packedGroup 6 0x345462f8b730aae15ec0938c11001622ec2a4863b0c8a02ac1448e2b1be6000c1e080e51ace110c077403d80fa14fc6948d1518be2dcc2ab89df13c215ec09389e7004e2774608800b1176152431d864500ca00744eb8079122a260c24e8e0901560a2471585af1be6000c1e086530cd612046458231153a36944e5873f007a1c34141806113c2275c4f386ed130604e4019406187220a8414d8d671b1e046c6bd8120807b01f429f8d291a2a317c5b9855713be27842bd812713ce009c4ee8c11001622ec2a4863b0c8a0074001866b19162a744e5873f13ae01e405582891c5637cc1e080e51ace03ba013c9df003a279c00183c113ae1a144f489dd010627845cd806108aa09cc1b08b8501560a2427983150876117c19781df004e1a24489803d10e204040608319120a0584106406580fa00744ef89e10b5e279c00189d70cae12bc259866700ca277c00e89e10b5e000c32b83c101560a244f4831516a212044eb84ad13ce2774041840117361a241c4823480cb1aec27786ed048e277447d88a700ca01e4368876f071a09140ac891b10ba1f9c09f8b588157277c4f387b713ad01f600e89df13ce27a4001807d05120f044eb84a90c6a014e4f0898304da16bc4eb86850d4a277403c8367047a079c184805280fb275c3db89de80a71fc455e404781b21e3c0b9403f88ce02b201ec9e70d8605cc36b8124803b277c4eb803f108600744ed8693007a27a400183c113ba111c25587511266226c4f2864713ce275c42189db08361a4c0e389dd00be278c02386bb0102014a023c9d70a3e279c4ed86930ac2244410586b30836164c42187030f86259c4b4822307f216841728159028500fe6d2803d191a34545b98557003a2fec08f88bb022a0fec4ed89e913c6000c1e089df13ae279c6f980fb13ba30442238b89058238ac06780cd0196010c29080ab13ca359c26781bd1a5227f421d82891c1214fc3228a9d1af60eac1c88c49093a110c08d89cb073e01ec09082dd1b1e0ae468e803f079a011a01ec0fb13d200744ed89e713be275c01e84ab1266210c34989e10912219420d81c70006017c4ee89e30782260c49a863103f213e4029c3c11062033406582c900862c942678632807b00744ed89e70006275c4ef8e2b17f62dcc608856b13ba37cc6468d150aae047c45d811507f6152454e869b18be27841e08da507d62e2427280ab1ace2c242218d1d05b6254c6bd803d13c2000c1e0807c807b3824023849d0c0a038c090401d93ba27a400183c113ce275c4ef87b7007a00742558b4d1086278c46c87cd041e1d243598053000600f41e089e300861f32029c2890dda033406582c9099e057407387b1029a25da021c0cd01960b1a01ec01d0006278441581a0805706ac07b401d803a0fac4ee401d93ba37cc4f38e2b13ae14845c48da513c627a464680030782277c68a8b730aae208410b8023117604541fd853f003a382424e87b7051231240878b41153a1a6c01588d90f9a03c409a8209019a032c69484cf1396304439f810d1af6031468e8019008e024c1e6812117fa2f740ba8b948057323468a8b730aae2e244eb8521004622ec08a83fb13ce277c6248b41153a1a6c00183c1021e00746f98e2b1b4a278462f8b090af6304468e818f12a628943048d7b008d00764f480030782085c4f38c8d13be275c559831517322e6c3db886f051203e421d8c4909e627842ec8985021e12240ef832f0f86010c308801d0176235c116816e803b34545b985571712275c2908023117604541fd8b41153a1a6c6b3844310de0a246f989e71b4a000c1e089df070a0c54279803d13c2317c584843b1af615ec16d83a9182204c40d2818f05e6201400c860900a616cc09b860f037225ec6fe8157016602dc00e849d0c22387c2d3802a81f70fac4ee40f993c62f8c253844681ab1bcc37d816c817b1cbc5d38b710edd02e637689d70d0a02544378007011e0e3448f870d01aa079c0b9406193ae1a1456e84a9000e1712029cb7313ae35bc6b88d670b6602e43048bfd0c0100f61ce83a30b79001e4eb87790716136c5e8400380060eec4f4400393be00f402980070e161c1c4e2870d13ae27744f4806100f2279c34287b7051205142fe80030abe23bc4ca899f130a114407c85650bd2073a001c9e913ae277c4f387b70512050409a89dd1892014c0038aa10e1a00f403080791c12058c18f83210bfa34a429f8d1516e6155c4ee8c11001622ec08a8b410c76191462987091b4a2a84383870d13ce127437689d70d0a1edc1448df3082e000c4eb80328007318463480d50506030442c82e105b203ec313815b1af616d419f89cf08661db417f83fd12361b6c6b384430006046c44c81e309da132405e853882c7058c04a41458dda039c04740d580d6279c4eb8a0909521d9c35086a910ae1c74426871701a9000e71589dd0242000c5d581451225058e3768173027204ac0f387df16dd05064ee89df007a014c003870b0e0e271438689d713d2018403c86ed13ce2784083845f0282260c38689e70dda275c09c80328283039c04741398d6605cc0b181e6800f014c694853f1a2a2dcc2ab89dd1822002c45d811502d217e431d864518c227a44eb89df13ce1edc1448141026a00f4715806100f2382424e86ed1be631246298c6902ce01242af88ef1132) (ReplayFast.packedGroup 6 0x15ec62f81b5036e28ec0d7806700de01842d385350d26276c5fe8015003235bc03b807f0b660164304407f835604dc18689e913c638ac30e818701ba0a2434080c7062a01fc226812f04320d241a6819d05d101de026853f1a52323468a8b730aae278c00189eb189204f41fd864513be06b40588549153a272c39f89e7023606ac6f98137061a38ac4f0857b18be06d40db8a3b17120ca44ee861d13aa061c06e406188ce23ca02cc9dd1822021a029c467158a05e2026c04d13be069c02689df00a61fbc4eb868508da214400181af13ce12a4521896d01e5014e4f489eb009a278c1de89dd06ce000c0db81b504d6275c4288043058e0cfc433843e809b27a44f583bb011a278c02689e7007e09b44f589e51b4a2fec5b989d713be30442b589dd06ce38ac6f98c8b1a2a155c08f88bb022a0fec4ed8d670c6a242c226831f03ce04b40308b8913fa148404a8a9d161e1a6c5148c490886347416d83cd015500fe4eb89db0836277c3428843007e071c461404d93ae02344f189e513d601341dd84a9156609b41448da51c56322c6b389df000634545b9855713ba30441b3882114be01dc005833f13ce37cc18f8b89021a22ec2908053151a045434e89fd07f6312402c8a9d018a0724239869b05b634746308bdb088609ec055404d93d60eec13689eb13ba0d9c001844d067e0c7c054805b015a2774054805b13be0d9c0f38003139e02344f189d7096e210c0e48095009a05cc384878e815b278434e847302d626ea055caf5005502a64f589dd06be277c1b381e7089a0c7c00189d7011a278c03c833f191634545b985571822002c45d811507f612dc4218e2b1ace2e242908b4d10ca011c49781ef009a0604630878b13661a7434d8d1d05b631240e28059088606ac04484730c122f6c57a83291ade18746bd8132811b27ac04689e713be275c4ed8693000606d40db826b035a278451d81af122215844ee850106ce036c02c898303ce122406f80d10b5605cc3d9829c811b000c4f581ad13c228ec0da81b704d612244ef89dd06ce010c06d833f12e601644c1816b01bd022e5b989d7171214843004089982227744eb8521031d021e41089928057359c015407781160e1c05440718a360472003c007006901865468095161d00fe48886d10a8100f6230837c8007000c4f540279042276a00ec03f13ad003e2d786150ace0222001c003003a009c4ce899713ae279c4ef87b7001e157c34283c113ba00f421d898500c201e4038807700060f0401e89e913ba0d9c136844c80ef1c244318289071a203c1d080730a62107c5cf865f137d01c64ee807913c216bc09d81070ca626fa030c7b707821a144f4864713c216bc14484f310e901364f085af13060e5a01ec9df13ce003c2af85fd003a000c01389e9062a23bc4ca896713ae277403c899d132e1edc4188823051213ac4c2803d0006277c00789e70abe17f401389e9062a23bc4ca89d70f6e0a2427589851062277442183c106ce09b44e784510dda06242b28741082207845cf403d871a114437681030efa159401e402793ce275c4ef87b705123694007855f1be6012400e868500060f0468a8b730aae2774608800b1176045402689dd13ce275c4ef87b70512003c2af801d000617f44f4831500f223bc4ca896912ce13ac4c2806113ae277c001801d001e279c4ee89e9062a1edc144855f0bfa23bc4ca84eb0d92359c254831f06421a146d28df300e201b41e0836704da0ad44e7812d1c56014c19f83ab074a35ec01380d719162a643358603010e262c0f4406188a21bb45e181030aca239448d803c809b38ac477839109be312420f8073132a2d040ef88870d7618ec03c88c311f61fbc41080a91ace34a429f80d50df619145fe866b0cbe110c2b58c8b10ea02340858c61139635ec68e8a8b030900f64eb868510fe066c23088a7006a0f9c35083a6804f27740ec81d300ee2a42007c9df00060f0400e89e9004e279c4eb87b705120e1401e86ed13ba01e4055804d13ae277c00e868500c200f44f4802700060f044f387b705120e144ee8079015602f403e800f0129013607383d910dd003e139870d13ba08bc1c586890ede0e34533891f179e0e243e080c1001e05240268905052d02ae01389df00060f0400e89e913ce275c3db8289070a00f4030807d13ba0c8418f80c101560f7c03c86ed0c4e0f6448f81e7008d02ae4ef8003078200744f4802713ce275c3db8289070a00f44ee870d02cd01f637689d70d0a21bc00389dd00f200d41ec80b90e1a01962fe80e680c3275c00e84a8808f025458a403d80c200744f389d713be1edc1448003078227a413684a9004e04d434289dd05da08bc1b38183007a222c4e7804700260c7c5da404793ae0bec18489c90ba220c45b487bf008d018600e89e713ae277c3db828900060f044f48027070a35ec1e0826d13ba0d9c226826d13ae279c34289dd07820d9c4e780950f6e0a242548df30bfa0c8418f87c3039a136c0b9865b0d4a2bc45a68c8b08da359c71581a2807b0d9c0f3402780ca01f44f0801d13ae277c01389e713ba01e448a868513d21bb405582890b5e000c1e0803d09de01843868283114e21640be8461128a290c273841d1376133c4c680e709be1f541ec87d9025501864eb807d13be009c00e89e713c2277403c853f1a52))) (q (q (ReplayFast.packedGroup 6 0x124444888700f624e40b681bf08c2029c22c8289101d01ee37689d7177a0204463404990c61bb44ef89d7156223944778ad711e205cc3d78467009101c653e81d08093203c27a402980ca06b405487b10056218c37689e713be27a400189d7069e01245e7870d13ba1dac1a1821f06c201e446d802903fd01964f4800313b6098c024c129000500ae05489e9000601d413180cd0196133c015876113b900b653e8070805702a44ef800313d2275c03a8021191a2dcc2ab8c490162007c5c48521002a2d0454e8263019a032c2678da513ce12746f980771ace34a4015804913c2317c2bd89dd0f56022456c8609163200b45448063009604dc3d08e0900c90126054800313d201d40108c8d16e6155c62480b1003e2e244eb8521002a2d040158099153a36944f3849d1be601dc6b389df035a02ac5fd82c100f60b7401686471c1235ec02480650fc204dc6c78d910572018c40880a518220f32055c0a9000627a403a80cd0196133c1318128813327a4054800300ea033406584cf13b6098c0944077815627ac04c89d7015a20fc25589df00ee1d3a04cc0ad13d2276c001834f0f2a098c04c833e815b02b427289de815b276c4f589e9000602a4131832504ad02ae1e189e88153275c4ef87b713cd028610786850b9d027600189d711be025c522408b96e62e2404588c4812f27a4001834f0e4502564f48321063e278c1de8003001e2d7a049c9d70d5a2604522408d8e36134a039c25b19162a64039408780ce2daa041c4b708c21eb41ed4027802a31844f08097004e042a037ca5b0eda027405040479a522a2403740458aae005445d8047113a0112029c9d702e6136c029407f93ae12ac27d893280ef106c4eb40639a52018a039c3bf04ad01be29f840a80cb25ec19a8675009e01941e3404b9af6012a032c9ef00ba0422030c2c5079a347c11c400b8aae002c4ee405d9c462aa202ccd1f12a5013e7158110809b38ac2a5404b8cba04c2024c4430261011602289fc808f2a344fe4041802a153201fc06113bd00d61df811880270174027400d80260032019c31302ed00ae1328176802f005c4eb401180222772012c1af0a89008e38a8024803726bc41485128033128c5324017881e1d3a00ac02313b9003e0618040800f275c349841b1086071a001c00313d60eec4f4400393d238ac026853f1a52000c00789eb035a322c68a8b730aae312409e83fb0c8a001c02489dd1822002c0c089cb0e7e275c4ef804b035e279c6f987b70abe23bc03282891ace016408d8079003617f44ca8bc312d2259c00a878b003200ac6d2803f036206cc37f86ed0e12218c1c683d907ce005c4aa401b93ce157c47787b7051201640d780651be61bb4024880f00e61af420f89950f161aec00c817b00561a746d2827301ce2eea00ac9830351001e4eb89df000e1edc4f3400793d227744eb804b13d60a241dd801513be01e4003401793ba247c07380bf063e133c59480551201001e02686ed0096277c4eb84a9011e001c03e891f0e1a0a0c0f38859008d00564ee800f13d6000c0d881b3015d001e02686ed13ae277c02586850952001a007c9d713be003c3db89e6801f27a44f583bb13c2013429f8d1513be15ec5b9855718be049c4ee8c11001622ec530863b000627ac0c0869b1a52272c39f804b13ce37cc24e8e2b001e382400a80170036208410e89db007e17946d28d67023635ec0904015801e38ac0198e0913ce12746f9804d0a7e34544ef89e10af62dcc2ab8c5f024e2774608800b1176298431d800313d6060434d8d2913961cfc14487091b4a00d438387090e1a27745b985571822002c4f589e113ae277c0258685000600540ed841b15de043445388fb141e118450640359a3a0064049802b0aee35ec090403393ae012c4ef89dd00f21a144f38df313c2260c026853f1a2a15ec5b9855718be049c608800b1176298431d800313d6060434d8d2913961cfc0d780e51ace046c019889500c200640158da510c603fc118838d027621d44b380e0806727844c180330352159c2fe8633144500ce02686ed0066277c025809480670e2c01a400f93be012c4f080331306003a019c04b13be27844f589dd13ae1a144f38003035e01840ef80830f8605cc019406592da08a202cc1df062a203c4ca404b8006278c4f581ad13ba012c4f081b5036e28ec37689830ace27a434089d513ce06a403288da8097278c00189eb035a17646f989e700b238ac02687091b4a32344ef800313c627ac0d68b730aae31240588549153a359c08d853f1a52345409e83fb0c8a272c39f8a3b13ba012c03f4059809a359c02c838b13ae277c4f380871ace0164026800313c627ac4f489d713ce06d40db8a3b00ee1a0443780c707be1cb4037868880ef278c6b3804d191a277c00189eb035a2dcc2ab8c490162152454e811b1c5637cc4f3853f1a52345409e83fb0c8a272c39f81b5036e28ec0a389dd16120064046804d13be000c4f189eb035a32346248147161200646b789d70a4201641c589e710860a1c3968bfd0b4e01da046cda513aa00aa043c9db08361a4c2b08911052a29f4437838c80ff2c245cd8019005501be3e5891f139d0166026853f1a52323468a8b730aae278c00189eb189204f41fd864513be06b40588549153a272c39f89d713ce1edc08d8df313c2) (ReplayFast.packedGroup 6 0xfd401684850d661bcc36886c0805f275c02f89e6801b278c02189dc800f276c003800c805b275c034806b0136194c26e402b8012278c4ed89d713ce00ac32f858310660032015c9e700be275a011c289080d00764eb806d010d004e025813705e625ec33a89ef009e0174084800f860e0f141514005800a2772006c013173d001600289ea801327a41e189eb13be27a400189d713ce002412e800d0bfa0c5418f8321003a260c011895b005600b44ed8693140627741b3822700b624443f9896309fa00bc4458153001e05543d98213067e0d2c01a8031042100d655f81fd035e06dc1c3845f039e0964359808504f203aa016c9e90006002412e89dd06ce238a015c9e9001a0c7c190802312b600744c183150bfa00244f389df13ae06b411087f312c627743e9886108be00ac4f489dd00120d9c001825d11c500ae4ed8a031222222c007855a8047279c00685fd003a00d44ed89d7005621944ef86930152000c4f48a03095627740048911005a09741b3833f0046137c03b82df0512210c13b8b4910ed00d6001800913d227741b3818c8053275c03c822a8047277c4f4800313ae291c5b186b6803b000c00480a9006a27a44ee800313ce008c4ed891113c200a44eb802b0956219405489df14060034190831f062a17f416f8289161601e400e80eb010a0f52014c02313ae00ac25589df13d2276c501869313c2003418a85fd0012279c034806b082a146c11188471076277410f8911001e29f42c98a110f0216942d4815101da22a2011c00900060d5c4ee401d93ae27b44778512801f276c20a87a6801b000c4f4800904ba1d844ee40098056279c4ef89e913ae1bb400489e1130624dc00686931406003c2fe8315063e0c840d489dd003a256c113802313d2003c00e800913c2279c18a89dd130617f40d4802b13ae277c04a845f00f208c2011c0230052117c577807900dd00a64ee89e906420c7c18a85fd1306275c5af87d300aa06bc01f80f50d66247c0a7402393ba260c0d489df13ae1a4c49b886300ce008c48e891b00522d7c25b8aef0b5e01e438a8091071a00f4188852b121e229424c402993ae10544f4800304ce015439183b30b561b7a011c8630dda288c58686ce803b00ac00489e1001a277c00189e9001e279c18a89830bfa06a44eb869310c61bb4255815f04c60072007c0030676003c4ef89d7001a00ac00489e1126e1bb44f3891f0046000c20489dc8047288c2b48bbb00fd003e4ef89d7001a1a4c015800913c224dc43186ed13ce000c25589dd02be102419d891f00ae288c35d811301ea17d401f400d93be00244f089830056279c4f489d713b600342fe831503522774007809508be01e4118400f93ce00ac00489e113b600344f483150bfa000c13189d710c612ac0af89dd130606a44f48003069e277c49b86ed016a025c04e89ed1446015c04985eb0d4617d42b483110e362284029400d93d2276c00182630252000a004c9e90012098c0014009801e277c4f4800d140600a4190831f062a17f401589e713ae12ac4ee8009032201e4024891f139e00f40118983126e06a422f8aef00dd008e4ef80a9035a00a42fe89e90642000c0068a03001e277410f89d7005612ac004831f0322012448f89e7139e256c18a8079007a1c8c2d688630dda0b7c144812f05ae0bfc0328037006200e402a80fd1226133c0ee815102fa26143cf814b004623bc3d480c880df05cc38a80910ac501960d689e900062a9426c839d0c8100f64eb869310c61bb420a809b0396164c2c18773013e00f438a404993be27a4014831513ae01e4015800d13ce087c0548a030d2617f40d688630dda05c45de876b0e26271402489d70d26105403780a30b061672024c0490de62eec4b58289104e0ed456b8123130a267c218400993ae00ac25580a90006002448f891d1236273c03282df0512275c4ef800d0d2627a45018029062a17f44f3807d11de1704075896712d20214468406593d200a44ee8321063e2c2a00ec01d027100264ee821f13ae00ac25589df13d20034501869300520c542fe81ad10c61bb44f3806500e201e44aa8009009205c43b5871515c2144c08b87850f0607b2038c9dd005227a4190831f161501964ef89d70d2601c2024c5fd10c61bb44ef89d708c201942dd88f1039d003e4ee800313d20d3c39189d7005600a418a88630dda277c007807907b1003e01489e913ba0c8418f8b0a801b27a4001826313ae06b401589db095627a4001834f00520c8418f83150bfa218c37689e70152277c39189c300922774038807b13b2003c03c84cf06de2ef4382817d001a1c4c5dd8085138a15640e7828b11e20e5203dc9e7005600a44ed89d7095627a4001834f0e46277c2fe8315009201c4376807b13be276c4ee89d713ce00ac01484ab13d2000c1a787230bfa0c54024807110c61bb44c2897f010201e44aa8171010615645708513022e1e143c1852912d219c2041c21f13d200a4190831f035a00ac37689df177601940c5408193ba27a40148321063e2c2a03dcab111ca23bc35984db08ce0412038c8630dda1b3c40d874a80df218c37689d70d9e01bc230871480cb27a44eb80830a0e11ec074404993ae02844ee402993d2000c131802913ba275c0d6802b0152277c0328a030d261ec437689e716a6039c3d0843b00e2)) (q (ReplayFast.packedGroup 5 0xc13183bb0dea27a400183bb13ae3044000826300f21bb40058097011d002e0078bfb13b627a40018007077601d40108c8b16e6275c00f8521171204340228a9d000234a4131828905be26240148027163231844f08e09093a155c00a88bb022a00cc6d28c49001a022c3dd8a89008e359c0258df305e619d4005400f800627a45b98007003e04344eb852117120eec03a80211916098c14482df131200a40138c6113c201e400e8e09001a27a40018007077601d40108c8b16e6275c00f8521171204340228a9d000234a458c8bfb13b6312404580470aae005445d811500662a24025849d04c60a2416f89890d0a36946f982f30cea002c6b384950f9211b43e3817f075e0094359843b0bfa2462006c9e90006001c1dd80750042322c5b989d7003e14845c4810d008a2a740008d2904c60a2416f89890052009c58c89e117f631844ed8c490116011c2ab8015117604540198a89009601e400e8e09093a36946f982f30cea002c6b384a102fe005c52086bb0d660062005cdf3000e36940008063026e25ec4f7805d009a003c084400793d6001c1dd89e8800f27ac004800113ba278c43186ed00160f640038003123e2502003c009000d002e00189d7081201e2003c9e3000e279a000c0010012278a000cb731822002c2ab89eb0002000c4ee89e90776034c4f2807304ba127c4eb800d003e1e8c127836712822fec2b5852117120104013805118c2278437c82f905ea21c44f3849d0952276c5018df31ace3694142802b0bfa0c547048079139e094c19f803b00360d2c49d827b00b2004c6248060800300044eb80110006279441f8795032e1ce4234400193d627a41dd89eb000600041ab89dc800300244ed89dd13ae12dc008802313d6000c4f4825d15ee000437a807880471eb40c940018022275c25b800d13d6000c01188131036007404880008047275c00884b70d0a1d22000ca390002008a008c01113d6000c1ab89dc80272bf45418012802327ac4f483bb13b600444d089e4800f276c4eb805f0b06001a008c00313d627a412e89dd15ee0044015831f0045004601689eb13d2279c18a85fd00060b7c14489d713b6280c4ee8079005e0214008891101d500be1ea89da805b2774015c9e90006097418b401190ca275c4aa84b711de23b435984dd09b61054354808c801b00344f5800306ae2772006c3c5001a27944ee80d30005003601583c513d6000c4f48075001a00ac1e2800313d61be443889d713d201d4256801f005a00740088b22805b275c4f5800313d200ac00f83c50df221c403a84ad13b6280c349825d005e194c37a8bc713ba17f44f380791222) (ReplayFast.packedGroup 1 0x277c00289d700021edc4f3400193d6275c00084ad000e27a400183bb00e90006000800913c500064f589e713ae1edc4ee89e713d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404800080a000000040008000000000000010084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404800080a000000040008000000000000010084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404800080a000000040008000000000000010084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 100, 159, 174, 205, 207, 215, 231, 234, 242] 0x404800080a000000040008000000000000010084000000010040000000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
