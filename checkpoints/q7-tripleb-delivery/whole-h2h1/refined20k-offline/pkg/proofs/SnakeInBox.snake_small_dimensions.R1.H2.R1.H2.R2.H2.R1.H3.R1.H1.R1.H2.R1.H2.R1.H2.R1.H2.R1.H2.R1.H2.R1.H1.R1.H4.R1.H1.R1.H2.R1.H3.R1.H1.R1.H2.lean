import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842f859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb8569236)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1161ef)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x124898)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x104a07) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc8589310)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x16a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe3dc024e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101e9)) (.fork (leaf 0x1021e43b859) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdd5b3364)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x122894)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac738e3)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x420740c815)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123896)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c638a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3544a855)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21dc39837) (leaf 0x13a844))) (.fork (.fork (leaf 0x103145) (leaf 0xba56d236)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xda1341680d)) (.fork (leaf 0x1111a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xca58d240)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x128820)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdf5b724c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239464869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b1360)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xce595242)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61cc31853) (leaf 0x118629450))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac678cb)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b899)) (.fork (leaf 0xe21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc6d8623e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe2dbe24e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1141dd)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10d1ef)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd5da4246)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xeedd63aa)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021842f821) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb956b236)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd85a9248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x120890)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xea1cc31853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161f5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe45c124e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1021e434859) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11718f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12689c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1181ed)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd159b244)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1e61cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104159) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1c61cc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1dc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1b1) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2444788b) (leaf 0x142854))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb035e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xcd593242)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f88e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12789e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xe21b43582d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x104139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd4da2246)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb5563234)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee5d5254)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbc5712e0)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023c4748b1)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12581a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61b435863) (leaf 0x130830))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdfdb824c)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd2d9e33a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a8a4)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1a433827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x106a0b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x104147) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x20220438861) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcf597242)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc29833) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728e3)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x129822)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21c434867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758730c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ea2d459835) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1121ef)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd65a5348)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x12b8a6)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8d6a236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd7da8248)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19222424809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10817b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2d452895) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10f1f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe3dc037e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111e9)) (.fork (leaf 0x1021e43b839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12681c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x131832))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd0d9a244)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe9dcc252)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720d412815) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c6785f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x121892)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc29833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17e2dc53837) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc6250)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c428831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc59833) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd45a1246)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c63867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeddd4254)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20238460881)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10c145) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c456831) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd9dac248)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10e1d9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1131a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021fc3d877) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcad8e240)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1288a0)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdf5b736c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd259d338)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c63867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a824)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b897)) (.fork (leaf 0xee1a433847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239454869)) (.fork (leaf 0x104177) (leaf 0x13b846))) (.fork (.fork (leaf 0x101147) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdcdb224a)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xced96242)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c728e3)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc838e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1d439853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe2dbe37a)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1151dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd5da4346)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439855) (leaf 0x139842))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12b826)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x102145) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10716d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd8daa248)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xba1340e80d)) (.fork (leaf 0x10d1a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda13425845) (leaf 0xc9d8c240)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa25449815) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe45c1380)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdedb624c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c244)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x110197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe61ac31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x5602c)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11d88a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101b1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b124a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x2022043f871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcdd94242)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be36c678cb)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12620c09803)) (.fork (leaf 0x1161a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc658523e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc59893) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x101153) (leaf 0xe25bd24e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10e1dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd55a3246)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d439855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17627c4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee5d53a8)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xba15426845)) (.fork (leaf 0x1622b448831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12589a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b43584b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba14426845) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xee1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x115195) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe05b924c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x123816)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11a804)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1e9)) (.fork (leaf 0x108177) (leaf 0x128649276))) (.fork (.fork (leaf 0x107147) (leaf 0xc0d7a2f2)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b324a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x122814)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1298a2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10317b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc7d8830e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe35bf37c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x124818)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10415f) (leaf 0xf05d9256)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a241cd4401943a0a940f9829887ff0a2431186610c350ff60f2829c87f70a74542829687e720ac568882887d706f450c43df801225cc4e78a0287ab285404982a501b10f0e45d88bd04f90ef63f287e305010eee3d9896d0fad0ee64ea8a26875b21f44428a32873f144c4f38a1a873720c41cd439d90d2218c519439b906a0a021ccc33b04f10e2e50d85110713027c1204387821e044413f4385950e1b1a1c1ca1b049629bc1234381813e276450d437f87660ec413c437b87f6216a1bbc38f072a09fa1b9cec31da50bb61768d0686df0bb4682435f85da340a1aec2ed1a010d661768cfe81eb03d460a435781ea304a1aac0f518210d4607a8c0e869b03d4606415782ae301a1a5c15718090d260ab8c02868f055c600433382ae2ffa167c2cf17d10cc61678be6865f0b3c5f2432d859e2f8a195c2cf17c10ca61738b88864f0b9c5c3432585ce2e12191c2e717050c8616c8b6685bf0b7c5ab431f85be2d52170c2e116910bae1708b4685a32ce417582d116550c6e1758b268633283c31943179426167218aca0f0b150c365088318860b2834182413b941a04ea185c76714450bde42b8ad710b50bd63bf88f885e7220c42a42f1942a00fc06a42ef850a17142df42ed99f6000467e42e38372286216ec08900fd0b6e45f88c104f90b5e1b1802d06d50b3e5ee828917bd055e5fd8bfd02ab28640aa81571436190451242c997d629a45f642bf982e306415ec189143103d6604828d181503960728bb48017002c5e28bb5057a002c17282e7178a03d45bc8b891736002c5e38ba5175d0af65c68a63171d03d65da8b6f14b62dc2005c2ed01ea0b9c5c582e516fa0b8c5b682df16ba0b2415f82cf05ae0b6c15e800b1da23b3c576400b80162bea15ec2bd16110b6e16d8b1285af0b5c59042cf859e2cc215fc2bf16810b2616e8b4e81eb0b9c17282d905be0b845cf8ba1171a2e3c5c48b7916f62dbc5b48b57169203d416882c916522cac5928b1903222c5a07acb3901ea2cca176cba517650bae1758b1505062c5a175c2c916310b9e5bf828b17010b9616c82e316d50b6617282e705b20b441648b3b167a2cd45948b2b164a2c640c78b1685cf0b845a542e585be2d62171c2e305c20b745a642e385be2d6a170cb4300062d1216fcb51050a2d4a16ec2bf05b22cfa15fc2cf057e2cba167c2d7059e2c7a16bc2db05ae2c4216dc2db05ba3b3c7668aea85bb002c57c42db857a2c1a16cc2bf05a22cb215fc2cf057e2c72167c2d7059e2c3a16bc2d705b23b347658ae885b3002c57b42d7857a2c12168c2bf05922c6a15fc2cf057e2c32167c2cf05a23b2c7648ae685a3002c57a42cf857a2c0a164c2bf16160b241678ec71d8a2b8a167c00b15e10b2615e8afe857f0afc1648ec91d8e2b92164c00b15e50afe58082bd94222bf2005ca0d15dd00260048aa900150aae0048aa700150a9e0048aa500150a860048aa300150a460048a9d0015001e0048a8d001500160028a43000d0a360028a41000d0a2e0028a3f000d000e0028a3d000d00060008a3b00050a260008a3900050a160008a3700050a0e0008a3500050a065098a0f145d09fe5088a0d145909f65078a13145509e65068a11145109de0058a0b001109c60058a090011099e4fe800a84cb27dc005426393d6002a130c9890015096e4c3800a847f2614005423d8f2e001a11dc795000d08e63c98006846f1e4400342358f1e001a119c78b000d08c63a98002845b1d34005421f8cb2001a10ec657000d085e3298006842b193400342078c2e000a0fdc6130005078e308800283c317b400341d78bd6001a0dbc5e9000d06d62de8002834716dc00141a18b5e001a0cfc5ad000d066e2d58006833316a400341978b4e001a0cac5830005064e2be8002832315ec001418f8af2000a0b9c0070aee00120b6c0070ae600120b5c0070ae200120b4c0070ade00120b3c0070ada00120b2c0030ad600020b1c0030ad200020b0c0030ace00020afc0030aca00020aec0030ac600020adc0030ac200020acc0090ab6002a0a0c0090ab2002a09fc0090aae002a095c0090aaa002a094c5270011049e2928008824b1484004412389660022090c4070011047e1998004823b0cc4002411b865e001208cc32d000903fe195800481fb0ca400240fb864e001207cc325000903de191800481e70c8400240f185ee0002076c2f5000103a6179800081c70bc400040d185de0002067c2ed00010336175800081970b9c00440c785ca002205ac2e3001102ce170800881630b7400440af82d60012056c169000902ae0b380048153059400240a782c60012052c1610009028e0af800481370574002407d82b6001203dc159000901e6095800080ef049c0004075824a0002039c123000101c605a800480df02cc002406b81620012034c0af0009019e056800480cb02ac002406381520012030c0a70009017e051800480bb01f4000405b80f2000202cc06f0001015e035800480ab01a4002404380ce0012016c065000900ae031800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x285206ec0dd1429194606a8a148c9f035c50a40db81b62852326c283005d06fe0df8a18896b10b45124435886a2892219c433144910c62188a2485430a8425a41bb837628620d7c1af142d19260d48a1680db000c03641a5834a285a0d6c1ad142d190e0aa8a130c85186e144861a848b091450d4247848e286a121c24314350ba600382e88493092450d464791ae288a322c8d91445190633e8a168c6f19dc50b46338cfe285a30cc679142d185e46d8a228c2b0aac4fc46139346289a004c009140518464ce8a268c1f1c7450e460d91a2288a305c9a5144d18264d08a268c0f267c51344eb89d6289a302c29914390a6e14d8a1c87f70fec50e4603850a16fa2a9c71f143910fe38c8a1c88731c5450e432f8012154a192c439087e28c2170c32f05c22f4c5e58bc9022e2852170c325142a2e945d482e1171a02fc5c745f79b7e14846e041a7834e285a1a0c341068609e22f7ca190306053417145ed90aa2b4c42d444f889e288a2f5c94315aa24f22dac5b5166d14062808e968bd3140474a4325864a2efa2d3c5a716c506f60de8b728bcf259c4a145e58076015c1b245e39ce225bc73945db9ade0e5c6b845d5993e1bcc65045d19b7e20dc6e045cf86c603f41b245cd99c2081466f45cb995a32bc64f8ca119262a2464545c79ade1f9c6b845c18dbe286a2deca1501aa297406945bb8bf61c522dcc7270e2d12564ba8495144916de0a98432893b0dac5238366885f01d403982e2884f254c2cd41c183822862193c14f14310c861ce885a85cf20cc4178a3285cb285406e8a4701b10b664ec89db05ab286c1278248859f12640ba847085931984334827c840b0b5450c4203840a080c13c4157893a289a09cc0c90a8903d61ed883714410396335866d04f903862178a24819304e42138a1680170b242db80f502ae0b7c5fc82cf064e0c8400582d905ca0b9c5ec8bc917b62e345d280e1171a2f245af80c9142903865b38b7b01ca2e345e480e116dd03965c48b77170e2e745d780e517810c861908b97174a2eb2193cba5064e2ebc5e1800b17b516de15f8c22859330dc61a85b7184a0b2461345b785be2fd41a5835706630afc61042df866216dc1928bc305be0c9c5d845b797ae0c945de8bb517aa2f2c5328bc8864b0b7c5d28bac85c30b445c942df85a20c845cc42d1864a16dc2dc82df05c216d416845b98b4e2d922dbc1bd16e916d65998053166916ce676800719dd16c669480051a5516be69b87b91a7116b66fd88891bf116ae2d58a231cce258473445ab942e399c2418e688a03288c74985011d2116a675982ab1d690ca675d80091d790c9e1908b9d065206f41728b7886430c9c2d485a7064116a60de8b768b4f2d7c50a809516c10afe60b82bf143a19bc60c45a59a361e0468e42418482286a2d1c27d0f5221522ceca19039601141f541bd96de02845b841b9943206e403e81bc846b0a04145827e8467288c11a823311a1166e4a18ad9127d16660aa80a10db609022c9ca2311ae2b2c46c4591875e0e9413f458d89060b5a2c5ca1b0296155a125c24b143516162808a2289df13bc5134583944e2754459899c8b0322ac456827c8aff19ec50b42bd857a199c50e4501936214045134569849e094412a827f074215a4518457d83ce07a413c457b935a228c4d242b38e5e0acc50b457981ee09fa2bbc47308ee28c22bac7270e56285450b803d01ad15ce3bf882c8ae3295c114456f84a204dc115456d870e09fc01c80de8ad70adc06c456988e60e8c1b545678f561ec413e405380a628622b2c0c1018609e220bc419082e09e22b1ca210eca219c4d6855a8ac328844078acb1021157e512809b015e10c22aec37706c90a5614a829f15161c822adc80b144115664698a2288bf20b422f88228aaf094412445558482091c04d855184a609fa2a7c09301a9153615282b70e2d152e725890f1c99151e4228847050115161128a530451150e50e82cb0a7f05c41fd453b886a29b42174539821a0a0400283868a6b17f442a452f9436139c26a82408a531a2c3488a328a4f287432f86b90e2d14964ea89d9144a107c50d45238f3e215a290c843107a0a0228fca6b037d14764ea81d71059146e45b88b504f914666298c688a1f327c12b8ca08a17204c5104505905a2ac4415448593921212281c2951439134e50c81c314da0faa263c8fd159e2402262c65f0983189430d44bf9cf60a8473e445f83ae117a230ca1d058a118225cc77f13aa208a259c2cd021912c644383f2895f296408344ad9b22369a255ce0705223822252ce9d094912a654d84f0894f1ba450d448989123a9a252c4891d4912864848907146512762798a7f09d1126e47f8a24852f287414b8a7d0525085e50b867b042e19e2247c9d5091d125e50c849907d5123e3bf8822891720fc51944899d420a9c75144878d761ae413e448593a628ca23fc6b70d6a09f223cc79b089911d6441882a88c328740fe82928387070c50c430d861a1e0c512445f847a0a02227c765135a234a149c29314391136441885e88971ac45134429854e14a2213c6311445028605085e314350a7650e82cb0539109614e8a1c884713b4513442186720cd413c43bd85020ef43b887dc812f025c2e58a20883f28640a9849305c50e6619e8398880f054c21544059436051c12544038d0a) (ReplayFast.packedGroup 6 0x1a223ecc7270cca1c822a9c18702ea285c39382bd0aa51f5645287c0808700ac02180da8f9b09e42be812c8f93242c48682808f8f26bc303451f9432147c1f547c58cca254c4a347c18eba170a2a7ca150562153a3deca2513ae286a3ddc65b0e4207f439d8a1a8f6708040ff82788f63285415880870ca10aee15482bb0cb91e9e209841104f11e660d28a71034d1e5e0e381cb04fd1e5604983c68f270b141548171053d14ee29d8a24884f19942134791942e0ac409981a68f1f289c4d688a90c0d1e3601a818b0c9917ce2f986028f17024c5104789915e22c413e4787915e1e163bb86888f071edc42a43ef90d60fbc510476d90d6219c50a847b007a0d923b5ca2110ce156a37aca1501ba295432746e9811e199a373ce291c811b967148e3c86bb386c6f7835c8dc737146ec46e19b3636d236fcd9b1b5d1b766ba8d888db735246af45b39a9235922d7c5b30b5d1b166528cba8d8732946604695869a323a325cc79191d173663c8c9486670ccc6344283850631122d8cc2b188916ae1418c3e8b4b30ac61f435986b21b9c6d8435986b21b946ce4359868e1b8c6c54347863e17346bb431f863e16c46b0431f8b4a0c7c1a383591a2116962d28d4a863f16ac18f86e119a516ae2d486df197916a61d786dd194d0ebe1a686db19210d361a686c518f50d3619986c318d50cce16e834d18a90b76141833318810afe142801306fe0b72141c32b057e30b2017c187143a05d40c685b9142d003e007800d05060134210802e846b0ebc3f487eb074a08d2262c28911621ae426245a192fe192a2a0c9f5124114f64fa85a087cb27cc34a431d8a820f92183c541063909d62a0827485d714f418342d185a22ee417585ab17a10cae168832b0b522eea280c6e90a0112fe25f86f48ed31ba437a47679c9239623b1ce471cb11d867248e568eb3391c72b47559c4638da3a9ce231c691d466f2836e8e9f36f46e9474d9b76374a3a5cdbd1ba11d266dd8dd08e8b36446d447439ad636023a0cd6d1b011cfe6b58d828e7335b46c1473786aa3552176ccc705d91c7e66482ec8e3b3274658471b993632c238ccc9d19651c5e6388c848017002c63047158016317a168c71505a22e5238acb9117550ca6755832886af3aa4194434b9d563aba198cea91d5d0b7e16f8c4886370b7c623400b85be002c62542e1863630ba16fc71506620d5c1a582e105be2fda38ac31b18651bee18d8c3086533ab419444899d3e1222280ce8f0a011bd674685008bd33a2c2f446f39d1217a225fce65097d1ba673184be8b6b39842da45ad9cbe16d22d3ce5d0b4d0dbe6fb836e86bf37d41af44ab9be612ac2d68e00895712ac70746e79b321b966c386e39ae617366ae85b18b4a351a1aacd1706a90d4668a83508693344c1a445af9a1e0d1a2d2c3590b5e16c468685a51a3d16c62d88d2c8b5f16bc69d42ed99b60bb2196ccd706590c8e66a83228b67334418f43598dc20d642d98ccf0b9a338a2d9c5b319e11b8665c86df99461b7664686db98ee1b1663386c398a20d3661e8333857e30a2195cbcf05d50afe2d582bf069a0ccc5f78bcd06550afe15f8c1a8b572edc2d4cb91174d06f659281bc86e72c8c0de432986e60ca42d48eb886530ca4760437386e616ac2d48eb68b570ca475f44bf897e39e42d58e6e897f12fc74145b58b6a39dc2d58e6c8b6b12fc74045a78b4e39d42d58e6a8b4f12fc73f436f86de16b4702436f8956384a1afc35f0b5a380a1afc4ab1c210d761ae85ad1bfd0d762558e0c86ab0d541ae85a51a4d0d762d88d3486ab16bc6a1435186a20d542d28d2486ab16c469943518b5e35021a4c34906a2169469143518b6234c21a4c5af1a7d0d1e1a383490b4a34821a4c5b11a5d0d1e2d78d3c85db0bb41a385cd19d50d1e2d98cf8865b0dbc19685cd19d10cb62d98cf686470d7c19185cd19cd0c8e2d98cf4863f0d7418f85cd19c90c7e2d98cf286370c6c1aa82e117e60d2218dc2bf183d0bae1758351068e0cb45f842eb857e30720dec323037a169c18f82eb063616d22bcc03f142915a66f58de90ad237a41f78dea8ad321ac51042f984a615a206bc00106d60b5c2bc82f881ab285401e80d701aa0d8452885908a73178405085d90a71144e28885130ae628922aac555143504b61448183029a04b22e1c0010f521de43aa45bf850a170c2df467f944a1b3436488f880ff0a14043807e8c630a1405c809f00fd15c650b89530c6219fa2b7c251026e15c42b744c1851213022bdc57b144d155e50d81470aad1b064ea8a2513b2276c2038a1a867f0cfc17944f3840a1d0a1feca1d054a0ff214cc5fd0d460bba0d5ca1d0a0629cc14c41a9942e06a453381aa89db289c2798a8509d912be257810a816f0a2c05b44f189e2289a274c4e9144d1af62798a26885710ac51246b78dce286a35ac6e314351a5e3728a1a8d1b1b8450d4007800e1d3a340c681142d0f1e1e38a208d1300043aa467d91aa288a33dc8fb144919e64818a248cef23f451242a7854e27c2337c8f9144915264808a2485570aac2a4466781b2285232ec71b1439196e38b8a1c8be30a2c2f84659901a28821efc88b07bd195e00082f888130a2409643c5878a28821e4c3c914410f2e1e58a20879f0f3c5104291852210221e6c3cd14411956146865c8ca70a1403f40d381a6))) (q (ReplayFast.packedGroup 6 0x2744156c2b7044502d64ce85370a5614c426184db099a138426f8451089227a4204847b142e287409880b50c0217fc2fe82d9143a28543008113055a0b9216cc289142a0324511896112260fb44ed83c707b20d6c43a40b5881204c450b82d9016a288a16cc409142e286448f81c1085e009413f83d907a615da063c3ed078d02d650e80b110160814204813105b202d445189c4816b28744d3880b135e08140e080c7016a089a058c6a50d62286c16a824f0162089a48fca1d040a0b3448f880a93d301cc4f489c7144527a61128223025202cc2bb83d7134228640a78a250ae7220c2b949e58bda220a4edca1508e615dc1f6897f07a6036c4e9c03904fd010e300804293a3271c51149cf8286286206ec601134603723dec073025a053c3de49c780e626bc50e86a51342269c4518a25029e28624e2ca19040a28941938935038210ac01280f904fd270e02289c1859a0b8a4d0c9d913aa26824d8c8a313aa269a4d5c8a3131d26a610281c29347044450a49a1944a054450d499f804a07024cec093142905160a2817b0811263e4ea89a6931b35646bc8d7b0b8e351436d48198bea20624c5ca2710f218224c4c65100ca193a4c3c9af144526160d380a50c911f9e23d87e69307088c053822693030c041b5497f82260454518497d942e18bc4a986188ea31eb43a8432b91a60caa422c361152a0da2421c4ff078d1d4644685fb10a91bee1f7889310bd178e14682808a032894215843500fa210a170c5e31876286450b8c27112e0b846218c5686e70dcc28045698ad21d421aec8450ad20d722d3c3730b4d12ae2b484aa8b5f178c37d45a9909616ba1a4c84b069106f62f181bd0b5233021a8c84b06a11cde42587368637178c18d497b8bc60b82141c1bd0bc60a0a16fc5e305bd0c7e2f1884b037a0c7a34ac5e3037a1a521d7c5e3037a0eba1acc1bd1096178c1ac4347837a178c42583471b1116ae0de85e30b5525e60de85e30b5232ea199c5e3037a0cca16ec5e3037a0b72195c5e3037a0caa168c5e3037a0b421a6c5e3037a0d3464a471780161c5a3b4c3730ed112fe1b984be8b6b0dcc2da45ad86e616b23aac8450ea91d4e422875286bf15a41af436f8ad2379c1b74977908a387a4bac8451c4125ce50a8111006e03720a8c151081125be50e82c707f925960c0818504f1258e512895582a6092237fc50f19591bf637f86fd0501252606d8a450ccd24d6249814f05c524c607f827e8aff285c3408ab70afd24be0dd8a75038524b66b782351ae124a601a8650924f327c1378ca092470e5401c83689243289c35889d90c21247e3588a1a9237287415281aa898f1f2445184c692271e2446e827c853728740c382c5053524167298e550a9638ec71f4605943a0b1c05e8604920706f42f18c3b06652406158865091ff0e441c98a3091fb024c04a855a8f4b1e94433885691f728543278a5301b508ae04682530455153e50a803d07da153a47cc153038123de162842491eb313444b868b142d23ce24486f3094a239a478c68d15821702477c90f088e2892476c0931429237651189ad0e2b1d742ac400b8bc61c544768c3911d6237400548ed8636002a475c8971849211670a84151c2d178e5f580c917d90dce2f18a25108a28620dec1bd0af20dca473ceb10651237617082de91b7124421548d99236246414044a38946124c4a043e787ce0fc451848d7830e062449f483f943a02f441f48d58946124c4a248d39796045c5e441a38346064413e40c5818a215a1ffc5f50bf209f2026c27d0a3618fc1ff4033809a00ca468c8a9134d00ce019864c88e3124c23848c98efe241214bca1d030e0b2c14b48c39432013c50c849f02a6061417142938626195a11dca1d058a0a4a0ebc823047620b40eb8280917b27642f08822917731340ee8c4e9173327c37b8ca0916b30ec2d242d1974a0b4244fc03f0ca122766a68d62913731343438c4e9133392c48d8e4c8053199c0148650912f31340e78c4e912b28940708a91086518a650b86290d0e18ca447c8350bae20a2445ce2d1c7d1be637c8280911331d463e4885993e1be465045479b7e151c6e041e18a1607842ad41f1894628620f7c1ef03e209e2440c09d016d21ee02281ba90f3275428b8a2490ef000413c4875870e036a439c82d03ae208a30ec6390c3a186a430c6eb10c1203e50d86ed101d025e04b865090e3186c13e486f8596040a430c6f1146521766db8dcc8103020432948598bbe09f2425cd090606342a149c187052508ee3b8882d04761f7a40ec81d073620a240ecab10bb220720d0c619034218ca424c77f12da1f7a423c0f504fd211673884a31ce5210e192827e907f28741548542907b1ddc3ad88ab0d1120963778280904331f4649481f8d1e18da40ec39b05021dc4416421d8ab2087430b481b89fe13aa40cc5dd0c050c0e18583031441125624a84990fad205e4b48949128920563af85c2902711ec01e8362902309145358246901f18f435b480d942e173c3cb8648901710e455e865c901305ec13c44c7898e2892403c2c5053d19d6331865f04f919ce33986750ab11fee019854e882b230c5138415117228923fbc14f08111dae51085c5137e1daa2c6c2d70b1a1f9e4b08a168983197c260476b94421d943b542398c8a08e42ac47e3914a229c13e47db8eb6) (q (ReplayFast.packedGroup 6 0x287429585310986136c26684e109be131c03c84df098602c42638485013601cc2428289064202c429b8a1d0986133427084df0616032451180e10c8a1d744ac895d090e09f44d3880b040a0c9c39a8126864f090405086030ffa0bda04dca17026a288c33e876505ee0fbc19f881280f31ef419385450a46026c03c84090a3a055451282f99342263c33b877b090d01e603c846905f20fbc17b4523943a131c3de832710ce148c24389a713420af4511865b0eca23f415644c794420f3c52a83c885f31024228845b06d60b5c17c827f143603dc2ae842a864f0c9c20481831431026e29b8a1d0986136c26684e1098e273c4d3809b0e4e04c432d82bd0811026e22c8131143615144eb809b015e10cc22d8408898f1a943588908890b02c426184df07be26b451143df94420fb404983ca86430a2405a430b94420fb41e7412982be056c4c38a1c824f099c4e48485064221fa090c3ef10ad03863be8a22816b056c2d140b1851214dc50e80e101621aec2d140b1942a03840588a21016a219c17b40b581c202d41f782f6816b138426d80b107be049c51080b5061604840c18a1882432884263851d1226289205ac0b50a6e138426d84c301620f7c510852b0a62288c0908183143104864d68a1d081214744e78a2504fe228c2ae8039064e286c4228545049e04841d581289327011c2574913944626b4451877c9213116450d4129825228c205ac0e109c2133426d80b107be288407c811f144626b405a8451089210d445189a1134d131e50b817b007a11ec3c843df824e03840588a210a6e136c26682f707de219c4898a151442288c4d684c7016a04c45108a23135a131c50e880b00ea09fc484830b0efa228c1ef49138266285a05ac33f0169242619f82d6898f28744058a23019201d44b08645114604c41ef4127824e266c4c98a23132e23421efc4c71449049e3de80e1067e02c451084db09c2049c1ef8537143a1ac450d814d14310f7e1ef8a18812b025450a47e7942e11ec0d347bd942e05ec50a803d08f61e42380c8d9000609fa1efc7bd134e26b45114327943a0f8c3de8a18824f136c27081270812060c50c4127824e0c9c07080b10a6e133427089d5144228740998131144626b44d386bb090e19d451087a51446242448380c9143a0f7c50e8a21144626b42ae891305ed0f7e13f80ff02360bdc1f7836b06d228543f3803f0c321c04392839d07bd261e39386750cb5244e1f78a1500720914109820f0b790f8e35289b3134d0c764e18a18824f288c51280e10162288426d84cd09c2049c185876512261024228845b085610cc07c844704fe0b5c1f782f6824f28844d6898707c604c451088371442219c50a83ef135a289400b899d0192047c093827f0ab200e43f3858d06ca0c14090831d0611267621984931431261e20481831431244e07084db099a01d40988913085603e413f82f707de285401c8845004e015c0df491388920bdc1f78a1505ae02d413f43e3944220dc285431d863a0f8a193c0b11442136c26684e114461ed4193477d8cfa2adc30b455d8d62275c4d343278eba057c0b1878905121a24193807908b60b62193c327019204cc50b815f02c6254c489432788121dec1938a248a3b0c9c20441a7807a069a263ca190926271225cc3370ab9116609882510a890aee01c88fa81c314dc0588a1d0bfe0a242fe827d144220dc51189ad14421d7428588510f0d02d607f811b093902c61448537143a130c26f899d016217fc2fe8a1504fa0fb43be8a230f0e1ea2058c0b108b2116c05a899d0a6e287426184db099a138407080b108b2116c05a899d0a6e130c26d84cd09c20aec01c8a14857728541f682bb00060a2450c8493008a247c51285251106168c3bf84b9098e147425c44c78142177c511824102aa131a15dca170fb60aec2f6888281c326a450a83ed13b6261c0708a23138e04c420440e184fe274407c811f144626ac07049db93b609fc08d89810bda220a4f5c77b0d1127a64d789a693530a2435d85a2857728743528a1706ca179451180270c92271c4d482ba8b470bcc44180c78f5e168a058c0b5133a14dc29585310986136c26684e109be02c423480c68c0318044d183c0818f02c43dc8289143a27a40398a23018e0cfa4f4ca1d081226844f486b1143604b450c49e98f720cfc0aa8289143a17fc2fe827d1432053c51283c30ef6263c34489e90ced1d7e45785b8818f17fc2fe8a1504fa1e2416c86890ebe1e24344875d018d0b663bd82d8848b286c1248a59048927a64668a2293cb28640df8a4b0381276e0988409013608923edc1330562088a058c0b11446285c0bd81330812271c11182b1142915c61f688128163287405885ff051217f413e8a1514461e242b883ed0e5e1ed4344477d94461cbe181875d078d16e63cf87da8ae31dec3be8a25064e10aa1e0ca1500720fb406d42d98efa10aa058ca1d0cca02c435285b8816302c450e872f142a088c4c182d900ea0f0408d89e507da26021e0c27f0782286448f81c0816302c40bd813313b61022058ca1d1432060c33289db0cb610fc05884090d62081409882490382288c09483c10ae209fc0ef89e890eb21543c1887493d30f4c51843c180ae00ac4f2836507820d9a4edc073143a199432d86b1143604b450c48758f6a121a16cc07900e6) (ReplayFast.packedGroup 6 0x8ec49e88a91445297626f8a1b0f5a0bcc50a8a59089a219c1f784691432230450d8a5b128e120c1b1803d142e1f145114a5b83e225b42034a59817e28645238a1d0312118252bc09d021129563f8882894831edc5204a5382aa081a2e9c5d30b7d294650d825102960912228c4e709be0ec42288a20949b28541528a49942a043c4eb407987ea01e251fca3f0c35290e31f861a88a3290c50a8a1d08a202f40d58a18948f17f40724a3b94762892521c9d90d62290a522c7ad0899290e51189ad11a129062fc89b6947f055431f8a19144a127c2154a3d8f5a0bca51dc49f080d27be129808d13dd120e2418a2312a6285a51cca19058a061c20f4a378de21ad2438cccd056e332a16fc2df1876310a0f8c1f112da2892103c78910e102ce11180b3044906d60da820704f9079e0f3840f02a128d653d8220945f03cc07c83cc945b047c08c83cc9457219c1f7833f01fe0f1a514c30f0cad287e50b872712f9101e5128511080d206e513837f103500ce0bf8032942728541f6803d0b79284604d82be941f07340e48a30941b22a424389a6941709fc2a88091016f01944e189db016d20e64a28abf1279201e6db8e431b9a0d7c47e456583ca201a281ca1d054a1594281448b9072122a504c0930445279e72785b4936f221c42a497594420f3452b83ce91ef1ed43db847e8e3b26b43aa42a7936e0a9a38cc71d0e32327c6508c9719162a24644484b854a07cc14f4755944e181c564860a8ad328740c388f6852b0a5432d436f8ad21d521a4c36f0ea90c8e191834886370c6c62d42df85be31723aac9750ea90d564ba8e3286a30d4442583551aad26f61a88d528f770d446a8451793ce145c50d42b7856e2852353c6a70cca1c9c3dd495d82c625722e5c0210b95262e50a81110136036a4b1c16313790bd617a8a24926b14444c5491f8596247a0a2c12f028924be4ec8a1b13aa21e44b14033817600ca41ec18312691e863d0883c8be71a8c2e285f28f1b0cf43c645b7944a14442db42bf801a0afa026c16500990a4e20882928bc71fa42c887eb0bc510be207842e901724bc50c442d9016287208eca2501ee047421646238d42188c32f861a860b0c0c18248f591ea313a2d8c5af0b611ba63748a14940f0a2413c49ed8d3a27b2478c8f11435281635586a914071edc3da827c9403275430549ff93b218224fec40d13f7103c13c438393b227541c18a2493f31dfc512435f9bc20d7a4fbc04f0c9927d650a803501b527ce45489ad0c1527c6313861a8eeb289448587750ced26f60af877b12b918564de861493df07cc152822693db171419a404d82c2057434d804c817f02fc50a47538ad21d4a473c8e70ba22882084c109149a04324edc05f00c2089a4ebca15011a0b924e8c8a112da1f124e7c8830f5a21524bbcdc9095725dc6ee84aa9023008400c8a1b0aa2027440849c9922239324e3cc4d03be313a4e2c8111435270e0348071044d0196032806b044d26ae2ef83350fe20fca4d4c6af0d5a09f24d0c7ff1006156210fc21f05012416010801f003215442e548e79b7e0f846e04767944638947168e450ece1da424488e7094a1bcc48285ac933f1eb44468854933b26e430a42b3943a0acc4c7c43f158e196a4c3c3ed078925762c0895b8eba1a22371cd6f153235c21aec6e306b925263da80e49213014450c48159432061c40a48cb8bfe17f428d48b98cd622dc49e43bb8efe0eea0d6ca17035e29240d64881822e285217ac96d05e91f9e4a48a148f83286c64485d5192632a2195ca15174a0caa3dec037039606c237ec2db0f6a1a222e5c387110115461288550852323fc148457b942a00f415880d2898f10ac07d843288a30a9450a43358bbe180a149c3b105fe0cd41494449806a0d8a192c113022a0c941c34429995e172c6448c9287d327542bd43df917222141404367993e1bf465040c7818e2152093c367151e0d9205ac45108920faa058c837085100b6016805501a5026e05c80bb04f101d603a8a2280f30fa451840759152137c26684db098614dc50e80b100f228543f383df00ea0a242ff85fd013609f409340758f7a287414480b50192232c18184c711ba121c03a47bd943a0a2405a8127090e01d22f2c5cf0bc90f7e56d83df051228743de82890bfe17f404d89088f7b02d44c787bd090e1f0426349098b8609f22f2c5e504fd23f64ba8e308fcf137c26180b1142a01e429b8a1d09c2136c50c83df025a10bc50d8a2515b61572395c7270e56285c0bd87e6902b126417147f78e52256c30a478b90ce1e2c19f429188e615dc4bf83e907ee0a421efc9ad07bd1ef640a80b5090d1df654783ca8a472894249842a8a3b28942498432890b11144878a2488d317fc2fe827c820b040c52e8104885f060c3fb433f87de219c1e54129943a17fc09443278192183203cc0791152288a03aca1900e601d450e8a25092610cc21580a901f609fc193880b040a267c21743278266285a190c0a10c050c2e441882280f3137c0588537143a0a2403c85ff0bfa09f4261809b024d0be6358813593b2269a093c7a90eee1a2204dc5ff051217f413e8a150606131c3ae8a2280f328542428079024e0c0c04d80e1142d049e24283210a6e136c270812703062862093ca1d081214740aa82f91449026e09a867c80f3121419080b10a6e)))) (q (q (ReplayFast.packedGroup 6 0x4ee064813a8633032418c47018e022b3a362c071157d06d60ca81b489db13fc1bf84ec8b531b142d449cb939620b230fc97f0c3e28c24c9c11113252d0e04386308e8f37346d58db68cf30e1c08342f5944a18fc17a40838132020a279c74709e5126e512849b0cf2278c2cc497992f216a24b1c96301c92d063d6893c8ef31de45374af3873e2bca59fc24100c20922594cca90d851c065948700961f2c3c2a84b3d9b5636ca191c48714dd06f60de83229677288c4a887650ab12ce63e48678966f220c4244b358a321732599c86b07da158257cc16d15f11b1634a850f0d892cc643387a310bd2cbe4508a2285c30b8456c4ae59af62b922baca15007a15d432782a90c1d2cb62fe8a0296532ca4654487f90c621fc42f4b2b85960a7a594c5d519152c9e3cb81a48ee7289448587730cf1040e16681028b771eb456e42af8e7616ea0e4c1c9055d2c961aa8e42862f014c18b4aff8d362bfa3b3cd6f1ae21fac3b34b23943230ec44b83ae9557309c50b898d943230ec44b8aaa8dc72b94371898c96432b3c2878ca885ab25fc47d42c194360b0416a4b1f99860cb258ece4b11de393258dcc5715b12b764a08add12792c661c78980962f289c454871c962b35e45724b1390ce11a417b4b11805a09fa587c3a101e12aae2d2851892df07dc0fc82788cab287405e896e8c5b18f4486862d0dda1952533c22514ce089a2f4c51918fd169e28c864a894b169c2f484a48dbb2aac36e45e38db6178c36e4b0d9a9e358a585cd7915ca367a151ca17054605c40d64b0984d600141ef4acf98fe2b3a479c8fd1d0e23ca567cc890f82324c5674b079b6625da582ccbf0645020e041865291e7390c72985ad11e52c0e7258ad31c992c062348a3c8c930fbc27e42af855e192257fc63f13e118ee02580bb0f19187e16181068b1f187c31d85488a7b14f42c7400f806a003a27ec8830f5a217a1fac2b507ea13f257ecafb0dbd17ce2ee85f289e313e42784afb8db61b7228dc1930a351a7634d869d04f92be60b3839b0bae12c257bc7a3128d0d661ac85d106b92bd604e827e95e702844114af1943a199432d4aef83da07f432d42f585ea28922b3c5670f092bb635686af0ace26a42c08aea8f0b1d74455878495d71d743c24ae98eb223f4574479d92a21e744a34ae99c8638b44f3ce531c7e279c47947798d721aec2b384870ef22572573c75d0f0d2a6e43c85110c1509ae64f826b1941240e099840885eb278417a487185160a02020c03100811d9e3f482808de71bcc252442988521d9a359c6b31536240a36ecd850db906f654d86b303791d166c28744895b3614256428395360a0a34aca9b0d661a521d7ca9b0d660eba1accd850d662a6c43883588b572a6c2d5497995361acc4bc433395361acc19942dd95360b72168ca9b05a114663598518869b1acc54d834c8e2f1acc38b400b8d66002c6388c86891310a424444a588521292572cd851b192b8e3598c6e95b31acc6364ad79b0a363a412c77f0cf10106020864c8d7b289c35e8a8309d50d1e3768824863f1acc6c28a9b063e1b7455b834691e710a425f88f295ab143c64440ab815608a2569c8ef05162362568c0c90cfa2b741934acf995631d43254acb92a6199449f41a78906254c0d38a16959326b40498a208d871b0c1914ac180a60b8a55fc11f157b02bc13f4abb8e761a643ec450b8eca142a55bcd590dc510a62148a251d32278c74d44299d32145c74d4287993210a2137c205050e1972135c26f04d609fa37fc17714311ace63181ed18c907d650d8c8b192e1bfa0f6c1f5143a1acc0f68a1a951738fc6e48a8a807700ec1ca8126956b23f47214aaf8f521ebc13e4aad8af20d8a224c3ed089120260bf880895571b6c554c6c50b51097664f825d19412a9e50a808f07da1f9a0bec2c702fa0aa405e8537053d2a961628a1c95471a2413e4a9d8aa2092a195c32b15372e3405f8b8e8e0331fc649870095331eec6b34a97942209e254ac6a10d4609f2285ca2110ce142a2b2c1870ac9196604a80930cb11526335861a8937126c5688548952735bc2c88d7095230c8c6548cbe8bc735bc2f18d70951f02fc1f782f6951b02ac13f4a8b895638b24cfc3ff133d01ae035827e879f2a2c3084069878e01a41e7432390e20c8a2d4c8710b510cb6438832c8e3f21c438f42ed90e20bb218fc871063d0d1e438834695172b143054a8987da2882543c8b309f725b44a242ab89f60aaa540ca1d0a6e08ea37aca15006e1bd253fc63f02aa148c50c486f80a221ba53ec8ad13e1222665684290baa222253ac8ad084d23be24288ef04fd297e4f085df10450a6e23e85928477287414d8a5f04751a3e626868f189d1fae6b787eb1ae11c062878ca88cf723bc380421f8342087c31941b7906a06dc41544fd89fa0aaa337ca250cde2b6c33d4a7390ce1e6c42f4a6f935a26c2340c681155618ca536c7250e5a28ca535c3ef10ce204a534c15d02b617fc2d14a65800a0a02380c4850e01275e03289d691b717fc3d24491944a236c2488a63814610d2530c4690bd9297624389b0920b023448248db91b6289252cc10f011a034a52ac9d911060bdc2d185df14aa0cd2228ca2502a6148a078c255049e28c2076c4e709be0ec451080d101d203b4078800108a2286c3d682f3017e296452e8a1914b6) (q (ReplayFast.packedGroup 6 0xa821beca2309e2288c181840b0cca254c27e84cb06f913c651288b48997288c3d689d1147a1e145808a3b0bfe295c31288ad14362bb41cf8a3e89431e8c42f4491881613c21adc4410c3d0d3e50d89c5096604442a8429594360b343c640eb852a11ac07542a183a60a8216ac4e311d62c6a080c0bf08d22afc16a40eb852a2a8451187510932285431d810101d628f2080ca1b03d62d0c0808a1b03d6288c00b88b50df904063e68279051204c451e82cd00a202fc23485dd0faa0df451d40eb944617f40758abf14062552075c7ad052a17f42ff80bf142a18ec29b8aa11446014424c888310fe217c43483ef11d20a54441885f07de21a45a7887f144a17f42ff80bf142a18ec2958aa10a62288c24c837d06ea28ec3b684a108d226a433a82890c4a040408c82fb086a10c413c84cb073e141c0aa808700fe0d6c05080eb06ca20a42e0856b0af220cc39a873d0e061862080c2951106217c5a78aa106fa0dd43b68a15094211a414485fd0cea0fbc51280bf0c76288c02881011106217c3b685fd14460c0c00084690cea18944a9888310be0fbc05f8aa101b212441cf8a5682030d3c13c896103f2021c041807f06ca04040758579007215ac13f84770afd0d3e1be8a150512197c312827901b207e4043807f051a1244075839f0ad60d3a474c0fd05aa0e343b687810a0a20d441987ef094211a44d4867505122acc47489b6956703345128a150c76288c18182890cbe18944db827901b218341cf81f90106052433d851c91d325644ef8a3311c729b4382c7350c1d1c0e4ac8a3289431e14511434f8342207206cca15070e23ec2bc80390c3209fc04680d885ab289450a852b154214c41a7835305aa23ec28383870292110428e4009920e1c943818705098223a4471882d00120b9a23bc14908cf075440542959566038c20c840b142a0f8c31d809b082e0a140fc8b43143628941818adb10c6288c55f84150cca119c4a98a03128e2d844b584a1056611dc563829495b728945118a1b157e280c5b0885695672acc51e468d8d1a1ad45638a1a939327247254ab3836e055c1cf8a2312a60c0c3d68a5710be220a52ec5090a0e286c4aa8a2494af288c2fe85ff0b021f1442787850fa611a4416862514831fbc2ac49b78f0203344118279014211ce0fc807e85ab28541a9839305a90d6e50a835b08e60b524aacabf16c102de04680b6916b1eb44e844a18cca288c55f842d087e1abc250478d943614440a982408cf3286c288895489cb1c9c54a865a8943288c23bc72d0e4a12844a988a11406251c0708967136a29b2167c47b059d0fd623b83f489c716c445a8ad8836f06dc0718a15081628945118b5114360144272841909c6026c5a1878d082d177607e867887c714dc05e8ab2836f28f405f85ff0bfa06dc40c8a22836f28542ee83030932286c166882b07c6220c51189ad036e0c0c1e18a5d0b8506de3c485b71476038408c878111de19ec1c38039036e20d459988fa81fb03cc07e838c9057043c52b43e3943607ac18182510aae24bc28884bd144a244c5118adb135a0f8c09c89530ab12066358878916b91bf651d8b43019a09e202cca15013609e403f805913060e1c17240499436054c1248049083d17765118b75143617ec51188a90606254c4d685590c4a177451189ad0bf626dc52087b514b9177651d87810dfa26dc52088871692280c24388190bba1fc44154049809215425bac8a9135a0be25b9c18304f12ace0c382cb10951fae35287270e7f196c559860e87bf35643a1873f1ade35c43f58d670fd21eec1ef8b7199520cb2364c9bf0c4e1b2453e4b2f89062cbc4a2453d8a7a0c5a5b7c0e50b752db66be874496d325e434a8b6896d7171c6a24b698baa2aa20d6c1c703591c760b385468bc317844144179807a05e43c8434b944e1e2438e432986960ca25b3c7a312812b364148acd104d2cae02984949563080c05e8b2a8c6326f46b342b9840218c2155c2b90555129e55884a696a326b45a84b6594d2297229ac88314d214d43c48aeb04f92d8e4c2827e96c317fc2fe84690fc61d744f54b5f817e2922412c699068e1b1a1abca2513aa2092198c33106ad2d764d681348f831f045824b5b8b9217642f844eb953e13aa5acc8ab15d52cae154817116552d5e16885a496ab35f4571462189fe024c11344f18a0e13c22a4c8ad0d5a188431c854886cf2c5457287eb0db60d9c5544b539c4a1b925a8c8a30ab92d3e4418a728cdf28944f0877f0cdd011e023806c964331d463e85cd16412d366dc8dcc92f331d41d78aa915aa25e25a5c20107152d2644385fb10b52c3e41a882a81e303c41d38b0e968f008404e85548acf19ac2b380e48717286c166838a8d931b243634a8b9516393a56bce4b0cf63932508c9d911a110a61aa842892bb004c00a8a108e3f057c4ae46fd82be058c37e458f916e1a842c743518e3e0d42176c2ed06a11cde38f873689130bb439b434b89120d2a198c48906611d1656b8744968b2b5c6d24ae395ae368a18dc31b15c50b7e16f8ae2865b33141964ad998b22b62148c477052113b62768a2681b30adc06c42af855e28720bec1fd02f92bfe0af895c8e3b1c7451345cb803e172a568c8a715fd003e05d800e959f2b44511426f817e09ba0a2c40f028920f641e8a18957f1ab4453863f0981) (ReplayFast.packedGroup 6 0x289c4d6835b14360b3449783b484630e1c47d421f8702090207ec789090e181a075c009144617ec44384dc81b3289c0f6857d0c120c4c360405d895a1d22004ca15001228f2024c52b07e900262fe80fd14061d4402e8a1b0092027c004852b154214c416680bf105603f442981eb0c76014402d828904f203ac1c9839106ee087c50d81eb06ee0dc406c8556843f155c284861e81d7114c10f40d98992195a024c0090a5614c43a880fd10a602fc02e8a1b059a014402d8105096603641fb811311fe15dc075849c80131d4407e8853017e017450d82cd00a2016c1fa80090142041425983f707f2044c06c823080131d4431d804900ba03f442980bf14360b340f5805100b6177441b8009082e027c5a181050966133c1fc89a302261554123838f04aa0a44075849c801317f451185ff0fc6214c3328953059e002450140d9943607ac28480d8846323fc2bb821f81d61272004c57f073620bc4198a230c4a164c0d089070e5a0c9c00440fd873e01743a88a23009217fc2fe8b610fc6189410f852b01fa02842ee823110be220a10fca230ea201245b086250cbe17f42ff87e300ba286c31d83f501fa028404f85dd082e20d44188833105e254c1678593120e087c396872514da0eb44ee8008873f2154441438b91262152118ca230fda1fbc4a9855881fb02fc50d82cd03d6014402d81050966224c37d83f707f2044c42f8867089e297406cc255048d0176441805d1446012455f885510b603643578a0281b3288c55f89ab140501765118049157e17f4501895480931264512840b009201744414049943607ac20382cd0a22054c1c58311062609a4024405d80ba215449b83e31446017442d88550cca254c06c80fd0fe21ed43db8a0313520cd207ec3e300ba12645118a250816254c332885b01b2215428282310f02218c51187b7140626a42ef86030cb610e441487fd10021cf41cf89cd01c2110c21a40d994461894356843909821b3c36888290fda290202eca230bfe17f42c08665099610f44288a2309760364265843d10ce016c1f78923109e289405f8a230d5a13040aa86250a5614c4205875100b6114c07e849d0a0a0e4c1c8878100ba28fa25dc46915d503662fe8a230bfe160424c8a25081619945118953099610f402d83ef14d6213c428863b0af202fc5128a230c4a1ab425d8593098214140aa87810862111422380d88af311a457544f992de206a265ca25081618ec24c8a1b03d6101c166815307160c4418986790f9a154410782130072037221ec88310be10f449b8a230af216fc51286250d5a13040aa86390736000c07e443d8bfa280a197c2d3065d0b0e27f8093099503f6295853100a2288c02d849908a611b40758953093a0b8c2c98391071e0b0c47f843d09f203f428380b08b7f14143e5457994462894205863b0932254c33282cf0af216fc49b84ba8b7f17f450145798a0a1f2a265c3ed06fe0f4225dc831106a17f451185ff103202fc51282890c4a1ab42c984c1043e055431c82b70e4e0e6c5af80030cf610c4219878106220c4c13f896f04f2021c26584bb130501761cf85071052028402e437b90061ffc070432793ba29b20f3ca23144e26b41ad8a1b059a014443383e9144a054c3b284990c8a1e0418983110ebe11a4243827d06f624d414281050a3a09a4050809d038a16fc33d80ad064e0e1c0f385788c8b0d6c50d8a25144e11443608a9b0c121aec3c4462b82ea17be3cb81c4806700cc13c45dd87e6220a2e0c7270c5e18ca2bfca230c5624342c945798136041a2a9c2cd0bdd149634589e4855b0adc15644cb82ae2bcc23944918c7e188a227c8ff0aee0daa20fc21f0c8902de2a880b704fd0ede511895f0c4a22c4227438993b214941668a1a86b7289c35889fe869f28940a9851c80b7016c50a434b83aa09fa08cc119083d038e166838880b7016c07183e91445038e1ad805b144e28940a982cd0c760d2c20a80e309962484511809f135a15f454d82408697220c24c830300b60d6c2a983b7144e18ec51189ad0922137416cca27144626b41668051144a054c05f85ff0bfa20ac1a5878901c2181c54d8487112a0d3c16c88830cf602845874553910e016c2fd84dd144513c6534878889bb289c43a878e8997038c4fd44a19446254c454855888872444536443d888610f45184491944e07b42be8609019a1b0220fc0f3096907460e981d114610ab651a82ac87d30fa451343b7823203cc1be43b593e6289a110c0a904410df6512815308610d6e02d8a27143627643588609135a288a186c1870c1d0c263528a6e860f0b3420f43058bfa27b2175caaf05e50a8644385fb0e7e21543508a0284db17ec34c873b0aa509a60c58b72836f028c05689e48217055417141018e4e183a07ec26d04d209fa075c867094101764bf8a310586042202dc33701d60efc0688a230ea201440db8499142a0df407e830506120bac18383b70542132426e83b500ba016c1a7810109321d44028837d01fa285407583bf01a20c1417583b7036e288c15083b500ba016c0858387022a13242958aa10a6205241ad88b50a390406512830d071a1f540808a3c86b710ec1ad42a18932014407e80d1099628541fa805109320ed40fc805d00b61244082810b05a60b0c08a83870c3e23fc2bb82a08997289445a42a18876))) (q (ReplayFast.packedGroup 6 0x1ec052880a80b3016406740f18072154206bc537143a1ac450d84df099a13845a1827900ea01cc1298244819f14dc50e817f14d2121a02cc17f142a035c02080f1056e28540138a170a6e035c02084df143a03dc04d8059050a022415c86751436033c52a4059808209e4476805881e3009c50b8537085a13342708a1d0cb619d40788a19050a01d431d827882ff1ddc3d486890ffe113207bc027142e14dc06b842d040a130c26684e1143a01d403980f10cb61c9c4ed8a2316ba0902078c67514320bdc40288030c06269c36a881081af009c50b8537143a02fc2fe84690cea033e30d81550512285402084df099a138429b8aa101ae024c5a1895d04be286c0508a7f0f02033a06bc27901ae0adc107860f048a2864521826900962894249810481af28540498059942a0fb401a85bc8083009c50b84df0986138429b8a1d15420054000801700820bfc02c8a23135a035c00b80110002009c50b84df0986138429b8a1d0a5614c455086a50d761ae435884870cea11a450d87a5087e0cec15b88ed0cae260c1138a15005a0fb4161836901f200e450540d7885a269c05f85fd142a19d430782b70e4e23b44ea839905ca260c5128a29070d033e4d387f9104d01661028027142e010417f80170002005426f84cd09c214dc50e8aa1142a016451180ab0bfe17f423487090e16081c1db89a702aa1b44120824514360fb41cc80a1013a029c32b80d70f0211f423a87f50ab102ae5118a1d040a285c17f800106760bdc32b83ef10ce218c434880513420dec23e82610b1a0dac07b80cf134e099c1318a3314da1cd432d86750642155202cc9ad1445010617f84df098628541f68794805b094412980f107460eac13f4027804e285401683890986138403a808d0fb500b604d802d142a00f43dc839904b21ec2016c02d02ea2862016ca15004e026c0168a15007a11ec02084e10712130c15880ab13ae09fc2e783ef148901061c48a150562009c26f84c309c2006400e807500b2026c0bf833d008100b63d185cb142a137c26184d3067e0e2450a809305621384261862109be01c40168a2b08f10cfe049833f08f1134e27084c30712285415880931306188426f88570f1628ac03884d28b97288443384788b870ac450445bf94321e5c13f814913c915fe0a982cd049915ee2ff85fd0ab70f0c2e1827c871314dc50e84cd09c22a84534855b0bfa0e222bcca15038e1e5c1c3855f811e1f9a1c4ca1d0d4a0e241148a2287130ed45108a231432289424981750d4a0e043c48b5d0712286c52581530f1a0274227455b91061eb442a44d3870e009c03a827f01361bd21a0c09d048100ce1a08032874f29f45014081813202021c0c9af0f12269a1a9ca1b061329a440c42fb87022572174c537143a0bdc2fe8289155e113212fc3810ca509661f7844c845326bc4d840b18b96096412f8a30804f009c51080b101262852067c6bb0d72168a058c0271442137c26180b105fe2882058c3c707da2852035c1550d6900b605f8a150562260c4b9827e804f130c26684e10a6e14ac2988aa10af20c0c06680cf05fe0bec51189ad004e288c4548579144614dc50e83090d4a03342668aa116ba286c2288a18804f009c2ad8095005a00f450a402d88f6287450a82b100d60bdc5af802c80ab02fc4808a14805b037413f4027944626b423d8303143a21ac433876d142a0d4c158802d0cb20234035827f0bca01541d380270756193c05f8229143205d440687bd085a084c10282e909a628c451280b1121e244a114c6bb0d72168a035c0ab026e116c11482510abe2d4450d402d942a0ac44c18a670af600b40354579802e005450a839914d613f21b8c371144d154e42d87f3105914fe50c849900a2154a28ac2b70e4e284c50b450995c224fa26eca1d055214fa267c96513ed0f26510877d079112ee51080710efa12ea16ac5af143230ec62182d4899731f40fa8c991111130644187ad0efe1f5a25dc07100ce0f22239ca17142a00f44c4880c88cf0cac2d78c43163631fc1a68701037907260e48a16889f28640e084c70f2d110e4a9893e8207027c081443d976a234c2d5440f8816148a206c00d06fe022c32943f7910e17821a5cc4d189e286445d834a87eb1ac430843eb944e275430843e9943a0a940f28604876b285404982b114250ebe17b885f073f1ea423441b1974a28545da88d312f102ae09b80ab03610e2e434899c837b0cac2d78c431636169428c8b2118ea0ebc0de8ad50d850df65a98e5080130cdc00443718a22108a051c26901450c9e51389ad0f12181a084c38704fe02640844083810609e2051c0ad0146071216cc3d907a1020e4b7809b01050a4631483ea83cf0c4421b410b88e609a2082c205021502ee05d864c81fb28541c5810481d7051c23340d98bf62aea02dca270c0e182c0f6892e8013285431d8a230012289c4d683e906b6289450d8153059a016c20a840f081a182c54d857d043e09e202dca230012289c4d6835b14360fa45128153142a03ac31d805b093203640f38a23144e26b41ad8a1b07d2007444180fd110600745118a27135a0d6c50d83e90eca0b642f640fd924621ac42d85ff05b217f43ae80fc83cf0a445138a2312be0edc46d81e685230c9c127825304aa09442a88377098e0c4424e851506fa1b1414843279446) (q (ReplayFast.packedGroup 6 0xf1c1e5898301fe02da1c0ca2101260f1c0b0ca2311520582121ca231c4a0e0202fc06700be090a1d1c07100c6090a1c4cdc111ce211a1c0ce2d07010e167218762823728841808981023625d21c1c9c30ad90e065128e390a96279a1bdc2ff078d0db608786e886d728b4517843085fb0bf4514435b88f6049a160ca1b03d60b02113c22714490936038806304990d5e4b688a110710d4e459817e804b070401282e2868317ec4468854867f25b44658b40867b10fc5618438864314244a042fb820a0ba653881ba85af0554171425f84be289a161c953007a285a15cc0bf0a9d0a6e4548aca84cf2a7450d4261944e097e1ad8adf124109664d68606849f022415c4241944a1e9c113c311147508960488a66837f36e43a787530eb21da419486f30b5a394c72188fd06be2cf46e7417f92da1eb441c41618b0a13fc30941398b0a26bc35e410d94c610aa07bc10d020e028444989d91045035e15284ff03e6282205ac1f309fe260a055c83b108228ca053c75b13d501ee1f78056804f009c50c40759436154413f854500f6091202bca1500720444327403188ce2c12013c027147900b64418504804f14dc0138031144228742fe85ff1032288a013c537143a015c04a803114422a840138a17142a18ec26f84cd09c214ac2988a1b057201d413c8001016a288c5a7802c80eb286c16684cd09c201d40a6834080af14dc50e80ab000202d45118031144226b42b18537004e285c0558001143a2a8450a84cd09c214ac298802d00ae058430180a114aa0a545b28a2480af2a840138a170a6e28740188a210a6214ac27084cd142a02ac2618563005a0bdc1f7842d123e015c4d68001143a1a94393812901ee18bc36385fd070219d4053860e80af000433a854d14d226b419d80010f1209f44d384c502aa1b444ea8a1b0aae2894291830f019a015c05b40b58d761ae423485a2805b26b419d80010bfe17f42348789098a18944d3815513aa289428e85230f020c3c0668b5d143620441138a51059a166413f802d08ea000c24e883511b20a6a055c0311442288c29b8a1d142a18ec06b84df099a138405a8279051201d440882e90a6a214405540b5850a2d0c1a940578072011416b884500ae02d207bc001143a1a943938129136610b4293827d0b8a0a64078862f144503c605083850d8e1b2c4e240d78a6e28745508a1509be138435880d714362d0c3e640318a6e287401880f10bfe17f43c48a2281e3137c2618a150c760fb40788075012604e40788075142a0fb431d8031132e137c2618aa101ee0a1413c839905fe195c1e387811106154a07bc03102fe03c450a83ed0062265c4cd8027142e130c2708537143a198c094865b056e260c2de803901ee09fa0bfc789144504e61e882ff04f20a1409c40f181e204e60188537143a288c534878881e3285404783ed0c76009c50b80311336247c270816101e20bdc40286030142288c4518a2514aa1e32078c28509be130c26684e100d20f2425d82ff00c6271413c8240819f220c24740b381262852020cdcb095500c60138a170082130c511862f09c200c450a81bf027100c629b8a1d09c2130c0138a1700820324511862f0c4a137c29585311542093c11280b30062093c29b8a1d0986009c50b80411446189426f80cf0bfa11a450a8aaf07da1cbc3c340cf804e285c0208a230c4a295417b83ef004e285c27084c3008203245118a19123e093c31284df019e0f1c03a82ff142a18ec13c82850b4500c650d8253005a01d4128825304aa2854018820705720fb41e8839902fe000432b8b1301f203c4422424f81262852055c3350b45010650a84e10082024c05589d91432089e50d82cd125d02ae02089990986288c26f80ab04a612ec5ae8a1a8157138450a804105f626644c88027142e137c26184cd0a6e28742958531154201d41cc89d91436093c1288255005a00c40bf801105fe195c16180f90aa21804055842c840f285417f8301013609fc1c383c082ff0e6450a83ed013609e44fa8035022a0e1c2bb830106d9010650a83ed098601045118027142e137c26684e10a6e2874550817f0a8a024c0df89a7135a0f1c25d82ff00ea286431d827914d2220c142895d0142208c3c0877f0eee148c33a8a52837f285404984df098614dc50e86bb0d721ac45578a1b04a2094c03a8535006105fe35289e8806328541f683c705fe00c2067ca23012212ec1e4822500c626bc1c189a6814f08143668a1b04ae24ba018c2b907960f1c13c80ff04fe00c44c540a5859a20aa02cc49313f101060208027142e137c26184cd09c214dc550805900f6029c1228a23143a02a450c851d157e1ac409a80a50262033c50e8a691106288c03d80a7048a02a4142808b1432147455f83af0ab609f41f7872e819f09e40258269019e06fc48f81f1092615ec466835680b301640208027142e137c26184e10a6e287450a809302fe220c53483ed078e03fc10386b113b2090404d8227050a257404080a104fe20a441180030eee148413e86750c39081e50a838707da024c26f84e11436081c5a1809b13ea09e2120c9d90a6e28745348883051201d41f0850510521ddc42c4227942a0e1c1f6809b13ea09e2103c4cd09c201d40398071048905fe50a809300b2137c26183c881ef1334550811f01f20f6c29d8572819f) (ReplayFast.packedGroup 6 0x28823edc1f70fb5170e2e188b31022288c45985c30ff2200450b892516c20ae45104811965a24fa400ca230cca170c4598b2d08851fe6596893c8b8702fc3d688b30cd624fc511816502ba0c8c4a98a210a9e285a081c051020500de2e182b1026e09fc1c380368bcf25342f347f5873a0eb442f4545815e15123f6c59106c11fae10282c508591f961f083c48edf296c50c440994320774204450994320b140fe81870edd1066332850885d3286424f81530f160b3402882e888132864166887a828704c40a1841908111f8650b830108f62d8a3efc03f007a1862123c247144d0a5e50e80bd052d1f2e14487d508d228f23e2c55b16011b5636a87d68f7f392c7268919090a194c50b87bd912e2862371c6e316291ebe27f84f58846009c20584f48db72c545728ab70db51eae04989828ecb1d9451047a595521e7600e868f16111e66510876512dd1e56544837a8f172864028849f0e7d0c4e5128313147513ae4d784ea838728640e18b2b03811e1650a809307da0a94494477d80a2125a3b9c1750046007c00d84930b7d1dc620c890288ff276423f86108b0f093c20b4555942e057c0ad895f0b0e15523b7ca191436289424980fa8edb2f2c4408bc88def259c4a589468d871bdc12b8a1a89f728640288814896f07c42498adc879b0ba4171424788161b0a121ce390eb2090a034c7ad09f5019e0348067096e091a033c07100ce0f3232cc1370cb11d961f686bc806f00dc06f407f83de01fa10fc51713b2087a3afc4cb163d133628b84cd0c2113be50d8a25081603ea211c4ef1542108a0a3c1471431134620a851709a213923abc77b1545119e233838881f7286451285b7080e03ec03046af8d5e36fa185c77f06151d0637d87e68e731ce43a08ab71acd169619585a48e7f28640a989c08417082c10484748e77310c58d46478c8e288a1f5c8a307d51cbe39e8860873f17f42ff839f0c9d1c9623482f28e23287439d865c8e17220c3bb88228e131dbc3ab8aa28e07325c65647018b02110a37eca2703fa1b0a37ac417059d194e34786528dd30bfc40946ad87de216a33bcc3b1432285c61386ac8cc7254457b461f8cee28920a3c147038e198a30bc0bd1429018650d8153004a19e43c680610c3d11f623e8a2681c32b3c0708617090611d22e5c9090b951b560cf87de8267032409986188cef18f4512890d114219da364ca1900a21b1650c814f093e0b8a361ca270a2212a2345c1cf0d0e285a151c023003e285c09b879705450e3e1c7868a8d7b288404984ff06f51ade02981f105c5191e30b8ab90c8d1a0e31786828c0b19ac56842d785ae27c2202c605144d094612884048d5f02ac6e046ad912e06f234dc96d1681085e3d682168caf220c42a444192ae195a21dc77b0ced0d063d68340885336ac2e88db31b9a37241af84ab069210a2192c325087611044bf403b88f60cdc01d414b829610ca1b3cb1506ce35c2345c30106d1090e7218242875f0fbc1d74689817e2152247c48f142d19ee1a3839b16b60a0232bc7a30cad0cce06180350665198e50c81c1149e070a32cc1eb0a89195e332832082031a640804653913621c41a54425857a199450c8aa50849193e13e8777154519362c087c48c0b22a43024645942a043c5534639944a25b43b946298bee000c1c4461f87a2052413f461d91062cc230dc39b0ee200b2309c51713b212a2305c093016918164d786068c0716043ce4085810a026432945eb92d225c44304203944e080c27545e188f60e64238458d88f600f42e7457b8aa215fa07ac0f5078915de511862f12a608e224ac009059e285a1cbc92f104506560ca815d02b6168a10bc8b312da24f20cac2170f5e064c0ca8a4507de0e5a23ec9d509a62b143084367962a0d9c3f48d6e872f28543bf8883116625b4260893d128e1f8419b839708fa0d941618a22842f25b444185770af6286c5348a1d142a1ebc3bf89d502b605742c685a310be064c0c887e10fae1f943df8217030e286210bca190596125402881b90bba208c50e80bd0a72085c1fd8582842f0adc15482168bbb07b4152855e8b97055440a458d910606543c1457791661e0c4b685768af7220c4b6857b142a29a41f4457b91661e0c2bbc1950bd5158e10282cb0679157e05f871108490fa650e83e914ee19522adc7ab16b113ae51384eb09dd155650b86750c3107161668051038910e628884388aa728541c3855f04fd153650c849311f111c60ba84708a770794152822a8a6b196c32e8a19040a014417182bd02ee285a28bc51713c62892293c50f110a286a285c3371559033e05080ce86370c6c62682df12f6309c6128a79189d0c5650a803f0629133e34d86c888f3252423c44398872289a199c011099d00c61998030860f0c1c50c440f881e2892206c1f90819029e45280a68a131fac50e40eb81d62862167c337059d0fc623d8b2e85570fc415544e98a1628820a8c41303fe0542254ca27095213a219ec33d143913964d28a26849f0ecc127408181720202253ca1b094e1ada270c98f14390e261c48dbe89a72804513401d803a00641a544bb8046007c1a5448f807a1e4223cc95b01c911d63cc8a1686f70dec51043f587ea289a233c28d0bed10fe4da89b9146510e643c893515be18421e8c1c1004a2a321dbca1d0cea13921d5ca210126))))) (q (q (q (ReplayFast.packedGroup 6 0x286c0a9851100a6113417982290e1a1c941f7834f098e0a5412282cd013a02bc13f8833142e024c2628043120d167e5a78a20851b0a345a740078e461cd43758006851b248450b87270c5e15541f28a151442248414643e58f36199448f88fe862f12442dc428d8816184c24988830f36285c31787270aaa257c31b869900a623e433280d9123e170432d83170c06167c4b487d107ca248c30782050e6a20f41468925040a0a4429c8822924b062c40d49238b02235c165829105c606e429c81550e1629f413e4921876a288248fc5fd10751a0e39386650d052466441866b0f422982489cba50656285446985b10f820f8c65a4911882a22a4254490f8c56102c26345ef80a607c41e64577967e17ba20fca23142e19944a9862f0aee107a484c6db1b3d213e621884e8e1f1c3c190490780a605544054033849e00ca448cc8b1122286a2ccc3f30a261662481c5b111d617a22c3c63b0b0d0a7e1628617053d20c63528228867b199419e46938d2617545b846938bd220c2146c28d03aa1a4a480cb150fed196e05f86170cb523fe4a88581127d23e64d78a10912b18c444a422f9a9a08ba448c5e9112123b62f48b3491d31b3c368882288bf237c22f48db944a21cc59c46378336065c31b47e982a6127c1e6469595fa0d72117c79f045d0e964b4894d128101b60ee806c86cf35145da8c25142e2c541b38d6f1ae21db434a83a50fd2194a45cc96d117123660ba84968f23285c50a87910f6209e2466c3ef10bd11463d687d515fe28943c0840b08a1232e1268904917b286c2a8892e9177286c00c8b468d2f25b434b8a24914b285401e847b0b1a2c441b2485990b238b244ac5db16a9224664988898a1e2a42442cc7510e91f8e28685071461058e22a836282bf057c0b1836314460c0c3f189ea9087024c42140e381c6286a260c96d09811dee335893e8e13353438445b984fa1dec2dc4819912222f218fc76d063d168e6a785b282cb28640b181650b460f8c50a45a3943a170c2d147c79b3e368457d8d9710ce35123c3ca25096a2a7c218475b82a6053c50d837f04c10886057822089d71614275471f8f8e289a386c75b0f0d12be50d8af504cd111672589171c99094e5b682170e8908961298224837f367c71d81be845f2d5440c8217956e358a015c70d017e1ac450d86bb0d7207b450185fb0bfe11a416d8a15127a07c450c82cd042e044402284af0966224c37d80a10eee23ec1cb802b045e06ea10bc1ed0d621ae43868a1914360b34234821711061ddc51281530cfa1c3410b8a190042288c35c86bb14061c342ff82db127e120c49e81f10886111233ec55104ce02841cb44458d62286c5128153142a1aec2ff82db0d7211a45018a17056200f415c8a2308ea28840648137135a1d7438f867d04fe2a6c3c08445096921ee2218a228d2f07c450c82cd02a601141e6468d8d2e0414346432b86562b6461d85a4879b0f3450c41d79106075a43cc665143d21d659a8a910d6621c6287883490b312ac3148dc890a7286402882cb0371213e58d88eb05a1169e2d388eb0be5211e3cb827f03aa1a022e0c5c1142d1bf651385370df9210628881eb0f5d20ee4418854906b32242d34833892618aa418ca1b1916143c417cc9316e10b461688ad918762d5a3dec5b10bd21ef4612475f8e2e1d7a176c00b0c961c6428c82ec85af229c16b42838e6e0a0a40ccd7f15c51fde6bf8b448e8b35fc3a247bb9afa2d1239cc9bd0e711e7e4de8d688efb1eec39c47098f7635a2196ccab06591ace6558b0486370c6c64042df85be3202325c2df1905002e16f800a8b9b1acc2e645f38d66192a2d8c6b318fd0cae19585b08b5f0cac2d742d185a216c2150c5f305410c36384827c81f703ec50d406180c228620c6c18d061911fe23f8a268203040450e464f955e193a284c5091435050e0c181428ee31df450c417b82f61dc21f5c3eb144d096612c8a2684a3094450d436d86da285230dc9bb0fed05ce0b9861a8abf07b42af433386720cca20cc41914390f3e1e78a268ee71dcc50c44238846289a053c79f014d1c6e3cb851e85c30b8461d831b0e360cac555475f8e321d7a176cb1f05d91d7e3af82ec8e6f0b442d7471b99061c6a04bc0970d8d1c6e63f82868e0722a421344e3881611c2244ca1b1916143c38142d585aa25ec16f871b05aa25ec16f800b091231d464087190e6e132c19584e28e37286c645871b0a1e1cdc6568c9719060cac2714519943632242ea87028913206450b848911a60b544bd82df01b22ed416884e30a32320c39b828718fe2e94359481985aa25ec16f832b09c614646418737050e263463f448985aa25ec16f8cb70912146419584e285ab0b5450c471b9916286c005850f0e3514660058c830e310b5640c8c25184e225c19585af05be002c16a8c830e321cdc26581f5050e31d463f8519187603645d2843c90330cac2d782df001632dc244871905aa320a40ac38701bd047608e811906c120466ac8d630dc51a063408a16881b004c20642fb943208140aa82fa900317f42348a0313d5075e36a81d68b87170c51147f98d7a09e23bcc09309fe1f6a2e1c8a312da1eb44e88a1710021eb44e887f914421de40ae85c29003251c3868a6f057228823fcc2b9142d170e2e1892b16c1170e51185c30e1a200450b8a6f0572) (q (ReplayFast.packedGroup 6 0x12643e481450596172c1488775050105163328af10c1e11a4082843a80cf18ec50b800914420fb43178727066e20c45138a1b0b0e254c33287df0c660e3c0338139914220c45138a170e4e18bc4a986650c660b3402880091442126429f81b90a3e0dfc0ee813904fe0a2c20f4067866e28841f6838f1436093c16680510c76126429f81b90a3e0dfc13c81dd05fe019a093c12f142e002451083ed0e4e0af40c381450d322afc450845512fa2bc42858129165a17f423483030ead01ae1f683371632278450b862f0fbe18cc0d08363024e0c0c1ca86470212242c3e481d5068e1764035880a828b04bc50b8009144220c451382bd07da18bc39383371436093c13482ff12a61f7c0b14067943628841f6827f03d60274033412f9062289c44188b5142e00f40fa8a21025e22840e187ad028a27843b9896d08d621241ad8235121a067a0a2c63b0f5a0fb401e81750efe220c50d824f09c607fc0a28a1b0a22054c1668b3f060e16cc02988450b221f720e1c831144e102c23d888308e20edc1dd412f83ea288445a8a1702ea1dfc4418831144e090c25589e104ba04bc4418aaf0bbe208a097c5d3142e18ec01e81750efe0b3412784e3029a07fc0e18017025e073c316846b0b8a21222e9c96d11421174260861f0c721b5402982290501171611a835a895707d451088b5142e20c45138a1b0c76138c0a6825d14360b3450b817508ba2b04260425d8efe220c1db87ad12da1f5a121c1f5144222d450b8831144e0a24453863b09c60bd450d41f58faa2c0445a8a1702ea07d43028a1b060e014c26041f583ea0c14175863f12da19ba0faca1b0b8a36546a282d5116a309c4bd8ba50656192c0fa8a171062289c0be8cb5163e1df42568c8b0ba2225c6ac8e870a96375461d85a5112208bc3a5834104ba367c6dc8dcd06be0dbc2e984ab06aa090a2e9cdc91b5636ca2e2c8b5142e20c4513863b0f96138a2d9c49305fe0c04134806085d72abc5b082ea86cf35646b18ba5076a0d9a2d4ca2107da0dfc3fc4599926624ec3eb877701c90c7e50d8c890baa20ba027c04f0fd105a66ac8bb502d20c7a2cbc149029e1d6c13f808504f116564b7842f04f1163e5d2843c838b234c5da843d0b4d00ce24c8175006605340e24575960e2ba22a9c97715d1138e12783ed07321ba413c449b996a2c542d98ba516d109765da84510eda16a20b4cafb02d20974496412f84f2105c097812c8557226c34782aa842f1eec10b87f6892b27242228a3287e3356431883f081ab1f0c06a44818f5a21fa1c2c8fd070911466a78d630dc51136391870482d332843618c9e8047008c0108a9282cf059c0b487668033006400d8a9281d303a436043f196aa2dac11743b7800e0c5651386a508090aae532834a831f28840fb837f0f31010e3d1818e800f010c0f58006831f199457885fd11fd001e0038a1a81e317dc34286ae800f001c50b80d901e21eb43328a1f031e010c0f68a150556247c30187d107c6285c33287270c1e2bc444187a111d229f423442ab800e285c33280f1143e063c1f2420b90da186a0cdc5fb0e21001e0218a15007a001c45a896d0f5a0fc410541998602154a0cbc4810555001e00383b51441001e0218a15000e289450d8153059a17bc541805314361eb41668a2502a6247c33d81eb1195001e0218a15076e065c0cd8637007a001c23d820a800f0edc0cd8199000e0c5220cc729129e0e2a18ac7ad123e0c521dbca2500a615d214cca250e0610642058508833f18f446440f1942e1c9c31789530cca0684331404381e2165c078819b032e010c31b8a1680872854021829901e2113422883b714360b340cf80530f5a220c59b86890b721254081882b0df6115a228c299089a1eb43ea88b908d228f21dbc6050b2a1f54182827c853303c40cd8197144a114414c8a15007a03c40cd8a25032e18dc1db863b08f605d43d684e306760bcc32480bf0f210a6650d8295013a1134050829902a60b342f7851100a619ea228c637142d0ede078819b0332001c2268305062b16543d6855b0ace16045b7859b102e1f444b8894f05ce00b20c9c6990e4e18bc30786cb0d8d03c622689bf0086014c078844d0dd6064c375844d0ddd064e50d82cd11421eb44b687d50efe220c0c98a1b059a1a8c14c85fd0ba602843e4849a83271a0c18a819316c22a542c7859914f90c563d682f281e3285c393862f0cca22d44be8a25031e0c542fd80d9143614440788581084e28e422883b681e31c9c35185c5053203c43ec45998736166224dc29509351bbe30287d508d20c1417546eb889a014c51286eb144a113402985748dd7286c14a82cd0a22054c050809d0bde0a6433dca250f5a156c2b38b6f096e243a2bac7ad0d3205cc182855b1106159c27e8b010d1212dc1f788ad13e2152417d867b110215d2341c94912c5198e18a86188c6f254c34145b98c761bd229ec6170f25115e0ba846508ae163438d444d8a7a065c22683b51441167e20582ce8a7b010c3a8853d076a288229eca170e4e19944be8315831e14f418a444d90f2285a146c9031925010e0218a25114225b448c86628453286c34c85d90dde1a320bbc9e10bbe0c2a021cb4f00861e8c4a8828d143614440298a2112222b2c49f88d5142e05dc39f4043851a28542cf8a1b048e1e6c352840b0926) (ReplayFast.packedGroup 6 0x1a6447c863b081611ec238833b014a1eb448f803d09260edc03681c90ee60354144814f13ca07340e580db0e5601dc07382b708f600f420583ed032e1454254808f0fc616fc3f083a106c1039e3e28a2081b7220c32d84e10bfe11a42c08aeb0eee193c3248a210fba0c0c32287ec81ab00cc512840b00d611ec238833b013618ec13c803d0c921ec204cca1b059a1ecc07d406d80662894035817508f618ec20584710676029434c83b70f5a247c44184930e4e04a4578865b0ee616040368289029e09f432789e509fa19243bb8303033a03543ee406d807a09e4043864900a901ae0358a1b0d32285c39380990a6e04a4036800101b626fc182827d0cea040450f89530b02133c27e85c10ffa19ca06dc33b142e288417f866514420fb450f845301d501b604c806b1436285c03686650d32285c29b812902020c144418a170c5e1c9c4a985810ab62c040d086230a921b4440e406d813201ac50d8a1700da19941448a2107da1a6450b853702521c9c27085fd143e11ac2298581007e036c1b1406d942e199431d827914420dfc044809b013214dc0358a1b142e0fb4393806d00662894249810109c208143008a1f08d6114c01f811b031e103447d859701ce0b8a075c03f06c5036e181864e813301b40358a1b142e18bc3938033144a124c33289530b82068404c87ad123e1a643328883147a1064240855b160217fc53e85490c9a05544b489710a4a28cc4e6881c8133288404c83ed07621af204cc033144a01ac50d8a210132285c332801307da1a64393865b143e18ec2ca809304360bc204cca210d3223e4205863b09f101b60358a1b0d32285c3938033144a0af40c1826d031a081404c800914420a4c134809b12a601b204cc46d013101b650b800914420fb402883370c5e1c9c3ef85c1071e11dc0848387072a01b204cca170e4e0af4317809912a61f7c104820d0b7a0fbc27e4099942e01ac0c1863b0132005400089530b52285c39382bd0c5e06842e08a1b0d3226fc0b988250b920a0410a8a7d160102660c38cb500d630944bd8a1b04da2ed4168864b0a322c7c6a28d5915320b543be8c3b16ae060c34c8033144a102c31d8e3b1baa09a414280db02aa05240d98c4d0bd21f046a682531ac602640c3806b1436285c06d81550e4e1a6415e8af114fa156c23440999442365c4ae837f0c26040c1f880a1013236ac275841d1b6e1ad454980eb1c4a392c3a786ed162a3a1c3a986291b3e37346d9835f0aa5036e13482850306026c0c3806b1436285c3938699031a0af40198a25081618ec24981271436285c512840b01b60a1444186990c5e1c9c51287810836040c51089bf020e1b1c01687f109f9036e06d842a824f10c421987810a2e049c4418a1b142e26fc411882d03261fc427e412794420dfc27580eb1035036e286808700920c9450b862f0e4e254c3ef80db07de13f2083c6cb0d9a208a081c69906fe12a427580eb89e204d2035c033144a124c205851102a6131c2db8103110600cc50b872700d61a64075818c80d700cc0354103820607ac1668a250a22054c126890482070c740db827e81d71b6436b8a250816124c2038781104502be5108d951b3e10a2035ca250816124c2888153098e16dc0f58a17057a0b3428881530926091459f80af12a609fc20485c080cf289420585fb0d4e0a642848247067a11b410284ee806720c4513812f00662284033806b006604bc174806680d7286c302806b0d32167c29b817508f600f40288337093200ec1f682930ae203f41c783030336200427085350cba1dcc2df893b029e08141c3808f01361d04083406b9442049c51e4067825e014431d8033114212644188a27142e1c9c317800914420fb4149806714361a644f084910cca254c50f81a101d6285c0048a210e4e19944a98a1b0d32196c06c826908aa0634102806a81d708a420f87c90b0a191c181850b08a603ac2ff85fd165a0c34140880f040a0a42075c00914421c9c270856309f61d6c10140679062289c50b800914420a4c12782690f1500ce097833700ce05d401e847b0066286c30280eb01fa288418282ea81d720c4513812f00ce00cc50d86050d32228408180eb126624ec50d89e100a218ec23d803d02ea0cdc24c83ed0ae2057c17f80e508d202942ef865d10aa1a343e7867e81d703ac51041039062289c09780670066286c30281030d32196c31d803d02ea0cdc1f68571071e0bfc052860f0af208143b8410394420c1417540fd8e4e0adc1f68515011e2032075c3050d05029629b8ab0806704bc0288831144e019c0ba8499059a040c298852b00662884052866b127603ac3418b610d460bbc05080fc814b029456182d7024e28f2052c831144e04bc033863b014a05f4150853f09c62882052c2cd00a211ec01e8175066e23640a38a3d017e02942f28648824f2cb45b04033859a014431d803d066e12641f68571071e0d6c27182ff07260e440a680330c56283c04783dd0161040e1a08831144e019c09785b901720b3c08180a500a2115c37d87ac81d717ec443893b10a9019e09783370932285c393862f001228841f68051024e019c4f089530cca1f7c319838f028a0a2c11482cd0272114c07584b8827318ec50b8009144220c451385870271051650b872712a618bc33281a111422afc4f0869900a2))) (q (ReplayFast.packedGroup 6 0x2b62084c6e51ca1041e1aa8e44820b23f43b0410391fa3912080cdb91b9d03f66db874c81e336dc6e740eb8e2e1c62073ce850ed1036e74286f281b33a1c3b440d59d0e12fa05dce870de5012e1bc804a81671d5c13e40b191c2117a057c69f11f102ae4218a20814f07dc0a140a580da173204cc1f702f5025e0b58172811f00341994077912a0fc2036c32b0b6101ae4b688390a361f5a033c2cb12ca212a02fc2831635012e2cd8375090625441b24043895a1d2a017ca2508220c4a012c7a311fd002e0558acc800f001c0058b4f076a2882005ca170e4e18bc003866512fa0c543d1855512be002c012844116ce23fc14d8acb008628940f886a30bfa1dac20a851115de017c2544025942e001c393862f0aaa1994340800b0cca0c543d1895f0e4e2d3c45a891f01322884512864d0d4229f4251840b12e200bc10a88b50da608b43218067004900be307850911f21bf2012c5a109e5002e50b87270c5e001c332897d0f4615541058a1b0d32002c0288043093200944508605014e278418b86f708d2177c2f6802f0e4221f4397868c804b002c512849f142e286c02887270cca1a6432d862f000e1a043d1895f0416012c0058a25093e285c50d80510e4e199434c865b000e257c31781a10d021e8c10582050e6a1cf423b8025142e1c9c3328a1b001601441028315144a25f401f808f08160024510883d08da1a6447c83ed00d9009624b8291020a1a4429c80970049012e307818d0596214c03b887d10ca217a021c7270cca1a6432d87a311fe010c2fe833502420254152889e804b28cc1d6886510bd002e50b8a1b0e4e199434c865b000e18bc18a855507ca029450b866514361a6400387270c5e15543d1891f013229f40aa854905120c541f288b5144a102c249864d169e2884441895f03421a0410280251436285c3328699000e1c9c31785550f46247c04c8a7d0d9e1b4439a820502aa15241448b4f1b2e30944bd8ba50656192c28c800b0e3203645da88d30b620c7c1a885c71ab21d0c256831512be06841f2891307e2082c32689710d02096c078874b116a289420584931c76288444188f91d0e32246ea818b08da11bc1bf83b7077a36ac145848b1b6e209c6e6878106be103c1b7850d0a0e012c0ea81df03b2077413f83e706d60bf40448268809730ec626880b00d601146a788111606367c7128574804b0b8c0e080250d6e012c0ef81d9077a0dfc1458847098e143428383e701660daa052c60f031a14dc165884a81331e8413e40779436285c24b82e300ee1a4434381550a72129c47889df10c1025e50d89cd146d023e028818b068602ea03bca170b12207a036c0930b7a082440d406b91a62ed45b483e3196900ce0288a1b059a2894019803b9436054c5a540338482286c512803102a6144424f816f03fe15da003c0070cca285c33587c5076a2882018ca250f4e0c4c13c40078f5a01ac0188a1b000e0c54288815315ba07c41668033007a0f344b68045123e28f42ff85810b36120c27e83ef023a00c450d82cd062a14440a98077007609fa035ca25000e2b744b6405f94361fac578828f01f500ee0f58a508067286c16683150a22054c56e81f1142e1c9c4a98acb0b820c8420a88ab115a10242db84c708d22bbc1228b3f157900c6018866b0f8a00cc1da8a208063025c3d680991b2a023c02f8ba500661a6425b803b00a200c416583cd02aa29f43e24031974a16bc01988971876310c58d864b00be023c04c8d95000e12dc01d82e90a32322402885db11a60c142e8869911f23a1c72d8d4505aa32d4157806b163e2ed4613877d006212b46a6822f09361d2c6cf8db900d9025e512800711421a6a01dc00715ba234c20c89bf0066225c61d85af18862c6c01e869911f23a1c72d8d4505aa37546ac8883007628f443f855b12da25a44b8875109fa1a2461382e10bd62c045da843d07de16c41a6862714fa152434983df02aa2a6425689e5038e24b45aa80a505521c1c04b40a58d32175465a844d152228cc6a684451ac62c5471281be81330ed4019408f80660ed4510406d9baa02ba035c7270252183c2c082fb074e110a02fc03302e2001c34c844d062a1eb42dd84b712da25a44b8805f08321fd42ad82e7139a1bc458082a714fa245c0aa87870f0200b202fc3b5144100ee53a87c48067001c50b866512a6166c53a88ab1601001e18a863b00662894249840b00d605d40038051011e00cc512806b000e017c34c80990ee6014419b847b007a05d401d829301fa01b413786c50135026651083050acd023e50d81530a220b3411383130f6615da03bca1b0746241202fc033144a01ac0ba847b000e167c29b8773066e124c3d6808f00ed001e019806b11061eb400385310a56017c003806b0f5a247c441809908d624e4335866d0c9e0ebc052405f944a124c2058a1b02a6144426384070f020b3423d81750c760184183854d089e08040ff87b300a6073402f83a3073203343ee80b107521272052c30310250266003853700d600cc51287ad02ea11ec249846b011e1dcc03b408f91060adc27e868907de1c9c23940778d3200f432d84e10c1e08142ce806d1442156c58084cf09fa02541f7805480db0fb40cc8570800f00cc512806b02ea11ec20587ad123e220c31d849308e20cec0038599013201ac0198a2502ea) (q (ReplayFast.packedGroup 6 0x286210aca190e6e213a0b7ce5502dd083672a85b481ab394c06a420b9ca605ba104ce2d0dcd08166a7879e8407396c25240d99cb60362073ce5b01cd080672d837281fb12b407e41ff8e8a1d220facb6d0e9507863a2874a80db01b414341df8bd20a1a0eec6db0fed075636d8da083932abc0e441b983aa06e2042c40b0109075e2d38a1883ab017c3de40a580be30ec2d587bd014a286208ecb1f0ebe0472052cb3511d602920e7c7d315b907364418aaf10a90726186827d0502176438541c789fe07ac1b888410109048671d8e2f1c7e39541be81208387393456b88c703c1070645489ad05f100c650d82c7144a28643c588c30076060401841bf944e22bc27241bb8f522b9a02fc05f1431013e50c8a25009e00c20dcc885112e065a0dbca27036e18420b3cb03163a059c49386dc836f2b7c30441b3912e285a0d1c4f70a0e13d20d0c8ad0ef5067e36186f8828f249c0a3419d98ea309464485f31436285c3d28978833719f450d41999436054c1628511167d065e63a8c25065631f450b80a505ba2a444938c7510ea2a440a3c527055504e64bb81471c5a048471f81390212006434a419196e221c4196418388a2367a083ce2f020d051e729854b028d05f63f187ae815f04143b1854b1c7501064bb804111ce178c36f404d955e075a003c007143a05f40b8804d058a02f41fe404d9436013451380af144505f650b8a2312a605f420a8007143a1eb446b8183058a02f41fe4183809a286c0be8415032105f6026817d144a01345138a23135e285c45489530306001c50e83cf0e3e1d5428b81ed0d561aa450d82c502a6092459f8a0311aa131c1e841939152110a0c8ca2713b20f3a0c6cbb511a602920c2c2cb0d91060e0038a1d0312061c50b804d144e288c4548405140a110a0beca27116611f20bdc8b705e905ce05e829c826b04d4195416f9cb616b20b5c18703120c82035c8550bea01aa0afc5f90f05050e51188ab0e2904862da812082732c0c2338a8a82533894445412181aa04a204eca3305ce27341fb406b85921c02026c007143a0b2c05e809d000e2874035804d147a17e43d680890a6e20fc50b81890e02288a04ec2a507f502262fa883a810b105443d406b800e287416580bd080101360038a1d059602f402682a507f50136003883f0112027450e8537031201340358a23142e18bc4a988a11286237c2c9406b800e28740c48a2300d6001c50e804d013a14dc044883f142e02f431789531142250c2f3896b0242021409c877e824321a43998614813b001c50e82cb017a1002042c085142d02260358007143a0b2c05e82a507f606040c2809d000e287405e806b107e288c02682cb054a0fec0c483e3011102765128a1b007600c2044ca1712a618bc44187ad10be2b741d2886912e21f4c016808585ce1cc4201863280d7001c50e82cb017a057c0268007143a021441f8a17013a001c50e80bd009a021429b87ad1106217c435827b00ae20fc50b81890c3a351416a8cb7176a1cdc61282d10c96234c5d2806d050e2c7c08e887f05e6375403580890e62292435f8a231c7628943d683a51ab235145da873705a2192c5d2806d050e2c7c54c88691b56396c56e8443015e12dc58e8971082a30ec51982e7139a0a9c5668915122e176471287670b6e0aac5b68c890f822da40a18120813b02f429b87ad1106217c435827b00ae02741ab8a22813b286c0c28189150a0b2c512803b052a19e43d3809d024a12dc511415f854a0fea092ca2502a614442db84c71579048622887c702490226003883f009a021450e85370f5a220c179885f031221a443f8a230ab625f404481910d39022650b862f137e2b74221855b12fa17ac45681a30d8d01ae3bf8a5f00d502160038a1d017a0b2c200404d809a001c1f18a1c809b001c41f8a17143a02f4511804d115202bc50d808508c2136c1a98a1b03fa0b2c044404d800e013432a8a21009a093c0038a1d030206142d44089944a254c3d6815e810b22a4003883f142e254c50e81890b3501360038a1d059602f402682a507f50136003883f142e286c042804d1446254c50e8189030206141908a03050a16a2042c007143a05ac5428121144a288c51082cb017a05bc1fd8181030a0dfc1498965010a28840038a1d059602f41fd829312ca02241f6818503020dfc0c4883f142e18bc05583010ada052424f8051142e254c16582f10c8207540dd416f800e0a9450e416b800e287405e82cb080104860038a1d059602f409082a507f504860038a1d1c7636ac0b585330a5a09ec6ea812082d7001c50e82cb017a1002090cd97000e32dc5da8737107e3094168864b0a322c7c6ac88d3174a01b43e08077144628740c48c3b142e254c2cd8415144206140c0837f05da04742568c891436389472d80bd07da015c1b68b1d024a367c2288b6909fe13b404983d5138e04841e4416387a60f645184139905a209c449813882bf235407d415582a6131c1a541479c7628947298e551c96393444c8e3f088e21620a2c6d70db2208a0a1cd451a9a356454c83f1042e0d9c6ca4007800e288a09cc0a110dd04d6475873a825f02ec194412981760cc2092c0fd1b661d4c0808124824f36cc0b38b0a80bf0b44475805e824b1d641af88f2824304944bf41039c5a040a08ecd590e862dac3be411b9886) (ReplayFast.packedGroup 6 0x88c1d680c916620fcc4148d4513be0b541ce81ef0f6a217a04bc897142e019401082ab0bb206cc63a8c3b063630944bd80891442169408d84cb0d1e313c626868b0736365429381291446254c3df801d09760e246d58a1509d2351416a80970ce21eb40e7802c812f050c0f7809680ef084c450806880d7356400c87ad06ae01ac65b8ba51c762ed43af8b1f032e01da109c1290062289a0f7ca271446254c71281b318ea289471d849f062207244108c89044e054c20a878715a6164a0e4cdd516e21df402e87530eb2036419480bb04162ad41af885d045e083465b8a751601025e4f08acc80cb06cc0948a27112e285c5118953142a0d2c32981c903de28545138585012e06cc15281f31106019451083ed042608cc42889ce8467215405f83d483df07bc06480d71442025a0f7ca2312a608cc44181ef0a09084e0d982a510b602fc4eb41ef847a08dc30641c9836607cc5118a1b033214ec4f78a25019216144508238825328540f78089144622a444b8a1712a62854152868f189e31343458021055604a444b8a1700420aac0448a231152254c50a82a50f5a220c2cd80bd10720a1c3e98a1b13b221ca094c59b017a19a43308287143617644ec870b039211fc142812883df07bc1a541f58bae2be42588a210a42024c27f8301130d07be04682a5017a043c17241d5911a0ffc42a406b92a61eb444688550bf217d42c0806b0e0220e4338897110fe10fc0a141c193b2286a0d5c665057a05520b9c8670f36217a0b5c0c102c505561528172811302241f18a148113055450a82a501120a5c12f8a228113286c0f2808882ab061c29b846308ba289c3d68a15054a02f452282f307de055451387ad05e628544ec82cb0bba06dc511415594360b1413d855f14d2247c2c182db03522894266815482c7057c50a404d82ee18f431f804c82bf017c1f18a188253017c1f18a18823b017c1f18a18820317444bb4089830e0a7a02fc7ad00be0fbc039c88310bd017e0e080cb142a1eb405e81f3054a220c02f808902be28642c088d70539017e50a800718ea01cc5d285af05be18746a285d10382032c3d680bd196e07cc1528dd5176a234c0d4805700be132c08e8b1f025212ec3058d951b56017450c829d0a860a8c0c4816b184a065c0c98e3b07e230ec0d8810082532a4c13f8a191ab201cc30e8d45038232dc50a800718ea2e942d782df176a234c02f84cb163e2a6408e85d101961eb405e81f3054a375414e85430312259446b816b142e065c56e8193082a289471d889d18760c3c480876f03ea067457d81d5045204a44bb8dab1b65032e50c8953142a20fc50b40739432285405e8a21142a0fb400382a50c16024c0f984ff038206ac0398029015501ce2968533144228541f68007054a182c04981f30c42035c27f87ad0762132426c854f0f0a0b940f78a1706fe032c180835700e60f1451284c7091a058a014c3cb0052270c49841c1942a1eb400c81c11106185c10982a51442024c1618280842706842cd88ab08d221520e0c7ad0cd61c4c052c91f0399015635888d0803328540038c7518760c6c1a08bb5042a132c50c82cb11a61eb405e81f3054a35642e884fd147a18742ad8b0110d61c4c19f8ba51a8a22b453a877b0352289471d843d014a015c16a8a17184e0a8c33b82c304da051c58e83b500aa2c8c5498e250e721c2444e8d950426006458586790382010a00cc22f00322d520a3cc75028d006600c8b28833f095c0cf8a1a8517289c4ec83f48267233c0994221899604720d9c0071429064625e84d7130505860b08220828f051c0d98190850f07942124283863224742a0863483df1e1401481ef13ae09fa140c8cd0ca109ee0f28568828f31d45b88147032109b650b82b104d909be50b8175024d09b624182c308e9097650a8a19056228942df81a711a9069650b847b007a06920d4c08d021e199a093ca17056200f423d848f130a049c0d441d391c62872054c0a90a8906160ed81d281ab2ad406a888b030a0972135c88310bd097605d832884b721ac5224253817e1f9a126cb0d0bb62c2a0e1ca23115e2372003c007143101ee58e807b0385090e19f8a3c825f001c50c40779baa1d0c03b80fd10ba04ba021cdd500862d3409740478222011a0fec2351a8904be3a981fc808f00e41ca8046824f0e642f240f19b2a08bc07880fd025d03c66ca822f113a3654510885d01e2049c2a3423591061e6c433885e845b05dc10d42298ba22d3210dc1950785074e0e9827e842f2c2c00c8aa8808336540c18db300810836548879d03bd08060b8820c83bf23b444488350d650066011801904d504066ca81831b660404020812986be04a2020cd95008104a61a4812880c33564586806080db16bc02f864b03be23ac0364107820a040c08341fd8eb20d7c55a810781b2082c05d8328815f041c5118e250a9602bc1058209040107862d1890882db17440f0404183fa05b402041839ab2060a0fecd95144225dc38e80419ab201020b7c76302de085a030c90116d60772017ca1b14320b140fe8a25093e00bc113896500c1080e02f828c8403080472782030651085e1018201065108360c48443142d0616727820c825f1d4c1af812e82532c943b180d9065202ec094816e825f2ad408280d5041604ba0c0ca190302061209ac5af026a)))) (q (q (ReplayFast.packedGroup 6 0x1c50a84ff007e024c03a8021079628740f982a5016a02f44e1856c80eb0fb450a403f800e002c50a809309fe288c454803f143a1eb41f682f3084e02fc50b87fb0fb60dfa033c09b102900fe1d98a1501da137c50c80bd00cd00ee084816e804300841e5402782ce1b7a005c00b11061eb442a400b942a037404984fd00ea02fc1f78a150076286c27f80ab001600ec50d8075143a1ac427e83ef142a28640d989d90bfa29a416d82f9100602ac1c084ff079603fc0698a250816009c1c382b5029205840c8851c8017094c2b588fb007e002c51140dd80ea287401d85fd143628841848a228157286427f80d3144a124c2058a1509ce135405180ab070e131c0a7863b06fd02ae273803b143601d450e8a15143217f453482db05f202fc27e83ef01a62894129856b11f6285c01f86650c760dfc144842f073e04cc51140a3944a06cc0a480a90a39009e03a8a1d142a034c51284fd0bfa286408780ab022a044c249840b004e037409f850d05a605f419781f903ee03bc1038a2509260524086851d019a028a06ec075143a28540698a2509fa17f450c84ff021e02ac05f83ef0926102c441803b1436276419280dd14460c241e580ff070e06140a487870f02033441189e50142042a055c3ef0076286c0558309144503765128325022a044c27f897f0fc610cc21a8149070e03cc16c400b942e28742fe83ef14d21ac44ec83090f120f1c1e582f9060609941cf865f098a189430786190e7a1cd436789590015034e03a8a150076286c50e89d90b860594116819502ee1574185857304fa02841448a1905ee0fbc3f780e9144218ec4b78a9680eb28641f18a14807701d4512816501a62874511803b132a2d9201dc075144a059400381eb01a6287451185c301ba285450c80d3143a288c03a8a250efe220c0a2803a81bb10b432e8a17142a0adc05882f311062d9417b85ed14421ee42c28ac907de15bc11288a481a7285415280270c2e159450c4007800e285203aca19004e07ac50a823b1446220c0a984930a22102c3d6885f05e60fbc05f85c3059a232c088812500ea02842bf4075944a016c16684930a46131c3c08551072d011651e825b017e08c201dc027143600ec50d82cd0c76220c0f580070b86033c3bf89d5114602c4356878d1442093c27f841701d209e43e6896d029a236c125852f0006083c1d5403b944a00ec50d82cd03d6289424981530a22102c5288679098e0e1c2578039023608641088045151e034a022c883144a054c24982cd00b604a41f1840f08161e04263834f008a161427f8a21037601d435882f9116211a40a2842c80eb155c124819b070e084401c80dd0d5a037a022c78111060b340d984f501da02a41c380751032276407b8823008a02842bd4129944a054c249863b059a016c13080e30aae27f426384af02520e1c1e04129944206ec4418a69090e0c9c08885fd0d59046e27a80ed00e900ee0a9840b0076285c04c85e081d303b435e407582a6124c16681b301c622ec03a82690639016e0f681eb14f607a451383eb144a28540db8493059a04a408d85ff0f120c9c02d8a210b0a2b241f6863b0afa27f4074837a82531eb417940f5837e20b42c280f4809b19bc4f0804c823b27f4263411b8bfa0fa2088c111057502de2a882b10cb202da08bc1ed0d622942058c7d5032a0c8a04eca2711520a2a04bc15b02ba17fc0e64095854a0aca02ac9ad13b20152047ca1704de00f452c4089830e06240b88193142d01de4a9826c80d7108408e8a2280cb28841bf8764803b007450c4043914222a471d8042805307cc51381ed03ca07040db402181fe02aa00ec129144e07cc44b8a170112288c4a98a150d1e313c626868b005202540498a21073615844318869035600744508321128621344b5877f139614a200ec897184a06cc63a8089142a00a40498a211446025450b868f189e3134345839b0ac22e94035818d10ce351416a8129144e021c02f808f18760c6c4bd85a50236132c6ca806500420aac29387bf1c4a007425d83891b56289471d8213030221dc0e4406b8112285401480931442288c04a8897142e1a3c6278c4d0d160e6c2b0886910c604a4513808700be019401082ab0d2223d444381f5111e084c4ef809c805306cc0948a2703e6288c50a82a5097601ac27f80970052225c50b8089142a04a451387ad03e6288c4a9807703560c8203bc06b0f5a01da014c15f017a0ecc1f680290155025e0d98065000a225c50b868f0252289c0f98089142a0a940358621033e035c06480210556288c4a98c4d189e1a2c1cd8097022e22842c981ab1286220c058411780ee1eb204bca23142a057c3d68883017a217c15f82e5100a028408b85f080ef01945128311093e06cc0028897142e1a3c0948a2703e628541528621033e035c0108c4f189a076425d801d03560604042813b147604f413a8273025605040ac85070a0101ae0448a15112e285c03288d3004604a45138a230f7e389400e84bb071236ac612897b189a313c3488c3b036631d418d88f5144236542d2811b099601ac44b8089142e288c4a98077036631d461d831b112e30944bd80891442169408d84cb142e1a3c6278c4d0d160e6c6ca806500420aac2938129144e07cc51187bf003a12ec1c48dab142a0a9434888f50bb2025c2c289b9136a) (q (ReplayFast.packedGroup 6 0x18c037807100fe130402984b3143101fe0f58a250afe286203bca3d017e1eb427e83ef01b217fc03f808080d7220c3d6885f07de215405f85ff142a241404587ad1106217c04287f30a2613fc0f587ad00d6220c0b987ad142a215442f87ff049e17fc48f83b1077e02d405c81eb00ee288c229846b0b021124503864e8173289445a8a22816b247c3808a2280d701ac05a82431449021605c87ad1106285427f885f07de024c1e280c1010a036c45a8a2281b71eb44418007142a21540f5807708ba144404984ff120a1804180827f0152052a060c7ad110621542ff891f0e02288a05cca25116a288a045ca2101b201fc040c91f144a021451189530c9a16042ad81f11602286431285b711de164a03fc8b5144501e63d68243123e159c511406583b601e201bc1f9010202e404584ff004200da00bc27704e2074a00ac0c1002a01fa008c011002e019205dc12f142902be05d80af01cd019e0338a1c811b031404640d98222285206bc1b91431001600284ec81a3055450e40cd84062862056c1b3028d0266126818280bf06cc098812d08b2161402f407d94420c0407a402787de009c5108b4f007a23ec3d88773070e16341cc8099029e2862019c40b07de285c15881a9004e28845a78049007a11ec08888fb0f620454089812710120cec1b288130b1a0334068827f026e069403e80ad02461f8c019845b086d009e15880931425000e1ae8003004d03563ac80af041602ee05d832881a730ec0d98c75063502ee06d80050175033e08b8a268113022451340c9800a0352062c9d9144d030e00280f0816f086c51340b5800a071a058c005024102be00280d8814b0014083409b800a04e2046c8bd144d00ae0158a26810f1c0c5134077800a091a03ac21f144d01ae002842280bf13445134055832a289a027c0cf144d0116002837080772b245134039800a206a019c00502ad00c645f8a2680471aec513401f9152289a00dc8c1144d002e35c8a26800b1eb40058a15144622a40028953053624fc50e8a1903e606aa002c00b144622a400f80c9142e2854158800503e21eb450a8945127a1bfc0d340058f5a002c51188a9142a285c00f80c9000a1bfc49f8077143100160058a150036288451189ad1152008c4d38007142e0ac400f80c913b2286c0f5822b0a2e00f40d381af127e251450c81e303961e5c00280310eba26c400f8a23142a0ac406481a71432286c0f58a2502a2054c263841109b6140c03540319446038410e823f04c623bc46f82828047007c0fd81ed0016285450b803d000e0ac40648a23003628844d688a90066286c1158023143a1aec5018a1900ee24fc4a286ff01ca11e434181f1035e1d743c08a250f2e03840a984850f0d008e0058a15142e00f400d8a211446008c01987ad1436002c50a8a170562007c0648a23006200e432a81a70e1d008e02f825b004500e64548201143100ce50c800b003628845118055143a22a44d6807503da019a00fc00b0036288451188a9135a007c03a8a1900aa28744ec89a703da019a011c2a5010e0304328401f8016288c01c8a1d0046286401c8a1d009e007c19c801b1442288c05880328047285c381401f912e002c00d8a21144622a44d68b3b1a8a365401c8cb5000e31d450e804f0f720a6c613897b05be122458f8a1b0a1e322c5d2832b10422a4411787091baa285416a877d1c4a35641a0889d18762ed40d8816902da234c0f086e10ea608a4080835f020600ec0058a150562007c511803d009e1ee401c8a1d0b7a023414d8d6f00460d140228b2680770d6405782091c7600ea027c01b1442013c24181c300722874035c00b144622a43d6859b0342291c052404f9446006c51089ad1152285459d803d003e0d8c2e78a23003628844d688a90606156450a8a1900ee011609b8a150036288401e80448073007c00d8a21144622a44d68b3b142a026c50b803d0072120c30b87b102c6013c03585cf06ca0e5404d8a17000e286c0f58a15016e130c29e8a18809f05e450b40398016288c45480b50036288451188a90b26070c04d8a170072286c4d680c30cda039450c8a0d050a0b1446f8163005e013c2098a248187288c00588a90b3502d64a287ac813700e40058a230e0500e60058a15054a286c00f801b1442288c45489ad167602d450c80391432286c50a80c5013500e650b89530942164c18180d3143607ac28882c50b1619e40a98199142a030c06081630f4e127c1bb80d70072154447781e681af0da43dc883911ca00ba069c2870b35031605e8a14816b28645128a1b0016288c4548a15016a02f450a40b58136285c0bf409b858a137203ac9d911ee269a033ca150402055201fcdab0ba22c1a00fc01b144221ac522401b803e0ed450b801b000e002c50a809309fe288c064862501ae287402a829b14361edc3da8b2d055a121c578401f8016288c1da8a17007e006c00583b5142e28540f982a5003e1eb201fca1d0e05007e51188a912a626844d68a15003e064c06289a7084a070200fca231152070c4d0893f036a215a00dc00b142a024c27f8a23115200fc03a80210136109c3d68a19142e019c00d801f026e01dc2cd8a870dfe0972033c00b142a001c27f8093144622a404d8427142e1f6c158803f00ea00843ca803d00cd02ae04984ff054a02d405e83828137) (ReplayFast.packedGroup 6 0x5e3d68854802b000c510837f0105004e50a8013142d003e0fc8003144202844ae400d942a003c00480050032286431d804d0019004e00180050032286431d8036801f001400c8a19093200340c5800e801b000c5108093001213fc0028a19144600341f68301078a0f6c07c811f005a1dfc512875b0f0d00360018a21012613fc1f680208013000c51080050032286c0f58a1900122894205849310820ecc1d88269059a03ea004c003000a288c3d688b500c5000e0028019001228645118a3d012e156c2fe84690b02004c7128dd501a6001c63a8009142a001400c8a1907c632d461d800d0f722e9409a82210ba22d3c19d8a230ab628f423482891b5618ec4b7846b08ca00e46ca805d0ea63514469834100a22ed406b84cb163e015c1af80bf04d63564013803300a622d4644819d1c76071401583850005004e17a8087143500360048a15000a006450c83e3196a234c5a78d451ab238940698c3b1446001c63a8dd5001a285c6128a3d09fa0d043d680530902025c2ad866512a616942fe8469008e2e945da864d0656286c64489a90172033410685810c4a06744b8896904422c7c318889d1342018400b80571b56011424a835f00821d4c035400d801228540028b4f007a006423d82b1143205d451184fd004e156c04e83ef006a2032004ca15169e286400280190012285c04e8064800b287400e8cb71c4a034c61d8a191446001c63a8dd5000a28840068537142a0a9400a84cb163e1d7c0098d5902d6032c3d6802f1c7600fc45688ab03aa2ed441f8c251b562d5c2e882350362293402581df006100fe50e800d0a6e1eb451181f300ce2862017ca23114201a2009ca19142a004c41f8a16802b287400e8c3b0b5e1cea009c015143a288c4a98a1503e628640d58013115a22ac4cf4015943a288c4a98a1503e628640d58013000a28842e88cb7000e31d40698c3b176a08542658b1f0ebe287400e8a19001a14dc50a883f184a2d5c0ef8739017a176c1528d951c4a288c0d88a4d040a012c5aa804303c207f2009ca1d001a14dc2cd400d942a28740f98a19017a246a002ca15000a28641f18a1c800b287400287ad00b2285400f80bd0f5a07cc50c8a23005e220c039854f0fe6285c0d585050fa60212002ca1d1446058c00680130766001401f8a14800b285400f87ad002a028402c8415000a145c03987f31599016650e81f31432019c511404d9432288c0f8849300b2013201fca19144628740f98537007d0196004807f07de13f202bca211b2a08bc052404582da011201bc007144200441f6803680a3163c50a404b94463934462807a808f288c396838a807f05ac48d4035944a014c580817b143500ae63a81d701ae227410b8098800738ec55a8dab1b66174401f809b0192000c058401994460062012c4ff0f55006600f855b147a17f401585ff0b02109c50b82b91b2a28642fd8bb5174a28544698c3b087a01b400c8c89019a02b471288970562309c05f80ab003e291c012803500ae21ac27e40359a8a28544698b1d010100c66a280308033006450b842714ea22ac2348070803328f4069802b000e31d461d801f174a04d4265855b1b56286444b8a15006a28947128e3b0a1e1eb400c80ab0bf617fc2fe82b9148e11a45da843d16de0094380854911a60ba447686971a8a19dc6ac8b71163a0b543be8dd5018500d600f87d501150066015803501a6122461d8a190f5a286c055801f142a00642ad8cb5174a2c7c03885fb0bfe17f4523802516de1c044698d45142e309c15c88970d2e38946ca8b1d010100d650c8035003e01e201ac0ab00de0ddc0158a1b03d628545128511093e054c1608a3d017e17ec2ff85fd0b02014412280e304aa00d44c9804701b20fe4032403584fe090419c8035003e09fc1888567009501be0158a1b03d6023c0378242811f28942888a5080df2854332806f142e1bfc047402b803e01dc015878e815702ac50b8a23139e17fc2fe8581084d02ae04e8a14814b17443a340819baa36ac00f85d1000e31d44bd82df0656132c0758351142a020439c805d0ea62ed4117885d06be041405280af007e082c0f08ab512f238ec1218cb680631df4384889d03ba07fc018409d85622d7c51e408f942e04dc0d6404b871a13f41f7804a80d704140354027942a28f427e80bf004d021e50a888314e6021c50a81eb00a62a02043ca17056200f43d6826b10d628f405f87b1011d0136512804c80a71994029406b9c4a288c06488b51c75014e029806a808b365c6d580fc803f007c51140318ea6011200fc0b5142e2864018808712a6007c0558a1b0f5a0272055ca15143a0a942cd80bd050d00c605a8a17015602ea017ca1b03d613fc20a88a100620ecc01740bb884e29d445584690f5a195a05cc1b318ea034c612832b099502ae05c8a21017613fc50a8093143a07cc1f683c9004202aa05cca21143a286450a81f307620ecc4b280d0806310544508030806f28843bc837f006e09e2022c80701a900c60228a24803700c400d80b8813b031400f809d036e07b403340b988d201da05ac3b51441022e4b688a11682291c51e408595ba288a040cbb511a606f203fc03d056205d419b847b101901de3d682f280e31eb4179406f8cca0ac450b40639442285c15c888310a9014e4418a3d068220dc05f851300ee))) (q (ReplayFast.packedGroup 4 0x8650a80131442024c00380050012180444180c68027001c0028a23005a11a403b400f942a054c166800b03da12bc1338033013e00dc13c40078032001c02d8a22800f285403b82cd0bfa17fc05f80071446009c009802514420fb406c4007801e006424981531446008c50a8439098e001c20a83ed00422882007ca250046288a003ca15098e046420a8021000e161400783c5023e03e425a403b944202443f2403980060ee201bc00300bd00d6001807c8037000c00d40338006033a018c003011100be00180c4805b000c0dd8a268057000c05b4027800606da012c0030119008e00183ea8043000c12c401d8006015200bc00309a50056001804e8027000c193401180062c5a007c0030075003600186108017000c22540098006008a003c0030c0d001600580039446001400988b5000628840038a150126001400c8a19144a124c205800d09fe012400880150012180413f863b014e05240c7803906fe09e405480a30a620f240d1800f0f0e145c3c0882708da0f5c0e889e4801300140098a15002a19940018007000a006450c863b031e28841f68093001a002404a85bd004a274a00aca150006004400280191432220c31d80150512005c0018a21142a0fb4049800909fe001451185ff0bfa11a43bb802d07c20f141818581073d) (q (ReplayFast.packedGroup 2 0x28640008a1b001600bc00d800c800328540038015144a054c00c8493002628841f680930c760b34002800903da2abc44180210e4a00043bb800f144600d428b811d000601d200aca15002628841f68093059a001c0028009001607b45578039003a00ac00b80b3002a16141818251078a15cc01d83db04fe) (ReplayFast.packedGroup 1 0x50a8001143a1eb405e8a23143228540018a1d058a00c41fe40039436000c0088a228007286450a80010006007c0c380d10052288a001ca1d0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008848000000040001000000000000010044020000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008848000000040001000000000000010044020000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008848000000040001000000000000010044020000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 77, 86, 90, 100, 156, 174, 207, 210, 215, 219, 235, 250] 0x400080008848000000040001000000000000010044020000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
