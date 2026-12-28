import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105163) (leaf 0x122894)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1298a2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84506))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x123896)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4561234)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x420740c815)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121812)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf45e1258)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x73066)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc53837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c336)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c470881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c63897)) (.fork (leaf 0x10a16f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xce595242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x109151) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6d05a)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12689c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd159b244)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e4748b9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c53867)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2dc4f897)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4c821) (leaf 0x146685508))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd4da2246)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcd593242)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10616d) (leaf 0xf55e3258)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd2d9e33a)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0x11718d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcb58f240)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10d1a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12b826)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcf597242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdcdb2362)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd0d9a244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e63ac71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd7da8248)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3545a895)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x146685286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd45a1246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb4d62234)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121892)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf4de2258)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x11218d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcad8e240)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce31c53867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c828)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12789e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10f1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd5da4346)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xced96242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe7dc8250)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x5a034)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc53897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdedb624c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd1d9c244)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10e18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10f1e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be35c4f897)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x144858))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd55a3246)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xee5d5254)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcdd94242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d44e895)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x123816)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722d452895) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf3de0258)) (leaf 0x10d1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x148689510))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746689d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0x124818)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x122814)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x129822)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdd5b324a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ca1e1c5bd04110f0616e8a04877f384c1d08e14877b393c2248e508777397c1118e6082d705ac4fc43b9825e060410443b78f861f1450b414f829e08121dacc7f035632021d9c7b5156a1eca1d8c9d113fd0ea61c88a6107250e8e2198a0a843f087c10c81e2870308241b687390f7501ce039851314050dfe4fc810b080605821bec10b07150dee4fc85db0c6d0ace15b82b3040d05960b289f886f31ad41b643778f6e2ac43dd436d8f8e1f0410443698ee625ac3d94367940212e43e3879e86cb15744fa435f865e0d6e22d842e869f20ec1a74353940a0bdc16e434f907e08221a5c56113e901be0378676869327f422e807b033d0d1e22e842e868b1c9447f88be86871f8c3f3820486830bdc4fa419d940620340ce8810867f2814112827e84d309a41358206866739f4746427184e23382191c27119bd0c6e1388cdc863309c466d431784e2336211cc23917ed0c5611c8bf4862708e45f9430f84722fc2173c23917dd08f611e8be885bf08f45f342d7847a2f92169c23d17c50b4611e8be08487090c5e542c784862f22160c243178d0afe1218bc48577090c5e142b580162eea158c26316d10abe1318b66853f098c5b2429984c62d8a14bc245168d096612c8b36852b096459a425b84b62ca2139c25b164d08fe58c8273047e2c2a148c273160d0a0e4f784c085030be450241ef83de1cb4503427f85de0b7213cc5970b32285a138ccd50002335a12ec2fd05c105860b089f8806b2804124803504a1095e59f8b4104ab14444fd407d80fa27f2121cbbf041e2f0211ecbdd17be04464fe811084772f345208bce84732fac1098bec846f15244ff40ed975a2eac5c18a3d1709002e0058b991751002e13c80ed04c62dac1308b5d04ba2d3412c8b3d047608e411e824304aa08dc0058e8b1d122b32005c00b15b508de11b8ae884ab0954579424384862c0211ec23d162108e611c8b208477095c59740ed84c60984122825904b62dfc5c08b6f16d22d645ad8b5116922cdc5948271047e08ec5848b0b160a2be40768af684e32c641388b1484f3098c1308245172a2e5c5c18b8504ee2dec5b48b5b168e2cfc51a8b4084ef2e145c18b6d14762dba139c27315ea082c57b427384762be2138c57313ed098e5af821116c10986122825d169509161308263048a08fc11d8b1b163a2c545848b0b160a2be40758af684c7096c595426184b22ce212ec25d04b6095c596425d84b22cea12dcb2300062c9212ccb31041a2cca12bc239048a2c7a11cc23d04722c3a11ec243047a2bfa121c25504862bc212ac25504ae3a247438aca84af002c56c4255846e2b9a122c239047e2c3211cc23d04722bf211ec243047a2bba121c243048a3a1c7428ac8848b002c56b4243846e2b9211fc23904762bea11cc23d04722bb211ec23d047e3a147418ac6847f002c56a423d846e2b8a11dc23915d608ec11e8e811cfe2b0a11ec00b15a108ee11b8ade847308e411d8e831d022b1211dc00b15a508e6570823793e22b72005c9ed159d00260048a81001508ae0048a7f0015088e0048a7d0015085e0048a7b001508560048a710015001e0048a55001500160028a27000d084e0028a25000d08460028a23000d000e0028a21000d00060008a1f0005083e0008a1d000508360008a1b0005082e0008a19000508264f989ef1425081e4f889ed142108164f789f3141d078e4f689f11419074e00589eb0011074600589e90011073e00589e50011073600589e10011072e4ef800a838f271400541c59386002a0e1c881001507063af8006837f1d7400341bd8eb6001a0cec759000d066e3ab800683331d5400341978ea2001a0cac7150005064e388800283231c3c001418d8e0e002a0c5c605000d06262ff8006830317f4003417f8bf6001a0bec5f7000d05e62fa800682af17cc00341538b5e000a0a7c5ad000505362d58002827714e400341318a6e001a097c535000d04b62998006823f14c4003411d8a5e001a08dc52d000d04662958006822f14a400341158a4e001a089c4f5000d043e2798006821b13c400340fb89de001a07bc4ed000d03ce275800681e3139400340ef89c6001a076c4a5000503ae251800281d3001c250800481cf001c24f80048193001c24e8004818f001c24d8004818b001c24c80048187001c24b80048183000c24a8000817f000c2488000817b000c24780008177000c24680008167000c24580008163120400440af88de0022056c469001102a62108008814f0c6400440a3862e002204ac2150009024e10880048123083c002408f841a0012046c20b0009022e104800481130814002408783a60002042c1cf0001020e0e5800081030474002407f8236001203bc0f30001019e04a800480cb024c002406381220012030c08f0009017e046800480bb022c00240598112001202bc08700090156042800480a7020c002405180ce0002027c0630001013602f800080970174000404580b2001201ac053000900c60278004805f012c002402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x1b4034458190ea27da1e3c20d078d0d7e1af8a0a8ab727d42ad8a91069515fe4fd867f152619f229dc50d04221afc42a853a812f084404b457d8c7627e22bdc42f141510de21b8a0a8adb19ec4fd456b8cf227ea143c2871405159e0008716842f085c4c14483917e281a111c223139108ae115848281a303444fa42e585ca2812171c2e3140915961708a048ab315644fa45578aae27d22b0c55b13e9157e108853a8abb203c5014555822227cc2f54553800207522a8c8111405085610a88828a9f1e8c50045498f42280207ac20f01e90a261448a0285170a2c501428f851e280a146c28d140514f610680688197032c4fa40d581aa27d2066c0cd13e9033e06789f481a7034c4fa424984922802019c20b0065059e0b389f8848f091c500436f86de281a1b5c36b140d058e0b189f880b7000c02d4539841e16c20d1c1a313f906960d289fc834306844fe41c9800e07220d3c1a713f909461288a00849f093c500424b8496280229bc8c1140d14d64618a068a67231450345318f362802297c79f140114b633b89fa8a5722ec50344318862282a294c58113ed149e10684fc8a4b16144fb45238af627da290c58313ed14762be89f689131b5c4ff42c18afe27da004c00909110a7e503895508c210a212dc2c1053e2ed45db80ed0a3a0a7c5da80ed17562eb45db858f17362e7c5c4825b16da08dc5b7451d93ea2e645cf8b8904b62db45b7809d813a281214fcb99053d146e22f810b0489145e4fa86df0a1e0d921e4c9f509760f22289c9f9020205bc0b54511985a192c61743298652078a27fc84d10aa285a272c4e5162d0a7e14f8ba2877b0ef472a44fb877a394a12bc257168512fe25f8b52808b280401e8045049513e63ce8a0084db351c1368d4889ef365c4208d98811b2804124808d049513d632b8183041213ce002820689e332ec13b8cb889df323c6398c6a89db351c3e48d4889d7213c50b42db940a0b6c51c82e4849b093450044e982160e4a273ca0104a228ac12644e189c227da251c36d094608220b4c16913f1129e1708a6505b5102641e8839142d0d6e3f282b586b6282a157c409024a0f5214bc60f0c2a081213bc9ff0dfa27da131ca0101e6043c3cc42618c42188c1024245881e11a2121c20b094d08f630f8619040908ee5008765128e1e8a11cc9fb0cfe2a8c33d40a58b7219da03bc077010e078a005c23b09ce08e411e825917b6090c157829700160914130826317762ef413b82b516de2db45d68bab167e2d04052854f13e90ad65a38b5b056a2dbc5d68b510aca27da15acb6916ae2d9c5be8b9117322e9214bc29716ee0ad40768b8c855f0ad407682af17222e9c0058bbc89cf1314602423b982e3054273823b180d139e12c8bd705be0c54163c4c51805096616384e7053e2e9c12c82af1725139e5dc829f17322e8a14fc259171e2e3413b825b847e2dca12cc23f052e2de211fc29f09ce13a412c825b09ca08fa274c2571689139e25f8b5489cb27dc58984e11629138e66380071991137668080051a05133e68784cf1a1e34441148a04899f28043b48d10899b27dc6e588791b99132e26684cb140e38bc4ab8e2c899b280471683f11c5d132e71683ed1c5d0ef61de8e5108c2393a1deca07077a39442228e4e877b0ef450544c79cda08ac73742b19cea002473b42af852e2df415884bf04c22d6214bc2af098e095c14b44c7897e2d5a12bcb3f13f62d0412b807313e913165fc89ff0c4a2fea261ccf5040633ca0cfc19f13f913062e08676897f2d3c03e8b50895f2eac5d685a90b4a0822252c2090422081a251c7210f4512760008221093912863e58498893f25844a1893c893b077c0ea449b8cfa27ea205c5c10cf90be64fa82f905de102c1b244998fa2082224bc94912791256232848e892714fc25784a68333281c39288c5033207043da44918eca251c49e448f8ee60f021d3ce13074e3852246c9fb02fa055c33c411393f218ec0bc8113041104c650388c1155a230a08dc9f7023604c42be448b89021adc1db44879016280a242c67513f505e64fc842102f218ea240c6bb0d7e0db223fc27504de081a23dc079040d11be63f8c810d8627ea236cd971b320ae442b8a02888b11142308a06886b10d4505446b8df215ea234c2010715119e4478891040911963b28a0505ee2802231c9f902ae05fc31c4461934227ea22ac9f70afe045c229c5890411111e2af89f4873b1dbc3b88204867b0e741cf820686770cf419d81e2886721e44fb442d940620445568812822f27dc2bf81170af510ae4068a02885322f45034427929a25244a88a0703d60922212ce1312063852211c85310b208221f6c3ed129e2802210c63713f107e60fc839d083f0e54522838e836331fc0d88c80883b19943308a16883711e450244199cae118c72c43bd9c9e39441de89951405105e5218166882b226c44c82048817142c50144059866311a200c9ff0c121b5a1ffc81514050fee3a2897507650fde18f819487eb27e40b58a4502c90fce71e82171c7d0ae66cb82b91b310f9e305893c87c735a46bf43db9bae08546ec43cd9cb60f321ebc2db14090f4e197842e879f1cec10443bb877639921e6c3bb1cc50f2e47e88fb142d06562218436829f06540a743c993ea1b942a0855a83e307c43958a06878f14f427e43c58886)) (q (ReplayFast.packedGroup 6 0x27da33fc5d50b42175c6db85d9063219fa34ac5010f6e137c4fb423b94021c9c11d40db975a2eac06d80e1040d1a4e0ff841e8313062424d4691881a0022347c46709211a366c78da480d701ac29e468b9b4a36da344cce303da3392343c0490bf51a161b682090e721ef2341c2f307811a06391852e8cff17746f586750cfb37e433dce0b1c3519e63a2896b0f7919de71a84111c6d19d62668323077613ec16383cd05610e661cc8a148ce728142b28a67078119c662e8c728cdf13e4554852e8a4f141c29343fb89be0fea336c39907fa0e4a335c429031214ca334ca01128e199639386638a6203ec2a74447896e16242234619940e251c4428618855f0f74157465d94061c9c4cf842a8cb7280425d89550a61193e4fa88630976193a32cc5890771193e4fa850f0dd6156214fca070e4e170414f444993461124501464d8a5a047c24d464b8fae1f4c50b463f93ea161c28483648c33281c300860686830ddc30c42f986820bdc2c382f88c7b1b7420044998132026c0f141ed83de07b4501434d89321af4360834c89331ae436086c30d7a126450b434d8faa08220d2c34d06c210da0d1c1a31486069231dc099013617ba31cc187030a179231bc1b902d118c62df89210a5518be4fa803b01c2033a072c143147e0522071c0e501c62852313c4b10485186e30d8617040904a609481e28c4b1bc437d83ca8c3f045c160810f0c01044e3d987b7032e044a259c4b304850ce64518a0b06711866085845f0a361eec3db820308220e2a30ac24b14b2093a307c119025e14a2306c9f50a16161c1b2460b84120db439d87bc8c0f281c29985350e4618162df8208837b14d40de84288c07222444582048947128c500460191fe240410444fd8a2a13f22ffc9f903720dfa20bc25513e90ca64fc841702c90c9e1938328837306e40dd8a148bfb07742a945fb806e026c09180328bf307fc2a943f787ee282a2fbca0b08ba15ec2fac187030a078a2f9ca01007211822f8c16f02e60aca082c10501e917be19b833503c517b609f8a49028117ae0b78173040d118650081eb07d60922224c4610892281a2f4c9fd020206b40d145e78a96149a183c30710ca280a2f2c233046a078a2d2c73f0acd07be0f78729140116866d28da70572362c6b68d7681ab27d406a8a33019d167e6b98d8c8b3b35cc6c344f59a9a3582278c2951a6d13966918d3689c7348c69e44cf89c6133a26ecc851931132e62c8c6e898f316463a42e785ce311a15dc2bb184913166058c2489870aec60f44bf9816307a18bc2d309e2353a169c29509ba34e214ac4bf052a0b4c18b8cea897f130c6924295897e0a542d28cb0897f12942d08c9a894b11f42cf8c8688fb11f42ce8c7088fb11f42728c5a88fb0b9c2658c4885cf0b442628c3485a30aec1738c2085770b4415d8c0c84eb09d43e787d904de1292226c65102f613d21f9c9d50bdd0b7e23e844c847f08fc16f4273847e2e7c13984c717650b4611f82d1097e2e821dec3f30779133626683bc8bc7384471045e19c1e38822efce111c3d17767078e1e8bb737b46ff45d99bda37f22ebcdbb063517566ca8daa8ba7364c6d545cf9b2a36a22e5cd931b5117266b48d808b8f350c6ac45c59a8a35622e1cd431ab516f66a28d5a8b6b0c4c6974271994a09c22d8cca704e116be63d8c908b5b31f464945ab989e3192005c00b18810c560058c3e85bf2e7c168423f85be08fc5ba42df96e22e2a158ce6705610b1e7338e6a84b30964614429184b2309a005c259001630aa12dc291181d09662d582c7062a0b7c12d825917b116ae1488c128b530a4460842b19cd20ac21ddce5d07750ef672583bc89f7392427d43f39c560fca266ce2907e50c8e71283228637372418d43199b8e0c621edcdc507b613346e843db87b63772278cd3509bb130c690431399e20c4a187ccef061d0b5e67682d6899f33a416944c3862e133c26e8ce7098633da26ec4dd1a09133e2678d1284e332dc13842bf996a0afa14cccb30531138e6578294862f169418b84e3195a13c465e44e389c6332a2d2cc970b43320c2cfcc6d0b3b315c272cc45099730c4262cc1d05cf0aec60442d1976209ca15dc4c7098a0b9c1688bd1175e0aea262c4c517f9131e5ce84bf96e22e1a12bcb0504ad0cce581825685630ccc15884c71ce50ac61588e7a86670ccc25f84c71ce112fe1588e7887e70fcc71d84cb1c650fce1f98e4286470c8c71c84cb1c610c8e1f98e4086370c6c2668dd486370f6c6f04319863213346e9431987b6377a189c3130632130c67f431989ba3432189c4cf1a350c3e1878313098633f2189c4dd1a150c3e2678d1885af0b5c18784c319f50c3e26e8d0885af133c68b42d385a60b5c2618cf885af137468342d3899e3452138c27105a613c466242d389c6334a15fc323057e13c466142bf89c6334214cc31b053213c4660429989c6333a14ac319052a13c465f429589c63332148c2910626096c5ea82d685231314600427384e60c3c16982bf17a509ce2628bfe84af0a6425f8257052a09cc14884e48b33170c4fd45979b820a046df450190f227da249c297073a081426d8492885f282c22c842e89d7365c6cc846d09d513f6106850109f910ce21982e0878b0f1450545858416124a034c20d00f601a20eac00103be0c840ea4583841a) (q (ReplayFast.packedGroup 6 0xc3e187839b062634c2373c30f1a5919561878d2a8ca70ae450184230caa194c275441192fa10420dbc9fb0dda06dc4fa4527818a1cfa05fc0bf0a4d1b1e11686c68daf218c3b0433393fe1be419946bd818a1af234ac30b0d291a5e18586968c7b1504378858b0581179e31e89fe8aa3141c2f34195912e282c442889d032a281a274c45b09d10d161a28a068897112422543ab8f9e11fc3ec8596874f384c70a83a7075506fe2a88a028337066c50181bf0dce1b5a337c66f14011dce19081ff0939185630a8a00888b11e422289870869131626784c48d7f253435f47618a1e1d823b4c4b70a911d8e19d85528ec31c9c4cf88168b6f16dc29643199b6e0c62210c4df08411cfe50386010b7e120a282c5b90a7108f64fc823d0d890f1e28283c6847b1cfc11e475186560cb40f142378ea2281a04ec09d046e27d232dc7270cb51d7e2d485d885cf0b4417384050d5a306238ccda107b71c646da83da8c8f245c70a41a3834627f2321c6470c851d7600f801d01b627d438789f68eb7363c345c68b06311d662768a008eaf351c5358d488eab137c3db447988f228123a9c74506d105260a48a2d028d112622489fa81a303444fa47518b82252421445278686149a114c2290ed2280206fc39901b2037c19e467d8126081a1dacc7319110e4e19181f10cf906c60d883b51429022e1c5808b07251d3e19885f887570eac50a474d98fe034c6404045811a0114103474b9b4a386c3a4cdb71c160c643a3c1f11bf11d0e52b828a8e7b100c1c5473788060e4a39ac6dd0a59166650385990a5507be1548a5d054d07b60f681ef14011cb63968a06882f1b7c287855880e701cc20b470b87c21c2a398c6f50e5f000c103472d89062a84299472b80060b0c103470b807e0502083c1070715159e3a185668dc7050c32646638c9a1bd21f2c9470dd10dc607f814482871b74371814281fb03f41cf837081ff03fc2cc8a06830734cc6a88d5309da347c27240cf940200fc1f28248819b153c33181bf04110176066805d019d05ee6168c2f02f6060c10344538b0e114a33ac4df058118460ff85fc8b0701ec2c1454393ea150c1b245e3973203b2259c54d0c22136c25945978426082221cc85f10d6285a12bca030dce157208ec43904ae047221cca0704ae38342f1870b0ce90cce2a08488860f095c18385971aae359c6a8843884b70ccc60d89f9180e1ab412d8c23186d1a7612b869c8baf095c33a45a9860e175a1edc30707b5133e19985a8852b0e6c267404186660e6c02082951a790b5e1cd82d6861f0e6c18745b5873616d2148c33305211ca6199825a8577010419982ba84b30ccc12c42d386660e6c02082d289e30104199839b09e111f6199804108f90c5e020833307360c5c6b044c380820ccc26144a580820ccc2528c9885cf0ccc02082e685a30ccc02082d081db0ccc02080ec8b57002c2d544cd84ae13321dec25707790c8e12b83228bb7165c2ed45d98b2e176218cc30706310c6e1838dbd06351c662cb8de883e3165c6f541ef83de07c45014109821203d238bc10b034d1c562778c5318b91c4e49f8945142d1af64fb80c709a61152069c6c10d7a0822068c0d3145203422a8c55d1552154213acd4704ea3522039c07313f51c46110822703c50b8650282f305c1129e2538a048e1f2eb42c78baa84e7280c6b782b904e51c364fe845f02160682385ce1b1c3a10947018e068e13384c37a8e148e0f042c0b4470584da34ec68e8d268e0711e450589d113fd1a6e3b2893c8d13281411282f705b919de18582a4862b1b744fd400b86660c5400586ad1831002e148800a8b2f378c19c8de486672f341998bcd01fe2f3a199ca070b322f3a12bce370cee1b2a020c59704ae01044fa84bd0665165e50083330086095a1cdc39b14061a2434d8a00860f37046df87010b2e0c1c5004701860627d237fc511180d1bf6501850d10b2121a37bca0b08b20fda37ac921123e0822379c7b902f20db2318c631140d00de100830b055900ce01b80328d071a0c50246ef8a5203c429146e9940e280410486070e4607042a7425584aa143c1464447888e27d2373ca9107fd1b5e0df819b0ab908f64fc897309be08f408946d5940e27ec06280c90b7e181c0c5849a8da7100c1ea46cd861625cc34a46cb92e627e21f6c95707da281a363c1e10d711b164b984df0f651afe27c819b0a61060629681810ad91ae60fe855286071ae4436830314011ae64348a028d6f164c2c88a168d672814117868186160b6a33fca0106da1a0410444399aca35f46c7867e825f28041b682090e46153a03ac45b087101ae03a806a82330464097851c8c87190c104411d9c1a178c33a8e1b077d045608e81150a390ea6081839f075109ce6bb8d8b1b4108fe4fd856b153e15b2076c23f01da09ca020c3330082095a358cd271a75197e616865f185d1abe70989211c2900c6068803101991ab66168177185d0b266cb82c91b311aae6fa8e068847365c2118d98823f04ec08f8550825b0ffc096842a8d5307fc1c546a78e36159a208c41113f11a96118822d03c51a8e457852c8d431edc55787b88d3f13543db4651985a1944617469d9c060efc2ee8e0b1c3619d234dcce303e23392183cdbf060e37021cdcce303de33921ccc39b07311a6663f86bd19011a5e280837709aa) (ReplayFast.packedGroup 6 0x22be15981f687e3365c6cc82c907e11ff63fe839a89bb137414a84e5057e0e6a455cd291a750fc642c83f0914f35444238d76914b1c9c3f0447b9a760c1a156c74b09e907de15682a903ee11ea14ccc9d0531228e4518a0083f707ec2a9445188a202bc15648a384a228b412748a18bba1d1c33dc67b09e9227e25b84f8913b2214553896b0921225e19c88958922281a16ec2dd140915f6709881f1c29135e26b857c89f735e46c5859d09f636822e8c775040a136c12145b3912a281a240c5b30ba214e2082c18502090de62408378912b267c30c4893933a221e4cc8a168aa3081428fc51f0aa1220e3938947133e10a23f7c9f713f21fbc26f88750f352206272839a90ff1c6c2b3487d8f9e1e7243dc83f037d21e650082f7049121c639288c690670e7441944c193f6267c260454998fe1524640486d9a8e192c6a444b5896a21ae2c4855a89270814105849290d31c9c2434861934a285a42dc45d0345050660c814113f1215e079836490ab143c052c99f0149214618183c08283130c0a0484f8a8227da2d2c71f0b491976287865c8a6312f443187270a611cae2a48206816b02dc05a46ff93a227fa161cd97058636620a0c4050dfe0b9a05ac0b502811af66cb8d9905921cac211412b940e1c94095442b8e3e10aa269c4530d7a134c292ca970a491fbe1ce87ee909b114c1b2410d81e204342be47ef93f2137c43a81170479047e0ce811f041113c6278839a8f3b1ee454587bc8d3b080c2a9462789b6189a227c7cf041110ee505843b089e10da27dc2b91ad90f3627d83cc883310ec21f8a14823b1064189811d0d3a1e72173cc430fde0b9a138cd5d083209c2425c41902390c1e6ae8419060d175e20c869c89eb10642eb439b9aba13d2020cc430fde0e6c02045c99aba17221f1cd5d07c50aee3f782ba85a71fbc62182d289e31fbc62184f088fb1fbc621847c89871fbc26144a58fde310c25242d18fde0b42076c7ef01d9101662184048b57310c2d5400b9886002c6278c66877710641dd43cd88320f32423cd5d1ac9210e6218c4c9083310c625483b9aba359a175ca0505d6285441cc30905c91fde41c8a010fee094241cc863097a156232ec8630cb903e650086df0a2e03e42ad483390ea136c3d9448b941610ec228843686f3122c1bc83b6905f282c21b8a51086120ae2a084530ac520960ce83b88fef0c0c3fb48238a1e1b7c500854108a60d2c28b80f980860c0c12440f581f203d2410c8750d890c5e6218d5d0fde0b4c27a880f062d207e3d482110de9001e0038a14903703fc2418abf0b31205622f87969027137c08b8112902327e426f89730af90e5e081839686230c44004480f8eae34ca20cc41913f913be63c84ee901b27ec3e087c706da14241dc880890172744505480986ca2a141a54189831606222a4c1af13f9098e5008263021e2adc2a44807813a27dc24a854113e90ee629683b90ad920160a6852c820b03e4082472194061c843f5471598d631dc38a4803941611743eeca0b0fba15ea400c1eb0ea2008c12447ff8e8e382a1f3c94d07cd04ae50388ff0a6504a609581288ffb13943fcc4dd05291fde021855885570aac51b82ac8feb31fc0d68c808fe31fbc4fb8b990e1e0b422f1c5e30fdf2db404e8b6e8f3f317c639879e8fdb195469f47eb9406218c28784868fd31dac3b682048fcb078c152c07b05491f8650389470a651f7653a84348c3f281423b8584820f17bc10081068a73188429c42eb85d6187a1f8c2c310a60fc23edcd4708fe3522376c2991912327215fcd470756352203fc07f040d01861438061051d0a661cd829884e30e6c2d68c7904e232342da8ca10b8e0afc1f186550b9634fc3af8d550bba359c37685d6852b0e6c14a464187360afa2d8c39b0b6117361cd827085a70e6c16944f1873613c218bc39b062d165e2df845287e3165c10343ed87da0fc450041f383e6154a247ca050eca2804177848e82ff173429c817f0c811f5e21e84410ec10356220822a80a327d401d80d4809f013c028819e8fab042c1cb47d3855a016415247d1912214123dbcda50b4213dc6c147af88f2274421b47ad94020db425184b90cdd1ea61d683af040d1e8e06989fa8ccf30b43338c2e8d331a644fd417993f2137c37c81788f43351c3ec8d488f3f322c62984ca8f3b37bc6fa4731875e0eb4398479b8a3e148a3ccc1b70a59095e501883b04ad1e5e085873c8f2b10444b587788f27103c3bc439b995606dc6544259873609643c88c2284b3096461d4791985a30bc60d8a4f18311e2e2a386268f1311dc3414783940e170439387818a562af421445958b2a166c104477d8a8227da0fac1f50aa51dee10181fd0f651de622d837c8eef281c2418aab0a691dd62a5854d04091d860ba817114291cfe11483c0848b0914207820114e60e3201aca0105de07ac01a46ed9af6386c6c78e0b1b4a0c643a34585940a0c2c2c24625980e131461b8c390d5a306425f4281850228022c2ca05043616122cecda11b4613dc6c1859c84af1c9412b4297817a0a5a30fc2f51429176e22985248b0b0bbc1724297852e1612111c997044516b62d68c7718d517660fd830b054916a64fb86250c3d07c62d481f086370c6c0f842d78636176214cc29905ad0a461488c3a8737096461e41f183e2176a189c1f11bf5)))) (q (q (ReplayFast.packedGroup 6 0x82206cc3a31415032e0ee821f03f501c64fa807105fe0364065428994061d0c14449bd899e27e460d8c230c8d219628085648503219414049bb873a1742452c30b04021f4a40ac8a5140d0cc60ff8331102926e670d89ad864626b24dbc4bb12aa18b24dac9f902d2022c2f5487b940e27ec0c4887a8a17218c28540cd90ca0bcc06649899a661b9c4c447698f8e1da2415c0c7096e20aa4d9cc6b094920de43a8519106d26c618683090ec126be68e8968935b0ef41e6898f05611c0619c831f12210bf617e87008e7b0cbc39e49ab940a126417983c093531d944b589a4933b267450249a782e6011c19449a58e8a21d43d947378e6e281a1d1c45b0745268e4fa88630976155a487c343121d268603d8996933b12641e048898a0e1302188c1bb06210b1e44482c688131bc420446658cca280232dca0110c6196c5004737933e1cda3c1c50f09810f0e50386010a6a04ac1e14737940e25543c1451d8a422a7428e409182161cda044c09101120e320acc20704d2011c133415593fa061c0aa8159069115461a185509337143437a46478d5a236222bc6471c250c4622b83109333267c301499793fa116c085819e932b116c3ea471793fa116c38b499398ba0ed61da8298820f1164083498f88f22744505498d991219021abc3ed07d60d5c45e48d391a6078a493c655124d262669f8984930f251c3b288bc8ac327d425b85890ac126166c18798882f27d42a3841693071e3c1214981863213dc6d2497f95761faa4becd550b9125e6184856492ef13b468f4799940234742768d271aaa172423d40e581ca0dc43cc4823904627d24b7c22d03f525a669984ed1101225619c889487330bb41cc48978fba225c2bd4895863e22524b3c4231b411ae611686b88d171d1c6bb868a835706ac0e449658bba35dc27a8d910e95205e40b89fa92bb11244c9882e90f716fc29543fb90ea0fea3cdc6f90c2e186c3ba879a825b143443d411b823604540df40cd825a03341ff44d3818a134a1bbc36d0c1613541bb495b8db60d924acc9a50445255e3738d3e8b23164410448178a1e1b7c0c041b5836a0352285c50b107e205a4a9ce470239180e10286030b7210a24a8c18506bd159e0c3835e858f1c7c2b342b1858e0ac24a7c3710a590a9622e82a48b2b363c6c5875f1b4a368418c8916821b043410444b1975a16545d5441793ea218c2588416870b0e141c1857a886329e4218494b8a1a04642b5485593f61b7c42a45a5911e16924a1c6df066524be07684be924f34fc492cd551085038e5d680e31755248e22c857a8f43232442387a109ca1d343fc491787b60472465cd911b4920ee6bc8d908c4f232c61645b19c261cc470a43d7940a0c2c1eb41078022003408344819136120229fc7670a7e189a187c5b1061d17362e6830e8b6b16c42da43bb8b9a16d2163c3bb058d172641d85c8921720ec6be4843907635ea148c2911085096612c88428c83328c320484198722102400c8011401203640689f4906720cc50548f791ee2812484c917140909fe13f8a0491eb242450248c18eca230225ac4b513e916963f185a48f131e24502429781660a5a293c0c90a4d02fe05980be865b0c7409283dd0da504161968104845711c4115481b91ea27fa32ec65d1405202640d8a0684c720244fa40f381e6098a363c3210d8d12ce3b384b28c7b18f44fb44fb89f609ca14ac90b05292466502868104622462487c415121d246e3a8883291e32eb45d588f101b524661168076922f0bcc33947df8fbe0852052c0a513f524560c281870e21244e091812103c512962528294849b09344fa4555829a16fc2aa47f7833e015c0d3424d8fee0932345cd910d151e7e635879e8fdf27e44fb86f90fdd134e4fb80c709a5105e20b89f49223281c4a38727085120ce221882e8a4b1d14419445593ee114c29284548cf7177433d490f8fd221fc102490d8ea220ba36bc34f0dad101620284c69217314c2524357910a281a1a8c35106ae051e0a38a290289096e12d88408c4b189442048479aa6211a484c21b0d0122e645c88b11179175e3a385d6920f27e460d86ad062d0b8e50282ef05c5231618c83db063604721b7cbad1756231406d436b940e0dbc51f836a920b1bc447a48f78d4a1a021f4c2030f3908ae1f4843f05f606d41154253807e0fac17b871104a51a9e31082610fd21a9a412c4490886209247acaa7091123ce4e88a0a91e300142ca487d8e7621f2395cc7f069a32020d6c1ad0e5523be5c189f5180e27dc5cc870f05cd041609081048c0b181409840779416200c2fb818700ed1cbe0d6872e91db31fc640874d035e06b427948bf8626382a42bc54113ed113e6a38d490f42113a2acc8570ab111f64fc8c1b0d5a11f23abcc0713f2306c35688be8307211c3ab818291d734ec464447b9a6613b423d48e981ba037a473ca0505ee18ec16e48df9942190246ece130f52385246dca01007e21e246ccc371081234e38885f8919f1af438c48cb889a30ba460c229118123266a88846918b084c2ca48c391fa23ec4fb86f909be0b0408b82790c01230643c8a04917f12fc20246818d022812114c229140922f6553893c9177251c4428aa7127922862ea8da50ebe0c6445042ad9aaa172c41d875f1af617746c782ac916f101462f48b58df21082459c4050995) (ReplayFast.packedGroup 6 0x211c40784e48f2707f43c948fb910a125a3efc2330bca12640368068842f23ec10b44d1932210c2167cdef1bea263c42542cb859e0b2c3b041d3844a11dc1ea41d1895213420e7c35713f507360e881cf039a074c21c87de8f4703a43d149e393f61bac20549c3938605824d1c32f138123be3a389a28a2327e460c851112f514c638a88de86c314c44fa435d86ba0d8443c4837907e20da45ac8b513f11e7e50282fd0ce51d5e2fa82b4828305042654101820227e2217ca0b066a10ba2e2c2f3133916f62de85c5101e34fa33ac67513ed0e664fd8b9901da18941cc88ef0eae27fc4fb8c070c3a27f44c986990fea0d5c478879e897f178c25f489f8216279a097ca0106da227c09742ad8caa171c69f83e30559264e6358c53192a264a3b4c7690f8e12dc4f1471d8e3a11ca4efca050bca0b6a4bdcc2311b11e7e5c282e68f03281438886bf85ee267229bcc9511bd11ce29b8a0687a30ce41e083d112e622f21ccc79f192a0a6212ec98f04b90c46239831086d71e0450342fb85f60e6206ec4df10ee25ec1d940518366037402843558d7e27fc4fb809b0dfe27e437c845f063a282c1a38477046607fc3a7882f06aa18741b5838f0822044421046bf81360cc44ff831d13a20d1a35dc9ff0df210021a3ca0b08ee17d41a346b5940212ec35f4107881e041a154c4e30551062e50385bf03161aec35a87130a691e8663b8c8c8d1734cc27688ea8553277c3d040678cf62324345405780ae019c1544845845e21122b1c50f0ac527ae229853e91a701e44fe45978e26165a404c4390ac10b06160852100fa067a1e9c3d314150406080816f00c50dde3b283768e5b07744694717868e282a03fc9f7018e13544f087b4805f27f4085802f0e2e265c02b807e8a672024396853307da17b229fc6df0a7d0b360e089a6800f365c6cc82cd000e139a4f3c9e713f1120e5038891029a120a4f4c9d11415279e20781609383282c22d857a810f021c17248458452086c422459193ee281c09585330cd60f2c37886ef0b2214a2400c3ed1382092229bc533154614da269c6f909a5165e503899f0256165c0984287940628040f58a75100201360268286915f0c2c4574087810e00b40f1496f8fea23c2159c7f509e61d32144ca0305660a22210c42113f114fe284826288c3188c29f430194020c0401f846083c307844b749e58bf20d5434945b78b6e27ea0f9c30b05c9076e0ed81f2908b22ec500426f93f61b74422417d8f9209bc500410d82f204320abc15702f911366178c2d18fe32042a486c108990f961f28a0693c72aac27c417d82fa126a4f0c1170582043c10449a1934227f24efc80f1191277639787f893b734ec4e4c8c9139235224eccc53098e275e2f1875693730a64644872f8a921cba4d1ce0b0bbe26e2456c4d504f2147244cc75103c607ee0ef81fa86fb25cc4fc81ff06f90f4e22c83d28c9f27d432786eb0a1e2a6c4d1472f8e9a27f400187f5040d09c662e85ab04e231fc640874d0e5e27f22afc50d0abd1ae644c86b880c727e40b48a2f02d5015602a806303411b5e30989fe820725ac1ce893c80ff01fc08182068d4722b4351440786861b5a193c3f9080e285207ac1e3064e03d24eac58303c51a7e3e3869e85e30bc450249d3940e17044a481bc81b3282c221831f01b112ae25584d189a2090a444c96904e913d66bb8d910baa1d7c2ee888909e9273610d8752939323243d087cf1a8d271e1ed89c5857236824bac9a70a120db22d2c76f0b4910c65058431086907a65038207067a07a223ac45f0fc90dee4fc84df12ea0dea004c475001126ee28182628e0f27e42018706934f28044e2854e92a30d2c131804380862802004c30d00111b4e09286d29287039c06484b113ed1b9625d86e50ac50a461488c2d04b21ca46038a4d185d027e04e809e850728040218282819b0bdc06640f981f227d2301c603140d20ae13089ba8f37031441545258f3627da1c5c38b13e902ce05985248f1702cc3c54923934e27e23b4c76914012256197889486af250c4ff430587c20d5a0dac3050369159e2b38a0a90ff2544505412d825a280a3f3c92314151ae63f1887e82130cdc0c281088a3b14744fb468784621a1a2f9c3350d71147e3f3851e88670bf4219417b94020bbc2f9401b8036005c0bd4969804200740bd495b8e0213a208cc11702321b3c2b6478d9a3e1e3468e48e9807e17b20cfc277033d0e2e2c5895a810b0214043838a8c2b1fe44b445d7940e37c42eb437d882225ac22f837c806306dc36f803089b3117c0fc446b85660aaa135ca01007a09aa1e1c9fb0e8614b2135c26b0c2901fe0b4802f00fd0e564a483c286d70e54523839085e317943c4429d864a0aba14dc29b053a0682174c0e703e9017e17882e90ec1014e02f8053034101660338059034107a60f4836a84a31ce41d987b50f9e09420fac9f708a6082428c852081bf27dc26c854d08d5035e06f88e901ae0cf20ecc1d903e92716542852e8f171db4130878a8a4b25ac292402f82d200bc0b049c39492058a4e0c947007e28023b1c76303c526fe4c789fe9113386c70587470632212615c8da4908b22244fd47438892264441744e7908a212450b42938526365a1d1c4771409075e0eb81f4862b01cc18a852c849b139c12642ff836607220c4c64d0312)) (q (ReplayFast.packedGroup 6 0x86c06480c301ce108c3a6819f00d231aa047c2bf0b62171c1f1823d12c60f4436684df0d8a347c1f6893f0756080c0cb8247054e325404788df06de1cbc13887ed09d60c1c31e8d3b170a349c17386ec847b281c2d88c5301da317439482590e2a37bc22d8e031c4627e460d810b0d5a24bc64a840511be06fc4ab8925060e363c69d85d51a4e1d7c68f867b092220543a384110e620c641c682931b4906fe62983b0833f27dc37c84df022901a6394825901da1c5462e8c73131a34cc4fc8c1b0d5a24bc64a88b30dda1fe42de89571a520f8c69d85d70b961f7c6bb859480cf0da427b82250436012c22d891513fe27443ee8a070b4a10d46b682f7044212642b285010af60ce46f78daf1c8e11140378c070e52314c12c89fb0802380c388806b041a388c699822913ee2e6411e80ed02161ab438a8c5d192a237c03d8069033e01cc24b848d0a32207441a882d18d60afc2d886c5037e31cc2e38c1b1a3e0f8c49787ed1166249414c85cf1a4e1d7c69d8066891b27dc4fd85230dde14a426d82050b72215429c80a50ad612340db860f0bd2082431784f2892f1b3c052877488ff1b241dc44358442126448a85830e210ec614c8c6b11650da61108499122a1c442c18a02847b27dc4fc86f909be045411e41438286253a072c3eb01c90b2e4fc8161065206ec16585ea81731cbc26e406f876227ec17b8221093208944ff845b122a15ec19c87dd140e159428089cb04521b5c036894912c225c421a84490e22274c2248a070b8214d436e8189093601bc0e3853d13ee01f4456406d8fba15ec5038339092d012e4ff82f70452012c4fc821b0e06088424c85650a0218744b5891508ba11144fb84df0df20454089404b8e06088448a84990e2201a411482250e220b54503896b13fe0c1444288bd0c52245410d89fb05ee08a411282210e22126416a8a0712d627fc025806d14061a5c42d899f007e2214035845d13ee068c2f485650f3a034c23f8501000a23fc3928369040e17ac29984e1017125162248991086921c64fd85a5040a16e42bf40b98172016a42dc73b01a6216a34bc96b110a22f44a280c70aca273c22e8697069a068a314c9fb00e601b411c8a030c52267c2b542d593fe0bdc48a8221093221c416a89d1100521c64c78564887308243008870879310e41e4497f93ee2e6438784c292eb1ab446c42e38616086c17148af8d5a22ca0b7c17302de22ba2aeca03133e15724b7cd7710851cd621b89fb0892170439a464383fe0d1a27fc4ff0c85242e3c58714913312fc45948439bde167c6d3859d06321d1c1ed82ce876b347c50089250fbe09d469d89690fea349c45b83b481db03b446c88410f2224ba405c8e9184621042888c07125d197632e8a028803100440584cf0f15202e2008c9518a614c232ec727133e25fc32e45318b5614c2400c4c70f1616b438a896e87cb0f9450042bb91d20aea3efcd5710851b9e6ab890a8b93355c2e4439b9aaa242a169c2d3073516f637385bc8f7b1b9c6a046558caa16f2320cc8b0c810a66645829885230a4463047a38522318a005c2910015096612c8c608f17096463144c784b2002a173c2e7098d132e17384ca8bc70b9c62f44c58bc61312267c5e3099d03b607684c48f0725544e2472d819226ba009c0130e5900be01789f8823325d45004115822a04623b5c0130f7903ce07989f48eaf1d5c50540cb8026032a2e2c5c5140901fe062807e843f087c44c46e38f0627ea35cc45d10150da639d8368842b217c10a44138dc6280a188c413062114fe4a38800843314fc4fa41fb843207ea333c9d11415169e4e889fe839b169c0e640bb8ed61ae2059c0bb016502f605e878a858f1f8c1634625818a1e8a200ca0513ee1f7c4d186671a3e27f44eb89bd0c4a182425986dd0df20bdc4c78a0b0802152c4b989ed131e1a224f6c68f140e0b7448a880293cf1d5c50549d7973203b23efcb9901da27dc04e87df137a189436e86ba8fbf2e6407684cf04b232543ef8c630b9a237c38a410d822e04324e2c5c10c021c9c4cf88c6935f190c2dd862c91a3306c148825b0fbe32542e688df13ae23424d1c9d113fd14c62d6853092df237c2e645318a6217324b1c9730921199e33382590bc6133a14bc771052d23a607684ce91a3318c62f84ee852f136c14b4667992a23441dd42b3865e1b4a122c10b0489006e2a4801b0cce0aca468c00b0b5a314c63047df8016318c2d64691934217ba30bc30d0d210dee4fc861706f51ef62f785f886f727e437c837a8a870bf42a1475b935e28022ebcd331a76060a2d1cdf10b9e1d7c3ad85d6842b1f0c2d182148f130edc50b89630f7915d6240820487470e8c35945738aea15cc3d94129940a1e2431c87de81eb04a407a4869940e14142dc88d10a6918a60db80ff0c5223a23cac9ff0c360d5a365c7950d951b8e4cf88688caf360c13945579346282a234c45908d112963fc84a50d3225ba25bcd6f1406167c4e2437193f60dc437140f3940212dc07985568b2730b4617801b0afa195c35689f8831b384c70a891d08ae27dc28e8523031a09e450b85930e11060e0c188c88a170d0c2854361939e272c1bc41459402051c1b08144908f282c23b84368dc327ec2b5852d0dc20de21e7c3cf11f1004600a800d0022282c19d834684df09bc23344e59192) (q (ReplayFast.packedGroup 6 0x1d9411581051be2143c43186df0f3636bc296856d102e03fc211837701ce14ec09d874d042a1fe469485d71a761b9c2e7875f023e1d6c6bc8d911b4a0c643a380e512d6226c4e583610f12285c1018941134e22f40f681250bca0f743b180b500650396072851f086a0f6c6fa884b1c46049419289df07ba051c24589b081cb081438d86f7090d01164e88a0a8027199c4e886df13ee2a742b78a0509aa27f4022899f0d72027c4428b990c66306c4748c2312ea31ac2bb85790de21bec2878c530dc6215411c852d102e317460380ff084631cc356892f116603e43198c1b00162e644748c2312ea1e8c2d6890b1a3e16d43208655180e24bc3568e47140a28044fe856f153a36bc13b84e111ea34cc64a84db0fda06fc69383b113b634ec37385cf016237bc3af80e5041a147c6c18d8f0f6e0c643a381091c460b3c08583db00de36841c283831b16061448a8d770f0217ec0098d6c81cb281417b820501ca0004090804b13390396502896b05ee0e741028305000202d416e8227011e039207cc3650ab6217443380eb05060f2c26483f30aaa25ac0d78a01100606941f5891501f106be0d7896b0796221438f87410b2223e40e28712835f08141e387f30b221c4c0e2853b079d053e36f8361047104fe084889c823f041450283eb05aa0d4c05b85ec8213049411280b70e15039619b87568163280401f82f7100606941f58915049101160848a070c6627dc50089fd0ade2a742878a0504ee1b7c27080b106ca254418185a71006061c48a8045140e169c07284490141039628789f7153a1b7c2b780b10ab618ac296404587d603e40ef89130a26011422480a0808b280450383eb13fa15b4072804511a606bc386410993a2282a058c9fd140a281c50089d11006061c0c287810ee5028622c831f086d027e2878daf140a18cc60d800b04ee1b7c2708e03013e218c4fb8a9d0ade2e6428b84f30dca27f447480eb0086096c08587a3121601bc2d684110806103c7118d3309da02844e889871416391c19c8891111e119c3f385510786083464a83990a6e061407f88b1115220044ab8def1c2a171c4c282f700ce1e042fd82dd0ed602dc12085ec814313b43b28d331c4627f428788630dbe1e6c50389d11416391c37b831f1ada0e6429b895d12ae0c3c29688170ada170c4be89250846047c2d18d830a3e0d3c414814f0fd61e743bf88bc813f1a5c4cf8d1f1402143c6d78a050c66306c00582770dbe13844fe8c6b021627dc54e870f0ade2e644748c2312ea1e8c48585ad0b6a1b8c60386ad00de24bc45b840f18e634cc26a84db13a2282c723809f140a282c22f8a010ee60fac4018105034a061c48a878101f1027e6f78c5310aa14b440b88b301fe190432a87ed192a06fc69383b11a76027c2118a05021601bc2018e2307fa10342078c071b5e00fc17b80a102422924091806706a6239c16d899d016e0c240008013027e15446b683ef1b0606c403440a1940a0bdc085806f0806388c7018daf07ea144c084817304ea019c2be8307133a1b5c6c1409f9706254428b8303052604841a481230242282c4fe845f0216013c04f89130bde02840098693105e0b7c056844b07de02c21a4c2dd0e2224541a442938846042c037840f1a66306c49788e9184625d435688b718e606fc6938d3b1166276c37385cf0806388c70183f50a2605cc13a857d11da0b4c41d8292816302c42f646d78002154234bc4e10c6628045038a050ee609dc4fe810b00de10341fe89d11416200c18f8187122a122c4178913087e0fd40b882ea8d1327f4092837e83931ef416c418f831e0722338cc530ce21a5a19fc86309e50896112833f1405089650282250d12214428b458f8bba163a364cc5311651a5e0df801b0dd913d65018d6f09e919662e089b68c7b1eac6a48d33124d18be5058459065e10da077c0ef069518a64fe845d00a5189e50181eb08860a3a1c4c88b0a090e1e1c3838900dd183e26587f91a3e28044408889062d17a637c8674859327d45c1870f057502e644087f50a920f42049cd971b320b24049885910a602e22dbc72f0ff9165649287050fbd163e3a589ac8ac731cc0df453d9b1e173c6d2875f063223ba29ccc9513f21ab412d88b713b206fa0fcc31f03f114a636f89ba80b7163c07089f4808f05cc023805a8a23274450584590f5d13ce36f856289d7110c41744d18dba12cc2db8204872327ac4fa438d871a29e41c844c5899622cc3ae8626897b1124268449793ea15b4296865904c5123620187d4821b27dc26f810d0ce91116709891d1c29074e1f081d2886b360c27d43d18fb61d621d8c97d057e17221d5c5410db624121b4c23d0a22301a173cc1910150b6649287df057f203c69d42938ebe0c1c33d8d8313021d1a138c9b31101091e2cf8da70b3a2312021c4bd008508f626288d910821e4425f419f85b21d5a047c70300cd01ee381806680df270c4fc406780de301c394803f13fe012c22d8e030e222454110849900d60894711821b1a6608a417b89fb18a6100412c89d1139e272c55384451c8e1f742bd8daf0aca281c6f783390a020da421a8d6d00ce360c03d89f7173203b438a8c5d011e088411289ff00ce2e646c184351ada0da417b84990aca1404025845b122a27443ee8def1b5e391c22289fb0802314c0378c071c46) (ReplayFast.packedGroup 6 0x23643c585ad06ee280468e84ed06f2280c6b782b9173227f40c38185064e325447b8c531c4627441dd8d3318ba1c5472383f70b8e14dc6f783e30fda172c492875f1b1e369418c811d0e8e0f6c33d86571c26385435788c9075e23c469d84c31a4e101400d839886f30ddc50084ed1a3a133c26386ad13ee137c60d8c2311b21e2c2d684db09aa28146c18aa71b5e380c05a89f509c2267c393837913fa061c0c28327192a23dc6298e23077634cc38a85c70a6e1fb44be8c6b06fe37bc1a48c07073212fc6938985116634ec7098e150d5e276c48f84230dce1d342e58d8f0ff21d7c3db875b063210d448b437f93a2267c3b28459063e02841ac84e9083e1044101868f1172273c3ce85070dc10de64e88e4686ef1ab426789f709be306c61188d909b613545028d831b5e02d44fa84e108020bdc0e988f51c4632545cc89fd18d6242c0c38185122a089419d85370f02314c2fd8743140635b43b9876b1bde07b44e88e470692301c1cc82ad0b7a34a41f181c90bae363c3db85d505ae0b521a4c26f046d0cee50282f7067505f65c289f5119227246a38d49116605f43e7833f86de130a16ace031aee1edc6c582d48677061c0c28915044a18443c0432782ca0cc42fa42df820e23da16cca05053a1f9a05ac9f513fa02d45008a05053a27443f3421792be24fc10b406b80d617aa156cb85097e27d445984a4853f12644ea4225940a0cd419b806683a7100c0ddc32f03a504e61128c72826b1b744aa85c1037902d605a8a0480e30f640928403065217fc2f58135027201c205ac0b5055a27f205ac29f0376267c05a89110b7204244fb42ad863e274415a429f867222343f341bb93fa116c14f84e1055a0cbc4c3863513a227d44fe845b14060a7c4c3841103750ab622d89d10af50a7e19c888d0af504262d28108816b116405a89d10fb902d64e880b4837b1ddc0de818883a704940e94165846a17ea05ac459128a1d944a384cf098e27d42708e470fce0f4c217843106720cdc31d8e23117a104431a8c1b184627f46358b9912ea242c3c585ad0376280c14f82ad180e1ab425f8165192a03c418785bd016a0bdc03340b59ada0f8c7018a03102a1c9c31a8c1b1bde1d946c18947170a27d468e8d2702761ef46c785d51b5e0b643cc8e13016a0eb41d78d7701b6091c14a875a8377042c3f3863b086210bc2c182f300de244c0dd832912f21f5a028c9f50afa01441d342d98cd61e7c01b86650dfa0f9216ac3190e8e047433d83db0d5e259a122c40f0489019e033899c855b1f9c3ee83d308620ce450384491176233440a429d866e019c4734293852615044fb429380261b7c40d42898732349a141c33b0bca17ea13ac92308d5092620281be848b11740b78328848313946bb4239984625d2117c0e7072103c663580f0844b1ab445b421991d2242c3568164842b28044ba82c9020a0fac17b88db03be2672106c90b1002237c1564157940e22141ca40cb82ae193410440b58f4e1ec405a4015802a0cac0654165916e05920f2c22f08ee0a720e5c1cb10c1078636085b0838b215440b8406829f1b7c1bc814f093614242df836c8363217c3e184f8835f281c3938998834b282c221890c831f1e9431e4061844217f201aca0105de07ac0308627006a19f445140b59a9202d2036c229122a01b20b5cdef1c8e31ac68f89251b1e369418c8747059e0f6c629813f1b42349c6c5811f1aed05966358c730d921902030c1eb088601820a3c9570b29006e376801b037d04fe635867113f9047e68f811e8277349c0e4412998d627f468f87ed076a0b6432f81bf1a4d049e18f895d0ad904862408550823f047c4ed865f1165047e68f8a011a76276c46488891165042626d855081e322dc2b1403398e600ca077c0f101dd00ce45980328027263c00940f98b4a1542075c51f121d039622f8244808b120410440438216103c037401393ee31ac5cc8633183623a461189750026280c4fe89d118a63174639804501ca251c485856f153a35bc13b84e109aa136c37b8def01d6049c30988d1192a301c46f892f0a7216f41f18043113a221407c82190a521804084404398d61ab44fe8c531166391c5058daf1c060dfc021889f07ea388c68e8d3302e615f401940eb8eca27f450589470dbe1a24085804300de1044248868f0a06053c07541098e3a098207cca05002204945058129016e026404d80ab13be0cec184830d0e2e20bc3eb8441087a05ac0b2818f064d03ae35189a681cb004c5018a0713a21bda05acd3311d5027e19581e0808b004c31984e1008a280413b89d1008501164e88a0a806735bc0df8032808727f45028a0305de042c022804300de05ac1728513081a027c18487d6813f05cc50185f1051e0a240f286290bd501164fe8221044e245434885f6808727f422e827f009e00ac2f786110ead00ce69381c913b613d2009c6331836002c36f850f013e27dc37d86f1153a15bc2bc8577173231ac4748c2312ea1e8c48585ad0026218c19f82630dca03ac0218c070d5a24bc45b8c7300661b7c287899f0a5a03fc393894710c61b941318765027e053c2a740338d5a31ac62988b30c820c3c0228c6b0d5a314c4598a0713fa138464a81bf0b7a274448c8d3309da255c4be803308920282019c9fd140e24644b58a051006061c6998e47192a))))) (q (q (q (ReplayFast.packedGroup 6 0x11843cd8479154e36bc4ae835706fe205c12d8df108460832025cd6d140600e450084ed1a3a301c39484c7192a27445058d331c8e388c6c189f5170a08f43c585ad0776171c1f1804b113a37c46d7839918a6349c38a8d3b11be232414f8d771b1e362c2e985a10ebe0c643a383131bea0f6c6d0859d1b2e3664161875b10a61cbc3fc89f706de31ac5cc84ca809734cc01c8a0109da325468e8c070e52131c11e878b0b5a0eec2e389d11416280c4fe845d1c8e388c70183bf063e1c5446f87ed13ee11e455387af1b5e0e644c28df106fe0d6410586930ead00e64e88a0b13fa117401c84430f5e0c7a01cc9fd13a2282c22e8a0508f21f7402586df10ae206c13b8a030a1e01540918039141611743ee891507d60c7c050895d091610fc0a1817502e2185c17540558bea1dca025c9d11416281402a896b13fa04144fa804b007e0bdc50583eb08ba11e43ee806713ee061c19581df04e2094c0d9849c812f37d4189405593a2282c18f80550886144202ac9f70642150436f89d113fa28145058773063e042c22e81f907d6280c287847913ce2574093881b024600e413b814302e617ac0d680790c52015402c80968643274450589fd020a28143b989f505ee11e4033431388f2212a182c86d11010c06110827083af16f414f81d6856f166c46e82a987e2163a14fcd3312ae052a0f7c079056e07ba13ac30b081e080413a42838d0e027c08285f5053d09c601f83eb03be21e2137ca070b0e16242c6858b0c02165a125c5870a2a1472115c7610c6d076e20683a883b31fe40c1cd291a76060a0ebc3e30b4506f64bb84f0835f055c00f836e831f0c841be40219902189463f401f8042007c1e8416581860314227415781ce03a42274019802e00641e8414b924a25dc09d41458076199a084c9d11415032e44e86131292170436e899f06fe09bc0de40b592061f82038c1b70a6500ee01d89f50d660424038889d140102367238a030cae0f6c189832680e327d4502803b04361a0201dc109016a27d427089fd030e061450289f709aa136c26f803b140a074c05a89fd13ee137c27089f5070a06140848a0500960b6c24c82f7113a01c426780b513fa314c12c8c950d5a27dc26f8c1b18462364298871511be042444e8d1f0caa34cc3f689f5140a06141c2849900022e6417b804b09b613546d78885133e02343a289d101f2147c27b85b90c4212041c48c6b076a349c69d83b102fa1b9c2e780cb1ada0774180853f10d2180c21c87fb106d032e723899f113a347c71189f5007e314c6bb8d911b4a0c6418d8335105e0d741a288430e9a032c1b88378811b02d44fe89f5011a35b419d408d9b06267c26780b513fa314c12c8c950d5a27dc26f8c1b18462364298871511be042444e8d1f0caa388c4fa8185173228141c28499009613546d78a5112d634cc44283e3154e274472380b1011a1e94495818f1a9204ac6c785d5028a1b742e0864d02ad05166f78daf0ebe2e146298c9513ea281417b8c070732349c69d88c91aee08940eb884306de09c2046cdef170a133c62982590d5a306c61188d90a621c5446f889d1a3e19541f1899f1c4627d417b803f1a660c1447d808d11b6092c603839903da21f4693813b0a4e1d341b78d8f08fa26cc2ea82a90ebe35dc4218c6b0c1d01c650181dd1146033c05189d102b6281417b822500c220bc1ca83868077280444e85e502ca0a0c2fa82db00e2280444e89f502ca17d40008185030e0a0c3a185e5128e2944442830d061206bc500889d024a1d944a3888504560f740ed83d507f22744417848b02960d8c3b081b900760514289820704221e0a0d7c5b3102a06bc481854b09fa262c321848c80e3280c4e8882f088210f415981d900e106ce46087c907d1052e115848b06c610643b081b302950e5621e81b886e31b7460343278dee0b3a178c78b0e2a14da084cdaf140a1ab405a84cf098e27d42708109140635bc4fb84d509be306c61188d90f1616b41938a011a3a13b44fe8a51030a042c64a8c5307761c5429b865507c60bc431d849917321e4c69987ed124a31ac4e883f7105e37bc220843d076a349c69d88c906e2100c31c808b00e20aca178c1091ade0c9c68e8b85099e131c35689f709be306c61188d90f1616b405a89fd192a0eec62987150a6e19541f18185030e294450084ed09aa27d45018daf12120bc469989d10fda0fdc4928def18d62e641b888c91a760e5469343b5992a2e142678c2311b227d41cac99301e20e463fa869911e2130a1b8c9d11c8e388c6b78a031c062e144fa8d7709ea36444248e131c2a1abc2ea831905ae0ebc48f88f106e21d3426183db116612dc3fc875a86e3388c4e88952864f27d40848a03016a0cec4fe41b59c26385422b8709123a1ada0adc3ef036904261938aa7016a267c4fe8a5113ee136c084851f0b7222441c88aa7016a0c9c4fb81090fa2136c26a89fd021606145288a0513ea00fc17b891505b61afc11288910b72267c3b986930bf20a8c35481ed090610a41a4881f0dea0fb40b9850d06e215ac0ad86c103410e4650089470e4e1c0448888c70742024427484110d1d0e16502891506a50de660d8b85097e241c459875d128613721bbc3e30276173c3af8964864f36bc5028e030d5a02d45c284cf098e27d42708d8308b227dc26f8c1b1846) (ReplayFast.packedGroup 6 0x2e645c1864f096a1c3c10a81cf11d2108c400890b18ba306c46f8c730986006c0eb40398032184c36e89f50072281c2e08949133e051401f804b12d61cdc47d888506d627dc1148465026207b417289cf139623f412788070a02206c378864b0f6a2352025c039140e267c00c89490b8227d430986dd13a2282c4fe845d140a0bdc16c8225122a06144ce82dd001e1dac349809d03da08dc1a4852b126a12ac331403993ea274450589fd08ba281417b87dd0ee606140334019992a34cc4e88a0b1c46360c60386ad0e5200e45038def08f236bc00c889d1a3e27dc025870f18d601545c1823d1002242c46f86550fda1fc40788d271a760ec40388039140e006444e8d1f1a663254603872913ee012c02a8b83047a242c46f87ed10021954635870f13a236bc55389cb139e37bc3568e471c46360c5cc87f101e2349c69d83b118a6132c070809313920c646b687470572172c3af82cf07b613ec0e783ab1836241c14a846f0609024e6f78d830e5208f44008d1f1216237c32a8d330fda03c469383b1053e363c2e9875f1a7631ac26580e113920c646bb87471b16210c04982ce80e3280c15c8b9918a6172c26580e10ebe2724034c3190119015601c8a070032227450089d1141611e44fe80690072281c00c89f700962744505847913fa0a4c36f8aa71396273c287899f00a901a6501814280ab2814503889d1402282c01f82f7110a25ac16c8915030a0eac052818105ca0b7429686bf0a02026c05b80ff0ed617b40f683ed0a66040c46a83cb049612843da404b980e1ca411e878b13a2282c23c8a050072281c00c889d140227f44fa8b99007e100417b89f71a3e36bc4e589cf1bde1ab464a8d331c8e388c6c182d9053a050c48a8399030a1d0c5018d6d05ca0b746298d270d7e140404e809b0e2a34ec3b588df03da195414f83e31b1e174c3af8c6b0096281c44286f9118601c440d404b9836007c025896e8033301c0348b83047a015470189d1141636bc55384791396273c01c8def140e1ca43568c951a66391c7118d8310ae27dc5cc87f10e1e08640788c6b100216f40cb8d33170608f407889570e5220042de8c6b0e1e1b7c7018def140e391c7118d830a1e006468f84ed10c6098c4be8559036a11ec6948295039e306a00ccd33047a03c44ab8729100216f47018def140e391c6c18d271a760ec40b98d33047a03c46938d3b18d6380c6f78a071c8e360c15c85cb18a61d7c26580e113b60c64373811d0e8e363c1ed867b003213ec7098e1502e222020b9cd6d0276363c2e9875f003223241838d770b42384c70a86af02e5065e5018d6f05720a7c1f185cb18a6363c3af84cb1b4a0c643a3808d0cf6060c70981711c2905d62a08a071402251c3b286df0a1e267c431823b0c1a04bc1b085bf090905ce6c58319075e233c08e4171875a247c4ee406980aa380c4e88a0b1b5e2a9c23c80391bde281c6038729192a27f46998e471c46360c4fb8c6b00d201544e889fd141611e44fb8c6b0a821b7c7018daf1396273c01c8def140e301c39484c7192a34cc7238e230a1e267c0558a011a3a13b43b2894710c61c9c4d387690f821d342d783bb0b8e2e64076890b11be0eac1db844513120e62034ca031ade0ae40a18c531732280468e80ed09da08344008e131c2a0eb448f872f039e01a2055c10b1416281423c845d05b20a7417b803f122a061440d87af05ca0b744ce856d0a5a09dc1868309015602dc354869301fe0ff405685ed07de0bac3b081aa80ab380c6d789d1141611e401c8def140e301c39486ad192a27f46998e471c46360c4fa8b85047a1e2c4fb817113a2282c23c89f7180e1ca45c2823d1b5e00e46f78a070d5a3254711817313a227f44fa89f7180e1ca45c2823d0f16281c0a28e03141628146d78def0d5a34cc7238e231b060b6414e82f7080224541cc818506762e641728c530d7e35b4280871506fa237c2de8957053e0f8c6c785d30ebe01541688c6b099605d43b283b30d3e0d040cb874d03b20b520bacd331b06347c69380e113b60c646bb811d1b16024c421417398d6242c46f8b99073228042768d330e52131c11e878b0b5a34741dd85c70fda25f47018e471b0626246938e131c2a1abc69d891f075a0ebc464872f09621af437382d10b96363c3af85a1063204741ed84fb0eb61fe462988b282e3280c6b782b918a62e6438a8c5d0a62237c0a18a011a3a13b432a87ed07c624942e58d8f0ebe369418c8747011a19ec4648e131c2a1abc69d891f1a4e12c416882488287282c19d82d881270f6c0498da081c331ac6998d8301e222cc69389db1a761b9c6c785a08127347c5008d331b2e3664161809310a6351c2db40559bde2eb45d5875d01c20ada00ccdef140e00640b2857d0551007e60d8d33055a220400f8d3311020de40ab872e80972e144fa8183119206bc14a403993a2282c01c84790ded00e601c8a0109da34746038729098e32544e88a0b13fa34cc7238e231b06280c6b6804b0dbe143c4318055113a37c423c8aa71b5e0e646298d2704b234ec2d688c9077635dc2e38d8b07c627dc3cd81cf04b60bc414f8d8f0ba616843af83190e8e0c7c189895d1bea205c4b383da80ab280c01c8a010096218c28786df13a2282c6b684ed1a3a301c3948c9513fa34cc7238e231b06380c1df831f13ee)) (q (ReplayFast.packedGroup 6 0x27d44fe801913a2282c00a89f71732301c5c1823d0e1e1fc410c8c950e52200435680f10b7a0f8c2e58c6b0a360cd40728def140e041c701845d03de391c71180230b62007430e8356807b280423c8584803b2e6410082b908ba1ab46c18c1b052a34a40e48d8f1b4a0b5c2ee89ad1c36382c3a383191b5a0c2c3f280490246091200ac9f513ee005430e8356802b32546038729170608f44fa89f71216237c4008c6b0e1e2744505801714060ae46b789fd08ba1ab400c8e471c46360c60d84bf01e216f41f185cb002a00f44fe801913a2282c00b8a03140a027c00e81230bea11e4401401d9406227422e81ef003900f644e8a06802b280468f826d0276349c6c78da5140a36bc171821b05de0c6418d803d07d60054143817b0bea0f1201ecdef1b060c643a382cf07b609cc46484e317320a52011c9f50a820324117401d881e248c011401793a2282c4fe845d003227dc502830b008227445058a0500320234500821b002e11e4340401793a2282c00c8a0506160234500821b008e27f4188803d08ba005c00e81f7057a0b143b080790bb21f4c4fb89f50dbe150402b8187103617d448986f900920994194404181ca146c083840f0402042c01b88a5066a0a9403887e5071a1a9448989f50092025405782670bd6029c054816d0372011c0ba403d93a2282c00c8a05011a280410d803d08f21a0201ec9f713ea1b7c01e861d066500f664a8c07170608f439489f713ea20040468d1f1216237c32a8c6b007a37bc02d88850e1e150450280191402086c13689d114160c2c6d786ad1c8e388c6c18c1b097e03c469387bd076201a43af89cf08f216141728d6d050204ec28b8d8f04de11b42378da506321d1c16783db1732314c02082d3119213ea036cd8300d9011e50282f508e20b9201ec9f713ea150436f8a050032280410d803d008e18740e7404793a2282c4fe8105140a00641858479094e200c0c3804680b727dc4fa85410dbe281400c808d1402086c4e88a0b061627f45038105007a11e455384a71006061c0e780479036087c13b802b020100f650083eb13ea143c2a086df04d209340f38207007a09ac023828100b6145a046c9d1141611e400c89fd011a246444e8a06811b2744505847913ee27f44fa86df0a82143c1498263103615c44fa88630c1a143c22385b312d61d94046895d063d023624b8181101a1cec3df407186161a1c3f2405780f2015c0d1406d8b4201546c740699b06174c2e58d8f057235b409d405587360afc37340238886103c1008459063e07a419e83968037282c238843f014100664e88a0b13fa117400d8a010eca00644a6802308f225ac45e8339032a280c3d7844913ee12cc20a8507047e0d843ce88e08047274450584790046006c50089d1141627f400c89f70072280c37b8a070b82184c36e89b702ee37bc15c8d6f0a82042c7018357103609dc02a8335112a1044037816902aa244a02ac541052600642e089d113fa006c5008daf1396273c267876509da347436e8c951a66391c7118d830e86206c24d86bb0de20d8460d8341184621cc323804b041900e650084bb129a1d9436e865b0a1e19bc5038361024d008e00d8a0109da347400c86130dba32544e88d331c4627d45c289f7096636bc02a89d1141627f400c801b13ee36bc5c284cf13ea042c7018c9508ba391c7118023140e37c40fc86f7063e0efc050843b1ada19b4629843f173200e44ba82bb01b6076c071405594061bdc6298a071732015460d89730df21a3c2a5881a80ab280c37b8def0572360c6b784cf098e09642d683bb0b8e0f8c2e5875f140e380c7238c230c8e1c5462e88df0fda24946c78da5063202343a388c90cf634ec7098e150b26349c1d6891f067e0922025c457088a285a01ccc6b1a6628042768d1d098e09642d683bb0b8e360c38a8c5d041a237c6398d971b32262442989b88047282c50084b3129a1d9439383670195006e4e88a0b08f2274400d8a03057235bc00c8613192a27f47118d8318a616ac01c8daf13ee2e6447482590b5a0154387804b1406282c22e81950c2628144b5806d05de09fc22187dd0f5e061c3a88023084e1a6c0bd404b940e37bc44e8d1f07760d5c60d8c2312ea242c46f865507c6172c3af804b09862e0c0a140558036280c4e889fd13ea050a025cc6b18a631746398d1f14060ae46b78d331b0604fc0948d271b1e047c6d280688073274400d8a03057235bc00c8613192a34cc7238e231b06380c37b8a071bde012c4fa8b83099e36bc4e789cb13ee1c3c5cc82c912ea200448588df039e0eac60d84c3027e255c2de803907c6384c70a84570d5e11142e5891f08a621b43af83c902d5012e4e8801b1406050c4fe401b93a2282c20d801a807316f414f83e30a79006e00c80390036281c36e86e2803700e428789d11416215c4fe80190c261b7464a845d1c46006c4b58a0500da1b8c6f889f70e1e073c60d8c6b1416117450287dd18a606146d78d331c8e360c18f86f70ee625746b686bf03022e645c1864f096a108c47482150986347c4008219027e1954693829f07c6047c6c785cb1aee16843af8d8b063236843a383db012d006e01c850f13a2282c42b80190c261b7464a89fd08ba391c7118d83063e1bdc6b68c530f5e28146d784490fba1dcc39a8915030a060435f8c6b13ee) (q (ReplayFast.packedGroup 6 0x314c12c85ad001227dc43a8d33192a027404d8e471b5e04246b78e030d5a388c38189cb139e24c449a80d900e220bc3ab86a10f6637bc220843d0ef61ce43bc806107fa10345008d1d01c613b434f87c507760aec2e3874d000e23644c982f11a4e1a2c41a818d06ed01460658025111a391c19c8daf140a00240848a0305e635bc71187031396273c01a8931126a1a0c2b2850113fa31ac15a80d90e8601c44178c9518a624543d986a11bde11042d58a011a3a080c39c87c706c2053c3bc874d081a16bc26783bb04b21e8446f801500a20e6436e840a80a335bc2768d330b8e0f8c5018e031a4e1a2c27a830900a100fe19a8792804b009401aca050212280c17987030ce6026416f4025821211e4012403398fe32042a481e0804b27f401289d11406050c5004025804a301c39484c71a66281406581091ade1ab42768987082225cc60d825b0f1616b44fe8c95173224bc45b84ef11be0c3c2e383e301e200cc04d863b13a20df43ab403398d6032c0848a05192a042c22d8a030d5a388c341808513a234cc6b7829f08b636bc5018e031c8e0fdc01a8def18a6347469380330d16384c70a8d77075a247c39780ac806b0bcc11382250ead009650280090212280c17986dd0b8225244e88025140200fc0ad89fd01b2042c01a82250e8620bc15a89d30a6a10a421e8185122a06240f685810d7e228c34182db10f2033c4fb806101461f6404e8133027a06e410187b50d7600a62088168804b032c4e789cb13a2184c4a485c10dba2814004810914060bcc3b289630922127c20889fd01b2116c08583f700ca042c22d8a0305e611243a184bd0c760cd40c386830bea244c012802902ce05dc09b813d0cb2017406a82cb0bd6022414740658eee10a40f68315026a126c14680030f8e12e40e3862d0cc21074273886f039a02043dd863b040603441c680650f5100465008d1d0021032e50280cb08ee0422065c0cb021103fe34f86848197032c197409f93ee21d4480809f0b5103f64fb85b90b7e1dd42e886d113c1032e06583a30211032e07e80cb13ee00243a2896b01ea00ec08440fd821227f406589f70a36036420187790406002449980f590ea0eca065ca051402032a070c8750f75036614981448197074c084406394021d9c1c0836d00c502fe41f850d0f3e104a01dc293007502de7238e0309ea0a2434540af89c201ba056cd910baa280c424831903e2391c6f78747059e314c1ed88b30c2a12da054c5ef0f26078a017c9fd113e00bc02485f4814f07b4301409f93ee070c25085190a39025e177827f10ca273204ac545017d024e60d8907052a31fc640802111021b0422740918bde07740fa80810f9e228a01aca0b006a245406c408d8092010a01ac3eb088607ac18f80fd0069022e3b28743029e020635087bb04061b2a03cc8b709de237c03a8c53049101d62768d330fda25f47018a07077e37c47238d270d16015427a84f706ee1bdc6b6407189d6282a035c62106861a9a031c4ad0a5d00264e8800880bf0e84463405b8216100c22f808b01220cc41aa832d046a0c74092810b0bea01d407a806b06a1015e00585ad18a60a42023c729047a242a020c457088a09e40da40159a3a280469984ed124d0046693868a8013282c00a8009080606ec5024009940a282c5008015008e27f44fb8057140e251c085832f08b2100c00480110e2e211c3a185670c720acc3b283df07b21acc4ef8501061a0c2402d8885008225ac02f8a07110a01044b5881511aa0eca02fc3b3140623544d5847303da1d3a02dc1250f2e024410180ad0d8a08aa02bc015065a281450586391005011e00a8a0b08ee2812020c293028900f66298248806f1f0439987b88013274450280151416074c00a8a05141611dc3178449065e0f4c22c840313ea27dc2a086df1402008c4fe8639001227d42878863092e15841968937102a1864503891f01210026501843d024a206c13b86f90e0e002402f88390fad007639587f88033281c4cf812b0c02181200bc725090d005600c89d114160054502830b003a27445058019002e0054502830b12da27f423c82db12322114503401d840227f4152847905bd005600b80150c2627d40e789f6802f00644e88a0b002e080400e89fd140a0c2c152847905bd00764e88a0b002e116400c8201081e041c4fe80e50a36042c19c8335071a007400a8a07129217044fa89d11416116400c82011106280c4fb81ef0a82008c39884730e4628141858037054a244a01bc45d02de08040858275048a19dc031821309c201f413b85da803b2804502830b114a00dc10d847508a20254023815900920e94040816304ce029c0dc40178032274450589fd002e00744e88a0b003211e448c889d140d0076500847911e9005e4fe80150dba00644e88a0b13ea281418589f70a8211e400b89d1141627dc22e80150c9e280c44e8a0b140e110c18f87ae802f280410d84a70b0a0b94501828105f2143c25a8365002e17044a48885133e10e407483b8802f282c5038803030a061c40d821f04ee0124015889e802b00644fe801513a2282c22e80170a36041c100833500e2281200bc019002a27445058017140211e447a4017802e22745034017802a27f400c89d11416005c5018283140900564e88a0b002e280c00c803d002e280c15c8d831ade) (ReplayFast.packedGroup 6 0x178a003c00713a2282a003c479140a00c4004801b13a227f40038a0708b60c7c4fb851f0fba01c448c895d030a061c059803910ea25ac3a28415140203d4035876501d6135433c8481069e0144305869b0a1a1e143bf8486803711e40038a0713fa041401c8a01000e281c4fe801b020a00e468e8c070e52131c5028c5304b216b418f805b1c4632540728d33001213b402388df061e171c4e88daf073201d201cca0505ee1dcc033401b88f21b7400489f713fa001c50380e510ea34cc18f84d9140a116c0188daf12ba314c00d809b013a0d5464a85a7173217dc35d8e2300761444474818f0d261dcc4f28c1b04b20e7c5008d1d007208a402b8c2301b613b402f869f170a0eec4ba84c30b8e1a1432f8078803727f4502803f13fa001c50380e5140a1254004803113ee314c2d5831f12ba1b7443a8d3309b2116c6d7894d09da169c02a87dd00e210ec00d8d1d030a061c64a8039170a133c12c85ad0776171c35680511c46017c030820305421b1412e8c1b0f5a308c0748b9912ea0dbc261807880c321d4085831f08b619b43bc86cb083e103434f80d70d0a03a42dd81810afe01cc06980d105da018417d403f9402274401f40618ec206e417f405f8a3e143409687e309a1017636f833280ab28144e8803e80a30f742f286d2807727443818099013606944fe4031800e28143818a0713a21bdc501401f85762362003ca05000e007c11487030d01001e0048a05006227dc43a80cb021227f4003889d003e08a4028809d0ee21d144b588850e06272c495803b0f6a027c02e805501f101760658007113a280450289fd0e062744501814280ab16e40984031803e08a42328a050e060b7200fca05003e1c0c0188a0104361a02028ca01020a09c424c4031800e032c4b588ba803f042423c800712d60024084803b134a27da003c031140227f4004801f000e143c36f899f0b4a27dc28f854113a2014414b80aa80a32154102403f85ee00d611283c1122a0ad2018c0cb13fa0024084801f052602f400389f70a3e03e423385b900be261a00fc10908f227440048109000e007c2078031140227f450289f70a3e0144343803f0bea116c3ee8035021227f4502801f0d0e00fc2fa863b138101463b687e908ce16e40284035801200c45008007140a042400f89fd121202fc343803f0bea1c9c4a3840f133e015417e8669006a0ce4274835b0c62033202ac673003d00d633586e88063281400f821b0e061a0200fc007133e00240658109140a1c0c55389d1028a27f422d810b13ee147c43a801f1402251c3938765006225cc37c88210eaa225434782030e721534121838f0f0e037c4f08827103218c403883fe8063007c50084ed01961d944a38d1d001227dc43a80070a3e042450289fd192a042c22d8c6b1b5e1c0c0a289d1154e34cc26784f70d5a388c60d805718460eec46c85c70f161c5446f87ed12fa2e64018863b01020d843e3805d00be0ecc347820309660e3c60384bf01e2349c34580550b9e2804393845b1c8e267c62982ad0eb635e46c882471ada0fdc295899b0ad500c65c28a050e06032c55389d1028a27dc00f8b99140213b46998d1d001204244fe8c951836015c1dd85c7099e1ab461188d90f161c5446f87ed12fa1d940038727128e21d428f810b08b631ac6d78e4709ee267c7118c5318ba31cc01a8d270d1601542e7805d0e0202041b087c700be0ecc347820309660e3c60382ad0eb635e46c882471ada0bcc1fb882f0a560a1424d8031103d017e208893100a101765008727128e21d428f85a5133e16e42df85511056018c25680e70a1a146408a847f0a3901463938947133e220c02f895a803f00244fb8875000e147c0658109140a27f43818145139e272c553899f003e25cc37c805100ba026c04e863b022e0184114892b126a0e7410785b902fe12641388199085208240f6869d00fd018637c800910ea148c03e867512e627f4085810908b6208435082030e7220c440c89e103861de41c7892102be05740a88997034224542fa881b069a179c0ea8553036e1b64111814903da1c4c2cc405d93ee007c50282f70e06051439f86f912e6002443a80070a3e27f450287030212208435082030e720174030815f0ef20cdc03d835280c327f408580090212116c4e789cb132e069c03e834d0a46037c367887080bb0bdc48a83c080a321d43b288950d1e02042a68982803f2e64200800913ee21d40658109140a27f464a845b18d636bc4e88e470e0605144e789cb1a662e14267800709ee267c70186ad1c46306c61188d90f161c5446f801f001227dc43a80070a3e27f45028703028a032c55385a5133e04244a387270eca014404c809d0c7602043c787c10f9220ac12180fd041e2244347849908521b2c041825280a3042450289fd05ee1c0c4e88050803f347c32a805d0136027431d801f13fa27443818142803f35b41f18c5318ba31cc01a8d27053e34ec2e7817d1aee02c416c85f71b22091c6f7891506fa17e4450801f03da0634603883506921dc43d9405d85ee27f4028c2dd122a0b6201ac6ed072206fa012c3e30b9d001e01a8a0500a227dc04d80251406002443a89fd000e0ce4446800902121c0c4e589cf126224d406c875701161dec0308a00800f2e145028051173223a426380250672032c4468a0313fa)))) (q (q (ReplayFast.packedGroup 6 0x17e1808a0080ab0c3c04140519406267c21540479a660a5405c80bc807b384c70a86af123e07d201dc5a50925000e7098e150d5e039c48f80028067191432484fe803f007c0564029941627444ff401193fe263c0088a010052023401d83fb13ed00a64fa8a0113f600ec4ff808d002227e414989a913ed0046500803b09da34cc4fe80b5192a34742678c53019a0eec2e38029011a27d44fd89ff0dbe380c02389d100a2388c30e8973007a36bc44a8c07006608f432e80710021014605a832f13ea280406f89fb13fe27f401489d114a2281402883f71406205c224884680a31b7c50389470e8624dc36a40479c06280401d84ed1a66037c4fe80b5192a34742678c53019a0eec2e38a510052008404689ff13f627d44fc8c1b01420bc402389d113fd011e0238e231b5e00441fb865d00d2264a008c9f5140227ec01d89ff011a36bc71184ed1a66325468e84cf18a603341dd85c70052008417887ed12fa281c6f780bb0cba1abc6b7801501a21d7c2ee806b1c361ffc18c80d31aee00444c94047830a061c197804700a22812023c32f0dbe280450389470e8624dc36a403d8976253402f4029805202344fd89ff140200ec3b2896b01c627da014c9f5005227fc30e81cf13ed00ce2678c07073208f417880748053028c7118a01007613b46998c951a3a133c62980cd0776171c4fc8c1b0142096438a85370fda25f462e876513ea27fc0468e0313f61ab401980df13fe27f406d8a5101d600a44c783f68067280c6b6865d10c613dc00a8a071be236bc2e783bf0ebe1774019806b1c361ffc18c88cb1aee00441cc803d0c9e0362019c9d113fd00a64ff898f1402037c4fe80db18a627e460d89ff011a281c4a380eb13ea1ab44fd86df01d2061c5288765154e273c4e5803313f2042c500804702ee015419a8895122600a202ac6df140212ec02a85c10e861cd44f1864d023204bc33f81ed0606107412a86c3053500ce60384bf18d622cc500803b09da34cc64a8d1d099e314c06683bb0b8e27e460d80a104b21c5429b87ed12fa27fc0468a0701e635bc00a8def073200446bb80a31c4627ec6d7808b0eb602dc01987f881d727444ff40a393ea037c4ff89fb0dbe27f406d89f901d2042c528803b14021d9404689f90e7a080c201832f024a28040b089b509c208441b680a281d309dc3be881a81b727fc4e88a0a816b27fc4e88a0a81531d943e289610d4102364fb89fb13fe00244fc89f50dbe150437c881a809327e460d80ea807703fc23c803a808b27e404680a8807727d44ff89fb007618741ab89f68077041c07f831f01be27f40c2818713ea28044ff80fd140a27ec36f80b50a1e218c4fc840f021627dc01185410f36206c13b803b00de036c02480e9008a02a2079ca0113f6105c4fa86df0a1e218c39380f30201041e50080b5140e1c9c4fd899f01fa27fc20b89f50dbe143c43180f3102e02942034101933e071207fc8f313fd03f64fd89ff001227e44fa861d06ae27da05ac9ff131e27fc05a861d13ea27ec36f833313ed02d64fa8a0113fe27ec5028a0301fa1b7c06f89f70a8227f440d8277007706140c38a5113f2103c01d8049015217d42f781950d8e17cc0fe8a0703da26543a180b481fb27fc4e88a0a81b32e6c5c189f5097e130c06c8c0681f3360c15c868c80d70c8c4c7806a80db0efc03640eb8d5a2262045c0d30632380c2cf80d5117e0ae437b8def0115037e4ff80df13a2282a073ce1311ba0dd43fb40df81be11e44ff89d1100627f206fc9ff08f2037c4e889c113f9037e19c8a01140e27d44fd80df13fe1b7c23c8947097a1b5206fc9ff13a227f423c835f13fe11e44e889fd1006037a071c0230155037e4fe89ff13a211e406f83390569037e50089fb13fe27f407189f5140e2a9c23c80e712c627e422d84bd021627dc5008765140e251c4fa89fb13fe008c43a80df0b12135416040e78a8227da071ca07154e274423c80090e2e27e419c896281c311343fc40df940e280430382090e460b3205dca07133e02ea06dca03069e08244ae87208177280450389470eca27d436f8863082e1c9c33488550a1621ec25140458176105c4fa86df10c6143c3cd8023008a154206cc6b5095d035e2f789c081ab167c4e340d38572232a068c2b90b9d033e02588ae819b096403c4041970601044fa404b970625fc4fa404193ee2e643878140807f01040258873007d032e0c18d768007000c0fa40bf821e0d2a05ecd33037a0c5a058c9f9102627da056c4cf06d102ae43a80fe814703844fb408b8b9e1c643af8df50bc2381c70e808a812f388c04b409f8a020b82034cd330fda13b44be8a07077e37c4701807500d10226711832280db37bc355406b80d6027a034c9571a4e01a469d875f11921774036808881431ab44bd408b80e6022a04fc0670561007e356801e812f01cc70d808b81160ac2044c07306320224158408b8646019a044c39300cd021604083be80ff37d403f40839a66171c4bb865481031d1c2ef407f8e8e383203dcd8f0ba501e626385ac8017002c2d640739c8e1332035ce470779019e72383cc80cb025c502402f881e00ba031c10d13f10186016819e80bf03a4396405b93a227fa02ac1b11401011e375865880870284505403f8bd227da01dc04313f100e61d589fe8063051c14f401b847a) (ReplayFast.packedGroup 6 0x1dbc0188121104500ae0f583eb005a0a4c0324023800602cc28f806a803327d436f861d0665005e4ff8011000a005c4c78584802f27fc026800313ea27dc2a08058800b27fc4c78004802727d4254886a800b006400b89ff000a082c008801313fa27440828803030e087a00cc9ff000a27d44fb8623039e27e200bc9ff140600144fa89f70a8e0044009804d00322aec00b82810045006600289f513fe013450189f70a8e0044009802b0502008a00bca03140e267c0018885139e27d428786df0a2e156431f838b002e114c2c680190c02062c4ac87128057000c5038885139e27d4501850f0dbe145c2ac863f071610b42c68019107a1c4a014cc53019900164ff898f0052010c4fa800313fe1b7c4fb8541103601342408a0304ee030428f879500222814009821b13fa274428783d71006011401d85f508a600ac002802e80870044009802913ea27dc4ff8a03009a28144e8850f0dbe0d0c01d80230b120bf40214039803e1ab4078402993ea27fc0268a03140e21545018a07133e000c4fb851f082a27d42a089cf0a1e1b7c1a1820504ae00a438f88670a4e1574229834f069603bc07b80fb08aa085c204401393fe013450189f513ee1504001896b00b201c44fa89f70a82000c059851f10ea1b7c287896b0e8a014402c8415139e0d0c240881b0072272c00987b503ea1f2c0e087cd0396224c40288f880e301c414989a480e3000c4fa89f70a82016436f8a030a1e25ac3a2887500a2147c4e7839d0902206c01c89cb00261ed40fa87cb03361f34443406b93ea169442a820480b327dc1bd87ee80a303bc3da80fb017d00a64fa85411406143c36f8003133e01442ba8028802f280c4cf801680a727dc43a8062809b27fc00489f913ea187436f833313ed011e699808b011a25dc358402d888600c4016804d00e100c61438832803b229c0188d4902ae0072022c32b03f500f65038885003100ee0088a0504360f5c2a18022806334cc0654025940e37c4012402993ea0674426402580fe021403982b100ce02d41df4023940a086c0f940038052000c0088a0513f602e40e989f8804325cc0bc40038006008430e89fe804327ec4fa800306ae27da001c9f913f6008401484790005008600489fe80072e0c26789f513ee1c3c5cc801f0f161c5403c89f91836012c00189fb00d60c3c0148a07063e0efc6f88daf18d602f44fe8e030046280c6b684f70062314c020887513fe150436f8c95053216f440d80390df6004c01089f901ca27f2010c29f004200943af85dd00e60ac403380b50ffe0c6446588a702ca055c4ae881703e900c64e889fe804700a44fe845b00b60fda001c9f9000627ec00489fe800736bc5c18b9913ea27dc38789f918d6306c02580bd099e007c3c5871513fa00a470189ff0a82325446f880113f61b7c0578003030a061c074881b0072314c37d801300820a642de8023170627d44fb870f173232544fc8c6b1836012c05e802913fa000c6298041053227ec4ff86df0a82206c00986fb00720044502891505de00ec010803113ee21d44fe8029030e27d436f85410022147c287899f0b4a029440b82610aa20e74105841703a202442fa403188f227fc4fd8003007634cc5c184cf13ea27dc3878b99003e1e2c38a8c9511be27e46358c1b009602f401489fd18a6010414c8d6f006202bc22d8a0507ee37bc00882ef122a0b9443a88010b7a1b7c2a0881b002603a46d7810b1c0602ec3af8075007a030c2c485b10a42014c02c807d05160684220830d061206a41d34023940635b432e84f70a3e143c26080a51a3e301c09d86ad008a009414a8021008e21d42d2839d0482167c130855111961c6423c81d1063222fc01e831b011100864fb88751a6627d436f854111561ac43fc8d1f004211bc0118765015220241c04075810e17743fc807318fe320401082b10d82113c04b403b93fa00a406789f4800727fc4fa89fb0dbe27dc2a0800304ee206a001c02908f200a44fc899700fa27f4085845b13ea02bc4ff89fb0022028c5c184cf13ea27dc3878b99003e1e2c38a8c9511be27f44fc8c6b1836012c05e86ad037e00ec603829510ea00a44cb807d100216f405789fb13fe15046d78a050216116c701801105de0fdc2bd8def066e000c06b8d331156021c6b780950b4a2154102820b00ea013c06840a3940602542d28855040a082c15a85ef009e0342043c0a3029602ec3af85dd00e60ac403380b50ffe0c6406988a712ee090201dc02913f2265c03e89fb13fe27dc4fa803b13fa27e4008802908b62814057899705de15ec19b80868077280c04a8855007502be4e889fe810f034415189a1010d000e4fe89f90216384c0018373015d035e4fe89f90216116c022804f0ce5034615184a6819f1b7c0c2818701d2011205ec01f027102ee15c8024812f229c03380d30175010e41280428113178404b406d814624943468319063622ac4538d8b0e3222fc2f080730562019c05a806d011102ee3a480b4817327dc4fa89ff0c3a0d5a050c4cf014202b205bc2e711d208e2044ce1d011102d670d8088814734a43de40739c4601ca03dc3e300f502364be85ca811717242e5401b803613ba041c8b709dd00fe01f89f6805f00bc4fc4049898a012203ac0d7141501c648d8a0a80d7007c10c4041819e0102034c9d113fd)) (q (ReplayFast.packedGroup 6 0x225401384490079000e0038c951832000c46f801d000e02b438a40039b06002c0008d6d192a01942768d33002a000c2e685c700f5002e0038c1900ad000e00a8a051b0636bc4ff8065000200344e5800713f218743b289731ada13b40018d3313ee0064346831903e2002c1cc800f00ca00343b289ff000e27e430e897313ee22d4494801713fe001c4fc89f712e618746c180650eca272c00c800b0732301c5cc8c531c0627fc00389f9001a18741ab8b851b5e01940008d6d192a13b4699805f0045003e49e8963140e009438c8d8b114e1ac468e878d05ee1b342b282db0136088402389fc8017001c4fc800d12e627fc30e88b50df2137c50280650eca0f9c0a9800b0bce064c04e83b30026003a00ac9ff000e27e4006861d00ca1d944b980011ada005414f89f709be1be445a839907ce054c00585e70326027400983b2802301044ff400d80ca1d940068010803327fc003817913f21be40008a0300ca108c01688770d3d003600389f912e60cbc00c8a050002280c001800d00360b6c11a823300a627f200dc00713f227fc4fb86f909be118c00080650a021a541d987c113c20db42a5811b0322186c3ba814d1169006600389f913fe27dc37c84df0002280c02d8449003225cc30e894b02250066502832f0096000c28082db0c7227f2007c00713f2019406e89ff013a0004501871b0c121be426f89731396253440886c500561bcc01b8573006615a4031855e801b25744fe400b800e27e44ff86f90eea179a000c00113d227fa000c9bf000227fc00389f90c3a01945028055140e258c4b988950016000c17989fd008a09f44fb802f0a0221d404f82e5055607fc007400193fa001c4fc8973000e27e4502800313ee137c4ff86f9003211dc027804d13be1404291807d065e003402c800100a218e4022845b00ca0ecc101876304f60a9c292803a8033000c04e80348017281400589f9000e27ea005c00b00ba01240348005013226fc47b818513f9002e50189ff00d202744fd800513ee1be42f38399192a301c30e8357170a2e640038c19003212fc00d88df05ce002c18785bd09121b644e589cf1b5e019c6f78061007235bc14f876512e6227401f80291c0621d46c180f90572007c018406993f6001c4df8a0313fe187401c8061000a0bcc33985650a0200bc4b1404980ba26fc4ff861d007225cc024845880cf26fc501805480c326fc0304031863200c2030c05d1406281c22189fd008a0c7a02ec9e913fd00e603289fa80630b5c01c40238006001c011402193f218740104027804e00c200dc0ed003500360068a04801f0174007806080c70d84032405d8c760022018c031000500e63ff85dd00ba02d4031803880cb00c40014063801e019a008c011141500d6007803480bf003c036405d801e01ca012c00f0049016e007862e80b3003c3ab4055801e1bda029c00f068d014600789c0809f003c2b3404d801e21fa025c00f0fcd01260078896808f003c03b4045801e20ba021c9d1141501064e88a0a807b10dc007c9d113fd0036006800f046a171200bc8e311ca22f2009c501094d001e0038002802327444ff4007800e27fa004c9fb000727d400189f70a8227fa001c9ff0012004c001801100b1004e4fa829313ee000c008896b0012269449c8004802327fc4fa884f000a24ec008803d13f1004650289f50dbe004c0088005137e087414989f7002e0be428082e4807b27d402e89f6802727fc01e8013008a27e2009c9f50dbe0104021803d140a031c0628005127224b4501801107c20874004800303ca281c32e899f058e27dc2a0851f0026029c411403d800a004410e89bf000624b40218a03007a010419282af127627e44fa89ff0dbe0ccc4fb4045801227d44fb854109a5010e00280410c3e004200bc00913ea032400b4041941627444ff403b8e72014a01aca0508ee1a0c31c8556806327f401886ff141500c64ff80071402281417b8031006a26fc4e8804107820b9404d863b0a0225743ab805f061627e44fb86f90c3a25cc26f802900c624ac49a8198806b280450282f7013a00ec4df8034808324540478337056900ee4e889fe807326fc1584031940628044ff89bf13a2050a017c9f713f225cc30e89351122223c3ba8028805b27e4211865309ad00ae3aa84330a9d00a64fc89f70df202c2013c12d0155008e635802313fa30644fc80e10949006e041801b12d219444784023983224bc0a089430091007e6998957008d002e3d1800a803b02843d14019816e1e8a004c01913f600244ff4019800a24ec4fb89f5039e27e2002c00513f5005e06182e8800b27fc00289d1141500164ff898f002e00142c28010802f013400b89fd000a27fc4fb8069005a27fc55389ff009a27f44fb8023000622144b58987002e2814002801105de36bc4fa805b005634cc64a8b83099e2e644fa89f70e1e007c48588df13fe013400c8c1b009600e44ab802900aa000c442896b130e347c35889fd004635bc3ef80bb1bde1d7c4e5805b084a1ab42a089cf18d61b7c085845b18a6010400e80d30632020403982b100ce02d403f80d50126301c2e0894911f6123c40d8277009e00bc1c185ef004e01ba017c7350e86140c29a810311ae1412016ca0700220fac0f58875000602cc3a2896b140a0bbc4fa829300ca1ecc3a983b304a2) (q (ReplayFast.packedGroup 2 0x1be421089bf0222000c12f8468801711dc00489fb0d660002002c00513f2001c4fd400593f6281400089fd12da00140058231045a281c4df8046800b27ec0028000801721144ff4005800a26fc3404003940a0c2c16d4001937e27dc008800313fe001c4fc861d00ca1d944b9800109be008407a882908b2) (ReplayFast.packedGroup 0 0x27fc0218a0513fe002400589fb000e019400089f9000a25cc30e889513ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004008000004400000000000000000080008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004008000004400000000000000000080008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004008000004400000000000000000080008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 103, 178, 182, 207, 218, 235, 251] 0x800080004008000004400000000000000000080008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
