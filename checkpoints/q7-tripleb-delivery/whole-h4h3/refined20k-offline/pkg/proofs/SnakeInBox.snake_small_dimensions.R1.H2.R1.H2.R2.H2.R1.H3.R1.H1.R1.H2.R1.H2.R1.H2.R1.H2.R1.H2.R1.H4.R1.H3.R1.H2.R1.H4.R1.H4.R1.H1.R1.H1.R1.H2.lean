import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x610a212422843084)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345688d)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19a2744688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x106605262)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12a824)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11de34270)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcb58f240)) (leaf 0x16a29451825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xde13c1780f)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x130830)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61cc29833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c678c7)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1368bc)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12581a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xba16c2684b)) (.fork (leaf 0x14224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1338b6)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12c8a8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xbc5712e0)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x125643484)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x18620c21803)) (.fork (leaf 0x2022043f879) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1e61d439863) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe25bd24e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x110197) (leaf 0x63e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xda1ac3284d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x13e2444788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10960b414)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11b806)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d61b435863) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1422741081d)) (.fork (leaf 0x13623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf21d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1378be)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdcdb2362)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf75e725a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc05792f0)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11f88e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfcdf225c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021c434831) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44e88d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x132834)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeddd4254)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb5563234)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11fe38270)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433829) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee15c1b817)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c678cb)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x117e2826c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x85)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf55e3258)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11d80a)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x19222424809)) (.fork (leaf 0x14622c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xff5f73ec)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e61ec39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe3dc024e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e22442)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe15c27847)) (.fork (leaf 0x19e27c4780f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb956b236)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a844)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd159b244)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x13a2444688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1318b2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xea1cc32855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb155b2b4)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11be3026e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e440879)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10fe18268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf95eb25a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce19c31847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc4d82302)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43a83d) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfbdf03de)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021c437851) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1622b41882d)) (.fork (leaf 0x19a2744888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x107607262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xecdd2254)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb4561234)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11ee36270)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xd219c32829) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x121812)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x101dfc260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c668cb)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11762726c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10ce12266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43a839) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf45e1258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbd5732e4)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x126645274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc8589310)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1322240c809)) (.fork (leaf 0x20220438861) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1b43582d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xda19426845)) (.fork (leaf 0x19e27c4888f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x109e0c416)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xee1cc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15626c45883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1d439865) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11ae2e26e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdd5b3364)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2744c895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134838)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5a034)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf85e925a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc157b2f4)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc6d8623e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3783f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12f82e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b435865) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x108e0a264)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xee5d53a8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6565234)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xce595242)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x102dfe3fa)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba36c6a8d3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x118e2a26c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdc5b1360)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x87)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d82a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbf57723a)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xca58d240)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14624c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xffdf83ee)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61ec39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe45c124e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba354668c5)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x115623444)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b42682d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee19c2b847)) (.fork (leaf 0x11018f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ae0e41a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x110a1f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf25dd256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd1d9c336)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x620bc1682b)) (.fork (leaf 0x19a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x105e04262)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfa1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeadce252)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb255d2b8)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x138840)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x79072)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12c651278)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xce18c23827) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc4581300)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021f43d875) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfbdf025c)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c43786d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611421803) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19a2b44688b) (leaf 0x151872))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf21dc39857) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12a8a4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11a804)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11e635270)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xd219c32849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcbd9031e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x420740c815)) (.fork (leaf 0x13224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1308b0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a233c668cb)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x116e2626c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1942682d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12589a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x1a224447889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10c611266)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1021e43a859) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf3de0258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbcd722e2)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc7d8830e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12222408809)) (.fork (leaf 0x2022043c871) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfedf625e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1e61d439833) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe2dbe24e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee39c5b8a7)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xda1ac3282d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xba15426845)) (.fork (leaf 0x19e2444788b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x109e0c264)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb7d68236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122814)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x15623c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x103e00260)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21d439855) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3ac738e3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11a62d26e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc32863)) (.fork (leaf 0x16a25449815) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10e615428)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf7de825a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc0d7a2f2)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc658523e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfcdf23e2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2744680d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1328b4)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xee5d5254)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb5d64234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x139842)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21a433829) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcdd94242)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x102dfe260)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de3ac678cb)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3582f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdc5b124a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de4258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x11d88a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf825e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe3dc037e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11562326a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xde19c27847)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ae0e264)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb9d6c236)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13a8c4)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd1d9c244)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c1b827)) (.fork (leaf 0x15a2444688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d432855) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c63126e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2744a815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619268)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x72064)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce19c31827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021c437831) (leaf 0x145e84506))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10760740c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf21dc33857) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb4d62234)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11f637270)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x121892)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac668cb)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762744c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdbdb024a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb215c2a853)) (.fork (leaf 0x1a228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf4de2258)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xbdd742e6)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x120810)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15222414809)) (.fork (leaf 0x12622c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xff5f725e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1722dc5a8b3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x114e2226a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xea1942a845)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1101f7)) (.fork (leaf 0xfe1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea19431825) (leaf 0x12363f272)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd0d9a244)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x131832)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1d439855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb0d5a2b2)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b62f26e)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12681c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c440871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1348b8)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e80c)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc758723e)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14620c11803)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12f8ae)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12789e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1b435865) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10f18d) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10960b264)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeedd63aa)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6d66234)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 7 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61b435863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x15623445883) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1035ff260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6b8d3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13783e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x20238440861)) (.fork (leaf 0x1aa2744a893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d8aa)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21a433865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcad8e240)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x18624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61cc31833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128820)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13683c)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd9dac248)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x12223c46889) (leaf 0x154878))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x133836)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12c828)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xbbd702de)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643274)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd259d338)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15a2744688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1388c0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2102202402803004)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfb5ef25c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f2fc)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12ce52278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1684296c8210fdd14ae3c6878f121114a62e9898b0ba1149e45d88c312110fbe1f6895707dd14963bf89a30ef9148e20b895d083114863e0881b0fe9147e3e4823a8a3b1cbc433451b8e6e219a274c27909d1146625388fc8a2f1cac38587688a2b0a3c14482388a2708fc24187150f09144647d83e907e20254211823c8a1b23cc082847302e5116614c84588a1723dc46586a28a130414208450591662292281c0ef09c5139e123861f0c8a1862272c2191296084a259c4b30dfd138e1a58347047905de0bb88f289bf22c443e88e089a7002444588c111c9130647e88af1172121a259c6bf093b1af4241449b8dc21b9c48444998f0226843c24489916622d418e4487915223f2242c83b107a08ea241c7910f1608fa23bc5470f221db2235c3b5095d11962eb88ee88bf176c4774459852608e2224c4d109a61aa221ec4d509450c462518311061e08e20e3c8f7039624ec0e3443986060bfc11c443791de0e4421ac07f018d10be16c82df047910b66c08d9085e30bc45eb440f85e22f52204c2f117a5101e1788bd0880b0bc45e7427d84fa2baa200c27d15d10fe613e8ae687eb09f457243f384fa2b8a14dc29b15b90f9614d8ada87bf0a6c56c43bb85362b5a1d7c29b15a90ad615a8abe875b0ad455e43ab856a2aea1d4c2b515710e6615a8ab68727002c557438d85b629721c4c2db14b50e1e16d8a5887030b6c52b4379856628ea15cc2b914550d7615c8a2885770aec50e42eb8576286a142ca0d05d60a144ff435185d627ea1a7c8e90e1d0cd6476858e862f1fb44d487f086271f0440d87ea861b16dc3694307861a08e2179c2450ae21edc2b442f1979600045e642ef8d5e1ac435986b5047e1ea43d5890882e705cc47942dd907e210411d42bd946628d415bc57b11e902362c6808d11ed0ad6559824715690a6e5688ad3020f041c4794283958224d4561428195da2bbc13fc13911e509f656f825915c105565508a9f14ee24c453c400b80162a3454e400b85de055416d8a5f0582294415e8a41057228c4140827f05060a6c15a827d0016363c6c689c08017002c4e7427d84fa277215ac2b513cd0a6e14d89f485070a0c502427f84fe2852140c2b71445055616d82c105660ae415d8a7314ea298c52e8a4d149e291451e8a2b143a0b74142828113fa27fc4fc89ed02aa27aa16eca0d05ba2822177c2db05820acc5448a8b14ee29e41768a6f14ba293c51d8a33124e28d2176ca7914ee29844968a6285d70bac4f4824313d50bae14089ec85bb17ac47842db94a6092452a42c185660af451f42b385820b6c15982850502283c5088a0913fa27fc4fc89ed029227aa16dc2bb143d0b0615c8a2c857b0af415d82b714410af615c8a2e8577285c0018a18857328941228a26856f09fc1598a1284ff0a0c13f8a0285070a6c14189f285370ad414d89e4856b0ad415b8d8d1b1626fa15bc00b13990ad613e89da856709fc1428a0084ff0a0c13f89f085070a6c14189e285370a6c1598d8b1b1226f2159c00b13950a6e13e89d8850b09fc14089ee84ff0a0c13f89e085070a0c1428d891b0e26ea142c00b13910a0e13e89d6850309fc4ef8281050636146c189b68507002c4e2428184fa274a13fc27f0502361c6c289b88503002c4e3427f93aa09f647589d08017239c4e14009801225f4005427b801225ec0054279801225e40054277801225dc005425f801225bc0054007801225440054005800a24640034259800a245c0034249800a24540034003800a244c00340018002244400142478002243c00142458002243400142438002242c001423f91da23a4482423d91d6239c481423b91d223b4480423991ce23ac47f423791be002a105c88f001507fe446800a83fb20bc00541f18e52001a0f6c727000d07ae392800683c71bec00541dd8c7e001a0eac63d000d073e31d8006839b185c00141bd8b2e001a0dbc595000d06662c98006832f159c00341958ac6001a0c7c561000d05b6299800282d714c400141698a5e000a0aac52d0005052629580028283001c2938004827f001c2918004827b000c29080008277000c28f80008267000c28e80008233000c28d8000822f000c28c8000822b000c28b80008227002428a800a82230024289800a821f0024288800a821b142c004410b8a060022084c4e3001103f6243800881ef120c00440f5875a0022074c28500090396140800481c709f400240c384ee001205ec249000102be123800081430914000409f8486000204ec2390011026e08c80048133045c0024097822a001204ac1130009024e087800481230434002408f82160012042c109000901f6072800080ef038c000407581420012039c09f000901c604e800480df026c002406d81320012035c097000901a604a800480cf024c002406381220012030c08f0009017e03b800080bb01bc000405b80d6000202cc0630009015e030800480ab017c002405380b60012028c0590009011e02b800480630154002402f80a60012016c051000900ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12ac4b684a690a323f4256894b094d0fbe1f788fa81470924051484b895623f2251c4a311f9211e25688fc8d571aac47b46a78d4e23da34ac69511e91a4e34988f4908b1a6447a46a98d5223da352c6a511ed207e00087068a0f09ec28340cb819623ba2e9c5d311dd17562ea88ee89a7207c269483d8002092a19ac08d066920ce1f488fa9063091c07343b184be0ec2417c24500f1031606288ee819f033c47740c7818e23ba064c0c911dd033606688ee8067090c019417982f223ca143c005050d122e1f888fa87cf0f9c47d43ed87da23ea1f5c3eb11f509de13b848a82eb05d4479406580060192412c2470c3107160e288f68483001c12041c9839223da407c27b11c11ff645488fc8fe3002447247db914623f2348c69111e91f6645588fc8bff229c47e45fd914a23f2252c4a511f917ee2fd88f08ad309142b445f98bfe23c22fac5f511e1143e2fe88f0875717e447843878012143a15dc3ab070e2aa4555815511e22a345498a7d05761f5e53085bb14c50e1e5468386853f0a7c15282388f9f136c08282da8f9b23bc36c857908c91ee63f589a50fe10c9e17a84e3064d1ece1e082388f63002427b850e8f5721a44d388628e531ca45054387870e2a5a2c7c58f1aa91ea62c78d52857b0af451b46fd8dfa291a29bc86310ce18ac3ae853688f723d4359869488db11ec236890685c330f41708c3e8f472dd435b8b768c4723d435886230d311e8640e88f08f3f001411e479d976208cc5d7479b97062e145ba8b7716d225345b04799987a1e4c61f46a38d4623da3bfc27308351de608284188eef097418e477391ee136c04481c28ecf23dc0e481c30832019c33245598ab223c23a8c2f506f60c9236ec4830dba08fa0bdc17b11e51d3e45888af121115ce2b9856d11de0dfc063474791f622d412e83e88afb15e42be88ef019e2474065473f91f6097425c83e88e67136c0e1450b91ee162c28546f988f2048c22546898a861da22efc6450c9608ea119c23311ee1be447845c1844208421c9c22104220e260d481a704710de601b815a85db1934327823a85b711fc34442c1848614da15ac07d017a08e2159c8f70c621ac4353429b8f6e1ecc11d428386920d14483427d8fde26b43f5400b85061ccc13e829b05722b3c15a838906f2002c15982c105b62abc55882ed0726298c5308aa1153e28cc51a80b50b8223ba1c9ca3b149e0e4c5318aa1148a177c478439394ba292c52d8a71150a2a3454c437986f229ac1c9815515010e261c9815507122a1454d800b15611cce1408af885072c2c584873305062bea399c2b915960f9420083ad85022bda15cc3ad0e660e1c54d82b907122a1a399caad070e2a3454b438785722a0c54082ed05770a1453342b9850a0de45364285870e1ccc39f82b905761ca4142473f857a28e2399c6fd14911ca64788a070ab22822393cbbd000e2efa392cbf7000a2fe2391cc050e9a301a38fc8f1197e20b4660470f9a4a21e4693458f8b1e23ea386cd7104f635ca1c6cd79001235ea1c4c37914e20e3437e82c114990de61c4870d057a0de2386c6fd14950af65198a35057a020c477470997d609d45f441c3838623da382c51f04761cf43f5470381f606040bd470191fa14ec37fc51f11451bf6521808d14891bee61b8c4b189a30f461f8c3112ca30a22c6c54910121632370c26d053e092a36ec70d0ee11b2e35986b109051afe00082910d7d1b163cf89088d831df43c385550d4208fc3cb89088d431e5435046bf84a6092a35ec86913562192356c69711e91a863cd823e8a7f167429f85368adf1ef42b785688b37166c2ce823a8bef23dc47885810bee066435441cf91ea07540e786928d3b1a7435f852a8d3b1b0436284828d37022411e430786120c1a0e5c1cb11ed12a625488fc8d1f23f4463883511451a2613984108d0f181411f4683807e03222ecc5d911dd19ce39f87450475199e47d8453077e0fa2332c423084a08f2330c0a5015208e232fc2110436253c369465d89720ef4257465b81de0fba321c8fb084a03bc1f64641823e139231fc26b084618f620d89390829165e17c85968c771f2c2de87ea8a3f1f2c28f46398e6608ea31bc5a10fed18d639a883f10c918be49b81788a73221c29c462b907220dc11d4629964e2cf2313c6070c121722312c8210fed18762c086a88c2f260c2ff45c7876a171a2a6c8bd0a99173640485cc8c2b23cc0be893902ed184e69c82771a75174640485d08c03251c1084535845e14d22f5cc8d069a323a2f4cd051a0e2144429823e811b023447845e598c231d22edcccb04be33322e5cd5b0b95175e35688f68ba31cb429745cd8b5a1cb43f7457b8af635922e5c57b1ac5172646088b91211171e25c84ac84c3098447d45c38eee1dcc3b545a591821bd447245998b3615a22cbc4b9094d165619089570645164e479847902ed109e68284271a0d163e6a784bf1aa116363b489a30ecd15ee6af82791ac1159e39987c90e121c1a2b2c8090b4220942a74563901214ba2b0c8f302fa24e40bb455f8a022024396852e8a7321dc39785388abb1d3c3ab87808ab71a24343823a8aa71214451454f8e6e1fba299c7c70a65153646289088a771a14341823a8a5314a44774539906a21aa29ac19f041d14ce3e2823a82fb05f4479453191ee1ab44cd86a48a5f)) (q (ReplayFast.packedGroup 6 0x1aaa4d3c5450c0a17624d2c4530df1268e2c3856888d311a422549a1843e08b4272496f893225ba4b0c96111ed02ae25184d511ed029e05380ab0471267e26784dd0fb5264e31886aa931f20fc16e82ed0581262e0cf84e0930f02342fa497d910225ee437886a92a723bc01e80dd01911aee25c895282c7057449981628d73096c1a3832481c3120c35d86b881bf038406f890692f315041604129825208e24bbc5430581210e1dc83b704710f4642183d111f925be08284db0f9e1e143c08275090210424b6c23f09061c5c3c349698dae258e32486d292c3160435985d78bae264c354495f897e12e42ff44e1815a245a0c8c4d509c21f6a0c5c18b0322138a248c49112a5255615b88ee839723dc0e48929039518be479862f02ed254e25f85fc8f670efc3d94951925a247c0408594929f02342c3833a9287094441e4941806e02ac0908032927f09c441e45c78b8e23f249dc0ef02c124e6369819f0de623da49bc8fd09aa128c49ac1a5034608e2498c255107924b60c0818509c5249e07f883092470f3c1e6823882b3056449e815a923f06040c2823c923b192443b86bc92330f1425c84ae8eef12fc47d843906f61dda48bc22f0442047c10d44bf897e23ea48ac5af0ad1244e15382a90471244633788f48d7314ac35c8482921f1d2c3f5490d8bd6326a26fc421098e106a13dc80704f61b9c26f490b91de033c49280c8920b23bc06b89038102032a310cd090c4124066738cfa91ff339c67b440799b632dc20348dd9926328a452cc69190522466348c7c911f310c62c488d983230b2393cc1918651c8e393872290fb2dec5c7487b96f62e52434c3f316c920b65a78b648f3b2d3c5b543af875e2cf2140c28116311ca657f8b188e4b0a04589470f95fe2c4a386c70911223292384c6fd111e325237ec6c5111a31fa362c6c510fa31aa362c40510f6316a202c3bb0f3a31121ddc35d0e4a30ba1aec6c506ba0eec2028be08d8b1c2460d435d8d8a0d744348ba68d8b1b044168b908d83184c3948b7c8c270fcc3878b6687e70fcc3868b5087e70ebc37e8b3e875f0e641f98b2887330a041d78b1485030e641408b0080f30914052807f033a01e22c8c8dd0b210a1614288a485d70a1454982eb0d8a2a9a1ccc28507321b0454a458f8c26163a450c6131141225e44b88a091f3340c68a48ed9a06344a475cd011a2523a66708cf291cf338467848e5995e103a471cc8b193d23866448c9e91bf318463b48db98c631d246ccc39189d235e61d8c4e91ab30ec62848cd87f23092178cb9b05e123065ce82f0917f2dcc5c348b996e22e1a45acb73171122ae5a28b5a91532d1c5ae400b80162cd2453c00b166522965498398850b22941428a68914b299453f438d9ad20e32200cd6707190f966b48d6c875b359c6b642b985722c721a8c2b91635002e15c800b163d0aee1a88b02857322941d6840107ca0aec15c8acc914b0d4458348a386a22c121c6cd6b071915ee6ae857a8b1f35342c748a19a96163a3d4cd490f51226e6a387a88c27348c30948979a42184a350cd1f0d41224e68e86a08c43346c310471f9a321882207ccbd081d102665d84088bb732e42ed871f1989176e2ed8cd091233244447cc7b111b319c43ecc5710f731043cecc2b0e4b1c2460b43f997ce0fe21facbe507e90f7e5f183de8e472f7c1dd4709880a1c8c3928bdd0e122fb2392c72517f51c8e3918c0885e32eb417843a997560ea21c0cba907011c9e5d2835c880b21a4202872717461e745d947278e4e2f02434cb8d105b2de4394cb630e1f2d34386cb3b0dfb2c941f9cb11075f0a0457e4399954a0baa140c6c505020fcc1d78ac515460e62140c28115e11b1654886c194ca29ea15ec9f9057910b64fb82bc871b10b41c6870d1aed0e361c68d7e885b10b4360870d1ae91b061c68d7c8c27184c69b870f1a59184e3098d408d431a8469a870f1a551a863098d3e8c431884699870f1a5118863098d3c881f103c38f8cc8881f176c66a440988121c7c66344098bb6334a203c4070e3e330a203c5db199d0fe61fc84070e122fd2203c72518050fe63918c1087eb0fd41fc870917e50fe63928c0087eb1c8c60743df87be0fd43848bf087eb1c945ff43df8e4630321ddc3bb07be1c245f743df8e4a2ff21ddc72318150bc617883bb0f3a2eea1ddc72717910ea620783a90f3a2ee21d4c727178d0e0620483810f3a2eda1c0c72717890d76203835d0f3a2ed21aec72717850d461a883f905762b241ef435185022bd2175c2eb07ea0eec1d48ac685d70a0457942bd87021bf415e835d05d60d443944619905a23c21f4c0a111f6091c04f80bd07d2104431081070c3114fe35786b30d6a1ac43608717047e15543c086a10d8912ce2ef86730476155c29f4007800e1b54259431191fa133c188470780021cf438e87068eff21dc28e43f191f622d412e83f08dc3133c3bf459780021b82073c247077203b4073456f848a15ba256c8fd05f212e42cb894b0959216e2cb88fc90b3090c29f465b91f6109432d424b8002094c1db824a90a7091403f82fb00f1169612381310202039a2b3c0010acd16661228598801300242d24699867a257419f469780c601cc19d42158fda263c3fa42118422250410a44ab91ea1a644c386968237096421280fb030203bc08d44a791fa) (q (ReplayFast.packedGroup 6 0xcea18fc325124a0c7a560c25b047925564aa825d11f525561c883248d471bcc35140838106255255fc681119222b255ec10108211c163a18704957716b440487ec957321dc4364ab780a600b40bc4ab590161ffc18e4ab384661aaa04ec09d0505159e38985669563057c078c0f111f52abe62387988ce316c44d141a18ce2068447b446991921f6a035c0c700d60322226c44d08d110f647e819f08792ab617a80ad074228e2343c6030d0d2aae2448aa984ba23ea049c15b01260572553c8f1075626242874aa590121fba551c2f704e2250a54ec0e904792a6e3a089fe9533022c4294a5799ea23ac44b857b19fa343c449889b0b96295a54bc12b02b5154e47e88c90aa52a561bf83970fea1cb2549ca8d02a92a462d986471517155c4bb431b8636259c18e49ff904216dc3f549c391e603ec0c081789383096411f472b84c21cac40f42bb938a2c3c4798afb13f20aec58b8b2a885b10b44e148e593822392203c9ff1382101a310c42d0c411c7e216871e8bb727042ed48a3938a228a391c9d90e450d764e289d9057a0d7461943df93b20f7a1fac9d907e923364ec88cc86a327141a84a89938a0aea140c2bd138a0a0215cc9c505711b1615e89d9138a1b1463e43bb938a276415e83ba90d3271415e88688c27271415e86128dfb0af44ec89c50df9101615e89c513b2101462c4725857a271439246c1857a27143608b8e875f271415e83ae8733271415e839882ab271415e815487e7271415e83f316d522ae00588aa9153002c4544897885a225a2c7c42d0b1d228621688a08d4310b43504893885a224a474c9ff11d1239e4ff88e688132704204440f938232c42074a8793fe3372542c9ff19bd2046408880e950716c43e587ea950308e41838271066d29fe09881350471072608281c894fb085c49782188d8f1e6c5a48b528d871b1c361823e94f7033448d80ca8f7b1eec3de823a94eb0bd4271859494e70a4414b823894e323f434088cb0fb529be34088f6865f0dfc2ca432d865a0cbc0e14a6d9542182c54f4a0398ca17ac5014a6b91ee136c08281c494d304dc533c22f042d29963a18a6390361fda530c7ff0fd9297e479822f14bb04140bd49978cde19dc47b81a1045e0862352c57b1136172c52b467f8d4a265c35142858de619fc1424a5b85da218a395c72b0e6208ea338c67111e9272643b89c88b031acc2c086a694b30e8417a8336914f16ec2d0890a80172714453800b13f22c32005c351001527fe66b83d119b1271647d8ac101e22b0a216c9c511e50af615e89ff11de152c21649c1996a32cc4e0881311dd295e6b7838c94ab16c42c2856894a723f44648835090d2946096847188e2112a527c8ef0152088401b80c6949b04ac516404b809600d401945c791fa133c2e34481890211cc4334a4b87160e544834a49826e04e4432493b830224ea523c80b06fe0852522c9fb0d7208f2521c08d0b160cea520c8c9106a22b251fc619103a0d0251ec48108e621aa51dc82111e128e61bf8374946f09cc1d08340946b23c4519c5b10b6a08ea518c23b0c5618cc27349ad935a23da517c8fd0f82269a516c037006528ae405837f0fe5063e2fd818f0be9269e47e88cb0bfd181646584dd0681151647786050a8a269c4c2c9850ba926e647b8581137128a630386091211269e4d388ee856f0adc2bc8594944f00d4024803282e311cc225416f82e205bc20c45998b0a1662512c8ef0dca15242944a2390f21daa510c8f3020a1e143c38559090205ca371c6e30dd214aa50fc25504dd07ae3b581eb0ed12876479804f11e611fc082813502e5077634881dd0d2909be137883c807700ec01949a991ea23dc0e789a894371994291407b810e01ea50cc4b1095d0266208841904d6026411e4a1791ee23244c9498193021dc250ac4d1095d284e2268906939b08bc4e6432b865a0cac31e4a11884e343a507ccf91a15283607d84250a45282e21084c70839282621084bb09d115de47a86b30aee1872503c4bd0a0d2816273823a940731b44c8cc81192d187647a869313221a52175c8f709061b2c30e42858b0a1a8a0aac28502aa0baa500c081123d27fe216804505791a5e08f89f680a3032c063869700a208f24fec0cb00a2031a4fdc081069616524fccb2103122c8a1aacc8d06aa323a4fbc23d123e00f40b149f58842122a4adc41512b610624f9c3ad080127c626e84cf0bfd27be5a58b528c37177c30d49e5907e27924f6c0d9047927ae022816283ab1aa40ea86a293d321dc43249e784e210424f2c70b103d278e24088f293c30a8c14e823893bf066c0ce823893bb15543c049db8442047c10949d997b209845ed49c199660e5c65a44218842270235ac887020a120420880a1047200ac0148172843f089410f89068c37186c41246af8d5e1ad24c0c9810edd264e47b86b11325275e0418579018d27565508a9f01ae037411e49d384e218f24e8c23508fa0e1a35ac6b51211273e6428c9a80f701ec41749cd826e083a4e5c04f12811c56241823f0e2a1e1a4e4c5df10c9271e6768cfd1a1d271669784811a61270e44b88930af6226c1d685cb0801270620f8906937f1acc11f49bd846a241a4ddc2a3053a0e224cec76b133a1db24dcc6b30d5126de20f846f083126b635985830d5126ae2b685688a7b14f416049a98d62) (ReplayFast.packedGroup 6 0x1f522adc6eb07421c0a29dc53b0ab62e3447b4a97924609cc55e49c1806e2a5a3eec3530fba27025dac4db13e214ec47b476f808a010c3b7451191f608f412d851080af015c5c44ac19582138c11e8665050d2ece30c878097630e045bf8b92965f0bdc11c49d9812e08f24e2ca3315d90cde19b896706711f663ec87da8e7f23ec1da873e88f711ec597470981da20ca2edc31d00de0c92081c10301cd0af65a385db138a276415e870919510e065a3838087f32d1c1fc4723968e1c8a1d4cb47075123065a388c085e32d1c17843bb968e0eea202cb4708092ebe0568b288fb326643ec4ae98b422ba25d6c23d09c6095c1914bab8b4220243fb4ba991f608e40768ba4974f136c044833a9383270411e4ba591f6210c33283ee9747020c2b4867d11e92e8617b8b9f84c620f25cec80b0e8214bc1c888ee973720d45cac88710d52e46228844a971f15640278a3b0f012e36117820e94030c9419082571401024613986e10122104225bc4b70a0d29a627e8a68971323bc01e890a92b31f044ac4b87820a10725c2c5570e5a20845944b7d8ab205ca034c34100d20cda46dc4cf09ba1ff2381c37b05ea0dd237dc51f048e1eca216cc1d186e1bec46a8c5f11b631c44708c8511ca326c4758b030e0610b218bc2f505fa0c5a282c8fd0f6a1412559c59f0db21b4a4f7cb830f361e8c4f744ab91ea1b2c25546dd84261804559454789061b742a3899c94d329a449589cc96f72e045a4882c96f323d42b8867d0d21025604a848a96e708ac3484ac9820a2b225b2c74b16c92dc639b87ff042919ee33d867d04752d8e5b1882494c31cdc5304b6b90f21cdc4324b678cde2902290c7410a412d962da894c96c7041c31988f308fe10425adc83510c52d4617e87da969f12fc25c87fc969b23cc11781370a192d1e5d0822b173d0ae615c8b0f162d16a662a82fd18a5169e2d4897885e7169c179460d8c1a183c11f448d897e12343fe443591de08e4053843484cb099441e4b3f89a214222d7c5af0b6608ea59ec1870306241a59dc86b132a218a59ac8f5116619bc30e4b3385b611fc1398971082520c61c48af710612c3657d872916562cb44fc8b0d0e1d2cc605682210c03180410948d191a21fc2597c1dd047d154e000813b0712277c47e855311ed2ca62dd851f0fd52c9e379859f0bf52c96119822f0d51258e379859f12c52c7e17686f310b3167c3694193823221620c6c18d0326138a4a6c7c1103a1faa42cc5df10b122fe30c881d09c61a6245ac8bf116a2dd45bb8b6d16c225345af4b1d85fa0bd43dc4a878ffe1ed43fb4a858e9621924cdc8fd0bfa266c3ec48e98b5e16cc16e48e791e22a343eb81548a1f065c0ca850e80a723ec1f6816102b6014c332440f881e23a21efc40f11cd0e061c083de86a30d4459742b985722cc2474ca8511d11c365428cee880f176c6498ca887f3101c4ec82bd138a1c321fac3f513b20fe4613493987ea308a45bc3f51841176e2ed8a86881332b420446eb816222da2d1c5a311e116ee2dd88f0845723d4375822b11dd16e62dc88f08cf319e432486d712712b5609e883f0e551ece14f82390f662b5250fc6770c921b5c186477791661dda17fc29d05fe287a4aac4bf12a92b3625f8acc8b03160447b4b1b876e287a095c6d90dd604ac10949e58e6a279258cc59f0dde181c1d5498b89fe262a055c67711fa19e433480aa962b19dc47a4aa3876e09c4498477989a21de2518c13d146109461e6825087930a4c1e48aa28ce31f0c33843bf877e0bdc12a8596949b02a45264285850a23da48ac3b7061209c435f46758cea15fc2b58914869f09841a7472991461ca2589c2330de61392481c90311dd28de17a8a368cff19fc47b4b118e961d2411d4b0b918e1f62584c87703d52c1e45985fe960b232c2ff43cb87920f2c11c4a138cee17f24faca1313e92c0e65584089603013c01949a791fa1ebc459866f134d2bf63d78afc95ff210c50f8238916f02cc11c40d1815a0342407c8b7101d27d647d850713e92bf616e8afc942b067c50a4afd916619bc4ac4af9946208ea57bc3c3078a08e2518c133022e19ac51848e591ca239a57ac399075e18a44fc8b0c95e7325c5438ca70bb52bc637986d295df008400f89d511de29b44784aed8e8220843f5496b8e8226324b2cc3d12ca30fa46ec8dd080d18e639c8638909723f4252896b10952bae47888210be920e6326883910c52ba641088030fed2b9e397887910d52b9656f823b0e921faa2c4c5a70ada19b42c44ae3824e04ac11c4a7b94f623ba06dc42101aa036c33240e581ca08f24e3c8f716be1e8c4aecb6916fd105e239841712ba2b1a381ca85138d017e40587ff11de01ac040803714f601cc02f8594815f1c0c479405f815e017c11c498d8fea26343f54ae185ba1d2440f4adf8f7e1f0c11d45898f8616242b44251860a0944144826e95bb16dc56b4a13889e284a3cdcb850f362d7c5b44adb85f2135432e4ad9842e24ac1074ad78f8220743dc4ad584da0bdc4984ad191de1b945684a618f6a2982569c2390cc200ca568c8ef101215242ea45538cde154a361cb750d862dda567c22102b91c1638287ea959b22cc4aa4acb950a33b2564c47308212b1e23984188b7b16fc2de823a958b096c18f4ac390161ffc1904959919622b2492c33d12b2)))) (q (q (ReplayFast.packedGroup 6 0x1f5e0ed823c8d83163c3d486c08f2f0d5411e8353991a0d4c647472590521fc238bcb11103a1fda343c5570f01166e3a08ae8839f18cc0e7859b04761a1c2ab8aa6880b101411f44c5898a286237ec0f102c11b162d585410ba51ace3c189830f0d16662ab8978843b19b42cc4213843a08b410946b18d661ac43578797047d1b062ae855113e51ad644d8550896312c425a89068b53168440e87f2857b16a459b87d705790fe62d487d7166e0fe2352c97f14ad1a762d4888e86bb2cdc3eb8b4706b918ee2d488de8bcb16a42f242818fae0a02314c5a90fae2cdc5a386c48c2f1f5c59b88688c271f5c59b86128b9f16a459b87d7168e1bf22e5c7d70e4917163eb8b370d810ebe3eb8b37075d0e663eb839882ab1f5c0aa4597966e18a21f9cb370fae0fca2bdcb371155002e59b800b168a2d722aec97f0af515464bf85ca8a7b16a462e449d966e2d0a236cb37168110b62d48c5e880b1c5c4b689830f050f6e30b85fa8777209c19cc5570ef90cb634e849d0a550c4647e884712921292137c6b1137d08360788690841316b436941fb966e16a43eb83bb111e259420241ef92fe2284352418b85f22d4205cc4db159102ae4f1847310c5014e47880ad0b72014c405809b90421d043f74097966e1f5c39289f90c51021626b8b3c80a7029405488fb1086081410680ab11f6014c05280a91086081447980ed0b49014e05680530176029405488f103f607bc10485b90cc209c404188fb1086298404088f5010a058c47988f50cee0bdc1388001123e24b435c84bf0972025c327864d05da147c5da809a812f108c00288f50cee1cdc04b84db020a2e1c20a847314dd025e47b86f314a618fc26e88db13e226e44d48841012e147a055c8fd0972212a04dc94f0ad1025e11f808f8aa214f2042c7370c92287c43b88f711e6120426d810514be2e1c0b980310cc9014e05688fb00a602940548843013623c4102820d03de16e412a89570cc2212c123873710422a6c2e88b850c762ebc3e480c505da011416040538b9e19841388001015a0814054820d014a23ec42183110672026c4738a8d11e207ec0f782090b72014c4108a9b0e821fbc17e87b50f9620f418e82ed11ea12fc25e8677010a023c37988f711e61ad4082832d13a2062c30a8a5f0ab212042ae408f840a02a410680a511f6210c2e78311015a23c410481ef03f6026c19c8661153623d433b80010f960bb43a08ab3018a00f4271864310f2114c04b8866810b1d04478882109b6236c47b82dd0de6155c2e280b90581014e3eb8b3712fe16a4138800111f6210c188842719ca2a7c45182b9168622a4650808505fa1ed43e587c113f609bc2cb831d18ca0bb463c88f516921d3428a8d17097e12e42f5867716ae304c6a188b514de33d45208afb161a023c47d83db07c2014a047cb41011e2d4c26d879b11ee2d7c4e388c10de61e8c5cc88cd15660ea453c88b715ea2d6c216408f8c7a23ca042c27111f6210c188808511f6210c1888a60810b0c6c1a48967097a0d141a588f5097e2a8c05589f10e9a11943f68809018a00f42718665010a256c20d808f048211b25adc82d10f721ec1c04a6f906a063442688628b9f091c05280a911f6210c04d88f1015a081410681ef0b7229bc4108a9b0e821fbc31d8baf0f920bb42ab82c1008a173c0624a6f91fa12e4425433991f623c40568a6f0b7202b419c88f094df165417e8a9a9483287c491c8f70f9e23ca0e3c043038d0ce6410874104f90cc63a089fe81730114062409b813616e405688f105fa2bb205ac87910c9026e056833111fa23c42dc809b0f6a2bb204dc09b017202d42ca88fa8663026c05c80b5015a02a40528205041a16e4478833106720bf4576433991e20ce43da8aec8673165447d43319246133c25182fd15d90ca630c881d0671071e076815b88c6056a0dac2fd0f6a0c8a05bc2710675026e05480a50136210c47d409b816e19240e38a4100e623c410281fb041a08242dc88f5143e23dc5378331065206d425188f3005e026c20a841d13c611cc3a08b5a94df23dc0e1810511e5026e074809b0479287e379866912d100be01780550c29071e05b88f10152029410281fb041a16e44798a6f0de6071c49188fd143e23d20e3ca6f0de623d44b4866901560ca40e34a6f91ee04140e54a41816e23c42dc84db14de23dc379896911e902de05b81ef04122f3c47d409793c602ba042c097010a072c20a868114812f3e039834702c6247c4794b0791fa1ed45834a6f899e136c53788fc92cb2594614497f9aae13746ac48a9966e2d0c454479b96de1e6a0c6c8fd106a1ff20c5c18b031a0a0a232c4b911fa12fc35d89b50bfd117e232897f08bd076e35b81db11ed2ce609288f2924f03b44934b37966e068459c46c791ee2d845b686c6979b23f425c8301094925ce47e830b09aa25ca2e2c3ab0b8a0b024b9c8fd12e6128a5e5c05504792f265658cfc978f1cf43a1823a978b23f41de812f91fa135442d403f872200fa094c12f025121f643e872280f3022c17d8078807f00fc15f4bc3867e24a41a04bc184ba0f9a5dfcb7503ae2dda5dec0ad023e08844cb4bbb81de057a40fc23b15be207a5dcc7d711e22a34536839895272a4c3ebc7d711e12dee5aa8b6916f52ede45b8c348e6b1cd439d823a92e725cc2544abd8b16) (q (ReplayFast.packedGroup 6 0x303e11d8a3312ed3036477821f12150d0e26d8342981721e443b81608ce719cc4544c0987420fce139806882172a4c4518b1714822d541f9810b11e917165b085c48f2b304c3ca4c0791fa147c2fe446991fa1a042344c0585fa0bd410a4bcb82c6024c5e5468f91fa1f04347463790121f0431b4c0385fa0d1c18f4c0189c60c7a488c1a1171a244447b4bd9830a01343174bbb89c624b45dd4b45908618f2528c461140d241e27984f9120d20ce1808b508ed31cbc43c84531735194e2298a508ca3194c32887688f4f1abc3d382ee8f6316dc50f451989a21462399c66504d2106a266c8f7020a1cca04ac09510650e961d284cd0f61287e3798b44930f16dc50f48cf930e214a184c30917b11c96467872497ff2cf40bd49bd845a26f25fec58b11ed2fee47e86770a09216636f8858960b23f43408b04958f04145634bf984860b723f8c1370a02112a39cc04b04791a2639c868881e703ac07987f097ef109c6854bf5847a10bc16bc04d05ad2fce40e85b70f71283e67a8427141d2fc64fc8a408123133c04844cb8996241a5f7c5590be92fb647b84d1020a070a0e4c8f709a2072237cc4570df1004e267801292b703ec212895a88032d245a9840111e92fae2db809a97d317fc4da85fc97cf2dfc1d44a19943208e2351c8f711a61a8a5f2c83f10822e4a5ccc8b71731175e2eb88f697a31cb447b866917a1063647e8681119206325f1c221166e02b40d086dc97c3006c00c801d13ed2f7e625842c929f253c5eec87d0f4623d230bc8f50c2e1e8c43e4bdb8eca21aa5b9c0ad13b52ac60b18ab116e505a60b4876897b30a7441e479598521e6434e46b18f2a1ac24e3c38107cb2d4c4e3438d87ca0e32104c6d9041122362db888c8b47168c115845e97af24ec4fb4bd5806e2b3a5e9c3a907e92f4641086f312c22f3a312c5b70c492f3e241896d0aaa12625e6cc970811237e46f8408976b04b45984baf927230d23cec229096d07f60fe85f488031e7408543ad875a10024bac9c7070112964ba84a4974305543874b99986a2d06625849c94cf047c5334b2d9542037c54f4ae18cd22aca54bcceb19f23444449858f07ca0e343ef871f1a1634342138ce311fd280660987268f771c6c3dd49ed990e326a466c2750c791c9e3938799142523064f680da8aa3342c2a8483187222802009c013001e2a5a3f8c017002620c2398c6df0fe1167608c813b15c11666398859d0b310fd646083f485e30bc41fa463b918223322aec2f111990f962ae83e4875b15741d6442d885a18ea593c42d18e512762168c7086a30d4424e42b9857212721d4cb99075111b6596846c839f073c4784ac98e5a2b222adc28b0ab52b565a088fc8dfb187437e453b834214ea2a9c1190aa5166e3da859a9137221c44d46c58d8a23ba3dbcb2711e1064e08a81928e5704ec56a4571827604f439544ed8766048c229817089230f4424843c58f6e15c20d1c3c503450e162768384843b15b410e445f88be23ba5cbc24d17410bfe1db82fe9523156411983aa93cb1cc454847bb8f76279258ccb1911e12a8e17b8aa297270bb439a88668d4718cc351460d95422a7c30689d48d4723dc2c586a28e47048408e82388b8b17143914b7b8e82218a5a2c6690da521ee5bf887a8217042c5bd466b91ee18cc33586a687771c841dd499182da08ea4b5c81b12d5223640e888c8b2f165c3ce46378e6e207431b46c191261c7c36047179006168438b475d8e5e0bb4454875d0901246e4c8840882bf058448d815e85770aec236499d808a2672586cb0d08d9260e1e883b51095049e1108127038d042e5a28b7e8213042c0848906902323cc58789f903f51ba643986e9102124ce110811f124f18fc4fb47a995422a7c4c189d48aa3163c38f855d0f520f942a8838c902b0e6c48347f991f6122c49983ea896b1fe440a87f4870b118425a83850452141a371c11d124d18ae31587aa865b23d419686e30d292e164b08993047d2dde27f85fd116623f25b3c98905652d7613786aa968f28a422f4b458f462d82306c0050c191f5e5ba8b7703af075c3eb41a3823a068a455c18311552d0e3868cfc90331abc40c853e96832bdc5e646bf95ee1afa4bfcafb11e62c3c4fc897e955f08840ad45c18cc2170229ec53d155d2cde05685c0965730c45094a618b7a298257acb3d02c52b264108a33150d2ae617a82830d31056e021815a94df0bd4141834081b3036406d4a57876a23ea072cb970751016602c80e494832cac2364a1994e624fa336c127020515c62b8866c9427311c29e49f380862b3a4dfc5bb14c1260e12c860c92ff1c3c2cb407580ce01d44924979808a010c3b4466d8cda295216cc2d9050d259e2cb8b54905b165c416496385ea1a6e271869a8fbb323464783550fb91f7e3d485508fbb1f7c3ee40f781ee03f40b0469b86820cf4133869a87032e4c1c04957868201a454e494f94ee23bc4788a8d14da185a41ec26d10792526043833e91bf31bc64085eb192d22ae113815c915316bc11d85570581226e41a889a8dfb1a54349822b0df9226e32488288347068c493488f91662d9a446c7ff0e6e1fda34ec88d0d3921a605685bb15da23c2425c8fd1166284a1ddc6730775211e3a0886c90531cbc55c47f18d02258a259c2430965083624583ed097e08320f7c6a103dd) (ReplayFast.packedGroup 6 0x193c3268685148a202c1bf8beb11e1130e26184ca8d0b12fc25c8c068ce7192459c88f304422f8232ec0ef0302057a321ca27047115fe47e87bd109515ae2b5857f0ad1186e09181708b4f007c00c82fd09c624922cec5490dbe177229dc61905a21492284c4fd0cb90d461a88b2105722a2457d89451645138631c8c0e89470c1c50c44918f5a1c5a21ec681163d102e1768672826704cc30d43af8022305a085c3af02150eee08a83ba87ef04542d340f397b223ca007c00f01e50d0e14686f885470e543ce429d8de62b820fbc8fd0ffa26c42fe41c384521e920a5c7cb0d09050e15189ca822722c437441118f92167207ec81514dd02f658588fc814323cc08f8a5e813f08cc37981c2804f12fc3a389711781005e478801706e2027c00b88f306e20dcc050874d0d8a009c41a801711e60dc4410888710c620e4327851f1756138447740a1823e2e3204fc97311f501be4118885001100ae43f897a804f23cc08f801706e202840138029002e0dcc3a6802b00021f2447d81030472208454c809e80570dcc479801706e22e343a6802b0ffe1ed4312402b86e623cc00b8371171a009c2ac802900561d341b6835f06ce14ec037851f1042027c4798371002e1382050c97311f5027e5d588ee80df23cc08288410c9a02ac11788fb00de05ea02fc9d3047100ae08284db0e9a045c08a81190b4e23bc47d8b330206208454c82391086028420881151891009e1b8801711e60dcc5c6836d06ce00ac1af80270b6e20843d381430cee23d2015c4db11fa295c251402791e608bc30a40178d8a0d9c1af837106da0dcc3a68017048600ac01382a3005223c402f81a111e6027c4438839017a067c13a88fd0d66147c5cd87570c4902f64438839034220840cf88fd0d1e147c41a8a5517862eac573892d159e23ba04fc6010a6a08bc34782130446136c082861513a205cc0c3840b14dd017e07e805f11e623c407e81130342067c0a188fc80bf07dc30a401786e20db44ef80bd087a1b144ef80a1017a027c1b3835f06e20db41b9874d0222277c36288f3014202f414e848911f6027c00b800106ce0dc41b9874d10c6219c41a884110f2311c32184db020a274c20889b708fa23c4117814b08fa0d7c1b883730e9a14240f4874d104218945d5805f11de1cec50388c08297276c08f88ef0c02084c31b822314dd050e47d806f89b606140c0892d14ea01bc48f8c470d7209ac5e187c1092101be4fd806f0c6e23ba089c8f10b6e2084543819f11f903f6479810509b6180429a822f11fa18540b980fd13a2052c0a1868707fe0fdc1f7411191e62ce426d81050222136c00b8001002a06841a1864d0c9e0bb404185bd0a3e15a40468a810ce223c2088c601045e274411188f10d0e0444089846f11e604e459e817a8d0f2dcc109822311de18dc53745098f961f9428f88f10eba1a1a244c9e3110e136c2844343800206844798c5111ea23cc1a188f3045e080c0174343800200540d088f10b6e20843d38323063a12242718493189e20d41a188fb125210945a24c5191e216dc41087a706460c741a58347097e124c6288bab0f960bb42cc820305ba313c431823d13c6061452f4c5183d2032a627c5fd0f960bb443188fb13c6221c5064343906a23ec26d8343168a01cc3324c498aae1d744b74937923e057a362c8f306e20dcc15382a9139a0aa4153837106da1b1447e83c7126d27364ef89cc8d8b1b1415482a713bd311e26d863e8d8b23cc36288fb07821b8a362c36d06e61d34489808b105e23cc04186c511e12c5626c84c916791b16045824510422a6458a88ef11ea20245d586d90f9208bc362823b188e1bcc2664c4791ea19345594c4589c62f0a621c74f0bfd1c0647e88c90e01063e0c7823e93b305ec01889d897d32fa447e4aff85ba090c57f88fa83df342c6a181ee976b14045da49a581b21cea4c8c3bd134907360e6899080db0df41bb8b3c80c301b403081c498830df41bb8420953b096c3fc420d91f6020c040866504190f86026817681b70f8c07783e1063e176c54e40d981b6036406986648e772e244818664828b05140a180c68ca70ecc28082a10ca518b61bf807f0639186e316861a8b4f1cec17685a6987f1ff425f85108bef23c44138233045e17dc0ea85128777221c1dd488d8f5a223252ac83514a900c60bd803102e530f62db882104f9151e2a3886682eb24f40ba4c3b86960c82125c271049501662ed80590649175e47b86af0cd2175a4f4c64913d12956443874116751a163428a5497ef23bc4048544890f23f433788c9090d23fe1c784bd04ba0c92399c7330479188647f86208217042c1c0471f8fbe24045fb871e9873159c1374c3381060c72617c9fd09c530b640b890898071ed412d8c0298570d1c1338a3e984f247c0bd4c2595361934327851e9847121411d851f0e0d30861c58420906324b441847098e1223ea60dc07f14f529462e888f0936723cc091847917b11e9e3968a868a33146447e40df81be2a9a3d2c39514a1151e4d9886485df1cb42a340d58f4e1e9417740c591de02041c580d501893066477839100d501be0378061067919061108640982f29fc5804c158e6e2a943f788ef01022b0a5ffc8f3023e2ffa5f8c8a311e62c3c58b8bf096df2d4c3638b6f13dd2a9639b8aa49823206c3a087210ef9))) (q (ReplayFast.packedGroup 6 0x33946748a111126163c38f838c952f0d1c56244cd930213323efc76d0ed6098455a46218c421f7a543c8070fdd2a162db86e895030be4600446b861611aa376c8ef014e306a36ac6690daa1bb2537c8fd05ba1412533c9f911e5297627e8ada94b7234c55e484d909a213c3c34359810e0cea1abc35906ae2cf24dac8fd17f626d45834985854e2a8a46bc9df0207040c11c487f8a022ab22ecc9850bb1042643f886f10d903d618e832301ea0422445c81306f6026a0bac17502e51c9644586f50e4923563a08b94875f198411c829f006e0eba259c83f05ba210425947db85fa0d1c5e146ff85fa0d2c19f452596de039207cc8f3023e03e224ac4dd092a1f6a1e3c8f7078e019a16ac55905aa14922b5c821150512de464866f106a28c437f44678f9615aa071c0830295019e4798779167e038c0334223844613bc23384b68fc7235446b8965186909365468155161a25fc3f14023849a008a387ca930e1d1c56397871494af0f741f1815e92bb1a8c56f40238046007460045079716141c1c041bf962e29020d6c8f716c206b44ae41af837e06bc5b0895d96ea25723f1c8f5169210040cf87e294370a0c18f482f80fe20ba04cc031013205ea12bc023003a095a50cc0210046007447d84b90e75281e0cf8a66908f221c42349f38e5a18924eec0c900d62f2a4ecc4b911fa23d4337883512ed27462a48b08802711fc00949cd91fa133c1da84ac82ff2cf40bf49cb96da2e0a252c8fd060212e417f84a4928730a43cc8b2a8b8f23f417c85c692530e7c1a28bc28ddb1bb436948a985ea31122eec5790bb9212610288fa887b1b6421e87b78ada052a16cc08d01121edc47b425789c6095c16c42858daa24a20e0c4dd020e070414246cf84da250a07cc0f9030205f2218c72f179d08261cd83b083931554367406791ee041401881c917da019c424415d808206140ae40bd817a23f20c7c8f10b161bcc0c741998b120bb4104418f915220740cc818e83ab23dc379858b03a902d61e8843101691b2636487aa9363041c0be49af8ab2278c0b949a38fde26bc3f6479f903a25145724205840a1e7c05980b11085258e1d08962891b137424641cb93b2072a3cfc79f11e124ee3a081bc8f3f014c47785d086e7118c1b945b98e8216e2361cbbf0f3e1b0a2dccc2503790dce49d892d09c601040b14205840a0dcc2dc483b90761c742b845b98b72202402988ee8b7316e429688f093330be4490440590ee1012016c8f3030a058c016861492470a744914993897211aa102c20511e116962288170840b014c47785d1040a169455186ea8b4b169447945998c9e16624bdc74f03ed14ce42082dd0a66268a4bbc4bf097207da1f0c8f3030a0f822d2c0ed0b491d4612e875086130954184497385ea1ae2242c485017925162b686708a5b1cb4296424f849e2e7a494c6ef06191d9e47b81050ecd1d2e3a08c3c85831d2c16049218972291247cc0811875233611e891f007a2b3a41ec78509322332418c83102b920de47c8a968ee312fc554831a84171df410587848c7328cc31c87ee899b1dbc3b8887902b1094e129883c88d7133c235448991e609c42444475811613321d2c1010a4508c611884750749101639b883685d725844c982eb0809244647b8bd10de6264a460c0a900720eba0bec8f302f624840be48378c92151a3a4c8370e9221aa454c8f10b16207437985b70bf50716031807103891a063408af0895f0e24257481f8f921f2c28f85df1509141e0cf83e591ea2d241f24225844a141a38dc23b0e36207a1f6c8fb01da0ee41f6484b823e27ca34ac8f5116615e434a484993b203ec11e4335954e0cd2415c8210e5a2eaa40ac37f14e91f8e47b8b5f0f462d6a3d6c8ef04420dfc01e84348f4b196c38b479d91022224357475d92be09ac3024759852a1fc20b0cb3d02c1129647e838909491d1e2db88f08d9f1e4424c46a7985e0c82333c18101de0592281c8fb05ee09543338503063d199e47d82550ccd18c63aa87868bef2a6411c45bf8f2227722c1cb3913c603ca28cc3b31435144e47e84b9076a14621bac8f1046608bc5fe85f4837b20d44438862836f046408a8835110e296a05ec8c7017a26643ed40e181c22d9447840e18f82206c07087430232045c3fb8a3311e103863a1872110361d1c40488ef0d9e16fc3a18243036e0a8415388f301c2155c47840e1901223bc0568501139a23dc09b89110f22201c390881b118e1f043be888b01c2160c2fb87d515b206f41c486a710921f6a070c8f70f161e44463823f01c218c45f141b791e61e442df8501101223bc05687e310161d0c390881b118e1f0409b891111e2155c41a87db106614d41ba88f711ea162c55383a10faa0acc0db85128d9f206c39086cf0a021d0c55688870f0d1d1e5cd8835110e1d5c431816d0f111b3e3a182a10f0a155c47845bf8e8616fc3e08a650c9e1c8440d8119022a045c47888a90aae1d6444387888c8f191c4bb44a98b761b3c10c44a591fa1294254473b91f60ed438bc8fb047a199454e46f9907e0b742ab83f68013222c00446e990421e9a36fc55913851b1647d84530cb51a1e2b6845e801320ac004467391e611cc52e438787460e1a265c4cb034223d43348677178a23da265c4cb05ea0be447e8c2511e1132e32488f31672114c32e867310c2) (q (ReplayFast.packedGroup 6 0x61402680648fe7272c5a58b6e8bbb1b642ee47d989720c42284c2f90a1111ae229865d12410ff625c800111e613f423584ed05520e221dec91309d905c609b8170827723ec1de813b11e613f4000830109721f2441d84530c361fe415483fd0fb11fc640480b88c6301fc489420f84661bcc107413b823204ec09e8c230e7a147c38e88f11042221c3188214832b11640ca47e38e1a33f441b47db87220f1a3ecc4b9095d0bee17d8b2e8faf202c1bd87f28fab221446847a188e62e1a132c239087209921f9c4cf07e510b65ef8783085912765a0849d0f07259461847718b6e25323b5c28f04711d6e2d088090fdd16a640485a88e63067c52e4729900a0e0c10a450f84fe05e2236c50f08da2c3c387417582ea23ca1c0cb4911ea2ec41c087a316c220b238dc46315611bfe4788a8d14da172a37cc9f914811bb65a388ee8d9f205c3fd87f68d8f1d3c2e487fc8d8727e441646b1830a06044b1468185ea291219cc115178e0ce20f8c7a117dd07b60f681f10ed9191e387882c8c6b1ac4137460f90361f0c3ea460d8a9220243b5415582aa11b45878ba08be3299c4b345258af614922ecc53b0ade22d44e58b0a85032bc4140449d989a12722decc4d164d10b6626842c8b63312c59345a792721f8a2d2c939186d167e45b87e28b3b22dc61b43a997020ea21c0cb8107010d461a88b5680170d4400542b985722d5a2b7c2b916b114ee15c800a8a1f2a4c39444c19526228a0aac1550e51019e03388f6833319a40cc4485823e233200ac0150dd90cd657188d6832f121447e41958766169209fc195027e065c19a850e89532f1c38d4027804e23ea233c45316d510fe3e086fe88030a8443f43f78f6a223a1f2c7c10fb50f6e2d88466878f22cc3b842538512094a1ddc2f913250e3e0d084a8851f0a3c4604133827a04ca194c7c10b4d0c5e4f788fc81cf0474073430d87b623c2178c7d911f90b564f182d484af17644774223871e088a10dc26704ad072e08b83ba835f04641fb413193c614ea007c131001d06b640e8adf0fed02e63968a62812f2c3c1a88097156a2d7c47b8a9317e21b3c1f28bd2812f025c47981ad106a11cc47d84511082215c42f883f07a206bc05c82950fe102e6479810508e629842de822f026e0e4428680310ab21f3c05c851904ea27ec3c1875b062d06be0d68841012e218442f883f169a16742b78559035e15ac27041ad880206b43248b8b161e0d445498bf115b22d6417880e516922dba0d6c1ad17162c3c1a88abd05e22d240728b5716de2a4c5f841af976a025a0d6ca9317e22c3c1a88b5915b2183420081ad130e23c20d6c09708022a4c5f8859f10ee1cdc43689e3078e2c3c1a88ad90d8e2f4c47888f3045e21dc39b886d13c609ec09b8bf10dae19dc56e85b7061a088437786f5109206b4103843f1102130405c81050ee609ac0e541ad96c223cc11789e304362d245a98b69035e06b45bf803116ea2efc3eb84e3036209ac19485f08c1b272c1f28bd2898316dc33b84c10c1a01bc616460d9212153e3fd854e8be32c7419d43c791e604dc587835117e22d6456c85f1045e067c478898711360f1a2f8c9cb07ca2f4a2cfc097080221dc2cf829511e6278c47d845107661fc22cfc73710d91006587835105762b642cf8bd3152625fc200459f85762c3c1a88ae5152625fa202c51f1055025e587835115262fc456c85f1161e0d445498bf115b2191c2cf88770c9218d436b8677080a29e458788f311e22a3404b8aa1153e2bbc0218221023e183c06e86c30d0223a42d781330c1a2b3c47d46c3961e0d445498bf115b223dc5b086c70d860fd41d48b7f16d22d245a9464795ca0fd420083a88be325fc57283f508020ea22f1c8e90d01167e587835115262fc45ac8ad917160bc40728b4916dd10165878351080a19bc33b8adb17160bc407286c717e22a340aa4405880a2c3c1a882bb15b22a340aa897f15ca0fd420083a88b3b2c3c1a882bb16b22b645c582f101ca2d245b74405880a19242b7864b0c8a147c415456f97162c3c1a88a8f157a05541788bf101ca2d645a48b6e880b2c3c1a884051716167c39b856f10ee101443284b317162c3c1a8821d15b60bc4072859d0d8d167e547815517e22b645ac82f101ca2d245b7459d91ce2fc22b7c87710ca1f2c259440591e221642cf873713d221042f188f310b221dc11984050e6e167447d89e907a2120439888f7020a167c1c185f105fa191c122856f13f6136c48a8a7f0131191e37c89e88be323cc42c87370b3a27a42cf89ab0df1178e5528abb0a3e17cc323459d8be2178c2f788770a8e1cc447b859f0a9227a44c783d10ada16743ad892312dd149645a85249617039417845258a4a0bc2584c8770e8b1cdc43246c796b21b1a0c9c74503252bc60aa88a295cb2d645aa879a8327155c0c94ae1820a2cca4e5c8f716be1e8c4e54adb801622d45a48b5695b3002c5ac88b4959f118c33349ef906a11a2367cb5916da27ba17bc2f70d9d2af600588b516922d5a55acb5f11ee002c45c88b50f462d2c5ab4aa985fe029a553c2a108092a76588886c88970a5c2254a9982ce058a309cb6705d5039e08080e683a7074c06c82408b8b184c2e2444b86fe0a440218434872f20242d689a2819723bc1cb80ca8253114c094844a8b8b2f742e2471f91f6) (ReplayFast.packedGroup 6 0x36e47d83790bd631e447b88f101b61e646328c291826130457d846d0ade272c3d18b5f13f22c3c387896716d22f9c5db8b41190a326c29d88b90c7623642f288e111de088408f8d17084e2f840ad83d31a8633941ef86a5159610245018a131862307443d8b49105908de477811f044223ec5f08391008630642318acf02c62774288893304d612ec25e84d715820ba459e415b8e5e25f433b8c2515362fac14286bd016a08dc0ad40db91de088408f805311f619dc231837d01b60bf454d43d397c20dfc17a8921076a19744388a0c86fb23bc021891508c60bd40ac80ed014e10dc06d437991e22a120b6cc1f186214f204ec22100862b3a019c8f1013a19dc0198ab30db219340b588b6813b027452a88ef0a9a05b41bf82f5013a20d44788557110e2b9c397883911f627ec0d5c72f06fa197441a86770d0a2a5c242416d813a0ddc47b854d11de1cbc4c581488207010c41840f792a2058a04ec8f10ab219dc04e86d70c9221dc397886509020f4447485e30da623dc119810509b605cc4f38a7f040611d204ec8fb0a9a23bc47886770d920bd4441855701ee23c4441855709b623bc364854d06fe0bd44fd8559024a02741e882dd188e091448f861504422f844fb81630cca046c01b89d30356040a04ec12511061b242a688ef0442136c477837f05ea27ec2ac8be1013a199403f872f0db61b7c4fb826b188e2d141eb83d306f103de11080f70e5e05b41e882dd048a1c8c12a8017127d05b6082816c81ef0dfc17a89fb01ee0f44623851d13ed220e2a686c911e219dc47b86f311a223c447b88ef0a9a1b241bf82f50ab219dc32681250c9e1cbc441888f05ba0274041814a91a3047c477822106fe0bd44fd8be101ee0f4439780b513ee291440a8933000a12fc04184dd135226e42aa823e886f23bc48a8043086e1c8a07bc37f05ea27ec5f086650d7a21e432e89f7148a2054135848d00fe2d1431e803707ae056204ecbe106fe0bd453a8595030203bc32e89c30236185407b846108fa0272447c6850db5220e11088ee8db72f844fd8a97148a247c07786db13851f36135842308251b7e36f818101de1b6e6058a3c8d9323c42db86e8838f245447783830086118c0e380a713b9153636488f10b6e19dc4b48233130e23dc32488ef11f6041454d87cb0a9a01e44d78a7f0dab0edc24442858cee0a122a7c8170a9d1b2647888830f921f2c17687cd11f623c444187cb0d92155c16e46c991de19dc47888830f921f2c17682210b6e047c5f087b10db61b54233865d0d921d140ff815a8f9b23dc11781050f9a15362ab82dd16f5056e3da82fd17d6026c3fd8a450a9a2d3a06dc8ef17c2197427180430722056c56689dd148a036c46d826b07ae18f2441ca9b11e121c64f18ae6816b197443c80b5090228323aec2f5068e1d744b9451d8cba28344f1851c90cf0ed40488998902727ec28c480396821e620dcc3b313f6249a0bac1b9037605d23f6c2f90722010c23188cd17c22eea392cb0f174117de05385f682db08bc3e6886281731c942db88f712ba1bcc2c588d30172244440387fb1106175a0b5c16d02d61b4a3e6c55913c605d23b2c51f0fd91a1e1da8686829323f441a8149036e15fa120c1d10481182647b88c905d5181e47e86090c0e1b1a3b1c559020e05e2399c59707011bb604186ec8df32c5c37c44e98eca13a21afc35f10f913ee41088f087530ea43d18be68753259c1d442a1854213ec4c845d3806619dc47e81a10cd20be447b851311f513a63b1837b04ba30cc2e940e981d21fe20ecc1d909d118ae443862a8d0f0c0425c8a148be716b445145ef8c9221dc43345dd90121cdc0d6450d8e6e0e5a039c0730b29111e223850c8bb7256c39943a996c22da41af83a88a97097425c85da898730741b1445f89b62b82184c3c306110df6092812303790dde3da888e86c7169424e435f969220b21adc66506550bce440887110cd0b6603c876a8293221c41c4033806616b440188f10bce1bcc2f985ef0bba1f3447b82f3029229bc3a088030b5a262c3f740338e8200cc17e82f5131a17cc47840338e6e117c473836100660b642d688a285b3171c47d403388be239c1bf881306fa0d8c1bb835f06b623444968183030e0b64478892d127a06040c285ad0db215642f386f30be62eac34385d511ee1f240a4854b11522c5411d8033067a091c044808b1246247a16cc8fd09860cf41a0826b11e2247c2f382d89247098c11c48e78e82117c40985ad0fde17cc47848d18ab208cc08f861488bf23ec2ac88d108be239c496859512461bcc4784923897612f447e85ad0466156447b84db11ee060c0c3810502ea018423e891f04d6228c07e8a5091cf047c119861488bf16b436c845f11ce247c35c88fa91cf047c11985590c29234636c85ad11ce060446888fa83b723dc04481db038a028a473c11f0466156430a48d7915608a4141445f86960c8404188f908be179c47848d1925a061415b892108be179c47848cd84ba12e419247538ea62f6a16cc5f305b1230612e84b906391fd6405837f0fe922de404851f13e5228e3e087f088870f4459c844310c5147643c851c90ff1ed445642bf84ba0afa42fc4530cb92166239851890af221c608483b904223c241bc3b50c7d026e2db837f1016026a402c64d10c91a1e36c868680cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8442f874706aa23c40d5806f05f20a8c490406f8cee132c41a818d00de0a1408488b10d8d0df61bc88f711de23c41a98c2505390de600788fb08a60d5409b850105ea0df442f837f044227ec5f0881500fe26141bc84ec86fb23dc1a988ef11e20a742cc864d116d0de61548ba886ef0e241dd435f88a21d621aac35311e22a12105c87704150d4e4e688fa864f0bd400b8a38862f27542158b2c8613071448142ef8766136c13584230f410ade33b873705da153c08486c68547202c1bf852c84f31f6c4cd4229982630a43cc8b98844f257c5238a4484171ffc177420994f2172a101cc1d128507f63c884cc83d3048c5f0846a83bb115415141db8f261aca0e8ca790c2d07061af8794836f088417c84b9152e1a5a0d5c8170ff61fba06dcc7901b5062e30c83a104f905ee27186191829056e1ec83d5126d05261d0828b0e05036e48680db190904c663c85eb11c1036e2d887830b79033e573865c816b00bc5c4409f97c20d541a987970fba247c32e879102c621e44ce408b823e08843f6400f801e273447d406d98522ebc401404781120d2c492403381e6278c3d5402182860c240d189350bed005621780650479003e00784db004223c42dc8015023e003c11786b1020a05f2010c015001e117c47d4015802a2954010402d89fe1a1a010c741002a06dc4438839004222dc478402191f61cbc00a888711de008401682f5036e20e41bf89fb0ed206aa016c93b184a23c2010c8ef00421cbc00a800f13160522010c74b11e100560078677020a136c478872f002a1b5c3248877123a17bc4f285e311f608bc102848107a223a416e86d5083228344b4856b011600c40b980990ece138c0448061038a07a410389df14d6076c1c3802503a2033c620869514e9005647d872f11e200542b182f5001e08bc33b86d9023e044c0828033005a0924044834b174e1a6413a8619074604c458c877d04161e140bd88890f1a120c295874f04f200840ee402d801e0054478822f023e00cc0d784db020a056c4f1802d11e2005401981af0c9a22da016c7ab108222da010c06d056d005647888ef016a0bd41bf88fb002a2a144fd40158e5e23bc00a88fb0442003c010811f013d008626d81050f9a311c4f183d10f55005647780b505ea003c019864d0c9e049400a808906962e9c34c82750c320e8c1cd8131038223ec040834b0042007c00c837f05ea136c082867713f61ef42bf86bb13060e143bc8327136e036c52b401591f6003c08284db024a02d439788f100660054117800e802b056c4f1801515ce0f440fe8125020a136c0ad89e30e5e005457383d1188e247c30a846108de11f4477837f05ea00b402482270506011c0c58275104207020fec665082a09d441081c0802b041426d815b08de11f44f188ef0cba005400e826b04062b0200ac8ef0cba0dfc48f823d13ee18540af803d005e0124114822711ae03b400a804703fa08e2101c8a90f262eca0fec84313a5011e33280d90842011c10440b591de1cbc478800f0e96309454d809b04420bf447d89fb016a136c08287cd188e0f4405540b5823e027e05a89f68117080c53f808b013d076642189e68383215442e877c8317136c19d808b1689056e3e68c2681b7247c0c18b3d084212c40ec400f801e23dc4c388f080a70ee41d2400f801e014c47b803301b6056c41f843d11e1056e33b85ad04e623c4379843d0f92267c52c808d15d5036e00788f70cee23c43798c251565003e47d88f701b60ddc477815b06fe014c0a18677106a23240c58033169e27ec54b8951023e088439b869711e200ac07786f31816151c402886b0c9e1b44442851f109219dc47b88c9031611a455f8309001e22c41c482390382023441741c18bae07f42fc415b91f6036c41a88f70e6e00ac478806f0b6e153c0ad805311de036c41a88490cee23dc464818b0e6e23c42db854f00de1bcc015811f04422f840e085b70a9e01bc47b86f30e6e19dc41a88c906ee062c5a78a97023e08845f0864d0c9e147c3b28a47100e03dc52285d7006e003c046858505da00042a98853047107062a3846710e619742eb84e3011a133c492415b862e06343e587c90e9e0bb4142408f941a088408f8be111ee1bcc33289330a4613740e0815b011e08ea0decb4f0442047c5f0873b0d2e2d4454b40df876a1b8206dc8fb01be23bc1bf82f511e2088408f805304e611fc47b80330cee2f8406d8a8511e1036e4fd866501b60f44506841b0a46205456081c1020201fc1618afe81b7088408f8be10e5e0bd447886f304e620842db85f5011a161452c80db05da1f244cf415b941a088408f8be111ee199434b8523000a041c5ae40df91ee23c437988ef0442047c0298849006630945f58a9b0e8220842db880b05fa2bac1d58953011a241447d80db84e602d42718ac1058a1a62029c0530e8219dc0de86cd142e221c5e888f080a723dc02980330cee06bc47886f31566193445b405391ee23c44c3837911ee23c437988ef006619dc08f822101b60f44420883f11d223ec5f0872f00a60bd41bf89fb01be23a441f86f305da161441085f481bf02d434b8815148a24cc0028083097e13744d489f1137208fc047851e80a723bc08f822117c2014c6128a9b0ad6208404d80b505fa102c4fd8a451266011425d84bd09ae03240b1818701bd) (ReplayFast.packedGroup 6 0x3a6004816b0671029e23f89c280df23ec12d80e8801f001c004874111f623c400786770ee21a3c016806e801f001c00488f103961d0442b8559110e23ec47e84b900de029c47e88fb11e201bc0d184d10972001c00488570ab2003c2538371034a25045518238814f2a6c17c8adf062220e4117844680df001c0048741110e01ba04dc0090a19001e05c88fb001223c42db811707a20ecc1da897107720edc47e87c10cee17f417882f311621374082800708fe104c39b8add0c6e1b3c1348a4702860514079823d123e0c0c07783d502be04942218285029a1d12003c00911e216dc47d8117076a23f41d987c105e60f441788677076e0ee440e80b901361d041898625014e18dc09b8285023e08bc198864d0c9e001c4f18a3d15ce1d5c3b0865d090a2884254825b0fa22e8c5278302800f23ec47881170766026c1db83b9076a23f43a085b700120c4c05386770c6e0f4409b83310f820bcc11786ef0442047c08282f109ba25c440e8413014205cc13a8189123e2884003825b0c220c0c012890a829b07fc29341378e8223f43e082f111861b3c0d74117822e1f3c09b4145955210e4039413791e202e447d81170e6e002409b87c1148e11fc2db82f3043e219a09bc117026e1f3c47b4137817223f450c88fb0972045c39b800911e216dc33486f30b16088408f8205026e0be44d188511016112435b811b072e01cc4fb413791fa050c27f84a4822f02e410f8009022e11cc47881370f8223ec54d8145020a04720a2c8f1026e00243e085b71536065c1794117801204dc2f980b911f6045c00c801b003a0f6208bc00911e216dc09b87c104620bcc0828a9b0e82207454a867711f6081408f8221045e0c9c1988665036625dc26d84190c7a278c13a877d022e156429982dd0c2a020c2b98145029a0fba198c08100e6293c21c41b380120cc408288fb0e2e199408d80af03661062198c9e306f90bce33b88f711961bcc2c58a71160a1aa441f88410d1a1a2c1bc864f0a6508c605c821f026e23c400487c11536065c47880090f822a6c01688fa843f23ec110811f17c1065e18088fb097204dc33b800911e223dc46586f30b161aa41c386b702361c5a09bc9cd11f501ce040807314f503861ab8ac4817323ec27582f301720ecc52a40b991e213ac00487c117e60cc405c88f109d604dc00482f311f62a9c46385b70cee1b5c32488350d1e261c10284ff106619e447b8a390cbe11342628231073a087a05cc00909d60bcc46388f1103a16dc33b87c111f62a5439080e101721cc40cb85870c1e2c741a6433189d62954179c51d020a13ac11788f100121f0447d82f3026e11cc018811d06610bce28e84eb0cee002447887c10b6e23ec3248a9b0e8225a4142802d05e61bd43e0827b0d9e149c621451d91e2261c47b43f188a20fc2237c41508dd132e265838c8a2b27e40df451187222302278c9f9050113ae4e688fa869b2e8c1a68594899b2f2422a447d939e11f2265c58f096f109c21e44b1985223643cc447d91d62c0c20a8475979211be1c684559a1e1152234c8eb1792105468783ad08ab224c20442bd8b9e326415e4407992e101a227c70d11d9112e3868cfe887b2b2c4764437959633fa217cc87193910ae29d88b88017002c45c44298af622e220dc53b116910566a188968817350c45044099a861ad21edc0830ad1093e28a824e821f043c5044033936600ca19cc5a10bb905de31781768633112c47742f7896e23f204ec11f0139045e08b8338812b13c404a41dd89d60772147c67d07b50a2614482f6801b0034147411d86fe0bd440940f3828600f4079837f023a088421a40c786fe0c2438b8319018d0f66110869686070f444218977060618b21e9ca7304c90d7e1d9847306bd0906069824087571cbc41388870e4218ac2d985570a6e1e221d2c47f0bb50e8e22989130c35056e12d815a81d303a4562406f904e072447b866911a601ba1c3c37f13f50df6413872f0b7e1c5c3d2825910f22b9c38a867517c90a061408a40857f118c15f43798b5e287a101cc1304050d5624c89af0f0d0c5e18b842913a905de0bc8177020e08cc33f43538ff62602193c19b07721b8a0d7c72f12fa25ea073c1a701cd05ae36c81af0ba605aa15bc5c711f5003e47e83010fb100260078009076623ea127c2f70ed506361218557119e08e2037c6f305d500263a3835311f623c40c681b90012003c239806f020a136c1178137013106e641087a705462c744fd400986a6226c0c6835311f6003c03788f110421e9c1518b1d13f61cc415b8741001219dc102813710be114c24286b9097611943e587c90372245c2298095026e0c9c00b83a30736093c59e8bd513bd06e654381b8856f0adc47d800f08e601bc08284db0a020634478882106a608bc09b87a70f7214b417e880b13f6026215bc18d001e0d4c27e88f111f6002428088210e5a1ee4543856b0f9206e633b89b5099620d414282b683571ed4574418d801e23ec037818d11de23c441085cd002e13b20c6c8ef001e23c42af4095889e12f41ca822480df01bc47b898711e1023e47d8095148901be007837d11f60d5409b806f099611cc1bc874104422f8442f83530e8e19dc47882a3104227fc58e87c913f606e4522808f09ba21045a7406f86a623dc1bc800f0e8223ec09b837d0442)) (q (ReplayFast.packedGroup 6 0x106413a810709ce271439587f8807300e402a841f161223ec506800500020eec27f88f1099e1d0442d8821150613bc27a84b905f2192c32285df0a3e2ca452389a112420a0c50d800306421cac04182750e26187459f826f11ed015600088fb0776133c28487411676278c27f885b11e218f43bc841904ea23dc08384e710ee1d0459d88891102208454188fb0972219440f85df148e22b410a872b117a0c6c1f5808301e21a4402a406f828a0b7202ac7fb093500e600088fb099e142409c8b08806b04e4584402f80f2122453f40218aae0b02000c00111e20084017883f10822b22017c94b056d008601088770e82000447d83b5000a067c47b81a111e2069417c84b9113e20fc44e8841138a21a4519802f0442139401a85df0b0a052c2b98ba3164a011436587de806b20fc4208a33105620843a087f510ee03cc24082dd141a16145d186a6805f23c400088fb076a069441f88411466227c43482f910ee20843a0819f11ee06a40d0813903ca29fc079848104aa0b7450681968043000447d83b5033e23dc4a584cf11e200841e2802f0f6a1284249883f10820b744e28243122a12ba017c8fb1296171a010c00111f60ed40cf88f70352069c47881a505f2097444f883f108214444e280830946052c5fc4001833e23dc478802f078a00d43228b110bbe26540d080c9033e23dc478802f078a00d42ef80010712069c33086451622192c14d899504fe133c47d8837076a06a44a581a100de00e402a859b116622b43948a3d00422cec4628a0d1102088403589d7047a2cd451386af14e612d2064c7ff0e16194428b89810cae12aa02ac8fb1296171a01ac02f11f6067c47b81a111e201543da88b30aee032402a8005033e23dc0d0802f11661ed443487410156124c25088f1078a23ec1da81a9034e252c2678729036621e443a8225006a23ec0d481a1099e04d453f800104e21afc12583e9138900d603789a110c608842728235006a274c31e841909160e2413a810704861cac50240c9841621dc3a286e916e204cc1fe8a3280ab23ec4a585c6806b108406c825f0afa1e7430e402f91f60ed40d1802f0c8a192c28f899509720be4478874110d228f45238a0d1242088413f819f11ee2c4c00186450c96147c17c81a110561a9c041814b0bbe00042b3838904de00d4024861d0192225402a86ab020e143a066c8f70296188c2ef8567047e11ec44a8580805f23ec1da84b90352069c4a5802f08fe02443a080df10ee1d14524829f077e1ecc2388661144e035a017c8fb076a068c25c82f9000a252c0d084cf11e21d040558a0d10ee1d140798a49012a00bc130831f15020d141a48221019a147c30f8825020e00c44db89bc819b1d0447d84b9076a033206bc3dd1501033652388691342139411a89f4805f23ec1da81a303962c3c414888911021d040028877149217ac6328b8b033e2d240d782b91396039447b87a316be10a41fa84b10bca08a4471879911e203cc13d8c13099e20dc0558a0d13aa30a425c82f9084e33944a581a119ea163423b8a79005e072c43b858d11f600141da81a30e8a02543a08a4911e203cc0558a0d05f2067c47b81a1099e225444c8227148e21a411084e513fa08d4041814b019a02544108741076a000408883fd071209d43f5803501ae18f2066c23b0c3e20940838523156e0752017c95918f2273c1ef88eb03da1874041802f151a1be42e586c30a0e21f4101869d18da22944488bcd080e2f246748d0f141e1a842c783ad0c42237465080ad06fe1a9a017c1a10c3a020c25c82f9045624ac0ef86ad0c3e147c5238921063a00bc12a80cd006a0e220f6c63506a61aba0eac0d90191072e47d81a9034e252c43b81b38e821af45248194835f2a3457841a59296171c47d41a39296171c47d41978b0a28ac10e83db185e0c8a0c7c9e11559062647b85bb14662c4c319867e82d713fc59b415f8b422a920a6c6f10dee24220a2c5b5121d04de1238101135e1382092c64514661ee2090c35702c5045e5af8725105903ce2da8a8a81d3177c2ab84e081af036445340cb87f600c205cc5730ce1026e41385b50aae0dd2039cb6505b901be23984591721008640086e7101d003e2d88798800f239423e4005800a0024478888c800b001c004807311f60ed400380b911f6002400788f10b6e0084091873700e60a8417c800513460064405846a800b008405c8123001e23ec42f800509720be403789b30479008600488f1103a16dc47d800700e612e417c80210136002400380731316001204dc34b1829008605c88fb0012001c03984b911e21cdc17c806f00422fcc3e187bf05da151c43c809b11e20024010800717e61f0c3df82ed02420eaa04dc65d0909008647d8009000e01cc0078021000901ce47e86770d1d001605c88fb001e001c00488f70cd2234c47885b7103a1bcc2c581d50d5207c4039812310be11e439b8177030a17ec0c78005047a020406b85b7044219a400388fb00121a3c150809b01e501ce47b88f10de600242db858b03e2001c46986690d520754351881d11f61cdc4ec868f04420be403780e90bf6063c08b808101ae212403980cb06fe268a08bc00700121c6405c8221023e087c39b858b103a234c47d891f047a05dc0b180ef13c6010c0228c0b0e9207b45c987c314b503ce4d182050195) (q (ReplayFast.packedGroup 6 0x20b443e8a0118da27b4581840f11d610541c684091126343c6728bc88297271c101414589b61084563411585ee28c444381150c962a7209cc8fd119602f2099c645103d045e00088fd159223c2088c26b1581040e139847f141a2fd4211821a81cf33a42258a111126102426540df93c6026206bc2f513f5004e4ba88eb00da004a05ec0bd11f9033643b8105045e000447e82f1147a1374465803108321994110830881931f1c3e28735139102f63e082f0814b000452a88fc813f23f403c807f04f223da048c25d11f5022e47e87c1106a02f2037ca331299001e470800680cf2f341ef8468802710544e7838d16061332000c8fb076a000427f801300ce1ed44788b7080cf273447d40018e820002007c09d1265000647d801300ce00140008221140e23dc478811f0f6a2dc40568b130cde0c2c1fb816b092e2f840078b3307420e94083850b07e5003e0028001023e23c400980670f6a2dc40b581a70442281c47b83f703520e8c68b8427092e20dc1c28cf5171606bc57d8a8d02aa15bc4e580e50bb209342d383c516e608d45a487a316be27e461487991042166c3748baf14f2071c2da8bdf1826080c04f8afd183a003c06d88e318f22c3c5d0882d10fa1a746378c81179a103c4758ce51792343c3608a0f19d2101c3148aa10f520c5c2f0878b1079019e4e688fa80271d0400983b511f5008e1248581123e26c2009c001004611fc139801311f6133c110811f17c212e407380390cc20954540401391f6001403384ff0c8208bc110811f139a265c0094067800a19041178023044208440d081a70352063c47d801391ee008c139847f099e004c17c80010442047c4788be1097227344648039036e138c1138a430f92062451f8c14807303ec212841c8047004c17c80010442047c47880230b760a8c47d8be1139a1da432e89208047004c47880050c8208cc11788f7110e20842df88fb139a19bc30440138e82004c1da88fa8027019c27f84cf05f2047c4788039002611fc13980910dc201bc247808b03f216ec330894d0046035a045c06700de123c01c847f0dc2024426782db000a252c0008221023e08640b388fb17c2295c540406f939a23ea01cc8f100ce0be4000808b091e00e42dd82a311f2029447d403991f6001408f89a111e2019c27f882102be13bc27a8221007230844d240398002001408f822100ce13f427a84ff0116123c4d0894b043233940738427185203246098b8b035e2bec54681550ade08bc4e580e5176e319411487990bb223642f2823311e215ac6508d17099e33d417c85eb13f2274c31e816f0ff209d41308111161e00e45d0884112ce1b6c4ba880b040630742908c6d01b631e403740a5899e088408f8be101ce19944e9866080df3204037408b939a23ea033c005023e03340458067099e02940028001023e0334045806704420be447880df0b760a8c0f488fa81bf03342498001000a047c045806703ba0be411089a10c8208d447d8be103d2140c1c58377084200dc54c8416814b142447d408b893e0f3c1e685c080cf037c00280010116004c0528c13019a11fc3708091099e0b6c1398b8b035e2bec54681550ade088450389cb01ca0be4632811f11e206a41268493031e3074261806703e616ec3308ad70046035a033cc65000a2e2c0d7800115f62a340aa8221140e17642b789cb01ca304c2cf85e50bd632845a481071a2e23dc33787a316be33d408f89f911e22c4c2858b0f18f22e844e7882d160621f45008c6d190223ec672842700cd037e1dd88fa81af0f844ab817b0479029608f824f0512003405283928117037c066808b099e31940008221023e23c40d3824d09262d241018c6d11f6339450c8be101ae19842dd89d30372199206bc4270bd600145c581af00022bec54681550ade088450389cb01ca3194045822913da176425885e51a2e23dc3d18cf513f2035c08f822117c2133c17c837f0d0203dc212803713a60e4a06bcca11606019c45280d70f29037e1dd88fa81af045c43e408b8002022c47d40cd939a23ea064c2f90442047c11181030562117450d4055839201545e7406f979a019e5e48d0f1126238c57988e519d2113c67c855080ab184c47b402194622be451980208003000447d4039904228cc0c6823a80030ed447d80050072067c53484d500022954256403980720154478800111ee20d451888770e6e019c443800080cf21b4435864b08021cdc28f821511ee19bc4648835104215ac4e2870518461c742b387550f1215542f68b8480ab000444388f7007219bc464883511e22954410813b1052177c2c2828f056610c201cc9cd11f500be37b88230fa9000601788f10072000427f87b516e100060178039000a1ed443480010442084201cc9cd11f500be01783b511f500d617383b0805f133c00088fb077613fc42d88f110421d04541802f113e01ba017c4cf000223ec284874110b62cec4f180350cde23dc117802f00cd00d647d8001099e14243a08b3b13c600e447d80010776133c28487411676278c50688891102001427f88f110b6208454184ef09ea12e417c8895115e22641138a4710d2000c01a89a100aa107c21082831436097c190849b010621dc3a289c90ae209d459f8411020e033202ac00111f60eec267850910b622643a088f11676278c27f84b90c7a) (ReplayFast.packedGroup 6 0x1e63c85eb000d01ce2138c6500b6111468b8cf50e9a000447e80050442047c5c58043012e118c12e809b084e016c2228cf50e9a000447e807306e2016a039cca101d220fc420807318f2024c2b5807c81d3000447e88f700b611145a48ce51942025c6328d1719ea00144fc8b8b027231e458785eb06a2272c07284b10bca238447288eb082a0e3420488931a1e2f2458189cf00da25d45a984c1037d026e57d812702c622ac5448b49030e0ae44e580e50962179404d839109f20dac539807f01ea034204dcca119ca004c41f884100e631e42f588e111ca23ac20a838d0812224c6878bc91606273c036897505762d4a009cafb15120ae44e580e518ca345c47b813918f20aec2f588e116a6239400940938bd62d24672800111fa025c6328d1713f200145c58a8f15e20ae44e580e50962179447088e511d610541c684091126343c5e48b03139e01b44ba8b53161e06fa039c06f11e1016e00088fd11ee19bc478805b00e601de47e85050f6a05ea039c8fb19ea109c00088f7000a23c402d88fd0e9a15ac0398c790bd631943d18b5f151a2bc42158b8b00ee304c2ae8c290f3223642f288e11942339447288eb13f22c3c0df856f1396039411489cf16062f24687840b071a10243508a0f19d22bcc6408c6d040625d45a48b5280fb20fc42080e905b901de47d8ce519ea109c00088f7000a23c402d88fd0e9a15ac0398c790bd6319404b8b8b151a2bc45a482b91396039425885e511c2328447288eb013a208461487a316be27e4155815f14f201dc5508a9f15de275406e811080ef13c45a9897500da273c5818bc91a1e102c1c684090d42283c6748af3190231b40b6887d105a2c3c2e5407391fa01cc09c405b800223dc02d88fd11e219bc282883f10822b2202dc05b00ee088408f843b11f62f8442f811d102a0404318405b9a2e23dc0028b73012231e42f58b8b151a2bc403b8afb02aa15bc4e580e518ca016c11489cf0bb212c42f288e1000233941ef818d179a32046368203031e25d202dc8f7000a2dcc04888f110420d9c1b6837f023e2cdc00088fd0cde0884021829701260f4403e82b50632016c02e85a10eee034434c88db0c1624b419b8a9108060ffc0bc4093800a01dc08f8b37012501de478800111fa23dc3378077078a29bc2da86e880ef01dc0028a8d15e21d3400088f713f22e2c63285eb02ca11040478c791692026a0b2c8fb11ee00145b9809118f223c405688210bd60dfc6328077046a047c1098b37151a2bc43a6822113f2000447e8b8b01ae070c6728b4901360aa421982a70d8a059441f884110c228d407982dd0a3e09142c2821d174627f45d4416599ea109c2f588f70f462d7c5468af1085600145c58c130aba30a43cc88d918ca179463c88e111e22d2415c89cb01ca08a44e783df11d60d9c3a6800111fa19bc4fc8b0f037e2d4c4ba820318da32045e68bc91a1e102c1c684090d42283c674840711221e5443e882d02961f2c3e487e90bbe2a2c28f824709ce244c083805d082e107c55c414b86fe2a34478875d17562754104409b91ee1e8c5af842b18261574614879911b217944708ce50572272c0728229139e0f7c68b818d161e2f340df814b19010246478800111fa19bc465858b027228bc04d8b25107e21043468a350a6501de1c1800500862dcc11980ad11e2000447e88f70cde088403b88b313ae18742828b0710420f1441f884105ba1a7c51a85570be901de47d8367000a0e0c00088fd01222dcc11a811f166e02b447888f70442118c0e180770f921f2c0cb84b3034501de23182f507060a4414b8043000223f43378221023e1d744a8816500ee29cc21a82450966027a0d1c319134a0fb20cbc2950e9a27220c7ca8d15f605545a48b52831b33d40c6413787360bd40e1832f08420caa049c2f507060a5c0218221023e0abc156815d0126056409b8bad090a01dc03f83d2831b23ec672842708d104de040834b06450496459866f119221fa07fc40f0f2a23ac4488415080e0e345a18454814b2d2415c408f91fa0f4446588fb05e20ecc3e387c5139100fe2ef8828801b000447e87cb0f92177c17e800d05120e4404880a508f20a34228803f011e23dc11788f100f20b6407f86fb0a862df42da82c0807f0b7c01f408f91fa20d433788c9169e023a06cc741042a208444388290eaa1c1c09240358bbe21dc3a0800111fa1f3c47b866f08fe09cc26f89c910520efc04a877b0eea183447884e1048e187c273866116c6041c26b85230a32036420f8ab7181a0e7c1a2838b006903ae410855712dd032e11e8665174a274c075823881571d0407988f08133000447e87c90f96177c3a089c910520f24065800111fa1d043e487cb139213dc04a85df01560e44337809903c223c42b180f30a3e139c08385230a32036434140cb83f2198409b88f08133000447e87410f921f2c4e485df01562834337809908a223f433784dd11b630fc06583f0831333a46878a0f08161a84204838c8133000447e87c90f96177c3a080ab11e20264079810709ce147a0bdc83f10822712030c50116ee05ec43240258a02041426d822f0e5e21dc3bf84810912037c0b980310ece277c03081c503ce0094068417b8c9619143de414b829631b20b7c05304b601fc132416b91ee1e8c5af8c1316a625d460e84c311c6)))) (q (q (ReplayFast.packedGroup 6 0x19bc110811f015a0dfc0a186530742035c009802107a220fc4208a0d0206015c3e587e10fd2147c03288770bbe150c16085c30a3501965f086970cca05bc53a4057874209cc23f875d00ae0b5c11e40218016004c556837f01ae0bd417f814308fe088408f8021000223dc005865311fa004c55682ff02860dfc3378b090c961914342851f092a23c4599882b020203ec3d6868080432f843328053047201fc40a832f0cba02bc1a4834508b608b4483401386fe035c005827308fe23dc0028221023e000447e82cf05860a2c1b88b7311e208cc01083d1107e21045068a3515822f8401e806501ba004c03e40218ca60bfc0a182730e8211fc110811f014e2b045f0818510ee2cec584850f0eea040430687ac80271614186400b800223f447b800b07ee23dc010800b00261cbc3cc8c13000223f44648835185219bc3d18b5f000a088408f89f9171631943fe82f116a212fc47d8ce50ed2022c6018c790bd6016457d8be10cba2a2411e8a4509c610ac124880b06fe0c7c2ae8ca108da23642b785e51396238407288e50452273c581808f0002002c47b805915f62c3c387408f92ce25d41018c6d19022bcc674844b1422023c1308d050bd20f8c0fe408f811e240446e81c11121023e21e81ee80b323f441a88770229004e00088fd07ee010c00088fd119220d433783910ffa2d4425f8955155623ec18a8769013a0afc02c884b10ee0452005c00111fa23dc337800b0a0a20fc4208ac911e1002e00588fa801f2d7c47b88f1151a17440e8400b8002319447b87a316be002c57d8a89085633d461480051716109c3cc85eb001e304c2ae88d90bca004c6508ce5011e004c3a0800111fa23dc09c8313107e210451a408f98f2238447288eb08da15bc4e580e50452273c5818bc91a1e102c1c684090d42283c6748af3190231b4101897516922d4a042ca8916920ae2009c00f0042109c000800b19ea23dc02d8d1719ca02141e8813918f2004a042c00b0042339402d8d17001e109c67a808511ee002c00088fd0e82047c1108be106fe035c33282f5001e19bc46587c1145e257c45788b112e61a043d287f901ee096443c8261008a25e43b687fb0f1e120c4d6814d11e1021663c80138bd631943cc8c2911ee1e8c5af8afb151210ac0028b8b1826157446c85e511c2000415d80a51396039411489cf07be23ac20a838d0812224c6878bc9179a3204636820312ea2d245a9400f80422a8c3cc84270e82000447e8c65001633d461488f70cde00145c58043012e0e4415f812711b233945a486610bca003c110811f0086058c0c3846311560dcc0938aaf04ba0e4404e8be105ea1a0440a80f711fe0f5c25d807f041a0ba411b8907137a04ac251400f9942003c17e82fb048628ec478898d0ad608dc16e83b30025003e110811f0086058c1b98aaf072202745f080f7148a27ec47f82e907ae12ec042800e8017000447e88f70cde002c047807711e1023e47d89f90982023c58781be811f33d4213809318f231943cc8c2911ee1e8c5af80010016130421580051716023c609855d11b217942f588e11942339447288eb0ade272c0728229139e2c0c5e48d0f08160e3420486a1141e33a45798c8118da080c4ba8b4916a5024e47b800111fa002c09c809111e1023e00088fd0016023c04888f0811f23dc010800b000200142138c6511fa33d433789f91716024c27683b300e621a4551825d0722118c04e811f000223f42fe899f0d76027c1e3863f0e12020404740918e8215ac03e40738722047c17e8072811f190c11e407393f60262005c00b000223dc47e866f0a0a20fc4208116801723ec6328cf5004230a447b87a316be27e400080051716109c3cc805b1a2e2c3c039800b1826157446c85e5011e31e42f588e119ca2d241a889cb01ca08a44e783df11d610541c684091126343c5e48bcd190231b4101897516a613040df408f98ca00843cc8c2911ee1e8c5af800111fa001402d8b0f00162e2c0398c130aba23642f28d1710ee1cbc21380ad19ea19bc11089f91196023c672809b107e13040df856f1396039411485eb11c6206c3e0809116920da45a98975040631b44f683df11d610541c684091126343c5e48bcd114a1e5443e882d0296046c506865b0d6e12040ab86590caa177c2b98844812300140488b72813721dc47e886505e2191406440738042000447e805b06fe02b447b866f0442010c04e82bf01ae01cc420809b06d2015c28f864b0155026e1e88005015a047c00088fd16e6084c38188f1046a04dc071807c80e7008455182f5000223f4231809d10ee1cbc1bf80ad11ee19bc08f88650c96191440f8c070d0a027c0138a4501da190a02bc75d047a015c41588f080b714042764021800223f447b866f023e1d3402d88351192221c3fe82f111f612fc3b48c0300e6000447e883511920bc43e487cb022a177c331802111e101ce32e8485049223c4410805480b7000447b807311fa19bc04d837100b5026e03b88f0812723f404b8b4911ee04e458783511396039425885e51942345c672800700da25d45a984c1037d01ce47d80730f32304c2138c6500b6111468b8cf51852000447e88f70f462d7c00289f917162c3c005855d11b21794049837100b5024e6508ce5098206fc2b789cb01ca08a400381390f8220fc42089c511e1) (q (ReplayFast.packedGroup 6 0x60c0c384bb01f9003606f80cf1265002e0018105000223f45de811f015a08bc110800b11e2209c39784db11fa0bd41bf89fb1166269c3d785ff061222ec3e988c3022615e41968a2080171cbc00088fd177a000c26d8105000a08bc110811f14fa067459884f909e6004c1bf872f000223f45de8003000a047c5988877001622cc4d387bb00c2003c1e8802480170014001811f166221dc1bf82f50e5e13e4279800111fa2ef400583d1107e311c4a8800c80272f8433280131166269c3d781f70bfe0f4445d87d31186037c4e9801d0031004e08f822117c219941bf82f509b6004c1e88c4713a6007407b401385ea004a00ec0370669006600088fd11660dfc397811f04422f840018105177a02b4117816313ae06040638113065a1acc478401392ee047c1108be1001621e432e87a513ee004c56280370241003e32c865516f2177a006c81b0006001408f8b3106de0dc443b872f045e088453e819d000223f45de80ad0142185424082d50bbe09d44988335006e02e4478400b823e28f44bb8a5f01c2247a001c8fb11ee000447e8003119220d43378221024a1ff41788b51097e1f2439b800d004202041a589fb15860c7c13082550046002c05f8661048e03b4380815910f205a4233400b800223dc001800b11fa20d4092801d001a0084040866f11922d443fe84bf06962b0c18f8261004609544fd83950716001447882f10f921f2c04588b1023e11fc139800f076600640c18187003e276c27b8b3d098e01d40874019803223da007c427001a304c0028b8b11ee1e8c5af8001000623f441a8125003a0084040866f11922d443fe84bf06962b0c18f826100462bec544842b0aba2bbc0458c79194217ac6728c6513f2345c58782bb0ade272c072859f0bca23844728a8d1742259c4ba8c1d0986273c581843d082a0e3420488931a1e10dc6748af3190231b40078a00803f08d44de816714150066139802f0696007c00c87370442058c01b876f12f2035460580ed0472021c03d8359117e103431c817d0c6607d436e402390ee1a2417b4021800223f4001883511ee049433788c916a21ff425f8a970442047c48f80210016000447e8003106a23dc00e873711920bc43e487cb0cde1ff445888af023e28c443b89c90bbe11e4084886d11e22214519854f09c21abc0a687630d55008634b87690cb90036005800111fa000c41a88f7024a1cdc46482f10f921f2c3378b510ffa12fc54b8221023e010c1c887db01ee01fc00689c90796090c17b401d800223f447b866f000620d44648b51024a1ff425f8a9700160bc4110811f06fe10043f389fb12a200743e587c90fc21f943f489c901ee1a5c021804504b203bc32e8c0b08b61184511897903d609841a788f1064a1c441a483450b2226f409f8023047d0076000808b000723ec005800111ee000c4d388fd0cde0074282883f108223c41e28a3314de2c440c5802104862ccc07d83d111e209cc00088fd02020c1c034893300f90086410827c803b000447b800311fa19bc26e8b068037006400f8081102a291c10a89fb10120142009c15b0605000e47d800b08fe000447e88f70cde0014110811f04e6004c00183d1107e210450684df0036088408f800111fa2f8404888f08037138c00d800111fa23c451981b88037199411e83a50e2e2b0402982e305ca137425f84bd05860b1416389bd12be28bc5518a4d05fa198411c8035067d000e009800b04e623dc00088fd0272000c551801d05fa1f2c3e4801b069627ec478880b104218e41238021009e0b4c4a482388043319447b87a316be000447e800b0026130421580051716007417e801b13f60e44609855d00062a8c47882a30b761d043e587c9072a0e2c410880b0c720084123800b04e611fc00088fd11ee19bc4e484e709da0ecc27b83af020e137c03d81f517fd008657d8085139603942cf85e508da091c2e88a7906962bbc09c8ca10bd609cc213847f19ea19bc110811f13f2293411c808706b21a6426384d7091a0b145a48b3d063e2a340b1826114ae0e644bc816b10f2345c13b8020806b017410c4021937a164a00dc00111fa00743e487cb0036000c009800b0e8223dc3378221023e00845f089c909da0ecc039803480430bf413984e3158208f41628c030c0a2d3a00ec01b00062a8c00088f70272004c00582730e8223f4337811f10d21aec4cf8b330202015c110811f003a00f4026804b11e22b4c17d85d10041015e2718057010223c42e88215148e0144561405784e62b0411e82c7152e28b417d4051949e0bea010ca4700fe014200dc00111ee002c3a0847f11fa19bc110811f0036007c04e818101de03ec2128a0d014e302c599885900a6013c435899f091a210c17d87750f961f2403f89c913d61f7a001c00111ee04e4009800b04e61d0423f88fd0cde088408f82cb059e0b0c053805700160b2c00082730e82047c47e80030f961f242ef89c908820a341528035087e23c404380f30df5000e005800111fa047c47b8139059e029c16182cb002609cc3a0847f0cde0884434899f066e2ccc046810709ce0084560800307c223c411989c5187214c202bcbe109c62b0447881b90b76015c17e843f0c0a0d044fd808d098e135c1ca838b167a05da02bc99f066e008647880630ba2291c4814013801611fc00088fd11ee) (ReplayFast.packedGroup 6 0xae420d401d85be0072009cc7918da036c009400d94ee0034477401d80820afa006c8f1151a003200dca770dfe23ba00cc3f90fc5004e6408066802333a4005400f91f633942138188801b29b40fd400b8896001e227846e800b02c40598ad480071f044b5400191f6000c00088fd000e001441a845e800b002c00088fd000a088408f8505132e26fa002c00b000e1cdc0028003045e088408f800111fa003441a888711e215ac007808901020d2c0dc85bb0432066c00d82fd0f920ca44fd803f09b213240d8838b072a2cf405180c102c5003e005800700060004006808b11e2208447e87370ad61da444388350442047c00785bb10d22c7415187c9007e2f8432e89f709c62914133825b07ca06d425d84bd12520e9c05d8af4801f000447e800b000e1cdc001800d011623c42b58769110e20d4002822f0442047c4cb86010432003c17e87c9007e2f8432e89f709c6099c60183e50026249449484bb097a0e9c16882d3037605fa007c0050006088408f822f0432000447e8997001a022c41a8007032211940078037009e2c0416582c9059a05d419b400f8006066c00088fd00161cdc00688f10ad61da444388350442047c17d8553152e00fc5eb400d800e117c00140078442047c00088fd000e20d400687b500221412006c00f000223f400685bb037223c2008c869132d003600280030442047c11782190336004430080010016001c045800f0696003404480790e82136c01a803702c6061c01e88f0802712542468c028023001408f80030442180400088fd000e221c41a800b0e82295441484450c8a192c28f8011149a23c406c8b8e802300140018221023e08bc10c8553138a23c2007c0030002001c03c88fd0ed2221c41a87410442047c1938011015216ec434866111e2210c17d82a30f961f24138803f17c219744fb8a451582003c3c98b4f01d619ea008c001000e23f43b488350e820014001822f0442047c4cb8601002200dc333801314aa111c17780490479004e5f089f709c61994135825b050e1e4c0de84fb10990046002811f00060884300800111fa265c0038327020a01e43b488350e8208bc11c82711546111429c8be10cba06f4560884f10761e4c1aa40078016088408f800111fa001c3da8869132e01dc4784007800601e426d832700161d0400088fd000e02241a58011004200d412182dd0ad623c2008c34b000a0884001822f001a022403c84db064e04140058741023e0004011801300020884001822f0016041426d8023069600340448079064e1d0408f88fd10ee28f452f8173029e00940088029147623c40af856b0036031417e87c90d3227241d98129021a02540a24013806a02a401b860102c6061c01e88f0800f000c03c84db064e088408f800707a2311c48f80130016000447e809111e1004e5f081630cca00dc02f40078f32000400584c1000a000c26d8c65084e041467a8741185232841178221023e27e45c580070006136c08287410442047c000881b017a004c00c87d3006e2f840b18665125a247c12d826b0f9a0a1c4f1801c800f001c43b8a3d00621f3400f400795f62f8423688590ade345c587870f12ce2d24672879b0a4a1ccc07288d9000d00f61a582210ba2006c03580c512160bf41ca80710d32043c0868a4a806b08e417d80b6804b076411c402391fa14843e0896b0272202c43483088043000447e8841107e002c3a0806f11e1001e03685e5000d007e057823c803b1e4c3c3401980160014110811f000608bc00088fd0e820c4c1c787c110d2180424a896b020a1484405813906121aec43b80cd147a25c452f8413123e05440a380c307cd004e00580050442047c001822f000223f43a08313071e1f044348601092a25ac0828521101604e418486bb043206744ef884304aa1fe40668be10cc9002e005801300320dfc06b4013800223f45de800b106a14140094019800223f45de88350a09004e00088fd00161da44438835000a000c1178221023e29f459884f909e62ed45de837f0e5e2e6c59d8be10cba121440a8681010612fc25d8977169e25f4439801313be098c00c88a907ae0e6c0b0401984c62e5c1b288a88027088408f800111fa00dc4e0816301e22cf4348869304be078c2e4400f84d6213c0ed8ac08017000c22f800a801b060c120400b8016000c26d8105000a08bc110811f14fa067459884f909e60bd41bf800d011202041a5833b067a09d4138861907360d9419a8941006e0b540688bff00e2034c087400d8006136c0828005045e088408f8a7d176a000447e800d1166003c006800111fa2ef4282400f87a220fc62380df123e004c007877e80272f840098162801b0dfc17a800b0006136c002822f0442047c53e819d176a2cc400683d1188e00640018005023e2cc45da822f044229f40ce800b001a0f44623891f020a136c06f800111fa20fc1bf80ad0efe158432c86550bbe0074041856d0ae602d45278157019500760018c47123e0bd4002822f0442047c53e819d166213e4279800111fa2ef43488845097e007426d8105136e09544e981d31435007619a80490e2e075c08d401997c203dc009c665006e274c4ef400d86fe0bd426d810509f213cc1178221023e00341bf82f50e5e136c082811f10ee28f452f87cd12a100360068843006e03dc0b1826b152e))) (q (ReplayFast.packedGroup 6 0x23d401b81a111de20840338055105600c4084878f0b021f240e68780803723bc404801b11de23c447d88fd11ea28942b684b311e2002c477819310ee23f447a8053080a1914423401b8bd631e40058c65171613044798b0f0a2a15bc3f980e50452273c3cc8c2918262d7c47a88f70f4610ac2ae88d90bca238402c8cf511f633941ef8b4916a625d41018c6d00a232045e4800f080e22443ca806510f9004e17c81a907122bdc1368930801723bc00588fb139a166c478400b801600dc103806911de00dc009800b129608040fa805b0045004e47788f10ba223c447785a111e627e46328a7709822c3c28a856f0836304c5c5855d11de23c45368a8d003617c43cd80e50b3e179447a8975098600fc60e88f70f462d7c0058037129623f40368d17169200ec43e8a0118da010c47d8637002631e402886e50bd632042078afb03f622442038ce501cd004e47a88f1171613044798b0f0a2a15bc477801b0be21e6c0728c1318ca25d42618c1d11ee1e8c5af8b49007621f45008c6d0086106c2ae859f0bca00fc0058037129623f40368113040207d468b81a10e6e23ec31b8361084e01442078ce5087a10541c684091126343c5e48cf508fe02bc529802f106a0f8453a88af00561bb2005c00b11de23d4479800900c200dc39b8809033e23dc4788589009a04f42c485ad009a04640d6400b8016171c47d400b91e2002c31b88ee8017002c4e688fa8017002c47888f3023e00dc024827308fe127c24b82f9034e26ec51b8c09068e23ec038803907121bac39c400b806e002c47d806b00d1002e477880911ee002c47e88f511de1f042c480570b562992005cb8b11e6130458785150ade1fcc0728c1318ca23d4478801b0be225d460e85a5083615742cf85e518f217ac47088f70f462d7c67288fb11fa01b468b800b00be109c67a80130e4e21f45a48064801731945c58c13098223cc58785150ade106c2ae87f301ca167c2f28c790bd6238467288f511e2006c2f88975098601bc1ef8c1d11ee1e8c5af89f911f601b468b8b4900ca21f40228a0115f631b40068051190222442038ce9084e002a035c2ff00d501c61828b1a80db01b447788f10ba101be63c85eb139d01b632988fa80d7251c50e89de80cb2c3c01d88f280bb27e4323403791de017401b88f500c2002447940618be623f201bc8f500ba23f401b88ef114623bc2d088f080b723f431b88f080af23f416e8138806f23c447d806b00ca017447e8a8d11de168437485eb18ca015c2e8801714da1e646148c791716304c53b84c111e62c3c4fc84f1003601845a4856f0a4a2dbc60e820311b203942d2803701b631b42f2803f19020144213840f00b6004647e8d1714aa2bec67285c50f2a2244008406b91f6015c02e806500a72a342138cf511fa23bc2d086e90bd631942e8801714da1e646148c791716304c53b84c111e62c3c4fc805b09e2006c0308b491a2e00d42b7896700a63074101852516de2bec1d485a5006e036c63688d90b8a2f7c01f8c8100a203fa032c06500d323bc2e888f080cb015c479822f023e008a031c05108e9015e03188f300ba047c032806911e223f447b872d0cde23bc2d08bf70abe017c4108057110e25b2034c8f311f633d44fc80630f322e2c6098b5f098223dc3d1842b0aba2c3c28a856f139603942cf8c29176e2f7c63c88ef00ba23f4478801b12ce25d42cd8b4919ca3074101813118ca00ec06d8c6d0bd621f41ef8c8100a21e545e48891080e003a032c05d00c6019447e804b10de23c4033c88711fa20d447b88c911de044c396866f101216845fb802f05d6206430389890cd6095c2a0840480cb017447989f900c62e2c2608b0f0a2a23ec67a8427000f23f468b879918262d7c26088f70f4610ac2ae856f139603942cf8c29176e2f7c63c88ef11e2006c2cd80350be2319457d89750bd608a44a782030262273c3ca8c6d1122229446f8407000d011647785a117ee202439b804480c723ec03188f111de194c2e8406391de23c402e88fd006a017447e88ef02261cdc68b8b8b14ee13044798b0f0a2a15bc4e580e513f2006c4b3897518262d7c47b87a3085615742cf8c1d0b4a10b409888f10b422fdc5368a8d0cde31e440488fb15f6185c50080db00c631942f58c6d19020144207806514a620d4464802f19ca22bc01582f114521f243e582570a8208ec31985810bd210f420a838d0812224c687843719d2101c4488b49102101962f58c6515f6345c47b87a316be31e45c58c1319ea109c4758415071a10244498d0f1686101c4488b491021018e2cd88fc801f33d421388eb001d001e5a1840f000d0186140896717160e04029c9f900a5008e479810509b6008a022c8ef0a921b944e8804480bb017447785d111e1017e47b866f11922d9c50b405791de180c02b405d91f613fc1dd405791ee23bc2ba89610466083c2d1821680a72d242cb405198f217ac48d404f8b4223c2026c2ed0539012e3978b9a809317444774045847e15d429440438bd627b201fc5eb11c500666368c81085e2f342078891080e006201ec8ef11e229b45468a7716a613c4479403b80361b0a01bc59d093900d63978809104216843fb803100fa0092018c7cb1055004620380108053047c145804f016600ea012c87702662c22011c6b102f9008640e815e803f) (q (ReplayFast.packedGroup 6 0x23bc0c98af8800723d4002800900061d0447d800d003a193432788f115be23bc47986690016022c2d6800700321e7c00880290516004c00b801a803b23bc00280030db21ec4478400d800a002400188ef11e6002c42b85d3001900664a28490800723dc004800311ee23ec005802d0115000e47d800911de000c005808b05f2067c2894009800a0024479401791e20ccc40e87d711990056458800b0cde001c29f884501e2009a008c8ef06020bf42d44005802223f40058005106a121c458866f11de23c401785a1000e1cdc404802b0c0e095c4438752802323c400888fb000e23bc00c874110421d6a008c8f111e6004447d89cd10421d04005888705f2001401788ef0b42001c1fb852f0cde24ec5ce88c1119a2bb45cd880d1672020c496889910f214fc37e401191e223cc00889cd11f50046003837b00160014477883507ee295433788d510f223ec01188991055001647788f1002218dc47b800b011623cc010811f033e13fc29a800511f5004600588ef0e6e004447e8835022600ac00a8025009e0bc4568862711e1005647888f311ee007c47d811f002223f40058835045e03e426d88ef10121cdc602804f000e118c023801702be1594615869b02ba00cc02085830029005e1bd8017003a258a00fc7370022002c47e883511de044c0158007110e1d4c46a875f11e223f4477880900161684410882b04ae12643e485e70aae19ec2698606802323cc47d89cd001623dc47d801f11aa12e408f82f9033e1cdc11788f111de158c2d081ab002229f200ac22b002a1d4c30585d4802308ac008401b80360be427f814912321baa011c2f9023e001c46688c106e624b4041871b02a61cfa00fc3d1106a23f40cf812e80370f0c18782528033094427f814901660dda008c4e9000d00164978004801f066c336400b91de23c42e888ef11e2003c479800b000e13fc18588fb076a24541bd84b906ee04d40598297144e1c0c2cd87510a960d6a007c9cd11f5002e478800b11fa23bc31b400b801623cc00488f4801723d4005879918522e2c26088f3161e14542b788ef13f22d245a98b6f0a4a039446c801111de003c2e888f080232bec387859707022ebc5ef80110ba223c2008cb8b098223cc58785150ade001c5a48b6f01ca27e457d870f16a6165c1c08baf11f6109c6728cf506be345c2f58c7911c223f447788f10036307c0b680db07be23ac2cd841518ca31b4031400f91e6001c47d835f11de23f401a88f08017002c479800711de23ec1af85d111e1002e5c588f309822c3c28a856f11f6117c3f980e511ee1e8c2ec8ce516922d4c4ba85a711e627e42f58b8b14ee130458785150ade117c3f980e516be109c68b800705c231e467a88fd11de23c4536859b006a319457d85e50016238443e8c1f06c601bc1ef88eb082a0e3420488931a1e2f240288c6d14262a341ae4007800e00dc4a5800e800f23ec00385c6801b16b40cc87bf0fe1001e00680070be623ba007c8ef001a001c2f988fc801b001c47a800911e5001e47d89cd000e23bc31b88f0801723cc587805c800f00dc003800b1296171c47d400b806e001c47a819f11ee00340078835024a31e468b800b009621dc57d85eb171613045a482b9139603943cc8c291826007c2ae88d9176e2f7c126813119ca307410180db07be31946368c8100a223d401b8007033e23dc41a812518ca339447d87a316be2d245c5800b0f3230a46098a7711de23c45468a6d11e62c3c4fc82bd07f233a422584b70e3d003e006800b0e5a23bc4048007027600dc0cf88f7119223d40d088f100be20ac2d08821006222642a2888712da05042ba81cf0b01003600688ef0e5e06ac478400d98ca31e42f5800f19ea002c3cc8c291716304c53b84c1006e001c5a4801f0aba236447a819f0572272c0728bb717be23841148d1711ee1e8c5af88ef11e22a3401e8a6d11e600d44ba8b0f13f22bec101800d0031003e4788037000e06a40d388ef0ba2244c4a5849f11e605c422988fa800f001c47888fd0c6e23ba003c0070e5e23bc47e81ab11e1001e47888ef18f217ac0058c65171629dc2608b49057223cc587851516de039411489cf11fa003c003853915f61c3c5a989f90e66080c6368051190229b463c879918522e2c60984c1003e157446c85e511c20ae44798b0f0a2a2dbc0728229139e33941ef89f911f6109c5468010800f002c00388f511f6014c4784007800e008c4784007801e002c47a8cf511e627e42608b0f0a2a2e2c47d8427000d003e477800f0abe23c2007c8fd11de003c2cd88f0801f23bc00785d111e1003e00788fd11de18dc478401b91e627e458788ef11e229b45468afb171629dc5a485c4801f17ac63c800b18ca2e2c53b84c100362bec236856f11de23c45368a8d177217c43cd80e50452273c3cc8c291826106c2ae88d90bca238447989f9161e042c1018c6d00a2103c6408b490b8a1e54448840711f63394674844b142212dc20583ad0812224c68b88f3006e003c47d819d03360ef2007c00b18ca2e2c53b84c100362bec236856f11de23c45368a8d177217c43cd80e504521e646148c130836157446c85e511e627e4587810b040631b447b8b5f129e1e5463c8c810bd631944488407139e2384028840f19ca33a422588fb001e008e47b88fd1192002c44388350e5e) (ReplayFast.packedGroup 3 0x11ea000c00088f2800723cc001800511de23c42af8007104223bc47d8003077e0d0c1e087410ab61d6a002c8f1001223f4005883511e6002400588fd001e232447a82f10f9223bc3db88210b42003400388fb04ba19bc3fe84bf16a2000c0918457110e1d04002888b005e0f1c192808306e608ac00a400f8006003c477855f11e1003e47d88f711e608bc001812d000e19cc177800f032a041448f819d0ee5003600488f511e223f4459800b11de1ed40d58be90e861cf433d4009899e000c00388fb00120a6414983890a11002600188f309fa13b447d40058016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800a00000004000000000000000008000a000000810200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800a00000004000000000000000008000a000000810200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800a00000004000000000000000008000a000000810200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 59, 85, 87, 103, 174, 205, 207, 219, 228, 235, 250] 0x40008100800a00000004000000000000000008000a000000810200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
