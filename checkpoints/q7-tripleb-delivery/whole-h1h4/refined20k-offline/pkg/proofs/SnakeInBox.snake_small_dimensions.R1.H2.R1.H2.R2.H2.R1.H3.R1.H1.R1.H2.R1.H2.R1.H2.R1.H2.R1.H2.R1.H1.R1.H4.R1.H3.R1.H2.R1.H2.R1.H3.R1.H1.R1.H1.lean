import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb956b236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd85a9248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x120890)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133e604be)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17a2ec5a8b3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11e88c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12be50278)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x2b7))) (.fork (.fork (leaf 0xd219422825) (leaf 0x110619430)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdedb624c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x145683286)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1121a1) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1408d0)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe9dcc252)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1478de)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11d80a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13b8c6)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xde1ac33863)) (.fork (leaf 0x15229c52889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10de14266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14267d284)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c668cb)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11862926c)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x14d693524)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1358ba)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x147e88288)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x108e0a264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x139842)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0xeddd4254)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x125e44274)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12581a)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12222408809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x134e624c2)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x116e2626c)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14c691520)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x5b036)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12de54278)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19623445883) (leaf 0x146685286)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13ae6e280)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x12a824)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c276)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x134838)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdcdb2362)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x13224444809) (leaf 0x143856)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f891) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c728e3)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14fe9828c)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x10a16f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622bc568ab)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11462126a)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2b452825) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x109e0c416)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13d673282)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12263d272)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12b826)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x111195) (leaf 0x1498e2)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x125643274)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd95ab248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1346614c0)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13683c)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x4f01e)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12ce52278)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x145e84286)) (leaf 0x1f63d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13a66d280)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb255d2b8)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xeadce252)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15369f28e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x128e4a276)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10e615266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x142e7e284)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4c821) (leaf 0x150870))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xce595242)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1468dc)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de39c578a7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x148689510)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10960b414)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x12163b272)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee5d53a8)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbd5732e4)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x126e46274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdb5af24a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x141e7c284)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15222414809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de39c678c7)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762744c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14ce92522)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x6a054)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x144858)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x132834)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4561234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x1488e0)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc157b2f4)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10fe18268)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdd5b3364)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19224444809) (leaf 0x144e82286)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x122894)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1386694d0)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1298a2)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x150e9a28c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc8589310)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e2226a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10a60d418)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124898)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13de744e6)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb8569236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12363f272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x15a6ad292)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb9d6c236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x124e42274)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd8daa248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13f677282)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13466127c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x115623444)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe45c1380)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc2d7e23c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12c651278)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d22e454889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x110e1a268)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x145683504)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba16c0e81b)) (.fork (leaf 0x15629c51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023fc78881)) (.fork (leaf 0x13225c4a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x128649276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc33863)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10de14426)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcdd94242)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x118e2a26c)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xe75c7250)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x130e5a27a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17e2dc578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe25bd24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0x10915f) (leaf 0x10960b264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1398c2)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee5d5254)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbcd722e2)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12589a)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14167b4f4)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1322240c809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x101dfc260)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f84e)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c678c7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11762726c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce9228a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xc4581300)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d84a)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x146685508)) (leaf 0x1f63dc798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x11a804)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144681286)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c48821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x122814)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13866927e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc728e3)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x129822)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x15069928c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 3 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc7d8830e)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x13365f27c)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec568ab)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114621440)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10a60d264)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x124818)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13de74282)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb7d68236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x122e3e272)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x159eac292)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x125643484)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x130830)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x134e6227c)) (leaf 0x1de39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63cc5d8b3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1368bc)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1288a0)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc357f2fc)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12d653278)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x13623445883) (leaf 0x145e84506)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xeb5cf252)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13625449883) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbfd782ee)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12964b276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a453889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10e615428)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdcdb224a)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xced96242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc6d8d3)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14f69728c)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)) (leaf 0x1f63cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x109e0c264)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd5da4346)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1418d2)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121e3c272)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xeedd63aa)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x149862)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13b846)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdbdb024a)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd3f8)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x117e2826c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe6dc6250)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12781e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1448d8)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13b66f4dc)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13c8c8)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722c454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x110619268)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12689c)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x144e82502)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd0d9a244)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140850)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14785e)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x120810)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1722dc5a8b3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x114e22442)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10ae0e264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd7da8248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x13e675282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8d6a236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13a844)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x15aeae292)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6360c6882a8acf20c429684248acb0624415439f873e0f5a2b1c5cf0b51158634c83d6870b0fac1c2406980d220a22afc2830512109441942ff84fa0bfa2aec3db0a3e17fc331406380c620b22adc82f05520ac403782d907b115661dc84ff098d0e9635383a50d59155e1f0852908d611922aac0f90591154e24384ee8a9f182435345458d5e233c356453f8ffe1f343c2880c8a6b15f428f45338b7216ec41f45318cbe2334331452f90661f0c46b87be8a5b1c6c38e83d68a3f19bc33483da8a3b20ac0ad81230311146e3f388328a330ee433786548a2f0a2c28ac3750695143e10d821d07a913e6243871d08c913b627c88b509e5139606480cb07b105ce414817310de05ba26fc2890e3220ba1b1c3630a8d1366109820f07a9085e10c821707a90806100820307b1135e64d8caa880f101c57e44bb880e2bea251c40715f112862038af6893f101c57a40b98172284a24ec0b91421126e05c8a0e893302e450644978172282a1fac3f5140912561fa8a0289270fd4500449187ea27fa247c3f513f90fde1fb89e6891b0fdc4f2448b87ee278a244c3f713c112161fb89de8907105c4c2447f882e260a231c4171301118620b897e88bf10144b1440d881a254a22cc40d12a110462088944883710444a143fd926a106c1fe892688af106c49140ef903603ba212c8310fce18343a54423849e0902210c4f9114613da20fc48109ed107627d84710989106622b8459107d104e41785f70eba1cca205c0c11049101e578800115e510064f4847913d50fe602f805c87ef276c1f089dc87eb27e44fd80fb891e20a407d883087df27a443689ea835328542568a168173281c1f28a08815726bc05589b08017002c4e089af136206a40058415082e270405c8975130a265c00589c3133e26a20d4c98910ce262a05cc9b1135e25ac42e896c8017107405c8417130e10544bc841312d210344ac81a907ea0fdc1fc840107de002c6548ca711d1002e00588f687df0fbc4824401880e243a1fcc40112390fde1fc892c87eb0fd449e41a98816252a05cc417082a10142068411133626744c4898b130a25d44bb896b12da25944a9894501720ff41fb8925124e248448a81a9122502e649a892f126202e420c441d933e26b220dc41b12220f74489441b87ee245220cc43d1049105e4bd83e312f91056202841312cd101620a8417080a0ff41fb8937127224c44928927124224540d38912882f10444a34415881a2552209c4130822102c4a44413881a255a208c93f00062502206c94d07be253a205c3f5080a24ea1fac3f907ea24aa1fcc40107f2246a200c40708022432203c4070816329c65288e68817002c47a440787de240a202c3f507fa24a21fac3f907ea24621fcc40107f2242a200c401080a329465188e4880b002c479440187de24021fec3f507ee245a1fac3f907ea24221fcc3f907fa328c65088e287fb002c47843f987de23fa1fbc3f5120e0fdc1fc8c9f193a237a1fcc00b11d90fde1f788fa87eb0fd41fb8ca1193e23821fbc00b11dd0fd647e83ef903e23e2005c81b11d50026004889b00150fb6004889900150fae004889700150fa6004889500150f9e004888d0015001e004887f00150016002884f000d0f96002884d000d0f8e002884b000d000e0028849000d0006000884700050f86000884500050f7e000884300050f76000884100050f6e410881d10750f6640f881b10710f5e40e8821106d0f5640d881f10690f4e407800a87a31fec00543cf8f3a002a1dec70900150ed6382800a8763188c00343af8c42001a1d6c61f000d0eae30e80068753186c00343a78c32001a1d2c615000d0e8e309800687431844003439f8bda000a1cec5eb00050e6e2f480028733179c00143978bca000a1cac4a3000d0e4e25080068723127c003438f893a001a1c6c49b000d0e2624c80068707125c0034381892a001a1bfc493000d0dde248800686e3109400343618846001a1a1c421000d0cf620f80068677107400343318836001a174c419000d0a7620b800684f7105400342798826001a13bc3ed000509a61f5800284af0fa4001424d87ce000a0f6c3e5000507ae1f0800683d30f7c00341e787ba001a0f2c3db000d078e1ec800683c30f5c00341c387aa001a0e0c3d1000d06fe1d78002837b0eb400141b78756000a0dac3a9000506a61d38002834f0e940014195800e0e8c002416b800e0e840024169800e0e7c0024165800e0e740024163800e0e6c002415f800e0e64002413f80060e5c000413780060e54000412780060e4c000411b80060e44000411780060e3c000410780060e34000410587120022081c3830011040619e800881ff0cec00440fd84f60022072c279001102d613b8008816707ac002409583d20012049c1e7000902360f280048117078c002408983c20012038c1c3000101be082800480db03fc002406b81ca000202dc0710009015e037800480ab01b4002405380d60012028c0570009013e02a8004809b014c002404b80a2001201cc04f000900a60268004804f00a40004025804e0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x712385c3e70e150aa6154882e901b0f84073422b845620b2116c22d105908c6118882c845f08bc41644a587ca12923fec3df00b902960528822813b0274411409f813e208a051c0a3104500ae1ee802a8fd70ac441742ad855a20ba155c2ab105d0abe157882e85970b2c41842d385a620c2168c2d110610b3e1678830867f0fa419f405980060162232c3e108c905be0b7882882e305c441447338e6620ba39ac735105d1cde39b882e8f8b0fb440647bf8f7e20ca3e1c7c310651f0600488108f771eec41945ad8b5a20aa2a3c547104d1cb6396882e8b5f1f1441945a98f8220ca2d2c7bd106502fe05f8824817b02f4412434d869a20ca0c7c18f105506460c8882a87e30f7c1f8444d889a2092221c4431049112e2258824888b1114412448b8b5e20aa223c4471049118e2d4882a8717169441542e580120e2a16fc2df05ca20f2208c82f0efe1cbc369407b891601ec4e789d1138e27144cf882301a226bc4da89a308222624043898a80f7118c4d787eb1046267c4d18411131201ec4c547fb835a064a3fccbad0d5a2eba3fbc82b0b4e22f42d54503948e140c52447f3850e0f522b5c00907150146028804b0ad5030e061882487670f7431483c90765107e27d841e8fd31fa4499446388c626e22ecc5d918e11fc62ec8c6e8fd7118c4dd47d98fb2257a3d2c7a512dd08165af820516c11f36188832904fa0c022e9c77f0cb1145600283d888ff2b5c0d88ad488bf2aa45468a84882f2d7c3388b60847f08fc43182468137208c04e885f013510562e785a4880b10c42d243f78b6a169a194c795065220c21fac0f905a10fbe0ea882c859b1f343e5883e8413145441941d1905e074416c82ac8363174c41581b1105105760ae815b07a902e611a882c81570b3441840a987ba0eca04bcb5f04122d82005c3ef0fd602e41fa840d13ee0fdc23f845f0016101420a841713ae27144ec8989133e02a44c489c512b6025c41140a992c625dc055898b1312271c4e2896b12da02a421c8824815726144b98983133226a405589bc88bf117c4c9899f134d11fe4cf847f135226fc00589d88fd706a451043ef946628c43f583ef14451fae20689f3092a1274246c1a9143d103624687eb08c626fc206847f13551fae4ea8463137226bc4d889d3138e21a44e24463881a267c4d3441187fa263a206c3fd08be26521fec4630fd61fc420684110fd20ff23f8c7d912c11fae3d289708fd324bc1e689308fcb2b8c0038ae48dff2c740028b1e84db1bfc4128bdf04da2f8237fcbdf0dfe2f823f0c7e1105e310c3c08c408fc331041898c428bb31764636872f18d517662ec882e8fbf322c1f68c8c8907324c0048c9488ff117c4cc84830f4a10544ba445f88fe1f7c3ec845e8fbf1e944b947d992b6257403188228faf2c3c3078b108f6305b441447a7904e1f3c23b85468f4b25ac034896c8f3f0f6c1f183d889eb120427a479d8ca619641dc83a107b51e5e00081cb038915364138477104e1f3c2de854c8f1f1534413478988ee15321c4c82703d60f6c1c483910a911dd6279837f03d60f6a2bfc5850afe15e21bfc4ef06fe13ca2c2c5810b0a147a3b3c32506050d3e1a788328ec7209421887518b9e110a397c7d7104d1c96048826704851c862728035013d1c660488242862b0c2418a883c8e13183435847078632043c17d40a789ca0f6401a80a6831320ac0a78123035a0622382c07910491c0e16c82db07b11bd603e808107a91bc614b829507a91a26185831710791a0e341868907b51ba6412844704f6110a372c35f05060d52369c72f105d1b26358856d0d4d1b166128761184d1afe07685708d771b94378883e89bf137c17d46b5953205fc54d45138a26144441f45618d361582359c62b07ad17662ec882c8d5b1b0c35e83da805b00b441146ab949a298a354c6b1114a1aaa062c0c510491a8e41584a90b5d1a761458691864a0be2343c7970ce91a1630687930ad11a06145867f864e0be20c5c18b105519ee257867988da119233ac2f9111e0bf2301c3250c05112613c8331089119ce62a83e918ad194643c818a8c7720940d680c68adb0ba42b64639984a309c3b5876d07b517a630687e70bd1188e0dc80c68c43031c41245458dde1512060c82510b6030230fc7bf118e1f12207c243111208fa034c069081e209230ecb831729186e5f583e717d9185663b86148c330a2c1a5435191160d4230bc28306990fae1f58c808c2b0fac63f45e58bca20b2309c75b0eb220fa308c4a7090e155a2f0c5cf0bc21684414460b8ea220c22fcc449113e112a0ebc1d70bf1180e13e82f88bf317e441745ed90621d3446e8750871b0e441c684bc8b971f9c2e545eb87260e3c25e45e98b2a1a9a2f3c52108c917961168883045d177627e8501107d176e61282dd184d1766635836918d9175e3cd82f88b9b199445186628b97183435345c98d7e20fa1f5cc7b07d631f229cc5390a6e0f5a2cac6950b29171628084fb0aea0e941ed45c38b52231c2d745bf8dd61aba2d0c82b02a615922cac69307ad15ee27788b909e115e6335866d107d15de25f88b9097915d63ed87e3107d15ce302865a8ae30ab444182ae85ff1e1c17f889105f515be35788d50d5115b61d883da82ef2a640bb8a9a8ad703e419381408ad31974468865a85ff1dfc3c382ff105d)) (q (ReplayFast.packedGroup 6 0x10241f848ef823a0be2476c11d065e0be2475c82b032e06940c743a787b60ebc1d3872c86d30da4416433b8a8e0cec3c748e9905e226c45c48e7905e11dc3c1873491cb16d435148e380fe020c1ea45b18b6a0dc42d848e18b6a12a42d8489586be225246fc10d0cfd038e19483250cb5038607180e11079234e25a84b307ad233625b82fa8bf7043c1ea45f38be617ec3d047758f1a140427945e38cb6197c1d1877486e312c425783d686c30d841b885e2918b0edc05448bf87b6147c3008664917320bc39b87350bee11d41ed43ab8e6a0eac36948b78e1e1c441eb48b38bea1e82457c11d0b6a12b424548a7861e21ca451c36906be16a2397c0850e5d226e3ae875f07b52266144827d051620bc44bc7cf0b4916ae0d881ab0b5522561b485a490e70bec43983028fe70a143f948938392203a447c02f0106042c015488d82b2055c1ea488b839a203a444c143028a0f62441c35f06a91926324864d0da51cbe0d581990212064a1b4c72f06d220ba43fc70d09be0c3c417481d8062047c015481b88520fc212ec25d1059206638a871707ad205e38a86050f411d9e41584a90b6a16b229fc30f04fa1d9a1f6c6e307da16ec29f40a59046029442c809e902b0184050481397122e8a408cb8917391fb65b28b7a8fd311645a747e596762d3a3ebcb3b16a9127e24f87d68fc32a7c55a47df953e2aea20dc41b15111f665398a888f4b29cc54743f987f2298a0d4c1a9147d1e7e5138a3e8e4306a451c46ff944e28e233dc673103a2ed2339c5e710362e7a2f3c5e710322e2a2f3c491102e2df2248c47f102a2d9a23fc4590fca2d4222cc5e708b2124423f8b068bcf1bfc59e44598b8a11644098acc8b8b125c4088ab6892f125c3f68aa0892f106c3f48a8a8837106c3f08a74891f13f427f85c488370fe43ef8a6487f30fdc24b8a4e87ef06a42478a3a84e30f7c009821707f106a624281a91451083608e882b02420fda00dc01d0036208c03c872080fb1bec138405d87be01f402f815100b9082e10686770cfa082c3cf437d89661c441f0848708de179a13ac3e10e2e14dc33d427384ea09ca078c37d01e10ff61fe89b508361f644e6448587fa12143d289b68bb319cc2ec48358ce620d240fc81f106921f66108c3290f3308c618486d984230c2434cc011825219e6008c1090c72f3c251485d97562f0242dcba91781214e5d58bbe909f2ea45df484d97062e5a425cb5b16e121265ae8b70908f2d745b9484589362d1a203cac1080d210e561840690832a5c556483b94d629fa005c00b14b520e60058a5887fb20e41fe8990907326344d24483990a120a24ecc83090512566428c88891b320c644407b80f6290a22bc07b1481002e03d800b1489103622b8a2a80f720e4246849d092a01ec20689f49073115c517483788ae28b2241cc8709050fae63c83ea8bb331a42ec483598ce17623f8cc650fe1208663187f08ce730fc339481f987a19ca389cc3b0e25186e61c8712897730dc25d44a397ba128a250cbdb094109b65ec861b04da2f9230dc61b17e120765cd881b970e20665bc881796c620565a687e58dfe2ce224dcb0d09351266585849889272c2424947d7960a124237fc47f0fca1bfc58187d716251bfe37f8b208fcb2cac596440795a6101a244cad1091111865678460893f2b2c22c447f9026127c3f28ac908fe2b623f2c7e515cd204e5598811953a1fb654387e994e21f8653087df9496125e51b848f83522892242c9cb083506a63ec81a9092e123c4f689c9090906a60d48a188fb326cc3d2c98d13410a46490829089af247c148448389ae120c3ef8c908907120c64c44d789ae1e943ef8c8e8f4b120c64b46738ce6314c3f08c488ce719cc62e47138e2631443f08c468e2719cc62d44bb8976313c3f08c44897719cc62c44a3894609b45f444a38c362fd2250c4a104da2f9a250c61b17e5126e24d84a10fae2c6a250c6ff1651126e5958b348933126424d87d71631126e37f8b2689332cac5994493892612643eb8b1689331bfc592449396562cc2248c49109261f5c58a44938dfe2c8a248cb2b165d101e203849108fe2b82248c7e515dd122625d848908fe2b7a244c7e515d91186251846108fe2b72230c7e515d51166250845908fe2b6a22cc7e515d1115e22b849b00f627c424944578352287220dc41b0932124424489ee883706a450d429188c21e943ec84590836115c3f44289852220c41448713105d1f466258329189903de38b846f0a521192073c3e1023203dc07345ef800218bc30385ee89eb13ec27a44059056173c20242b18f9e20bc3e883ef05611ef61ef807300ce017235fc091029e06b409181928cf30f8433c41cb905e0b6c35f41c58002072c14081c48e031f9c41887ed0aaa20a22afc27d0abd05b641482c1058e05b228bc8330f9e1c543de44f987c213e2063c517106500e6412804f0072031a004c5df00121e643808810818303040624449889220922b8c571105d184638e86108b87170c415434b869620ca1a9c35310650b2616488308a97152c41345498a92209a2f1c0070bc508a6114882c8f4300042f743e987d21e82398c731105d1d363a688308eab1d54418474f8e9e20c23a5c74b10611d4e3a98830870f0fb41c340a18142208a2d5c5ab1055169e2d3882a884f0f8c213480f8002) (q (ReplayFast.packedGroup 6 0x1a2c34783d693e720bc3e7898693e30494006803113d127be415880b07ae14e4219838a93db0f0c36442df819a033c16f84e492870c344a145f98bf220924f5c1c903dd27a61ea86f50055279e25583b28ac7158c41549e59532160c54d49bb8a5a26ea4ebc07300ea0f523b5c2dd05e220c41ec876b13ad278e5dd8c2d13c32f2c60e84a11103266c606477b8b6e1dec3e2422d910208b23b0c831064e0b42175c2eb0ec220c24efc43508660f5a42fc82d03a621621d1c3a30b9902fe05e885f017d277603486a6916b20ac21a88b493b716d42a349d98dd61a9a42cc82d046221641154939905a27640ea8939105d27664168259046122d608d810713b220aa3a7c8310eaa22d43a7404180820302031c063104527662da83710b4d275e00183da93ab18243d049d38f9e1f1a4e7c6eb0d0910de21b892f139d274638a862b1165273e411803504b2028a4e6c33b0ee1272e41585250b6a1fda4e4c79308491c26375870892cb20bc1eb881912c9270e1eb852d0c1218ac3d049b99372209a4e0c4a9098926fe2188824937b1c344ddc7e70f8d24be218892f104503ae41380eb01d2151c3e7882e937314943d349b7882e2da24dac253042a0902478c42b11e1055641989210d1a16a204fc1551051015e04e8057013d24f62e3893c93670f2c22349ad819a033c41e49ab81660f624d4c30f105e11dc3c184be934f173c470461790660d7c30b448587fa12144b589ae934b136448349a3885a12c41e388c492ab1e4c2a989550ad1158e21885629203075c4bc87a090c71e3433688ca8e43100451a8291133e1c8428186aa8fa31f44480425d84ba218a25dc7d1097509b612e826c906f100441b449f9246127a22cc40112460a4422c8b548927248c249449788020a4424b8aba8933248c24c48459246211222bc40108ad1036200840c83530a4420081a880f7100403d45e78522248c20085e7173911fe2008923052211fa3f4c2910802248c3f4441b88020a4420d46738522248c200867289230a44200892309222dea4d0c29108021c822e2c401052217124bac2910802125c55a43f988020a441fc43f788020a441fb448588020a4424243fd88020a441fe483b801620ea40fc7d1103d17663e885d8906b1f4441a47138fa21c4a30dc7d10c3521a64ba886890cf25d443344a184ba1282251c25d17a2128a4cec97517f9266e4ba8bfe83af075c41641bb86f20c8c13581bb05c9105620a882a933309f44184997824604941ea499588be29b453b45838b0e160c1ed47958f2a0be2428c0a310a202824c9c82500f2030a4c8c32f023e0be24c7c3cb0f26196a4c6c82d04a617924c3c70d11361cd20c8c82b023a06ac0c84985984a1dc46134983905606b403b818e93030a4420083f70a061aaa4bfc3190226224617d889105f925f6318897b8dd61b7a102c20516a62cdc59f49798c4a18a41eb42ed8ec20bb441849738b6a209a41cc6fb0dd6103a005c401107225e451a897712e6002a4bcc457001525de0a48a2292eb2fdc1448bf8880310044134923924620b212ec25d104525ce206807a924f20ac03b81b3124d25c621783c5118925be19282c892db067c26b85468ee702144834111822225823b8c7730ee20f6a054c42f078a02a22fec5f10bfa1e824b5c9c701a227124b4c0430de620921d7c82f0bee19641d7872c92cf094c12449658bea1b4a4b1c42b085e0f5a1d6c04512c10e861d483a10d610e8e1d683a30d612586017802a917320bc1ed88b90bee0ebc32c403d805a00f40154305864e0c124aec60d0ead1e063c0895c92bf1dfc23b857692bb0c4c417495b839a25660ee880e92af02cc11c83d892ab181c1eb44f1870213c2228c45308a220fa4a9c82b0332044c0c6495182260c4417d46558a3e19541ed494f862220ba4a6c51f07b617dc32c46578cae19624a5c3290cbd081e10383d892930dd41aa494780ce017220ec4fb08e2107444e84c6928b0cc449f854892870c1c41e4911905606ac488494184c2246a49fc29d06861112485c4fb07b50ba6353890b0d620ba41ed493d89fa13ca198c33104f2111249dcc1b18510e161b28384915b0d9c1c34549904e1524456854a87fb267c1fe49398f9e209a49bc3bb0139135e23b88268523135c1dd8290926b2cfc5a9404d8142013404e4149948e0524524493388120f5a442c8310156221416849319812306a497c0cb104924b60d9818c9257053c0a883d49197197c465866092530f0432f492790560664084818c924b0e041ca85ec92472bfc0eb8b0092431f9c1bd883084bb2f4c12e8bd491ff0b5c47f491f8d620ba4353491d9532160c54d491b833a065c41e446788ce119232bc89d0cad1e261e5882481bf067c3c4882681b3271c4e280d901be0f6248cc46507ad245e1c7878e922b2e945dd4913905606cc488c11d0ac9243e1928302921b011c44741df83be203a485c5ff0d620eb433245a1835a1682484c51f07b617fc332490784a6090232ac5f70ca9078e25f81e30989241645684c09207099c11f40b981720f62480c81f0c360fac410848d0c2a127247fc2d5107923f60fc823e91f706b441248f9894e12ac1eb479d94ee2a323c3c66f02be058c2e683c30cbe1e6c18187870f3923de19388ee914b0f2c342444d889a229422348f5822623ce18882fa91e3) (ReplayFast.packedGroup 6 0x6a64c481a88bcf245c4c48a5d10ee179a3f4c98914ba1fa220dc98914ba106a339c91714ba262443b8672934326244d045c5931229742e24975931229744ba43f9931229741fc43fd93120ff2355ca5d0d5520ee52e883a801729740058a6b15010fae54983ea8c2b2a4c30a4acb922e2dfa534ca5d14d1299e52e8a669593245c5c046018c0222fc45086608aff18343aa45358afe14d42bc487b807600aa1a6c83306a621ec1a6475f848221941234753906212043af8752901b03a4406449188f2151a23fca5d122e262423f87ed110e1242397c92b0e5d2b1e17583e30ee12b162378a2e8bc70f2c37485e28fbf1f7c2304a1d90661f3c50e42a587720f6a151c2a3054a08a2561c6e914dd221e4438b4a95272a4c4188c730fea31d2549cc7306f631d248bcb75105a08545bb445f9526117a3a4c0fb06f61d24442489586be20cc1b4889511ba16a21cac395122d297e0be882894bb297404f8a5e95230c644394995950a2a444ca4ac1810a09541204abb8b9e209255bc88118392ad6317863107ad2ab612c8aac8bf704542fd4ab38fc2127a556c03503dd2aae3f9899705f52aa654c817b15352a9e0d68113033201dc0c94aa1813e231c0c84a9f84ce01e412143f7931220944d8896b07ed2a763c082fc94b70f5c4fa87a0931712144c4c989010e262a519ca79151a296a04fc09f146620aa54bc3cb0df2199a54ac99d16ad185e1af82830c2e21ec1a94a8f84a601e41224a8b8a42148c1eb462d850623d226bc62d09ad2a2608988cf86320bf2070c9ad01c2111a105c20b0b991d4e30588cf0ea52a1e4a1830295070454087850e94ff20bc1ec81d30ab5248e41180cb14c519ee41585250fed10062308aa315710a4607482a880b708a402d823084db21dc136840112460a4433d8bc888c321dc230449f90ee127a244c8770911210e43b8842880f21dc203447f90ee11fa3f4c8770fd1124643b849094eb20bc1af827f0fd529ce03183f10a56209a4a5c325129525a61e6804712d2197a0d5c82b03561592538c08f008600aa537c6f30bc529961ae838694c7208c01980a494c31cc41d5839507b5244619786748b0720cc40582ed8d1a1eea175c2eb05da0f62282c583104d13de240850509ed218618c811305f50646415819110c2244248ec91d104d0dfe1e585cf06fd19f65af867d16c1296e5528a6d0fb129663c0830f0e590e4e0f183930989295e31883c90cb52366418874b11b21d32103c0170022143a088cc25184e1db4088409796be2d8404b82068d3b243c438869c913b131c44e84c488f311e4413496f89f225bc2324a558bfe242a527c4870acd29361e184ff09e5269e4058525134d05be4c1882480db20a40d6816f00da1ec2037c06f0fd5292e4b18a458812110a4b7c83101f625ba521c4fb098529060328856947f16f42d645b38b6617042d64a3b8a5214ac1eb468396be1a0c5b04a3990661a5c3dd499b904a099c022802b0132102a43bcac70b7a2b1203dc99b00f6203c51e407b80f62952407ca47149221dc51a4111984a044461346198422241a22dc72d11b21b4a22ac45508b60f6a046c085081d0226044808d045d02560598095045d07660ec880e8a4f1494293882910660dd41088618946f183c0ee865a8aab20c41ba8554921f0a2c48743ad822a0eb2398c82f0e62232439a4a338a4e209a518c429085a0f5a35bc82b010a0664328c82b0ca206322d0c5a11055172635b85c8908321045488a84945f20bc3e786d290d3209c3e7833a90cf054c4c14313862620ba251c4a310d1124e251886688c31184249445788ae29524cdc07b14ad21a64cd8868945b266c607449b84da2ecc5e444998932248c24d8b48941312645a2499d89322d0a136c26d133912865e684a086f70dec41445bd8b7a209a1d3c827105e11dc3c1833b098a1e3c0f58391074d275e0b18a089353208c06589d70145261e4c3882e92b7083c4ad493986d224e20aac37502a925c618c89a889af12ac4b8419f8332067c26b84c4875b01d41d6479b8f361e4c4cc8302945706640cf84d7097d239e18788e691cb239441548178d26205a4f3c32906050fd6418837507e909c600682708217010c08548f18d1e23c24e8c69913a11dae1db89e682230bcc3b5408181020442514c52108d612bc232481b8a460fec1f9881a8b2f027c25685970ac91e7e41b879e902b205441140c3904a01940614a2787c20f520b9c173105128960d688288b5f1f9c2d74a218df61be437588250122091250fc28d051e0f5250ec5250b49286e235854694330eec4af4a178fce14ba50ac30f05f5284e146895894232f2c2504a0f879613ba504ca09105d2836023802a94170eec0514a09913611d43984173835a05ca503c47b08cd0c4e15587eb08f20c4c25f4a0582a6252242ac2670491021e0438822818b209406188550189097612e8866821701d4085896093fb1b14418412b93fa20b2078c0f10255215e41280c310ae1882501cbb7140326745e3826c93ff1dbc613490b89fe242a1c9c39307b527f65d68239175d07de0fb8b4a910f2d7c4438b608d6718b435949fb8de627e61e5865e93ef2094379844290a320c416d80f511090376428882281af23fc06b80dd0e051ad65468aa2890b208c4cf848482ef1ad40bb883c85930b2404982d093eb)))) (q (q (ReplayFast.packedGroup 6 0x15ca5b5c4e50776028a5b4c06312e6151a4e9c52513a51b4e0eb81cd0da61dfc4174b67879a196a517c435086615822f7c477145d158629683d70ac217ba5b2c06101b9270e34689c285230a444174b638f9e20643e34b6180be03724dec7cf137911be29283d7103211bc2bf49bd8d1a26f25afc4870afd0e5619d839507b50c6e405834c845b096c18d422b905a08b41154b5d87ae258c4624b5b9046246c0524b558df61bbc1224b51931620dc51e8a5115a52d3e147828d11c52cd6616861b16692d36254841c95e3094c5784b498a460fc225bc4b705f12d1e18582fc968b2b4c2444b43950a25d228ac82500ce145259eca7107a92cee41289b112d6268259cc27d064e0c02580cb3716012cd641a835b091922ce30388b2888301a422080bc8b0720cc3f385829667027c0d58828915b183437c865a86370c6c4564b318c5e277a597c087010a170a596c70303b60b4a595c11d05f901be03782a886e709941b9856a8e4701d4015471f984e1c7c3914539903214e42d24b298c3a213a444c10d111205021d6c3ad07a92c9e4718240964b16d423b84c49647262c58a4723984e0ce439181e295ff13fc261444b8f020c0a222c44b115211123b0c83101f21d82305ca010c162eda380c60f0e0122be08e8aff115d2c864718255049124ee4188c170bb624ea50dc52114352c7e3c08302961b047c5864b1d92ee294258dcc350c3527fe4ff8c24963310243534a0f8eb21d6c50748cf821a233a58bc5b51516169a35aca770d6a11ca58ac79f0a062942589c52d13a9290630786a6910b20940648a408f071e0c18140f3906203cc16d888488cf11f42334b11895a0be2587c32f13220be4586c11907a92c2e12f831496130a0c1814b078a4a16d458348dd8b5223742d240c3904a03240614b078b4e22a42d64b0595461222573c99d15cd0fde411899f07ed2c0e5b6884c92a701dc4a94b019696105c3f64aff915616b2341c2550ebd025e04b83e30d052b8626c8ae08f130a1417d44838f1227da1f5c3eb0905198628f866095bb20942e78627104a10c437989fb07962b72452c6f91149263e30686f9131d2bf64d68ac895f72a142304af98912126257bc5cf0966234c5188a44952700dc5494af58bf60bea300c51f0c012bce5db84a0821301dc0844ac3904a173c3798ac295e301e442a46b79056044c35b4aef94122d5a576cbb909412b7e3068ade8f7b05643de466187861982575c1a314c92a0628f89090786232a48cc39107b515fe4698918893b20c43f3857e891b123424e474d89021d320e0c1c107b527164e38455138904260cc810915012ba61fe86fe95cf2d5c572cb6d14cd2b8e5cc881095c3093c3af4acd8a1e0822564c0a510592afe15982ac9573032406680cb157106860d088fe83cf291c0f38a4893e311d42524959843625624cdc0831335210e008800f13e112664218498880f101c24c48459086211224ac40710890fae1f58494891b0fac246484d95922132534cac91725299e5648b9088af115c534407b80f629a2244cabf0911294e5298a6686270aac18940e581ca20aa248c52509212a9e0a98aa68c2f185c41949a78862269a433c8671055275e0b489d6920304dc09f8900940f09f408683110609256e2538a0685030a044ad49a38c52268a077c47901dd127e566849e95bf209437c83cb152e0dfc56ec6e90a3d2b6e1088a8e932720944d6899280832094065804089ef170427b4ad9877e111a284c9c7138a142406c4ad78422094c1204ad58b7a06642d3497592ea127a4c4c9891849014e3d8805302e11f063f787c08fbf2a8c3ef4ad3950a28ca24bcb991741118624b846095a3094c26c82408f4b1aac3d24acf8dd6295a566ca6d12e92b2e20485f8957b2dac5654ab9819e20bc13f83570ab52a4e12a81ee90d7147c4fd40d3938e034c4e242ab905e1fac43582aa950306cc0c94a6b8af2197a33ec67d093d1426002845482f72a6454d817b0a1114560dc80bc82fb2a6454d89e502fa05ec28a420195322a6c0be817b04011f865168c1c8cfb1f643f0467796be2d8433e8676936f26dc5654a5f96a6289206dc0db01ad297655e848885d730941758c2694a329445334a2596d22b2a507c4191135278e37f86aa93130bc4613453596da213c564825d172221b45d28534903b1aac53c47f18b9e283a3ecc6ab0fb118563f886148fa32d045a9460b974217165b48acb1719161644d860a8a6b278c3e844739572118220ac6ab14f22a32179c5c5093d0bc617882f307b10ce66128ac7184d0cde27d8473098509ce0218075103904162c28534820316d441340e58b9e1054460846280fb041408081f301ca0cdc03e827306711fb63f287ec817f02fc41249819066084430b49179532297c54d47c18ba21f02248c82b013e28942b242ad8fd60ab41b4849091431f7441f487b8122168237ec09f02a6169a284ca5f07b1141e37e87c089e720bc0b1816908ea261a0f3c5070a120f6a0e0c1c103ce13ca278c39109e1180630083da805b00b443d47e98fd21fb2410c6611142199233bc67707b50d6e410861486af0d5c1ad883c890b2624242426d922e29744c4826c8e43262452e872090ef29744c489808fa32a4c3e847ed922e1fb222cca5d131221dc22c44979312297424b484d922e213230ec9170c39) (q (ReplayFast.packedGroup 6 0x21e459a4609917612f2176c83305a20dec176459f8df61bcc12241cb83961d440108a488b3718bc2b9458f823a2442276c2111105137e1878b08877f2794414800315520f621c3c4d9049e21521b9c1070d6612c2195c3bf09fe13b2178c1af06560dca15bc9b5105908b637c860d123e1a9c28f840912f22a5a0b3c76d0e9905761e68045139d056e346858c828b06741c3413d87ae181452d40e9813e1494104404f8ff2000c05c4029810e00a41ee842d086a20944118199105200ce35f89a4805320a402780330052166c2c780870b4603a42188433104a208c129813d01ae209a09ec8231062044c417831104fa072c524802103a61d4413a836706ca03745bf830081d3013c01988310b36168c413813d1046066404381130852209435f808d01d2269209ec0d7105e0c4413e811305f503a60178961015e029206bcb971065020640c8a1c809f20a40438823154e209421886188067021c4118033106618640198833104610c44128aa7105101364fa87bc8067208c1298081105e013402782830622044c019815b101a03a407d8571056e2722019c087104606640278081105e0134014859b0b1e167c08980d703ae0734413813d07ba18640198433138504f610b83d502ba09c40c986e502ce20a206bc82f05060d7c18887e705520aac23c822d027a00bc10b80d6827b20bc1418087013a015c13a82f10c321d3c30489de81d714b42c14081809e208c04386190b36168c4de8826809f166c2d1804f0fce0134411859b010e168c2c18a39120d013e417870d028a13e2026c3110226137a019c4870aad00a6043882300660664531892f04a6209c0268063009e00a449188250b36163c2d181130ee61864040821509b220cc1f080eb146204f428b894e92a31fcc4a84b9790321f3c27c4b8b8a3e17325b9c25314911d460e58750828b1f3c41340598efe17ba028c145007e032c019805100b12dc6190832d107914c63378530867f217c272408b81160cfa494c66f12512d961088b8696bf208c05080a3077628aa571c83106ea09fc42848c38952209c2da830f0f0220bc5c984771216131242ac09110a917be2f7882e8b1b1f9c2c688c30f7525f60fe81f90179244e5718bb8837f06fc36e876a868f2e5c41741bf92fa1a343758b5f0c62046c08b86df12c606dc0df88250f261bac34686df010e20ac30686670cb619bc3348347051223b427a8b9107b50d1e41587e70d1a2d9408e891311da2ccc1a34b6589ea2e441ed4b5f8d9a1daa1a3c3470f752d761e4868492fb10d45ae83b310161a3421a897d0c6218343758641034e1e4c3334b5d8236041c46948c58a4a209a258c4b111891d4641783d90e061d425a8c371097d2cf614782f896270844578455387961e4c2a94b07837201240a0415586ea055257bc82f0622072a524c82309ca2d941ec43fb87e60fec1f847f5864623fa1bdc37b0fea20c2523c16b02d225ac4e2882493571bec0fc856891f70f341e588fb017921d60348b7088af115c523807b081a288c43a8a48825312b4094413185b604c2275c4eb135505560aa883295d71acc5ae49d5822e2d7a230c3f908c126e613386fb0c1a15a2460c8c110550fe61fc8b5092e72c3459e495987f22dca330c1630cc124fe09b8b1291ab2bdc41247058dd61c12459c97313711f0e5c5882e8f831c3c45947bd8e1e275230fcb07105516be12d8aea8b331e443e0407d865201f21a8c83306a20d2a27cc8330f8623542d2438b871620aa259c61f1065086610c87bc845b12cc27c41a3834608b2220c1b108811116222882485270a4c4ac40b981722eb22c6c5af1065152e374893f0b1a16642a549bf877602722d5c1b9137e16aa5d9c8a510611f363c987cd106116ce2d9882a90e30be44388302976320bc38687cf11d11e2e2508bb9170a20421f4c78b07d123761878aaa8d2320cc46e85a510620a24348467f906623742d28831051219fa5d5c70d0b5d2ea641b8b151706288c51e8a35065e233a58bcb0d0d010e861d083da94d72c5c415492187ca1fe22bfc90b08410556490815511b61eea23dc99705f111a646e883285a71f9c35842cf88f611a42bf41a190620b4c43782ce8263208c16c84e50262068c0d049ab8b8213a453547058df61be438282448ea3074c155446d83ae08a205ccbaf025602e2150c825078a10b43a8429f8a4a1f3c3e14275905e018c03087030559089e270857e844b11b413a84cb0989036e11282270fd5035e15080ed053e216402d89aa81ab035c06d80d50e0504c653188150e0504be3f9888a812b04c4097809c8113025404482ce974720b4129805f0451071e0e381d8918306b4495856488c7075c117438b88c623041c5444f888603442274b9f905e11dc3e783aa973b20644194b9b8a4a2e5e3e787be972b0c3c14188729727209c292882708ee16d443447bd80be1ef25c8c6eb0fce1834346891e9373018c4dc4b8b88ee1f3c39a4b898f020bea5c3c3690f9e0d325c1c50314a12e0625682fa90d7189c43549e3946a288c28189e296ff0c7419189ac8b772ebc5d685b90b762df635c86c1107d27562fa89d496f7135c30883d696f3027c0a9852e952f1e4c54b4b2d90622cb41ec4b7790621e4c46c44f98a6e13e25bac82b0a4a1d9a5b9cb5108e52dc637585ca93bb277431045738dd6) (ReplayFast.packedGroup 6 0x1f9c30689ed1371157e536883b153e095438c874b061e1e6c08e88a70e9a157c47e88308e9728d422b8a7b10820c3c511874b081a2c5452783fd023a2ce45d989b08e97262c4ca89e30e96126247ec4e3137123ce41d8ab10c8629ec420840714ba20a44ca86b71446262c58a46ab94da20ec4d389b107fa20dc03d8a7b1082140c5118b15132a12642448ad307ee1aaa229c453080d1d7653e89948e972b4c244474787fa20da395ca7d14f2117a384c00b108229b453d4659801629f44204553904a26c44b581a88a6f20c413e81da88fb1834169443f85e62c0221ec82503721d72212c329064e159a1d6c82504ce1452152c27d054a157a103c20710450ea63a3848108f90a961c1849c8523121c4e442078f260a944e982830c1a10fc3f38087075a109421e8825040e2c34488829107521bec3688adb10590ea635383a905d111f63068625105a20e417443a984d225e2103c7e7087e18344e98283054a021c1d68425087a2094000820713be08fc37d83a9137110f621486f9146225e43538001161e10f2148c29108fa16d4413447d969a209a212c2910952109420f8589169a209a212c0870c1a0a941d687e7045a209421286fb0da22b6c41644258d4e247c134851f12f22f2433243ad8d1a0ada1d4c6a7036e09a41eb429193a60a0c188842505220ea437d83ad05f50ea630687e7084a1a9c1348291054a274c21f89790751119e12a8242884b0a9434b868d0d261654518882d036e1e4c41289b9151d0ea614183a9050623cc47e88708753183435382690f260c4432d81b707520f5a1d6ca83047d0ea600085fb05f50a464e982a5050610fc3f3880b086210cc21a86eb13be2cc451788250a5a00041488525104d0a464dd83110bf624bc0eb860d06d21cac148874b075a0e3e24082e8854b021c152861910590a961c789d305061f9c3468b910e121b6c36683a9172a0a92174c1c305d10ea638e8537050611f41d481210ffa1a0421243a98e3a119a152c51f10e61e0432c865307520a921c7c7e70e3a14dc09f8127010e154c3c989d5090e20944ae838f105a1864589883917222a024e9c9d31016021c30c882c91fb2a0c47e49d78f26293420f83da93a720bc04389d30d1a0ada4e9c70d0fce274c413440b88161bec4ee4345868a090221fc43f1059145641280490a2910fe21f8431104a0864414443f810e003400989a4887b10fc21e865a8aa722a42148a3111a6154a3a5c82f125e1d5c3a582dd0fd51aee183891a807720941ec84e5007603021bcc5790d761992172c37905c925d619388ce927f04fc2ca893e9107220c04385c29157242c25485b5083a0f6c1dc8559098211e43c082a88fdf1fbc419448b8b5a22ac245491d87721302489c311021a0c0232cc781061e1962284cab312ea2474284439f970a204c489425784ae0e7a464c82f0f9e1c345d883db1192275a5b0c82311c62d82226c825078a173c22641c38386196a540c62715011d36193874c979f1a5c4194bcd904a01dc272863a9797004c00684d908452af614583548fcb289455e88870fc92f26589882c92af1f9c5cd465f8efe1952263c6ad0006255a080c4790202131a304c6090985190e03d898b106d18d631a86430cbd2f06421803104aa0f345e081ee978f1fcc4794acb95962092055c83101ea0b6c0554bc58236041c3bf83b716a1063e2de85b5031d2d1e1bd87e706a1298e133809104220922282c1950a0915ae0d6832504de0de42b542bd857a1ec23f7c28b14c51b9644086e48a0f173c40487ef0a0d1e4618f8b468a0f1e442834a9f84aa2a7a5e0c6710cbd2d9e0898650949f28d42818bb488a7265452e442788a6109a0fec3cd03fa15a22b0c831149e15823aec8250eba2d9c05f4209911a08225abc31d064620f21fdc69b07f52b16562882e9243248405c472193622094411896b0e41295e306879314ad270e4e18bac93b318344ec41db9062076c16c81a09093094c5934847908e21244438b56936726cc4124a978c1a2a5a5dfc32f05f11bfe4c586fe8ebb012413380be8a6b26744258b570c3a14d22e9c82f0bee1d743994447888e174a35ac829150a054c5368aaf0d692ed651e8a508e671ccc41742cf822e049c09f8537059d1ff619488548687017c3fe429d853a0d0c2fc4b97834a06bc41e445b88b620ba5bec3ed0af11a8e41585cf0d4521ee43d882a966b1bac30286a68bbf171c2ef883e94bf2d2c20b8a5e95b320cc0a98a628eab0cbc46742b985120ca415c875491871e044138b9f1185283e412889b141e2b6258cc37b0d4d2c2604288228a630f0429841c383861992566c32505f12b0e3478b1894c720cc1ba835094b7209c292878e8d672b34419404d87ae1acc02648b1975a08cc5d747378bee0f6a399c73711621cca51cc47709912876378874f851220cc2c1880b0d1a1d3a50dca6d15f51136226882493872df45d74509955214224a7c3cb158524be1948300922f16d441348bb86d20d7c27c4883810a208a2c6c52d0b191186536850308c11cb650d882685cf1dfc39642e18b6a257a16fc2df05c20b9c4d641c186fe07021c0c8250b9e10c4241437786ee0e0242ac4ad05f1111e464865287030e043c741e98dd2111c0f483da901b11dc5a8476d8b0620c23a7c89910610efe48b83be8e9b09f418046e5983a))) (q (ReplayFast.packedGroup 6 0x2b944798473910e2d4a1c2c82504ce0102039c82500ce012427280730c450bbe4d3882482f305e41778384831716f42da818a85db20c413e85370e060f6407a8ae305da149441343638f3e2944529880f0dfd0d4e4158091036615921a5ca6d06950cc641285cf07960cc21a5c473150a1f621a0c6eb05d10b1e103867a852729444bb83fc84af1b9c37086de843f20c419281a084031dfc10041b58e1a20cc0da8211105906d60da825703da09dc3868833051220a41ba821f068220aa12bc2570e861cfc14488b705260c94567429390e20a4c415882708ee22dc2da8bc48527087c4144257869622dc12b882b058e0a4c41342c7869622dc1ee870d106620a41ba8257105606d403487450e7e1c3c144869d10e2237c16383c911a613bc0d887b102ae143c4a98b5c869706d40f682770e1a20cc414837504ae20ac14483410e1a20cc108882c86830d4c413836908ee276a149c4770b6a2f1212bc829043f1c34419828911ee06d403487450e7e0dd40a9834b0436087423d82c712a222dc1e4857b03621ec2104c7fb132906d63868289041206d44164209905620b456c8828836b0a2438687410e8a0d0441288270a4e20cc1088829069a16d423b83630c2e2e1c10f87430e221cfc438885506060be43c187f1023e082422d81d705261be425f83a710421a9c0da825686831c344198341105a08443af8253104512c61db895e86831c341a0882b051220b456c882886a31bfc3ec4201876e08021a0c7410e1e1c444ef89d90d1e27d455a83c90961087e386821f05120b041a8882c843f0c9416087430e821c4410f86eb14ae27d4353421f8e1a20cc452882506821bec43286a7043e20b4483882286831c34419828913160d0411f882293170d4c108882c92f71bac54049538df608fc411495180d210244128829035a054c3d8494f86322bd2333c7930c1a199a49fc327111124be1bd83750e55190e41284310c850ff61fe8a5114a6203c57448fd8e8e293a084c83b0211157e3ea87fb108226542af41a98e8e06a2479cb6f14cd230e5b78a68909b2dbc42648af96da29a2423ca09108d21de5048b5890c326744234837933a2d62244caa5091111ce552847288af115c53d480d88ae29f2005c457001501ee03d8a7a8ff701ec53e47d580f6002a3e0c87714f11e7e4c5879e8f7b262c41b43fd87fa1e7a2a5c78106520c0a019c077006513ae2e884ea87df05a41f743f987f2286a198c3310a951c7609088ae854b0a241524015802a2d82104c209106516362c6883281d703ac419413d956a04f2148c3f915f5040638e829081db03b4080477b975620ca3aec68b16690fee21583fa853f0a7c41947558faa1dea15bc68d056d016602c882e82cf059c418474b939220c21b9c11706e5056e0ad88328e572e6c419466182be1982390c11b127d07f619481fc859f1c5c16747098dde2b0a016c08f00591aae19489aa8cb318943e0450582c614120e0c6e903811936478804c8c87253c412462b8c9e193425f4345955e262c41b807b0aa62e0c1a244c98952242c51c44538c561a2c3de44078c4e25ea1f7c90b08e213221a2c6590e4108062da880c80fb29b403e898b106e01ec0058aaf14f621042038a5d132a2e0c58a8a4f1446267c2a98ba912ea2eca03ec07d10510426420845280fb01f408489af07fa209404289a70c8501f6355810904aa02143848467056e0d144bf8a890d6e0c643aa807d04022a4c1f7882e868b1c2408489af07fa20dc03d8ba90cb2021412a82410d560d144168a850eba12642448bcb1466278c395832f1222230c595472b841e265a390c4070eba2972384c109135e0ff441288a510621c843558109135e0ff44bf870904fa20bc02c864b05c11c8635b83448e132a1441b807b14462c5432c88f70e951aae08489af07fa20dc03d8825051221845118b150cb21aac4d783fd106e01ec144886114462c5432c88ed13c61cac24c848914662a12355c8a5106223dc4f1872b093212245694643868a12160cc8b66868b2ac441b807b14462c5432c8a7d080e29744ca410982120a244308a23081a01ec24283451582049409184d91059121643f883111ee293c32c8a7d132a12644c589e316890d1608483450512047417c832710fe20c21a2c345146a115c24289a713620ff441b8a4f0cb229f44ca84990e422d12242c113033201dc3288828868b28d422b8a23081a293c32c8345134e26c41fe89e30e5612642448ad2821304241a28643124e288c2428b148c87293c0848077081a288c0cc81130ca220a21a2c6431562196453e840714ba2652084c345134e26c41fe883700f620a454287090212044c08e8a4f0e9504260d683451016149408487cf00ee1fec0cc86aa8ff7064c0a984f88e97278c53e899514662be21a2c34514da23ca2afca5d080d0d16560869704aa042403b820105c2192c2af8058840325fc4308831068a255a084c82f0e9629b441d882f11fa269c4d883fd106e01ec53d88410d56080441b8a4f021209cc41481510fe62a42100c99515f2044c0cc8037061e29b403b8a7710521fec0a8882d04b207540f78a85151a2a8c10086eb0c4e1e6c5e0895091fb20ec558864314f621042038a5d105226540d689531446262c58a474b84aa0c3c38c8ac10f361bec34b855f12fe2184418849d054a) (q (ReplayFast.packedGroup 6 0xee572820511e5009e4c08828804720bc011882d130220a2012ca8d0695008e41481251056008c29288268047208c092882b1016009c0128023095a1014412803b019201940608621047606c451f805680770494415880b095a10144128831027a0dd43468823105e0a0c08a83dd03e2023c375803b047609844138a6b02b216d44ef846b017a209c2358005113a132c112890a817b02f4031872d0f5228a4265889c817b20bc09e8283104620c41ba81251056202c256840503e2209401380230022003c4d480a30e060f6406681fe807720bc09e828310620dd4092882b1016047c256840503e21bac412808f03761a34013802507ba030406580cf019a1c0c0ff803b000a02f4092882b101612b42028825027a20c441782f5063a2ae40e9882c817b0684168860f01f6089c3d78203036202f40b084ed1059089e353891f088215fa112c5570f520cea101c82b101616b44f78421097211920ffc1251056202c2568405104a20bc09e808f106206ec1ba828307ba0f9407a80ab05a2183c19482f5063a0d5c157882708f229ac0ac84330db60ba432d87af044d07c641288510a6e099c01d413d824a20ac25685f11066202c25085a7027a277c5578115023e288c2068a4f0ff6265452e855f146a158c4d88503133e2094411896b12b2211c41483a9168221dc23985ad150a009c012802307ba15b41128c050a06208c4cf81b1082e20bc17688310bb630d460b8b990da21b6c36b882512d626c462f882d170a094c5728ba510ba2e340f8839f061e07540f7867104ea000c1018b4b0b9a17fc4138a6d13ca1fa20f8cc17106206c441285db04fa0e7c58088850a6e0c94133838503e20f6422081ff10a2183c58c42258efe089213ac82304a620c413e8825061e07540f78275014603240f8839703aa0c3c418827d10461c0c2ad827503420d9c1b28b7f01450e5e30785cc83e320c413e838503e21c0c10f42ed936220944b58959168228945a98b4b110a14dc133803b155229b422c413d824a2abc08a811f1446103452787fb106620ac40585f1132a29742af8a35095a158c4d885030942267c412882312d62564423882907522d0443b84730b5a009c0128023027a0a2438d8715073a20bc6028c350c5e2094176853704ce06c44428825088200ec303875c85db105c41885db182e317c5a58b53144a230c37585cd0ce220b45c28253171a2e9c42e839f0bfa2c0209ec62f027e04945578115023e288c2068a4f0ff620cc415880b0be2265452e855f146a12b42b189b10a0612844cf8825104625ac4ac884707522d0443b84730b4e10cc62f802707ba0bb45a58b53082e30d451288af0ada04f42bd882f1062176c6028c17072e2e145c68ba710ba0e7c3688b010c7e1732303c37b10a117f618781d503dd0bb6419882b1016158c41185ad036220a4442856d0c0a20c4192880b13a220bc1c282ec894320cc092882b0a4a209a1cfc813073e2ef425084930dc914de41883250a6d17c6092882b0b6a209a2ecc28904fa1db22b6c82b1066202c07584330b4d137e30381c280eb004c007810f178d00ee4128075007502060408832898f0cbc43844bb967e20da1a6c35f06990ea6411882512d6267c4d88aaf0a06288c24f8a8485cf242c1ed83b90c110aae173882e82b320ac4058b7482af0c442b6408f8c4a023c418857b075220ac26f85fd0cc2075c2f88157105a0d7c413828b02b22bdc15584c710b2208a0acc8ab0d862164411415782ae19842f881d7105a0d7c5c285fd14da20ec41383a9155e20ac312857b180a2e6420b8b37011e20c42ed828b182e2d2c0008baf0976056441444bb946a115c4208495109618744278829150a252444684bb0622045444844bb944622ac591815f132a279452e86b5152a2cfc5728b53174a28945dd8b8d09262e844368bb70942220460e8c2d097620ac28184a90a4a2abc500849b17862044405840510462c044cf89b1148e127a25dcc0912761c4c2ec848d0c2a30d425d4159851625240ac8b168cc320b433086fb0dd61be44128adb1045198634986250c0a1e843d784df123e147c2e645fd842220b226fc3a91056023c418828b000217f44158831104e137c1cd45fd904e20a41cd83110bfa0d7c41645fd929222342b6c1151121137e1888a8311210ea60478831051620a41ba815309da20b21cdc5b516990d26043824082af0e6c04788310516285426f832910520c3c000882304aa18941d48349111a055c0118b2103de1bec33886050cc90ea60478831051620a41ba84ed10590e6e0ea882c8733047418240e7801e2234073438f8a06127a16ecb410fad023e4528825073220ac1c7828b0f261c6c30380010c4a20b44148375104e023c312857a811f20bc1af84ed111a023c1cd89010bfa1f9c41c83a9123e1d5c45582dd05550e6e08d813f0b290e661c7828b073220a41ba81530bea20b4276882e87331894390438f823604fc387868f10460e6c1cc86070e361e4c330838f0ada1bec373470f8b2a181c38d86250f410e3e3c987e70e961bac1c746e795b620b22b6c79305a6172c3a5849d090215b2347c8250df21e4c41283cb0c0e15a233dc82b0a4a2392311c82b00ee24b230bc897106507661ea84d903b115ee2fa8816838320941e581c1136511ce58184731099159603f89a489df) (ReplayFast.packedGroup 6 0x4d20a1c09311be20c209ac60d0f26007404d412188620d22073c68d1016055204dc6f90ad1024e414882d04a6026c0908093116604d441688290242024c459809b0afe1c343e7825308ee08441af82290da60a9c0738b26826b199434b82a310e5048604d882d04a616d423b8bc50efe01444128135013620b42da8477178a1dfc028882510522d940d3845b0bea17dc545878f067602bc3fe8855065e048209ac8330c0e19943e7870d0afe13cc25785570d2e051c39881e3061a1cf4356840306aa15ba090c8ad0df21834468865c815f22740f18918813720b4129882910620c9c04d8093116621cc17c82a3023e046426c409b905a20c429383270b6a01444128829013620cc58888f705f212e408f8119134a021c351409b9062149c193877f08ee16d45b2878f06762c4444e81e307221cdc418832708ee2d941fa89cd0555022637c866280a301e441680511062007404488330cca15fc4da408984a6084457887050d09014641685270112042c090809b051e1d3c26c8903151e014437d801d0d0901460448975021620b404d828f09b20484293874f1206105c5a58829051a1cbc5578a1f151e2f0c3128c03186a317c59b8051021a03e41938b99170a06e460b814904a6267c00c80150f7a0bac05780b70282154c0a18a51017214d204dc089024220cc086882d064e0c04129809a824302240868680811320b42da80890426083c090828f143225ca090c121105a04d419382f882670dec52081a0811320b4293812104a60224146828f0e9e2c9a044c82d15e2094c1938527024204d430085b508ee2f143bf8705106622cc2c38829026603e404488330f9e0084405820506ce1f6c21984eb11c1022654782e7011206d44dc873b0f850b9e12987051166149c19382e6871b24dc4af42e78af61dfc3e784770b6a01e419d854714b6185434a81ed05ce0f945b5838c85cf147c17387010cc518565e2877f16a220641dc8a60826b094c03c811f0232136412088330d1a04d2090c681105a149c2da8079024218643bf871d09a62c92028c10d03720142300c6270ebd16be4198087085210b44da88190e55026e459813b0272026a2d6c28905f10b9e1d282e6897b01a44c9446d93be29aa1b3c8330a4a035a1a6c46d0e69085e10b8b8683d707ac25e4093906608441a6408b8126022a186c1e313e5096e183832106010516186836704b605122d3c00b108229b422b458785461d322b6cb371696105c5734021900616b200fc3170b5d0066010801f0032208c03c8b728a0b2a6454d83b30b0e1802271cb4b15de198226acb4116a626da231c3ad0fd90ece54d850515310eb60af81630ced051e416825311662634231401d803a04342da84770efe15b209ac8330f9e1494405820d0b4a145c38b89de803b069c419801d0d261a54271401d803a16d423b81338952135444e401d87960f3441181a7111e19944188829104a007403c84c7075a287a00ec823104a01e41e68829037201944cf87bd0aa618545a581a7111e19645e18c351732317c4188c1701f20c9c312893f0766233c60183c3003a051c59b82eb1242105c099828d0e5e2e142d34133904620c40dd807905920c041b78317026a04cc57e466590661c344ab46599066202c34686588183209406081bb05bd118e459846300b1198620b8ae4888f0eec223465990661f3c292867e89c7138c1e4846e8c4b0c9c13e8912834f0f2c0d34615963a0d8a2e9c2f9153a19d414485d2834f208c41281a700f2186441641a78b6a20a40d38153013e12a4274848a8b5b1b8c3aa43ff87fe0fcc5a44509933e1bfc41187d90a1112e6405861e87670c9c086814086ab1bec12341bd86da0d520d3c1a70b6a1dfc23b856c834f0f34411888f034e20b410884b9106218341e58825151e06f43c98b4709c623620dec82300f2094c14b86f1002a02b413841b7935a102a0d3c5ad037a069c0db83b28b5b0f2c4128829105a208c10c84b9106216b454586150b6a1dfc23b856c8c2b20c43068823079a223c50e8b470f26138c46c46098c1e15ba25cc4b90b6a11dc3bf856c89730c9c145887087571cc41d5839484ff09fc25c460790661c342ca89568bfb1f945c64293947a0a4a2f8c779098116b634586588b4f2abc29a45858a4a20ca012ca85004914d6104855f14ba14d21bbc37706760f6a2bfc525101626f22b6c4d5138108ee40e823a8ac720cc14586b287a70f4c450450d904a01e403244b9842212e2277cb8515c912e61af8a04802f005c57044a1944a230a236c73306d211b2244c8e315ad11ce0438b090b4d11961b287ea88c3018c15640f381e62cb222cc39f0f822a3211dca85151a08ec24442c7858e1fe201dcaef007510165d68237175d0e7e281834a86af1e5c0388abe855f2cfc1574025903a009217ac81d0f490bb62e4870a858f14344e142af90ee13ba143cb27050e21ca14fc471113909d65428a8d0912140c11dca6d0fb1089e1448b86840b20cc14f85a90d362062101c16302d2065446441ff93620ff45368a77151a209c41284610fbe034e069817c80cb209403280c90c4107c6312857a83a70c6412789ea82c30f2451b40bd85060a2c2c2882e804f105c3f64023824a009c011813d105e20ac41688270b6a20a44c08057858e20aa013c82d105e0494415880b004d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3433a403d808e0314292880b023200744178047018a14940a388311732176c60b81b9170a2d2c20b899f068a212c30e8aaf104a25ac4d8803d0c4e1bac1f68747180a2a141048a5d186a229c3128b370ada03cc59f829514be2e345d08297092602e455b8af3175a2ebc3608158818300fc060415989d605620dcc0c5008e202c2928119105a20a441280c5003a20bc047835f0a4a011c40585b50b561bac346862700f2094c0a38831064e03e41ba8949095215541fa8a07163e0b2437e860f05b610cc4ef84e508d601945a887a307762da4051412f860a09241308942823f25dc5da4119939e13a43b3403d87fa25dc01e40c5803a20bc41689811051019641686b1123e102c0628065105a018411c85e480cb0f34331851f07ca0f6411a885e808f00744178047105a01941078213161a2442032c047105a0074417825312220904123811f023201fc47181f5025d011e02388a500c9042e37c89330bd10196032882504ce20b403c840e817321f41734065905a209400e882f00ca0c4408580b904261fcc43940b9904a01e4483882c80cb2094416825300f2090c1398b37082e26c43a38a2307fa1fec1438825105a2e645c28047053e20cc3f3860d169620a40dc896b00f230d45e1801d105e1bec1658215041e084c0628b0d0cea0c9c35581fd182a01944cf83f70172117c422884b0c3a1d1c51183fd0ff602e422f882f1312301413a856d052a09744368283091a081430d8c2d156e284448a83c312410b2e412882d00f2241a139c82504e60074417882d0d06084c3f988a6853f209403c861910590a66102848c8463302414c4047808e20b2099cb4b082e212a023c831008e0074417827d050226440098b0e808f0074417883104fa23dc00e882f105204cc02389810952187a099c825173220a44188079136200744178b85008e18942ed827d182e30d45e18c05114e186453688f714460ff453b8a85151a2d2c20b8b37081a1fec1438995108a212c30e8aaf14ba15b40998b8d14be2cfc200839b1552013c1864133852a2e8412e828f10da28441418ab707d630b4165404794da0074417882910620a7c02381330c4a30141cd8b99170a000c418827d114e189451185db182e30d45e187f9066a094c418832704fa0d7c30c855504221eb43da89490106183c354888d0d5a0734118433591ee0c36206807b050e105c59b8b4b155e2c8c24a89951096297430e856d109e245412e8a1110da2adc173c283185a1234165c61b04090a7e5c2804700060074417883104fa229c20b8b37026620044038b4b0c4a288c20685b50bb6305c61a8bc3180a20944d8807907fa2e643fd82870c3212a44ca884510961874015884f04ba21b4141848d040a186c6168ab7142224542b68a5d11ee2aba015c7f900560a7a136c673177209b2163cbb709350a9e51688788537220443c42999102307a14bcba717790a565d2885a851f2e945de42878faa2102005c00b10810a0e62f881e84e3317c41a420598be0d6a100cc61103d06a6630835a834f018c1f84195901620ca05ec289017905562da84c88027004c2b24149832a0fba0a3c2830bb1041e0838200802b004c00a4143841e224a09ac48b105504060808830825714ac1fd403b8076138a05cc3630f81011e00e882f106209f447b81351002201c00e882f106218942da8327008e00744178b99155e02e462f8b85082e2d2c417883104fa229c59b8625144610342ed8c17186a2f0c60283630a69011e417827d10aa011a05cc83104fa094c193821106be20a41fa870306060a6c02d404792420ee4417827d175a2ebc095892101721ae43818163008e130407681398f0215c209ac82d0267007441789811051048609982d080670664019410d8426251a079c9b114460ff44cf83f708b1031641280cb007e102a049c831066a03ca02ac82500f220b40648061018a01544c64051839a2232023cbad175e1fe43608512807b06a4528402f8c3a214a015c7f90a160b1a00ec051104a20b400e8135005e20b4129809300a2209441481a7052a0a5c108848911c62d54015890d0de2223413880690ec500ae0288825105a094c01e802f042204840498295052e238c5aa8489003a069c14488290b6a11dc01084530efe0dcc2098a8b021a047c023802b0776257a086c8250de204341ef85d5101216c2086c4770b6a0a544168289104a1bc444683df00be09c41b8834d00d20e4c3ac875b021904d641986650fce15fc34b85af0ee614942da86a2821b1144222403d803a20b4129809310520a0c14c8285130219942bf8697050d00be028801d114a209200ec82d04a6024c1448051104a20c4193828b051e09f45a7852710661d3c3e784f9005e2694121811f121a1bec5068a9d077616d423b8059097e00742fa814306e100be0498831051620cc41685270e9e2d3c147803d021a2694448802f105a094c4598139013900f602888250df2024c418828b10660a2441685270f9e13e440088070e9e2d3c13e828f051a20a407c83270b6a11dc02c877f0e6217d442489a5042a047c01e892f09661f6c00e81350c6612fc0a18b50826b04d42fa877f08ee16d4337863f020a18f42a88b510bd60fcc32a41438b3a164c5224135904a1be404488cb0c1e1a941e782cb088a1064563409380a220940498143098e) (q (ReplayFast.packedGroup 6 0x1fcc50a42659052011c419868d01f21f9c132815b051223b2132c04710662a8416f826505120d1a16fc11d177d00ee54a803b126a105c22d429784ba245414b40f9823a007431188290dd6011c419868d106201dc2de8199033a03e44188327023a19d207cc82f08ee1f3c0f8877f12be0eec1dc83b7147625b41d58063051203e412980a303760b7a07cc83101f20c9c3b0812106f607b41804463905e11dc4af877f07720eaa22fc09913d10a6e579829a88b70ccc12e85c504ea0312160cb4b03ea1f44139833305811166419852b0d2a1efa14ccb4b073e24d414c4119974212345798118888b050c4cb42c184ba0a5a10dc2c11829031e14580c7064a086a14dc493018b2adc14d80c4887b2d2c57783d0854f28442e282a6852f21b421e423184620a5a21ec283142210f42464299882e1712062c36d04e2031214bc36f053230542ed829687d710f41f542a79742280c251836e85330a9c14c436f8fc221f4141848d040a06ae1b6836f035624c221ec41f04090a66141836d0531107e55b836c835706ac602400b88ae002a20cc80d0015019e033880c85eb0bd41a543fb97320fd21b8c37104e50fd614f827317421e2a1f9c6ed0b31096e536825a87e3209437c81c08743247c1d043ef8dd6295a1e8c41706ad0dce5a587d106e501562298054879f0d6c1578503004909be3f3810104dd0efe15e8ba0875b0b742fe439980d2153a0facb4b03e90e462c0876909490e1627a889f083d0dce20b84a086e32e142e2433397320d8a08ccab706da06a2009c333035e0462006c00d0025019e3de806702950a4e47e874705250dbe6178b1a84e330b4138436d985a2c6a1b5cb4110ed080661a8200850730d4141429596060a521b1c84d05290d6e30e829486af2c0c42743559606214a1a8c81d08bd0d3e3f288c2857b1f945c7429f944a2e3a123c2bd104d076626d8246839f0a7c41841bf839e076208dc1bf1061005e0088016820f046c083434d893204ca1a4c10902650d163e487db0f8d0cfe1ab882e86330c642fd8890804f2d2c24f8026866b28ec4ad432f91f6196a0e4c1c905950c361e88578860b20cc4058140837f06fc2b3430190661f3c40c852e85cf20cc3868a1685a720cc16987ba81a704bc11d8b0501a62682172c32504fa21c216ac37d0c0d0b4e46d85a88597083c50942c98b1a20c215ec47509e21e3a15dc3ad0ff10ac61ac836b15790a7e3c9860d0ea612041448b4716ed0a5e362882e84eb09cc508419b907a1a240cd425186b20db41a7419b84a2066c53241bd86b206f20d5c1ab180509ce24b8296807b2bcc01e8aec849f1bec13382e884931364127824884df1654116424384c2090a132c32f023a19d2131c80b04ce103a12dc07b050d092e4cb8674848f152c26884c081230244133840e8487092c124421d880617e210dc21d043611ea11cc101021508d643a897c846717742f8883e841b28d4511850306a107d626a8b8c83d70c545ab830283cb048c59e41df8d122d5c18041db975a2ebc119823716ad06e62f18824836f098438c41ab8bb627f201ec03d12410566418860d0fce0a24152849d10721b220a6c3c310721a120a5c7bd149d050641986990a2d04be4068994823f0aec15e411984ca0b92062c2050919030601a8b5a817f284448a8093975a2ebc11a86bd0a06024a05cc82b029e06aa015c5bb138600ac288891c81270efc33e407388320f6a033c11f06c501961f3853280ab28ec4de404983be1c22023c01d105220ac0a98190808307940f5403f975a2ebc1198237123500f623188108073209403c8384803b011c06289a7018a00f400e88290a4a011c40585b50b562094024868d04ce21d405f401d904a00f41978047003a20bc0628525028e1a3440585b5105a20c441485ab01f212a4239803f023a05142b58b0700ca01040a680390df6098c03488ff024100fe062803d1052019c00e882f0b6a20940238525028e0cbc02488310952202c2d58473110a076c07c8889116a04d43fb843300aa00fc5864067803a24444174065910a076c41888250092024c38183d906f60dbc0d0814b0c1e06da02ac00107ae11ac269889c807f011c40585250b6a2094418832f095211cc00e882f028e076c2d5851500e6019c137826310a2215c1b780cd150d00f6023801d105e03142928147104a1a3440585b5105a1bac313825300f220a42d5803d023a00fc30687e7112a21d402a823d0231015641681450c4e20941698065019e0334477832916e20d0411b83e5067d00fe0628525008e202c2da88290b56209403c803f00aa08f40614055807e20a400e882f105a00f40a280c50a4a011c40585b50b561bac412868d00f2051c4188825047a0e64183805501821c0a02ac825106206ec07c83270ec204841b784bc807f20a400e882f105a00f40628525008e202c2da85ab0dd62094346807904a6051c41880f9105a051408e8825037602e416d82d505b20b5c16f8055064e0474412803f02820534097405587b201544a088148173209441881bb064e189c41681a10ec2183c1bd836f1146019412d89ac807b20a402386270dd6007441780c50a4a051c346880b105a22d401e80b90c1a21d4108858d0866083411e8118817300f405c882c82331e5421e40f3861e0ac205cc831064e0074417820f0426) (ReplayFast.packedGroup 6 0x40e4168253010a0004302899700be01745d1822f00d202d408185bf172e1b0c0c7839281831bac3468007105e1f3c6018ab1105202142428a23081a010c51a8503176a157c0978a5d02662e144168c1710620e445428891095a2e6406081410c2e16a444c87170fc60c0c19483ed0efe189c4cf86ff0696138c1ad82d7104a26c44b5810d071e265c0fa81431742183c15985cd184a19b4015804685af1bac1e58963077d03064188891095a001c417882d105214a4295805b021a20941e581f115d5016e4488125132e287c0008143060628ec3078329159d001e41688311052021418781d5028a09f413f88910606049409184d904921bec346816100b604341218aab0286183c15980f30b521f6c3f18007105220b4418830f11221a3413f8085090a058413e8303024a016c0868aab02860acc07985a90fc61f6c2d281230c1e092437d8b8108ee1c9c1f686270b9a191c33580c0800f0f04003862716fa1732060c5dd0985016e4148085090a20c44168161061e2244092812304921bec5368b9909b209f41818323063a010c3cd827f0bb607545588a23081a28d42818bb50abe04bc52e8133170a305c5428825135e085c271835b00b60304187879b104a0f2c2cd868d0e2e258c1df40c1980a189c494825b13f207d43388ba1155a0f1a02dc68d04fa20b40a281d5061e094c04284f91176185c079893900de016c53f82d701aa02d406043c79242011a1dfc635080d0586042830f1122049409182490df609f45c0879b0a5214ac55a83bf104a043455580010286058451d43bf8a5214ac1e5859b15d501b603684e480e711440394191952a24d40c843a188a62dea1a9c35300b10bae09f8964854b04ac3b8419189420dc4199819084730bac19c806109fe130c0cf89be80772e1401d411b906218341f787e702021bac346852b1476046c2b08ab509be12041d041e98dd61a3415287f307be2ad417440e3904a0f2c23b88690f9e1784071862f0c6207a425388f912c60efa0f4c82507961bac11c828b142a07a211cc2391061038e412898f10620a2c07143bf881227da0f4c28b11222e242eb83a7098a295432e40418f0211dc3e787150c0a17cc47385cd00820e52044c3a7098a295404440e3904a0f2c3e786eb05f2175c071894b077e091c2ff824d03d10f0641787f508ca2d5a1d1c5ff074502a650580a8877f11dc37983cb0ae623e40dc8a6f085e28ec43442b584fa0ad407984688707242c1ed838308410e7e08382de84ef17dc1554045808a210a10bca85146a288c12c8ae9073d01de41887930c1a1bac1f78153039e2ddc24389f506821a9c55a81ed081209dc4128077035a260c2d0851d12da049410b4391950a0e421dec825136225ac20d439194da1e721b0c47114850d4e325895e868f0ee427f8905058104e657482f481db20bc25487f9009e0ee427f80ed09820b6c09c433790a22cb219ac4030fc614a4253867908ee20c4145896f0e92183c3b786af0b9216e427e85c706c1032606580c90ea10cb63bf84d709560edc4128a2b10cd05561dc8154864f20cc1458ad8864320cc0a987ee852f2c041df427585ba0eb4199827482d31dfc0b188f9076e0cda0b1c33507ad01d63e788d709f605a40b1877f08ee1c3424087e708a6226c252832709f611dc0b4816311361204252857d0f9e1dfc38687390722114c30888050ffe235c40587b7052e20943778b7b12c601d420488f1159615142a083bd12be0c8441f43278f7e116451d853b11f20edc0a443218c7a0fa2173c4fb08ee05a40b1889b0902129426b877f11d214f42a1895b0c990a5e553829685bf27d41ff804c85830ee457f429b831e12c214bc39b00ee0a3e0d681530b42063c256841c84eb09d408e4049932e00040e6804916f509be41887e70f26183413787090902046a142c4170b8909963c98385045901d60cc811311ea01d432882850de9096647e8a351446140c57484148087010c41642158c1a026c1e3810a83670a645d041919422047612e80c481f32e84023c28f0535010e08e8047106600740218831064e021459980f90f9e20a435b86510b7a19d4477828908c503e641780431062047419386748173035c29489648087010c412811d008e20cc00e882901f2021405c8b33120e02344d282150df60f743f385cb0c1a102429687bf0f9e20bc33a8329064e109424e83830d920f0435540f99052007407c81b30322054412c811d03aa0c3c33a82df065200c4421862703de19c44b441b3836620ba12dc9af104a140c28440f9905203e40d9882e81f3010c4d7874704b600745588b37092a2a144148825023a163c5a586f30c4e105c298884b010a1adc3288a2314da0ff403d8675170a26543ce8329065a0c8452e8505007e2a542b6840106aa24d408e8829003a19d419680850ca20c8401f8327182a105c0238833036630145c285c504e6124c5cc8b91174218e407c41b3808e20cc3e7868d01322a843bd414f96962bbc27182c106b6024c14b40f995e6031204cc2e71065010e03b81b3023a011c419801d01f2249c12983530e4a188c2de8829029e241c4d28215008629c41dd809912be20bc33a8327106218343f388a5081503e613280f9008e20cc5c88077023a007431189270b7a1bac3c989cf029a189c45f84dd08390b9e3e782e685bf))) (q (ReplayFast.packedGroup 6 0x1043b5882f03e228ec41283cb10c61dfc02d8347024e1c5c4ad8301173e15743ed8008808312b447c865108121534241810509b627ea004c0730439001e313882d04a620c44148085090a010c34686eb000e054c108827f05162814158882f06d20d7423b877f03e20cb451d8009035a219c43d818f0a9a12b42318869015e1ebc1d14009905e07c441883750516054c37588250796002425684a711f217845254009879620bc0f8877f0d1a20c402d871701ee0ed43e180fb063a0b8c16840078dd62ac40218a35105202142428a23081a140c5da812f14ba2e14003856d166e157c099882d04a6305c4188391008225ac08681bb031206b45cc8a6d06b602942ed827d00ca301404989b107961bfc14c80b11742002402384ad170222c420286bb0ca100264148831105a001c31386eb008202940218a35010a2ac42428a23081a140c5da8391182e094c4b581ad173229b413e8065015230142ed8b850abe04bc52e81330ada0d6c59b86ff053209cc24980c50086189c1e588630dd61a341f680090f3200ac5798b991741002649e89f90cd615d42d48009059902c62a58b890ad204944cb860f09b2222a049cb851446103451a8503176a157c0978a5d026615b41ad8417166e2d2c4168a8515d2085c14c893504e62e842498047018a024c58083fa815309f40a28085031204340d681bb013e12442cb88eb031e04944cb84d90002222c0e682431476183c47f83c9076e196c189879b06ca250a032c68d0c4e288c2068503176a04bc52e8b850ada2cdc5a5877f03e2267c03286ff0c2e0b4c1a582990e2e1ca43ed87e3126a09cc5d08519004e26c41e5896300b6095c43184070ffa14cc4af86411195009e5c2840d176a157c0978a5d026615b41ad8417166e2d2c542802707ea2044251836f058e09b41d987f8814b2e145588829010a1214511840d008628d42818bb50abe04bc52e8133000e15b4416804117320d6c0d6883103761a3459b8c17072220bc601847703e21bfc14c8ba100ca185c44c82d30e2e1f8c04484ad10aa19442de895f10d20ee44c28b8101fe00fc0234089808602144148485035a07c40328b851562288c2068a350a062ed42af812f14ba04cc2b6882d17320d6c1c88a85166e267c37f829904e6124c5d08b4b069624d43bf847712d6105c129834700b60e3c4d880cb004e2d7c1fa881100c60dbc06287a7058e27fc2dd4065813e0a6c51d40419562010c51a8829010a1214511840d0a062ed40978a5d1696001c59b8a950c4e0fb420b8b850ada157c0998c1710622a1441289af0796135c10b8863126a0ccc2e28273008220bc60285db092603141fd8b0114da096a02dc34709ae0f2c375868d0c4e258c1eb84090256069c2ae841d06c216f44df4041904a1a3431387cf03e228ec2d480d70fb61024215848304ae177a003c007105a20c441480850162054c108828b11d62524158835d008206ec12181ea808320b4145821102a625241ae82b1010a23ac3468485105e010c41283cb008220941e5882d051608440a9894906ba02144b382b111d6094c3dc85290a562ad411c805b010a12143c085ef03ae2e7c41787cf11ce0c24294852b156a20941e5882d12ce1a3423b80650ae6040c2eb40658a5214ac41283cb15d5016e181805b06522d5c02f859b01fa02a451d404181c602dc1848781008620941e5882d051608440a9894906ba0ac4375868d105e021424283b501121c5431780410ae60d143cc806481131e04412882d051608440a9894906ba0ac4375868d010a121441784770f9e094c4b180c10f5e02243638ab5159610240958483034e06c45af818f08ba13143e2848e81130c243c08825079620bc23b87cf010a0e8c04485bd031e06c40d7894501c2242c1d380a4818320944b1868d105e11dc3e78649080d02de1818329063a2d5c49e83e7016e045c09383b516c61ddc3be8574816f0f2c2cd868d05ad02c63468007105e1f3c4188829010a1214060816f0282185c2d488990e2e1f6c3f183930c4e267c05884ad11f219442de896d12be0934327840681632e145588829010a1214511840d008628d42818bb50abe04bc52e8133105a2e641c886ff0696138c1ad810d12d616a441786171806305c54280b11362127c0fa8ba1031a067c3c680b6833f02145cc882f0f021bac23b8c0304a6305c0e180b7071e14040cf801a81c720941e58153095a08e40c580e311e10ed641784770f9e045c093871701ee2d8c1a28b9f0fc601940f1837680cb063c0d88b970eea01921d3c3bb098502261e58089105d08e63fe859b11f106365cc81890c1e1a7c0a18baf132e0f540238651005a16f438f40b7810a2e6441787810dd611dc60182530b9a0e9c2de85bb003608e402340b1835a02140c4810d105e05043c086eb04a612144b180b1105e05044b187810dd61e342eb8125132e09240a180b70c1e0ed455a8409034e2d7a058c18d156a10240d38b5f016202dc4218248831b0f2c4fc865b074e183c2de8143132e06321dac6df0b9a0ed429983a687271a34003882f0f9e05bc2d487e30fb6185c38b8831113205044148085090a11dc41283cb12c6189c16b8863080e095c3fe85330c550226434808882df03043c08829000e20bc23b87cf013e14a429581f112ca23e41db84d7145605ba1c7c239078d) (q (ReplayFast.packedGroup 6 0x26c44b581ad10ea2ba410b8a6d15de1f6401f800710520214242861100362094013802b105e0c3c0228829000e0214242861100362094013802b105e18343c983ef0fce1a34092811b17222764416810d03d2265c00083d712f607b40b3892501e61522022c78911820574421403f966e273c3138417126a0f341e188fb094218841278b9901960ecc147836312422acc48a8b01057a2e8457984a3007e301411882c7133e179a01fc20300ea0152015c60d0f261f9c346870d0ea6046c1a086d91379009e414868d0c22006c4128875035a183437587930fce009c41481ad0f9e1c3423b8b79023e05b40c7830310aa1e0c0f1830f1722261a013c82f04fa0c3c50a8303024a05b4162809f02a624ac0e282b5047a1b64197401b87de263c317810a802713645784009821a1112003c831105220b4003832503ca00240038831064a079441688290056004c0228386802720b400388250dde20a4418853f105e11dc3e781c90d1a0c940f284d70efe006c36e8013027e04dc4b24013810a1214417877f0f9e28ec013865105f216f41448462801300240868af1041e13644cb824b07ba0102004c085090a0fb4416868d10620c940f288250dde135c0048831064a004c4168085028a09f4140824b0606084c0a8805f00ba259c475898d00d2097c47f8943046e182410f4009905e1f3c23b877f008212b402c83470d9a1b7436d842b0012259440c83750a52256c3e38731066a22e2004c4d70d1a20c43e784770efe016c3bf84d710620c940f2882d04a612b4092834709b2002413e828104960c0c02f82a280131dfc23b87cf0d1a20c400d800905960a340ee812b03ae00fa02dc6910c0614ac0044059905e1dfc41284d70dde20c4256834700b20a3441784770f9e20c416581dd03ae1b4c10f82ab054a206202cc82f0efe11dc3e78997004e0f7c1754041905e1f3c04284850ca20be42de828900b2118c2fa8a3a807f087c3b882aa8057004c04281530422243c47582b11616259a013c825105e094c04284ad024a265c26c83df00be017440c816316be01a45cf84550bf1006e41787cf00120f7c29589970d21002641787cf0171001e00388050ffe1b6436786cb0dba2ac44148085090a288c2068043146a140c5da855f025e2974099882d04a62e1460b88310722006c2ed827d04fe00244b5810d037606240d68b9914da009c4148009105a043404281891062006c13e8007100a1ffc36c86cf0daa12141878161142a01945c08303024a265c1e184d91116183c15985cd01e619a43238645020a0d842a483db04f20cf42df4027966e15b43c3876b06b6009c4d8802b095a165c3fe88550ca227e418e803f020a1bfc2a68299180a03e2015ca23081a140c5da855f025e2974099856d06b61e1c59b83cb10c602c401580410796218c23b81f11476016c0938717060205a43ed894d08a221a42dc85330b922df43854041980a011c5d086ff0531009e51a8a23081a140c5da812f14ba2e142b68b3716962ba410b8299126a09cc5d0899f004d00264188829105a006c13f85db000e20143ff86d90d9e1b2c36e8ab1010a1214511840d008628d42818bb50abe04bc52e81331696094c5c28c17104a26bc1e5821715de138c0328b37082e24d419985c504e601cc3b58825010a07c451d80410ed607c451d877f104a0f2c431805b068e049c38b895b060225343ed816b001101ce6028493018a0fec5808043105202142428a2315622a1451a8a6d04b5019613e882d028a021418781d5142a1e6c18181250246196c18e832309b209243078143132e24ac02f8ba311d626341b280b51079006e0038829010a121441787cf0036054c3db87b3014a06b40c78462803720bc3e78007100a1ffc36c86cf0d961b745a58b85182e2ac40218a35105202142428a23081a140c5da812f14ba0e44032896b173229b4044882900ca0214242882f08ee1f3c00388050ffe1b6436786cb0dba1b545588a23081a010c51a8503176a305c4188391003602142428a23008628d437f401b86961dac0f88a3b003612b447c8651112216f44b6895f08c607b432583b90f560e941ca8a58803720bc0f88a3b105202142428043133e1dfc5c28ab11446103451a8503176a157c0978a5d026620b45cc84e306b625ac23b87cf1806094c5428347003620bc3bf834703e228ec23b87cf0796016c43181270e2e256c180805907562e7c2ae87db0c7e16e4299807305d9006e4d8849f03ea2e841c7801b0196024c4b64089966e15b43b581f1133e28ec37f834b053224d41398ba1011212b432885bd0a9a257c231810507720a2401387fd13f226c2044c82d10522e6459b8085090a010c51a8a23081a140c5da8391170a2ac441786ff05322e840f88a3b0abe04bc52e81330ada0d6c3bf84770f9e300c1298089068e049c38b838f06020eac06587db0b7a16e45648b7d088d02963d987b71052054c41784770f9e1b6436786cb010a010c41283cb0152010c3d987b70f5a20a4418828b02a620bc23b87cf0db21b3c36e86d5010a038c1d180a50362063c23140a98efe1cc423183af031e062c0d884ad128a0d1c1c140a5904a0f2c4a289b30372242c4f3854b11ce130c0f083828127018c5af4065800e20143ff86d90d9e1b744168253105202142428825105e02143b581f11476) (ReplayFast.packedGroup 6 0x20cc292809100261d3c09e8acc806712a44198085056e0c940f28525104a173c4d3800d15a2103c00881250df6092c5668a9d105e0a2444c8b250f9e2e7c25985a3100e200428084fd121615d42e48403053a11242134007800e20b200dc819158a0f5a003c0011052021400d860d114a20940868033105e001c0cc811306221afc3c483d51072011433a4007808628d400d8829000222944d888fd025e169c5118ae90a062a1412c823b093204cc042814d073620cc30888250066301441781ad0c1a1f9c3c98b4b107215a45ae83cd0b2a17a4286840b08fa247c36480690222032c06780cd0d5a25ec1ed88fb02fa2f0c00380050ba609ac5e682b914da0bec50a87d912862cdc3ef8179043600ea022c1fd12c1010630687e70f262d7401fc59505d100ce419857f05aa0f740198106805f20bc3bf80408037000441988311732006c01f8b37008612a420b8c1704a62d2c51a85a7150a20a444882ff008a051433a85db06220c1c194832314460e6c1a3840d149e04bc422884b009229b43ce804707360ca42da84a904a620a404287cf116611dc0178b5f1726296c0c08b7f12f605fc04680ad02e5011e6028047178606dc0bb8b05032208343ef40499696105c000883310622e6400d803f166e010c51a85a711220bfc022831114461034527812f108a212c2548347073619d419485db010a20e42818c17104a26bc56e85cf0796268c5748bc3120e15a411d86970bfe27141ed83f1133e206c2d183f906ce30140c84047950a010c2068a4f14da1e744b58b4b082e2cdc51a85a7025e211442587f90a0620cc0008829134e25ec4cf89b1077a07fc0b580d315de24d421e89e509420bcc14b8046808b021441c8253105e22cc020819902760272020c82f08ee1f3c2da84a90a4a041c01780df12da21a423180af103217fc13b83b103da15ba01fc5b509521494042897f1072224417f830f12e20d1c417864b0c6e191c3e7847714b217342ff8394803702140928123134a010c418801b0002044c0428187030a063c4198183005e0e6c417827d01da176c6028b4b146a288c2068503176a04bc2d38b37108a105c4258253024a048c26c8a21182e2a1441489a70c4e267c1fb8825136208ec4b5810d152a0fe44cb83d1126a222c250860f008e29b42e68ba10cde19a414f89e5087d00be129808511660e3200dc0850002061c0c2818f024a048c26c818304a620cc2928829084609243a789a7104a090c0868009132e06fc038801b1066269c41282530a4a20a404288b301ce0284056806c803720bc0a2830f06060cfc15f82c30782018c029817102ea029a000cb99105a2ac44148085090a288c0218a350a060004419801b10f626bc10b88250ca2054c0c5802f018e0bc456b89810422259c4178c0304be11dc013891b063e2a7417e857706122cdc1dc8b85133e00fa013c2511065006e4168b990246049402184ad105200044198153005e031c418808511d62ac451a84851446140c0098ad7130220944d7882f1806085c23b877f170a0b044cf8045105e1dfc23b8085024a048c287896704be004c4128ad70dde094c25682f102a6006c01382890de20b9c209805f06862d7c03484550bf21b5c2a286ad045e01041154045966e00fe2068bb5025e2974157855f108e2ba41e788310d8a3054414883302a62a140e78627152e1fe43348915138a124c24f803e8083075c208403f90da08041d68118805f00044198829005e21ec41288a510620c9c416402f905a021400088330c3220a44c0882f024a054c091856310622294412810d0de22d1c03b402b922a0aec1b84001905a01040178085105200ac32885bd00021214129840f120e0034107803f166e21fc0248353105d00fe5588829010a1214511840d008628d42818bb50abe04bc52e8001005e02444d78217108e00ac5368ae9008200fc60a8b9915ae103c5e1804503f219d2022cb85105e300c36280448093075433a830f11ba07cc01881ee808b12ec54283cf055e047405f8274808300bc414802b000220c4416803f864a021430181e515a20f74020402f905a00bc414802b000202143288907011a003434b820f0df61a142e588a5079a01a4412863b0312117a017c82d010a000430c8b85182e20c45588829010a1214511840d008628d42818bb50abe04bc52e8133005619440cb819d00022f0c1c888911732011433a830f03b62cdc2b6802f122a2844251836f140600fc0d94045982e2ac44148085090a288c2068043146a140c5da855f025e2974099802b0ca229b42de800117860e44542882f18061f3c23b81f112be0ee41db803f14760d2c0a7833b130900fe5118043146a1bfa015c001105a001e0918125010a2692000c82d000200fc0038829005602142d08491013220bc0c486030ca206b400983dd04de266a01fc829005600040428189024a004c416402b800220a40428485000e209426b802b0ca216f401f860304dd00fe41787cf0e1a0e842958462805720b437787e70d1a12b401f8123024a021426c802b07be05441a1839916f500fe41783a10efe04ac1a38bb0805704943f98048804f0c0c0de831f1236299441e401b85ee06f418a4001800e1f9c3468043105202142428611156228d4511840d0a062ed40978a5d0abe2a145a5813307de1e4c306801b104a)))) (q (q (ReplayFast.packedGroup 6 0x2bc4413807912ce00ec41783110f3614943a7805d10520194129880b00ea01b40208031003209ec418897b112a0f940388a4880cb01e413589668083208c03c882d04a6017441380dd01a2259c018c5250e9e20a4405807500da1bec133862700ca00ec4178311119a1e6c2d9801910620404234858307de1a1401880410c1a0b3438d89ef09c21d942f64019905e0c4400c8525101601d441180730ea22254034407590461a34419801f104d01b6036838080e320bc416885f0166036a036c06d00e200ec4134071905201c441881bb104601b441988270a4a20b40348072807720cc411880b000200ea039c82f04fa2bdc4118253062201e4039820f038e073412184e5026216d423080dc80e720bc18885fb112101a6418882f04fa01e4129806880e301b4419868d0fce2762036c823003e209a035c11501062582034c82f062220c40dd8af70346017c00a80d5019a033c06484e50ae20d9404a8b7f107a022c0d040658dc219ac38586a10b99017641380011045016e4118001104d016600e882280af0ff451a85030271001e5a5800680ab2cdc5578419092a203441785db180a265452e8861165209744368283091a08141b68ab7142224542b682af05ca0bd451186fe800f2cdc425800680a30ca44118831153a00342a58115143d0076000801d1055010e03580428043008441288a5106220b4000882b104a173c00f85270c32021c472404d82ca1dfc0aa404987720b82022ca23081a293c2818a35155e1bfc0124021803e01e430c882c803f20a400f80011056011429289811059007e00f88250dde20b4000882b105e011429085230a4a027c218801d0fde20c402684b5089a0a841e2827b0f260dfc01040458002007c41588250b9e10c4472401f905a007c00084a91055007e58986eb0c4e084403c801f000220ac00e805100620fbc0a687930c1a1734334866d008a0e2c40588030daa2604082882f06fa0b7c229804d1212226c545848109ee27c405e8379170e1f74024838880a3007c000882b1062149c2da8134809307b43534045840e10cc4c0882f06fa013201bc46d1055007e4168b13003d00b65d68baf0ff21ae4360834707721e1411940218c4e1bac28f8666803f20b4000882b003e17043c9860d139e138431386eb0b9a19ac336802d004220bc2e889810c1a1bac3c9882b1016015c346847d0bda16dc186402180420f4c46c402d905a0004415801f0b8217443c989cf09c2189c375860d0b9a19ac3368037105e2604000882b0b82174400f8793139e138431386eb0c1a1734335866d006e202c0164037836a00843098048803f007c589882c805b06ec03c882f05160dd4000882b04320d7c4c082530422149c276808f04860114098831114ea072c0e685fb005a223200fc051105a08444168037000220ac418828b06360d645c3859100aa007c129807910e22dfc000882b08ee2da406e4051905a08444168831000220ac1ba882f06be2af404f828b063601e40dd898104a6023c12180450622055c09880510fd5011631386eb105622f41cd85b51396277c235889d0ab213442658225121100de000882b106220b42938059000220ac41688310a4e015414586eb0c4e08641088037170e06ec03c8253003e17442c486cd105a000441580210c4e1dfc23b8b690f1e011408280cd019e195c32981d7126e08a4096835903bd01662da87f6806f00dc4a781d3112619c41cb40558042189c2e885c1117a0e6c083877f0b6a11dc59284d1099e25ec2cd88cb151615e43e9833a808f00045ba861f008d014e41588330a4a202c45a80eb0866272a024c3d312b900c640483f2804700c40118722808f06c44424045810e0372021c0ef01e204a201fc001105612a42da8b2f048100f641584a90c3e272c5cc8525116a10cc1d4803d094621b406b8283180a0faa01dc82b0a4a0c143e789cb116a10cc36b8538806703d409040298c1a196c1e486110fce00fa013c6fb0dd6119a009c4790675001e49a8417165215b448a82a6800300cc4148001000e004c01481130f2218b4417882d02a606640428113032606bc0d2821115ae259c2bf825f004e066a019c013000e20a40148aa7114a2092014c82d006600a402180010952004c0038829010a094c4c0821114c62b5c4178967104a0df423b86fb0b9e0cac2838431073600843bf839f07b6283c209822704ed00ce0008007002600a44168829130220bc23b84a90b6a1564083839b06fa08443c980850c32259c31386fb117e0e7c219804c805300040038029105a02141298a6305de2b5a014c013000e0004416839b04221844042861912ce189c37d8040802720a400381531062004c3f7882c802720b40008525000e20c4009869d008620a455388250796054c08980850332064c0d8825304fe0844014859f105e1ba43e788250796044c14586190bae189c43586430b16091a009c013105900be485889c802720a441880070642000413f821104a628840174007905200cc0d6800704ce004c4198001010a20b4131840f15e204340ad868d134e083c4cb82350b5900ce02180851066000441289a7002612a4308882d001a241c4da820f0cca1f9c4cb882f0d0e0e141164013800e20c419281e5000220cc2928085105a004c019811310e21d3c568840f03f62582009c32503ca) (q (ReplayFast.packedGroup 6 0xdcc3e883711422128c436800906da1f845018ba1053e009c580402980e620ac043882300b220945cc896b136228d4511840d0a062ed420c87fb0dfe0d445578a5d069a0e6c5a580290092267c3fc8959150a2bbc1e8849f011500a6039882b00b200a44188b99178628d451185030dfe16d41cd882f180a09f4076803b04ba01b45088915011e29b4009408f80b201cc5578a35144610342818bb50ff61bfc1a88a5d170a138a046c82300e620ac0438059104a2e644b589b1146a288c2068503176a10643fd86ff06a22abc52e834d07362d2c0468049133e1fe44ac8aef07a2022c5368b42811b01cc41580590df600a44188b99178628d451186ff0b6a0e6c4178c0504fa03b401d825d00da284448a805900e62abc51a8a23081a140c5da87fb0dfe0d4452e8b8509c629b4009408b9786105c5a583730fa20dc450884a310462e641298bc300e620ac1cd841705c20124083804305aa0eec3fc8c170146032c19c886d00120db43f08a0317422e142e24089861e0c0a01dcb9900b201cc51a8a23081a140c5da84190ff60d445578a5d069a2e14594402980e620ac1cd8793007200a44bc826916ba00ea014c029106501b6602882f1062305c2ed806c810b01cc415842900b20f2c454842d09521be44aa8c1708622f0c5a58aaf00e229b451a8a23081a140c5da899514ba1bfc17a8aef105e09f42ed83490b6a0e6c602841701da2e641ab825d10da00241b68ab7142224545c284e281072f0c20b8b4b06e61f441aa825d10da00241b68ab706e22842027c097009e182a036c86d083e0022016c41d005900060748000809b057c026404580e6016402240218042208a000c823000220aa004c00900da0a0a01fc823007e20ca00dc82f003620ca040cb1310450186039806080fb01cc30f883280f701cc4e5883280ef01cc4724075904601f441940579446015a004c009091901ce0008822801729b44138059146a002a038ca6d104e016451a84568013081400481a880df0854419406d80120802034c15910650196004898080c707c441940618cf620ca02fc88310650176080883280a70b3c419404b856e20ca023cb931065010e4598832808311bc419403d94e620ca01dc5e9106500e63088832806f165441940358b8620ca018c715106500be386883280571c5c41940238f9e20ca00ec807106500664638832802320942e781c0801f003c008884880272c8c51a8aaf0dfe0bd2004c05b1056208c0048013105a2b5c5898827010e20942e7867a8027208c00f88268013208c0108826800b28c452283d68007000c0048005104d002602e882a800b007c2c240038012209c00f8833000a1b5c41386dd003e005402e88b5105610cc040882f0bb609f4536801d0076288c21883f7081a293c03d89950a0608ec51a83a906d6000c59b82dd069e0a1c557849510c220b41998a85105230144cf839b0b6a014c0768c17002620944b589b1003a28d459b8b0108fe00e429b817a80270af45cc802b092621b45d08af3156e09c4246836d040900163f388308007002400c883300061f9c41840038062006441988290dae1b6c36e86d1002a209c02e88b5105610c42198081073616d45ba882f061e00f4002801300c60ab416d8003105e0c3c00a86dd105610c441284a90736095436d86d107c60f6401a803903de012c105882d0046183c302805f0286289c01b4003905a01841ec800300722424273855c80270064018882700ba20ac36b86dd116a10cc040882f007a0c3c2da882d086e00bc1f1855b0e060da40098570805f20b4004837b003220a4018882700ba20ac36b86dd002a22d42198081105e00f4187839b0db61b44017806f112a0102017c05d105620b421b8015003220cc01888270dae1b7445a843301020014218882516ea12a42da839b1052095404384e507b2028c02383bb03b225ea002c82f061e017441584a9104e16d400281d105b211e4079833b005d010642880ab0c1e2e2a01ec1d5105900c600480190dae1b7414480310c2e209a018c833105e09f43f388308033007c4134009905200c4004801f104d00262188825086a10cc41680190dae1b7400a88330b521eec169852d06d20a244178831061e07543f582a900de2854181813d0566229c00480428063017441540198032016441340198dba1b5c00c87bb0b521b6c3688015006200f4413403b8a0628d4511803b156210c441289b1133e25ac148403d906600045ba88b50f9620ac2e088bd0ba216245be85cd073a00dc235889d09a2133c465403180ba00c201dc503144610345278a350dfe0bd2018c015144610345278a350832203428186dd0dae0064169882f0f760a244198b370da2021c4158aaf132a10c42198435092a297441289b10a5a267c1d4886112d6099c4188c1712b20dac16e834f064a176c4138b75036220a45c28285018600e419982730e060cdc5cc821f10de2e84090803d03ee110200cc01f104d005600a805d1055005600c8833101600544128431104e017425480e48033208c00f8826802b208c00a8833003e209a00ac823002a007c4134015905a00541078213003217ec4178311118a051c17d40198076209a00ac8270a4a1d3c411882d00ca094c405807900ea00ec4178311119a00640658923002a2b540398433086a0b2200cc82d1046) (ReplayFast.packedGroup 6 0x267c192827d0a6e173c00580071732305c0448871166e288c1cd8057020e0abc28185b50062002400080468013245401784290cee28440168023004200ac542849f06f60b7400684a3001221440274021904620a441889c701b210ec21c82db0065004600880251055004641680390b9e12a448b802f007600e401b84a9104e009c010801104c900ee02c8826800720b4001882304ce01e42074039905a000c411882500f2099c207402580e6209a009cbc30007000c4158073104d004641180131369000e41388230022000c01240378002146a003c001000d00d6000805480630004030402f8002017a016c001009500ae000872a8053000427c4027800201f2012c00100f5008e0008b9c8043000401c401f800200d200ec0010061006e000802e8033000401540178002008a00ac0010031004e00088d7106500460008194801f00042c2400d90c212ec00640098fc221f40d58008800320b44118001003e209a000c0010102001441340018422208c007805b105620944138059000a2b5c1e585cf010e01fc11f86f10df607e44148443096e0194204882f00020df43c9897915bd000602d882b0b9e20c40008076801b2e64012400780e62abc24a8075166d001641688230026008400a8253000a20bc00387cd001a01e4008883100ba053400e8027004200540098005000e20bc18882fa802320bc1888890801b01640098005105e008400a800700e620ac2da84a90622161441283cb0b9e268c35184290df22554418827d05f5001e411825300e620ac08a810f09b200fc3af8aba800b00840318021000a045c0038793002201bc4124007800a005400988231062001c03989a31055001e412800700e616d44154007802e00340034017804200a4039882b096a18a43bf8047076e052432f4011802a0084039882b104601e41298793114a199416a8825179e0f244dc8244800f005c18c40058042008c039882b0036001400a801100422f3c4118253002601e401680110426006c039882b00420b5460b88310026208c1e683cb00d6136450f8707000d00b601686f9006e0f8426c806b0176103a01bc0731056173c41183d714621024227803d01b900b60088073002620ac01082d51062084c10783190036305c0034005904a0f2c2e786f9000a049c029836706620f6c014c073009a20aa008c823002a094c3af8010800f208c02c8a35133e2cec00a8b99002601e40398aaf00ce052c536899514ba04241298bc31056008420b8007004201cc021882a800f03740658007004201cc023882a800f079c17a804d12422e140034011904600541298705003601cc415802105aa20c40098825079623540084005800a2092008c823001e01cc4158059001a241c50f808710e20ca4008401b80e620ac01082d51062208c00a8253002617fc33480290bee17fc039882b00420b5400a80130426083c2fd801b002a083c00982130bf62e64010816502d62614039882b00b20b5460b8831155e28d4033814b14da265452e83491786105c4118b4b00f2103c448831904c209ac18b830b06222cdc6018a95004a20a4542825d02ee1e744368401001224d41b684a106e2278200dc8250796173c37c809b0f9a014400d8429148900a6382800f0b9a1804006823f104a287c1e586ab10e1009e13e8068802b0054009402589de0a5200ec823179e00dc3828b5c802720a4012806500e620ac02c84a90b6a004c20b8b4b155e28d4511840d0a062ed42af884b0412297454288230b0a01ec03086a3008a065400e85c1104a26c45778bc312d62e6401683d1004e301412e80290076105c5c28ae480772454508823114062e845c281f5133e127a014c417169601cc5578059146a288c2068503176a20ac25485b50026157c425820914ba16140228aef00f6007403085c1104606543518825005a009c602896b136200945428831182e176c041899f093d009e20b8b4b00e62abc02c8a35144610342818bb5105612a42da80130abe212c1048a5d0b0a0114577807b003a01842e08823032a1a8c4128079005a2e641e8896b13622a144cf849f01150096039882b00b216d4009841716962abc51a8a23081a140c5da855f1096082452e8a850ed60e6c411882f18060b84024899f07761bfc0128aef0042161403d80430d46065441289b112d601e424f825301461fe416a80cb182e0ce40414013804201cc415801308520f2c21684a90df216142da80270046018c024877f08ee2c9402084cd0ad217fc1bb402780b201cc4158013095222a41e586f9085210b44aa80851061004e41180031046021c129808d048a00a437b803b004e01cc02c8a230a0629b40094027804e20bc039882b0b6a01642548bad175e00b411182210d7a1b0c2e089d7133222aa013c03b180a00a4039808700b22e645e18a35144610342818bb508321fec37f8351155e29741a68b4b15de0f4412e8027133e208c02c882512d626c4039850314462abc51a8a6d1685009e602841716960dcc3e88371142201b4047841710460a7c0138b00811f2e845018230807700a4039882b010e208c1298059104a2e645e1896b136228d4511840d0a062ed420c87fb0dfe0d445578a5d069a0e6c5a582e10092041c02182d5133e0eec3fc8c1712b2028c57783d101960ce401d8a6d168500ee20b88231696))) (q (ReplayFast.packedGroup 2 0x209a001c073104d00060088831104e01cc415827d064a12a400080731056112c438834707361fe2000cb851732209c0398a6d007628d400189af052600444188c17064a0004009827d146a022428180348003208c4148013104e01cc5578a6d00e200ec51a882b000626bc149899514ba00e400888310952) (q (ReplayFast.packedGroup 1 0x16d423b804d0efe0eaa004c007000620ac000882f104e003c00b8028800f000c41580390b9e000441782890036006400e883114620c9442a801f0b6a) (ReplayFast.packedGroup 0 0x4138005000620ac0048015000e00044178827002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000090a0000040a0001000000004000800084004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000090a0000040a0001000000004000800084004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000090a0000040a0001000000004000800084004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 86, 91, 107, 122, 156, 173, 175, 182, 205, 207, 212, 215, 234] 0x4000090a0000040a0001000000004000800084004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
