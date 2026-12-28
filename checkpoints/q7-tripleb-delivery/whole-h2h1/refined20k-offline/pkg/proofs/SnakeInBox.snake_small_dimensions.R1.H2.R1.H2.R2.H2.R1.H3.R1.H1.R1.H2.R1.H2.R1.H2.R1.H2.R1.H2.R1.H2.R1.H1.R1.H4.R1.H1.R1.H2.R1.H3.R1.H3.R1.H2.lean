import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe61ac31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe65c5388)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcbd9031e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x13224444809) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf4de2258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12589a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11a804)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf21d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x107607262)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a432849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc4581300)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d877) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61d439853) (leaf 0x146685508))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe05b9370)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x111e1c436)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac738e3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21d439855) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x151872))) (.fork (.fork (leaf 0x108153) (leaf 0x103e003fe)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xd219c32829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x114a27)) (.fork (leaf 0x1021c43786d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb7d68236)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432835) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf0dda256)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622b41882d)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10a60d418)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe619431823) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xca18c22825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5)) (.fork (leaf 0x1021e434839) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12d8aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de1bc2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x16e2644b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10e615266)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432835) (leaf 0x149862))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xeedd63aa)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xda1942682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x11518f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a432829) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc658523e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f879) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f82e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61dc39853) (leaf 0x148689510))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xd219422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc32855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeb5cf252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd1d9c244)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x105e04262)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfadee25c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc32863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x2bb))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x110e1a432)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d639c718a3)) (.fork (leaf 0xee19c23827) (leaf 0x125643484))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb9d6c236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12c828)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x142854))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd8daa248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16626c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3182b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc9d8c240)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15222414809)) (.fork (leaf 0x18622c41803) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x128820)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17e2ec5b8b3)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ba36c668cb)) (leaf 0x340380600a113c27048020))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14685c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c7250)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ac3184b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x121892)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf5de4258)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x10c159) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee5d5254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd45a1246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x10d18f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x108e0a264)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1d21e434865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3b85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11361f26a)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xea1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfa1d439855) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1318b2)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e82c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021c436851) (leaf 0x144e82502))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd219c32863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110619430)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce19c31827) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb8d6a236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xf1ddc256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13625449883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10ae0e41a)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d61b43582b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x120810)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x12622c41803) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xff5f73ec)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x115623444)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3ac728e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13623445883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf7de825a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10716f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6d66234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde1ac1782b)) (.fork (leaf 0x16224447889) (leaf 0x154878))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61b435863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc758723e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x2022043c871) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfe5f525e)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x116a2b)) (.fork (leaf 0x1ca1a432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb2d5e2ba)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ea1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12a8a4)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd259d338)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x10e18d) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106605262)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xe21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1021f43d86d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xee1d439853) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11161b434)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf3de0258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x10e1ed)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2644a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d61ec3786b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcad8e240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18624c41803) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe5dc4250)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3946a8c5)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762726c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xd219431825) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c72869)) (.fork (leaf 0x1d61ec35863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121812)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15224444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf55e3258)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10210418821) (leaf 0xdb5af24a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1aa25449815) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ca19422825) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb4561234)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf21d432835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x123896)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c63867)) (.fork (leaf 0xf21a432829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4d82302)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfc5f13e0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x144858))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe0dba24c)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1358ba)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x122894)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10c153) (leaf 0x131832)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x5602c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1161ef)) (.fork (leaf 0x1021c436869) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdd5b3364)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8569236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10ea1b)) (.fork (leaf 0xf21dc39867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf15db256)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x124898)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x720dc1a833)) (.fork (leaf 0x12e25449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e264)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc8589310)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x20220430841) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f725e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac568ab)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3ac678cb)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xce595242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x85)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf75e725a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d42a835) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12b826)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x12223c46889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043e879) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f8ae)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb255d2b8)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xea1cc32835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12a824)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c336)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0d416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x105e04406)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc357f23c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x6a054)) (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61dc3a873) (leaf 0x145e84286))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdf5b736c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x110197) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11161b268)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 27 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1ce1dc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1dc39837) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd95ab248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d61bc35863) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xca58d240)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19222424809)) (.fork (leaf 0x14624c41803) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1288a0)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ca1d432863) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239471865)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c470881)) (.fork (leaf 0x1021e434859) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12d82a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb5563234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xee5d53a8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xee19c1b827)) (.fork (leaf 0x11018f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1d21a432849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f88e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439853) (leaf 0x148689288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x113e2026a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb155b2b4)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xeadce252)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd159b244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e88c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x5b036)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12e8ac)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021c436831) (leaf 0x145683286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 16 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb956b236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8ed)) (.fork (leaf 0xf21dc33837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf25dd256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd85a9248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13625c49883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x133836)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf61bc35863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x120890)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x14622c41803) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xffdf825e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14585a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13683c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf21d439865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43584d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcf597242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x103e00260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0xd219c32849) (leaf 0x13c848))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x87)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf85e925a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1101ef)) (.fork (leaf 0x108a0f) (leaf 0x143856))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11b806)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd65a5348)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1a224447889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xf61b43584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc758730c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf625e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb355f2bc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc2a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x106e06262)) (leaf 0x1ea3746a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d21c434865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc3d802fe)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf025c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b924c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644b889) (leaf 0x63e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x111e1c268)) (leaf 0x1141d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(finish h)⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 7 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf45e1258)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x12581a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10ce12422)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e61cc29833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11762744c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14222b2c95906ce27241b1436786ce25622b1c67d12bd153617b854c811b02342eb89568ac30ac4143455d8a0a257a047c9570bae023a2aac311061a0ae22a7c427085e02d422782c08a9725540a484b5064d126e18a849a84731ee411c87bc8a93255c48f86a48a8f0b2c33a86110c1115160a4843c8a2f257c33a851591fa239a288c6510cae128a286c28f03da0a0a283c2cb0c2218d430444f383c20a1a278c7270f71137e14389bb050113763df8a030f79136e48d87b889af06f44aa44d591fa24041d344d392a2020414780d289a320f441f82be897b246c4af44b79006202c4b544a38f8e128a253c7fb0fea25aa251c7cb0585126e18982b88923255c29e848d811608fa244c5c5010a256a242c103020a0b02241c9bd0d2911fe4ab8249134e091223cc08b123e255a23bc951079a01dc067408592a20f3404280ce88eb0e2c1c482b888e70f643f6446f86da0dcc160446d9b9e377a19ac335185d117e19a8c2c88bb0cd4615443b866a30a2078c0f1168910e60788b42886f03c45a0443181e22cfa20ec0f1167905360a68b36881f053459a4409829a2cca202c14d166110060a68b2e85ff0bfc58c43ff85fe2c5a1fbc2ff16290f7617f8b1287b70bfc58843c7865e2aea1d6c32f15710e8e1978ab6873f0cbc55a439d84222a6218ec31d15110e6e18e8a8686470c8c53d4331864629e2181ca6b06620c0c52e4397866229621c9c94f0bb10e364a5859a811f2534047435b8bde1b521abc951007a033a1a8c2c90b8216ea1a6cc410e5a310a19acc2300023092193c1b912a90c5e4628955009a2562184c07700d90c164208843057d0c0619e805106890bfe58682cb161d05365958b2d029725540a5814d12ae18944ae42fd9636267c58e42fb968e2d24109c18112a903c659c82cf1675037e06f8ae48017002c57a8ae50426002c183832f15ea03c45558abb159a002c57b8ad515bd084e55f8997158103c65728aa1131e2a8a005c33501e20cbc55e8307155e0c9c54f831d151e084c17e82ff06020c1417d800b1bba376c50f400b801628b217dc2fb14750c161848a4486030c1452942ff8602298a17ec2fd14e5084e18b8a8081e30cbc1838211063a0c8c5688ad3157e2b0455d8aab155a2a8454d8a8914f603c418182ff14b6297452b8a4b04262922078ca6b01e2299219acad515c50cc61988a47058e2922198c2ff14950cbe55882cd15650c1e1088327153908461978331060e0c0c17f8a6d14de299c52d8a5d14ae292c1088a4886630c8c53e432f863a2a2a193c32706460c5c53f4327863a2a32191ca75000629da18eca8305922a1218bc2fd060e29c217ec30105fa2982180c30506022942182c309060a290a184c309062e376c6ec8a1c862f002c515430985f628e2183c2fd0606297a17ec30105fa293a180c30506022902182c305060e37646eb8a1a860f002c514430585f628da181c2fd05fe293217ec30105fa28fa180c3010606375c6ea8a188607002c513430185f628d217fc2fd147a0bfc1808dd31ba22852180c00b14450bfe17d8a3085fb0bf417f8dd51ba6285a17fc00b14490bf651982fb929a28ba005c9491441002600489e500150be600489e300150bde00489e100150bb600489df00150ba600489d30015001e00489c100150016002897b000d0b3e0028979000d0b360028977000d000e0028975000d0006000897300050b2e000897100050b26000896f00050b1e000896d00050b0e4a7894b12cd0b064a6894912c90afe4a5894f12c50ae64a4894d12c109ee0058947001109d60058943001109ce49e800a84e324e40054269925e002a12cc8d70015095e410800a84771cec00342398e6a001a11bc703000508d637d800a846718b400342318bc6001a117c5e1000d08762ef80068437177400342198b72000a10ac5b1000d084e2c680028423162c001420f800e1624002420d800e161c002420b800e16140024209800e16040024207800615fc00041cd800615ec00041a7800615dc00041a1800615d4000419f801215cc0054195801215c40054193801215bc0054191801215b4005418f801215ac005418d801215a4005418b8aca00220c4c563001105de2b0800882e31574004416d8a9600220b0c5490011057e2a2800882bb1344004415b87b600220acc3090009055e183800482ab0c140024153860600120a8c3010009053e17f800482770bf4002412d85f60012093c2f90009048617b8004823b0b3c000411b859a000208cc2cb000103a6164800081cf0b0c00440e3857e0022070c1610009032e0af80048193057400240b582b60012052c1590009028e0ab800481430554002409f82a6001204ec1510009026e0a78004813304740004097814a001204ac0a30009024e050800480d7027c0024069813a0012033c09b0009018e04c800480c3025c002405f812a001202ec0930009016e035800080b3019c000405780c6001202ac0610009014e02f800480a30174002403f80b60012017c059000900b602b800480530154002402780a60012012c0510009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16462c880fc814f0b3405345098a12257a280c50112bd1cb6285895e887b10f44ae46ad8d5a255a354c6a912ad1aae35589568d4f1a9c4ab43a7874e256a393c2f71261157e43a895c85f30be42af472581a625422f2c2cd0bc91c8e3d6895a8e3f1ea44ad4393811a0e4a38dc00105a10f7e165811e874b0e944ad43a98752256a1d5c3ab12b50ebe1d7895a85d30ba41ef4609859201b2066c0cd12a1035e06b8950819f033c4a840d181a2254206ac0d512a11366163802a837f06fc4aa430b800a0c2a21fc43f12b9111e223895c888b11144ae4443888625720b1c2cf02c50bb617684d8837706ec4aa4065800601920cbc19712a50b1616586088487090c4ab4245848a255a120c24112ad001e00382c4848f091c4ab436186c22562324c64912a5190e32189528c97192c4a946458c8a254a38cc2f912750da61b4895886bf0d7c4ac471791d6257a38ac00912811c4e472895e8e1f23b44af456791d2257a281c8e712bd1166281895e88ab0b242dd43f78012159a1d1c45508b225a2191c3f706462c0c57d8af902162542191c3a312a22b5456c8323157e02bc560470d99c616e467241998332254a18dc31906360ae2385c95f123a19f432b470985e60bc426d895c8e0f1974251470592aa05ec0a183268ad728143f6405780ae00b42b5470380aa0b02380c89f140d013e0278a688a3b14746d146ff8a3a36821d1c3a315dd1a4e3498a94837306e455246fd917e227a312c251049e0b04170862506891bee4ac82f5098605b236fc227134208aa369cd7d118e35fa194c1310da50c96194846f064a04c421286d381c208a21bacc9506ea325a367cbcd0d762f3a366cce30f9a3392363c33d029e0cfa362cc090576301a361cbdb17ba2f345e78bc1137e2ee235ccc950f12325a352c6a512ad1ace4a880cf13220332358c7fd0ff20c3c19e46af82921112351c34512fe0d02350c2e512b51a7e4ab8247047e1114030860c838307044aa463b91ee23cc4b5462191fa24044ad82e5084d129e25387ec8b3b0b9429684268a931f243e2896a88830b84227842a875b254406b897f01a50e764ab824d048d0dee4ab85d50a910d9625d816b09150cbe31a863b057d0c1e499859c85770aec4aa42038406080415c42ff826a089217ec3bb0f9a256a108c36512b1053631e863f057d03c61f48495084d037e220895c81b7255c31086b50d5102e664a837b192d002e17e869f01e2053418e8b2905fe0eb41ce800b04220c1c1978b0915f22c2c55f8ad501b62afc57c8a910172254206dca99155a037c55f8af901b62a8206fcabb15522ae45678adf01be2bc21cec39d15922b5456e43ad95aa0eb456f8af300162c2a34fc2fb16a50bf65b38b650d3e2d5417e8b568d3f0c74592840f08720ffe17d8b50863b0ffc34f83a315e60c741d68ae08d3f2c1c1d18aed15ca2c1457d899915f10e8e18e8ad515b90c8e1818ac4863b0c0c1ce8aca86070e8c34f86a1063a0c8c02783028d431a4c54b469f83722a9a027ca65009e299a34ecc15000e305a34dcc4f000a314234ccc5d0eb51a5e689880f1a2115de6b984ab1ae914762bb8d9f0a3a36722bbc57712bd1a566df82f91b810f1e6e380091b910eb61ce8acf078e06e41838aaa873b0eb434a869307391a560dc8aa88d272a444a8808315250d363498c4318820d3417a895c8d272564620872b18851a3e128822700f6254211fc23f12ad1a3615f874a837b257c2b888e483732a840468aa2813b25540dc809d03791a2e4af88fb0cd623aa344c89f14151a1e0a5808d0d4608fa1c3c7ad12b50e061c383810581196e4ab81410bf5195e472895e849309244ab465392b211bc16080430ac919464af891b106a2392327c82d105e0afa323c64712a51896126824f04a60b041be862512d119360f181e5057118de1a28301085e109c0ab86368c8323e441288ec8c6f02d41604631824e0b02317c48f093225a2316c7290f8118ae01d89528c531214160803701b1189e2928253044d1896247837f068918660f2806c809f013c4aa460d889e11441604603816202cc15c416d92b20d944c2836882c300140b6816106151806237833e8bfb1e9c4ad423b8f8208ec3dc45fb849e091a2fcc251058117de04080ce8bd7355c4418d588bc711bc1b34225844a262411445e18562177e0b384de8bbb111c4d284408bb303fc16180050909175e4ab84ff09de08fa2e4ccb90f2a32ea2e3c6590cbe25aa2dec91b123e25742a589568aef36746cf857711fe256a2dcc7d50fa20b0a2dbc5d1060916d641c8837057d0d8e1b189588b672e0c5cc45b1979a09545e745af8f8227a43dd45ad8f5e256a2d5c5d109b916a63e089eb0f7d169e29182288b4b0ac407f45a38c66168630986088b37257448d84d110ed16666c382ed1b11165e4db827e8477087411d4595856a03fa2c9c80d09b916464c680f88b1f32dc665458d9a3a0ba468f45839b52160a2c5c51b0a09162615880f88b0f274428445858d5e255a2bac5751b65160e2ba8db08b030a044da827c8aff245c37989408afb18e444f457b92b212ec1b245799aae114c6ac45779b3a14bc6cf45759b5a0bdc6d745738d0a1a0c15f45718d0219fc15f456f8c72227a0e1c1c312a915b6396895c8ad3257c0f38568847708ec161456b829212d40e245698a36)) (q (ReplayFast.packedGroup 6 0x21f6045806c84fb0aac13e487b811a08fa43cc91f10ef17543dc48759abe35842bc8d451a9521be040883a90cb2df40ee8b7e90bf2f3435f8bce90b32dac2ed4857894a149c17c41b995aa06e2429cc9f10a331cc644484b96fa19545bf402f8e4a00bc067484996fa073c5bf40df92ba037c4e484448c2f254c30b86550c95211e3e585cb0f79211669c8d4a8d831b04161483d97462eaa41dc133044520de197860a898b2f343608bce83ef13144aa41f583ea07dc15c483383d207ac15c48318112029a416c0410375209e4ae8d470af21ddc6a78d5f1001208648d854312b91ffe22687fe843b1f0410e87b885170a4c14589688c17182c162481f83b60bb240ec2b101e9206666d8cee902f33bc67e481598620b9c619427d82fe09f2179c2f30e351c764f585cd0e39085632282150c95204645388b112d5203e17e82c0900b35f42628d7e90031df422e85750d3a0ffc2c184388fff112c4b447f9852217823fbc6b705851fce35b85e48fd71fac4ae47f197562f023f7c5c108a914fe10e85cd0a7e255a3f5c44b095e111238ec4a305861c743e047e992be07b43f1c51f08b1125e24b83648fbf174422a42a385160a8c26f47dd893a00ec19e47db8486268c12247b78a321eda3ebc2ab05111f561f383e505710ff6422895f07fa20ec4ae47d3867e27141a147d18c6616823e7c6db0c721b52297c52f0a32159a3e3c03f00a603523e1c87f11020b0a272c4e50f6d066e4a981cb0072066a3dbc52f0a0517de4a882990bed1ed615382b712d101e64ad851f00f20e9a3d9c6d503f21bbc4ab47b183fe07f415c47af85b60ae409483f103fa1eb60a183de87f70fec1fc82b88f57254c2548133032f065c4d481988f53071c0e582c08f4f02041d347a585ca12a419e45dd8bba257230cc0750c311e8e4af88f91056140a3ccc031030613622f3c5e708a91e5e4188833057d0f3e3fe83cf12b51e2665c8cc28f0f254406b898b01a11e1665f8cd88f0732fc6694781993632ba1eecc6f19090e5e1cb83dc8eff2f4c5f3469b97a62fb234cc41d17791a565d38bbc8d272e9c5e1440188022e62163c2c716e9198e5ad8b748c0f0b1c5b745db96b62dba2d1c5990d362f522ccc41d0d322efa20ec41d0d2a2ea220ec4010d262e6a200c309083a2e12184c2c708022dc217dc2c9002611d418442c787b60bec5ae402b801e003416380490aaa00aa036c2c9016201dc0fb806c8aef0b2c41986830b45147649a88ce899f24d433144cd926a181a15ec9350bb5024615e80908607133c26641b986062ba40dc859916010f6e18183db0aee2baa22fc45f0a391a5e34b851c8dff117c37f477d8d2e1bfa3bdcd531ac91de66aa8d628eef354c6b147759a66350a3b7cd331a811db668084368ed7338467a476999be33d23b3cce119e51d9666f8cf28ec732dc66647619922329a3afcc93194d1d766498ca88eab0d3463d433597e60cd23a9cbf506691d365e58bde8e932f245ef474397962f8239fcba11765002e0058b908e77002c5c743038e760c0c563473b95862b6a1e3cdb7078d10e66da83c6881f36dc6dd43ff9b6a36ea18ec31d16f10cc618e8b7680170c740058b7a86470cc45af431d8e760ffc21c840f06460c74593473b86622d8a39cc33116c10f1e6dc83c68aeb36ac2ba451d9b36147237fcd990a391b166cb86fe8d3b365437f445f9ae2117a34bcd6f08bd11766b5845c887735a421d44379a1e10da218cd0d08611636685858d0d2e345a2c6c58d1a450d3661f834c881330f42044405987610121eecc3707b90cd66028334873f300c1cf439b98020e6a1cbcbfd072d1a6e5dd8699974a1a565cb8693970210765b6840185f62d621edcaff03710bee2cc82fb083a100458f8afd07b50bee17d8b4a8b332b9c2bbcac315ad013e52b804e88db295402743c788da0f1c34a8dc4878f0f1c6e6446d88da15dc34a8dc28aef0f1c6e5445f88be36142bb8d7a88bf16646c7445d88ba360c2bb8d7888bb16646c6443b887636042bb8d76887716646c54437886e1a5c68d44378b1a349a218c4310d2e3462218c58d1a490d362188437069a313221bc69b18b510c634c8c6888131024218834d189510c634d8c5888131a646334405880a10241a68c4888131a6c62b44058d3231921eec3dd080a0d3462344058d3631521eec69918c50cd619a83dd0d8a304a1eec69d18410e7e22f839f0d8a30421cfc69d183d0e6e22e839b0d8a303a1cdc69d18390e5e21d83970d8a30321cbc69d18350cc6198843706462c8c204433185f62d3a0dcc1b9086210141ee8b2083730bec5a6404f873e06e4349839b06620e5c0274631807a25421eccd071a0a0f6468283cf1a0d0f663fe895a86030f6440c895885a300041a283010c620b422ecc5d5011a17342ec45c38a3614c4474453f8a7a14fc316895c823f0b2c0bd8143023d16ee16485c30b751cde164807500d91a8647d890111fa1a84217473585960f9c094811e8e670b24054808b00d9188647d86208b430b2c2d0461985921862320c64112bd17ee4ab813d0bf51cc600082db07ca0b42397c2cb02f2051408f457f9236257448f89210a8a255a004c0090afd1bde15d86f689e70a3c27943518be219bc1a8450b80a600a407f419d84fe26ac141419b92a6066c4cd819c8a0b257c28589bb0a09) (q (ReplayFast.packedGroup 6 0x19b43088633058922c64588b7e8cc7168c3314a3785761bbc26f44d392a2040c26949e98e8a28cc4f44a3585960ae2501c66914050e861d08095136d1cee39d8956932b1d643ab82be81fb246c38740f781fa265407b49df8562277a519c4a5094225a2518c8fd0acd28be48f8566945b19c42814a2b816e1822514c95f0ab61162218ccfd0861289e2a1870e8a2f257c4218516846f0afc11b87c0944b174426e44d98096136206ac95100620352511c95f0eb20c14389488987f62222510ca0705e5287e4af88fd143b19ac44a4a1b923e1ef230ac6150589286641a895e942f242c38c4a05925228144ae4a0b860a282a50ac429085e04d42558644942307b45064a0b91fa282a506c28f044d282e335897694131dbc15f40cd81aa264c0664a0787de0fc415c4a05925a247c28283e312bd280e2e089a48edf07340d38667113102be057895087b30f643b74a018bd625724f2c9e50d9a256a07dc0fb130a03fa4fec05d00c2089a4fac95100f60eb2490cceb0b1b248467d858c8fb7008400c89570bf202243ed41df96fa077c5bf4589809a16224f9c7db12ad27be0358097044d019e0338093044d27b637786d493d31d6c3a78345118e2562383cb7d16fe212c38349e78cf619e415f48318042007c00c85f91061279667183c119c9241e4838718902f336c40b8430939f32544e78c9693c71d5c0a649e18bd6352c69a8d3893bf013407b498f92aa05fc4c749dd8be617c42da49d992ba11440a080de93ab0afc3ab49d3855a03ea08bc16f02e60ae2089c7ff0226045c30649d182aa0b02034c22300d208a24e6cce3110633924e3c957176e1b3c4e1cbc117ad0f6e4a88ad507b5270601a89bd8396068a418c485106117e612785f8936f254405684d2936b10f409d8444935b0a3c4a849a58ba611524d1c389133f0b641868888933700c419e43a3820e04241d184848d872f743618bb7178107ee0fc81fb0e25189e0f086268c83246c320485f860215aa2b6c85f098a0b0a17ac2f50ad925861a089c3067d180624a86008c4b12543124885815202ac15c445388a6119c4ae82c1110a25824ccc3c912d1265e6778d5f19fa353c2188991923234f24c7c4bb064d26363a087470ae5262e4e183aa828f051c06f498992ba12d422249838be617c415f497d81ea264407b497b811a1ee24bcc8090f7125de48f88ee92eb256c1d7898b075125ce37786a491830c04460497180861642041c08312a118963e980370c4925be33888fd11dd25064a0895492db19f448e88ee8c030c3c30049678246093c1124965806e22e24b1c12b0445258600182c2929f0b9431b494991f623ba346c7510d1917d62fa893b1291090e4ab8247131a090a4a6c955037e260c0e0494b8532088a3eec3cd0fb925264a88037079a0352493c3cd124d251e3ac87570ae51b8e37180cd006e2542316c8090c59251601b82c0928717d449d80d69283010449fc2b5064d24f6412891b11dd24ee082895092730b6415c493781f2017c07a49358bd21f7a499c95f1042159a498c91d0e2524be067806701a1135617284d4924f0b9424a833c814b088c0528226924b0b7c1a24827820e04244b4480182b20b02395c9530c3622b4322459d892a167217ac72b05ea25621edc89b07b51db619d89cd06851ce628f83a688db11b4413469788da2002318c46d0d2d0f661ec876c887711b421d458d87b216322d1c6310e710e5e40a8396880b2054202404f8c62013c2d18bec881320542044755902a1d52198c63106610c8e3188322858f013c31882c6863b18c418e46998c62013c34c45998c62013c2cc4607809e18c4303477d809e18c42d18be6880318c40278400861318c4027830887b718c402783da837318c402781b8883b18c4027841d17851cfe005873e8eeb11b43be445f88da117a37fc46d0dfd1176236845c8da71b4c3ba476f8da61dba218c3d9086110de1ec8d03086d24863698d2e92331b4c6984917855a13ca48ac2c10c1a0b8c214491182f205f415c490f858218341708428921325740c3c149048d06160c281870571240e2d88bda9203231c174896891ff054416048eb837626b40e147ab92a600ec14c87aa91d300c406748e780621f4a472cbcd04ce2f3a471c2f50f8123861b980370685236e4ad80810a5a0e9246cc95f0cfa247c38948d7923e23562e687ba91a70a3c0ce48d182fe0aac14248cf855a02b414148cb809e18c45b58400919320ac38748c786de0dc44b448c192b209441278653117b11bc17783689177020404185fc91732544068898901a922de09988b68bef254401d83cd0bed21be296886e916f00ec25481a2916b25641ba8ca291632df4424865912a522be2ba869d0b0622ba452c51b03da089239dc6a713ea1a9237dc16d0df615b2005c6310e7622c45b48805114a002a458c331001520164248b548da734a41fe8d2a8c632c6c09a8b1c88db1b4c4ae880512a9013e027863108d922be6de83c6914b0c8c18e45cf8bd2173c22a48a38966122a450c4b308791fe605687f8913b247441a88ee91372bec0858af88bdb17a42f682be91330afc2da86230a0d225e41588ee912b257c48f8566911f12d4245458182fe0ac42c0488d92aa012c4aa84c3029205f4193488985e21c6a441c15910ff0f0416046bb8d76001a1bbc3770581) (ReplayFast.packedGroup 6 0x6e653581b88b6726842d9441d934229ac20e473f93421cfa005c9a100162e845da45758f6e15d22c1c7b70b052a5e6558cb2952b26845cf4a9393422e724dcccab19691fde298851b0a05157e2da86230abd1cb64af872d1372116235ac6b50fed2a46099851b084d04e609c83de915f1edc37f88ae951f16c45db4a8d97b22e8c34a4a8b91f202044ad4a89900e1b8234dc69b073504a64a9803b02512a1e4e5833a85a70b0423782d3068504a64a98129033312a40cc4a8582562342541c6ef0cca1f3a540c09500aa274253fc4a90675273e63f89cf19011ede3db895d1b4a24ac6d347b79b4a150c6d346c3978e1b0a133c51912be14c43db8a130acd098e1338263058129f609487ac93432e4c0f78b949207255c5dc8bc5120510ae21789a1085529ee2fc86de80a7014c1604a799322353a3a8c74b0ea20afa4cdc3cd133529ce1e68a7281e30b940784a778efe0e5a300c2c1006e180253ac2e50a3210ba539c037068d270e5d185b11756270a0bac2ad02ea0a44056855b051129c65358ae511360c22537c12b023d29b62fc824887b70f6c535cabf015e2b02229cbad1782114a337c7b3191919b6336866f057d097e237825f118d29a631e82c488830b8422089a1085d0e0664a8381192d299e1cd8bd717d5299606482c089932994389406b874e01ac1d7439b89920e6a1cbc4c9072d0e7e264839e8ea713243a9433589920cd2532c9f70e1d298e2ad827c8893052422445158a2a257a40ec04d1039297e4178614932704c4228842c907b2f6c36186cf10792346296822284fb23444c9827c8cbb2df432e8b7e8f1b32543c68c9688a716c45eb421b8f96086c3de43779aae356444384528173325464b80b906ed297647c893c8dc31b64370896a84b7096c1234a4d82320bfa346c1a703421a324d6c0050585228603389f49063255c1568245013e08fa33ac4a30e42173426e45e381e212542bdc0b5085d13fe03d8830823b22844ae411b92b211bc2bd411984a609344b440e981d21d3a07bc2cf08dd03a64a88745023a20d407b84ef09fe13dc0748119023600042f1895512ae0ad44ac8675149a1f6c2fd814d08de261435184ab08d518ae04480fa8bc725443a2811d106a03dc27784ff09ee03a408c811b12aa25644ab82b5009a19d43ed85fb0bc611bc23989850d4615ec1e781f709560d0c2be862a8ceb02b433a45e392ae0ad44ac804d0fb617ec2f1411d81ee046408e895712b2293c4aa49a392ae093c0a08242930b25641b48985042119d6156850c8b7719d433b82be81ef26b41c4895b134603dc48f84ff09de139c08c811d0eb22054477889d060a174c2dd8a0312aa25444ae85dd051e113c19484850759294e4ac84c3009a0d7a4d6c0ad12a1268e27f84f7015e268c2f9895111a625524d1c001123e03dc27b84ff015e15c4477884313062544469895491bf25441478a6081ef03dc273838912b623e446e88fd000213dc27f88df135a13bc07481190236047453185f11306294c4a8828f065225545328a5d009a04d421380690956268c2358a5e94cb25643a74a6381ee13dc27f8951015e234c4aa4a6192a2040c4fa4a5f88de084252dc05d01f5294e2178429026a296a4ccc3d3133103de273838912b623f427f88df0232046c3a7895914be294c2e984550b7625443cf847314c204c44a88959051e03dc026895481ef0d9c1b6846f090a27f407b4a61851e088a529c38912b61d3c27388f911ba23f400084f709fe237c4d684ef01d2046408d811d12a20a3c530895914ba04d417f8427085201a407084ab08d6294a530c2bf0eb1297e40685d50fda1e4450d4a5d94a20b1252dc4ab082211ac3ac8447057e295e31182c4935b296c4d6863914ae254a4d6c951135a02b40ce895494b702bc52d85f112a2234c4aa4a5b865e05344a98955051a067252cc66b1139293e527895c94af19f40a685d3026616ec111829912a1295605e80bb0685294e4aa846f009a0842235c1f708d6227a528c14b0c4625544ae84c30879293e2618544949b07340578983055a14323a6c95f10561d32264cbf9053a2fda18ec31d16d62dca229cd5708a635620fbc4c903ee2564462895c949726cc1104a4992a61b6c3954a47892a0b6c19e454592ba14f42a247e392be11d43f14a4592a20f3401d86b294870b042fc807f1483019c4f789fd014d009e0138053037528fe1018a0707bd21c666d8d4f19de10c44c845979a8a21c46a342818b2e0a023ebc1e10fad28f6147860304fd27ee18b8326937f0204111472189460b0c39087c0902b1d5c3ac85708e9b23e440a47438e9a1d0c5e68bcf178a2ee44df8bb69233281c28c850491830a3c0f68288902b257c28189fb0e1d1b4e095872e8d3f202446044378d3e2572202c4370da50e6e1cd840486630cc45c5431d863a2e32369c9190da5102648c8d3e869b102440a834d18f924b62048c788f67102463b44c9899225522a1c92d0a86255a14ec29d12a119ce33986390db61eca444c015111128ee4af81ef12611e9e4ad852d0f4d24ce29e89329213247c4ab891b10422422464c8c912bd22de14c88b69347125425484ab12a618e434445e78cde17042f34799862a1e62357c95d0a7a1aba17dc00d05f51dbe103876e91d70fe44d1445388d2114a42bc8eb12a90f2e1e588569473)))) (q (q (ReplayFast.packedGroup 6 0x14c43c889930c0201ec1288b3b165a26242a188e2882b10544ae895f112629aa20acb1701be180420a807b04a22cea59ec95f0ce223f44d04b3b88320a3c1104b398842108c589822504a2180259bc121087d28c64af8671146107460e889688c8319044af4b3582a604845964b33918625aa598c96902320a541134b2f816a0882596c95d0292110a595cb250ea7255c3a940c7818e02923a9c89311b104de09281370ea5280e2f88a02830720342f7856a82f7060c0bd4b298142032c4a64b2782960c9a130c26504c20b02176c957056a2c7a0e9c1d305d928fe42c8805157127e61a48a3f08dd215e09f873783aa215a353c6a70d5227e44ab41f383e61cda592c8c112a1290603d8a40964717443dc4b2185ea1ca41084b1f92ae14f40a4823e889314f4224418792ae14f40c34365893a0d9242cc66310b22852574c09d15d123062ad80ad11812c76098822501c210b258dc2f50f7118ae081862a962f2c5c4ae4b1985fe295a58bc13f08a2037a589c24f1625182e30f860a962b04840a78984900f201c253417b82f60ae2589c131044908ae14a822a918305fc15888c0962307440eb82c09427159c5098502961f2f5c1cf4701829a1c02204c45d1986357c66b840892e7255c494897296071ecc5814b0d93de0b020d8c1b101f129c64a88ad514e12c2e65187628d731ae4635406f80de0eb2019c31100652b2e2ea87bc947b256464083751595103e4198a3c878f103c1e349ff8f7a27fc3dd4a7d840602b453e4b09925a32324f5c3c9023107fe0ff87328b0b27ac2c2460f8b22255a21cc60f05890ffe1ff8438938f271c5564b078b8a17342f24a7d8522059c53e4b058372176a581cc8d1603328c5494783999e1e0a57fc08b0c1108ee440823a95fb147c04082268cf320bc33c860f0c3a29a2204cceb1a9e16342044afb9176088a57bc04300c92b265d18bab0d262b221cbcba30b3229dc547839695eb07fc2484a3f811225f21c1c80d0bde1fb21bec7cb0f7d097e08c838306f9097612f825d118d12464ab82b5092126e648f889688ef23ac23b82b892ef20544bb4753802e004c51f46d387ce07a4369434d8ea60d3219ac33506991d563a987548aeb0cd43aa440f8aea103a1ffc57507fd1d8e4dc8762952b26e46644a939372331a198c33115290c7618e8a94873f2fc41cf4a1597122a4a4cec99d1429118e231895e923324644af40d3853a034a0bac1f902e9242e4048959060201341b1488980222222272c3fd09c907f61f881fc8ccf20a433340ab8156242a235c4ab08d5265e33c88290c461f42229c453132d118e28f84750a0900d601a810503960104032446188c2118c2424971820a25c2579c08b057125ce311897295e307cc577c075044525ce4ab85d512e52bb66778ccf19b52bae175871a95d3121407c47ef8ba61fba038c08700e11a1e15a86868efb05a40b282b8872f1df41cb4aa7954e355a573c23f00c2091a3bfcbd70d35114e3bf845286fb0df42fc4ae3999e335a52ec08d09b91a5e2b98a5c8737333c34b404f809e0e6a570c93708dd2b7e4ac846f05820bac1b34add92aa1eac4a8483b8a3620ea396ca070e592a465038a9095b716cc3494a9f84162a7a56cc80d0bda1fb256bc075140d2a5e6508a9695a7257c1828a2c88db26442364acf8ffe2b3a0b7c3fd07c628b2094c953052205bc0944ad18be226523bfc77f17ad2b3e287899c959b11bc351499d885e26742144a7d85620a22380c5b50e011dfe3678bb886831dfc1cb41fd82ca07f2019c03306811e362048d4e8eff2ad43bf46678cce29f23c5cc95192e1e343c54abf92aa2dac4248abe959732245614ac9932e16c45eb419992a600ec0cc439d822a044a153c957054e0e72563cbef073d2b160a6864f113d2ae65c38a92924b0db449245c18b822ae2561cc9f152d2b0603d846e86fb0df408c4abf8bb616ca55ec1f103e60ae255dc2a7000d2ae633485ce922f02b448b4ab786da0c2a4d9c9b304812a9e5538d588d2f1ddc66d8696909f16cc5d645fd909e21342fe4ab58b661a52362c43b0b071b142c14ab398ea3222546cc9f152e330a2b6c2cd000a15b24cbcbad15191a5e4cb8696915f26446c988ae951b2edc4e38bc115192ac666b8920955f23e44774aad97d60e6a038c0710c1122be6a78d5f08ba22ba48ec95f106a247440a86568b170ff441a858a9037206c54b4981868a26041a14aab8a3604cc2548a07084d2aa62548a90954f119c23482c094fb188c30a4799808e02ac3cc41fd83fa29f252cc8fd14b1242e018802a920b242c482896a954b0afc2f3c5d10bcd2a8e41a891b12dd1e061ee87809543199c33482be953f082425185cb0b252a764a886a3075a055c2424a2d92be23f45164a9b81120b0251dc1ed03c228ec4ab4a9988fe02343dc48d58f962352429c91312d5206e640895918d60dd4429471590361c52535c8210a7a1c3a166cbcd04c62f3a0b1c2cd058505060a081629343224c281455f92ba157c15f478b8f160b0a34ec69d0b05143e287851312d1232e29888f9084d1ede4d08a6b119511b63db846c8d2f1edc34b478199561e02027ca6b1342013a3b1ccab0ec5163e655858e858f29ac163469994d6268434c459994d626842cc460794d6181a3beca6b13421df2200ca6b13421002184ca6b0611) (q (ReplayFast.packedGroup 6 0x1cc22c2c9570b0a1ab23cbc2bb0f2d1dce1808772873b0e7467140fd81fa257a5c3c01d00322192532c023003e2192004c81311860022236cd3508d90da601e80ce805b0da4016835e832f065c4a940ef81de256a45dc2e711751d2e3a5895e90ef24a443b49a7859e1c3241bc1f7113d20864108933101f283c38947a7838200a4532436792b20d9c4c383688c3b246c3e0452592ba111c4d38442892f156c1f4849685ff046429282fe8a17025c0318240873b33944f2880e8227256c17287a6822327bc31440ef85b20e9a076c113073a044430640eb820603ac07780ed01ca142a154c61d106d043616e8428800f0aa40868006854f255c0f382a6970b079c08c822896bf2d7c4ae4b8386da0d0c3ad424b812e018c1254029838200a41934b81935206ea5bdc14b064d2dd65ba895e96f322b401d895293172564261804d1316294a536ca6d12ad2dde4af8b75945e283c46c4b7191f2140a0ffc07703fd2dbe17a877106bd2db6046847e8e630bc43984b6792ba0fec5afc2ef149d1c5e298851f0e2d05b64ac830102da261c1b347ad83c205e409587ac96b703fc07c808d0602247c3dc49bf851e147c0f689be968707b428f80a48a17027426b850b05811a065a187ba828f257429e81468b9f1a042e743eb890a0e8c1f5483f8c6620fa58ac959162a0db43514b3d8d9a32ea1f6c95d07da0b02596c9570bf20b04112809b04852bce16082e10a9d2b2e01b80649593254401b810501a12a6620e8aac947f20242d4423385fa0bfc1198a3f04c525ee4bd80fe91c7238c16049498ce22522547c98506c6010c02482c105d60ae2537c2b50c55178e17285e2947f000c2dc44f1901a13c2509c951079a00c4359437f8832207a12fc24f04a2097c1bf83850581275e160846f05de26124bacb1512ea05540968984934301ac31b498d91f624f2382c95509760134382498b93960d824c4c07f13de0ec22efc2910bbd24c615c855509b3244426c43a992b6262c1d449078b4625545b58b73147d20f65d58903178e20f2471c1d512a9114e17283b082830b042fc8140883b0f6c2d18b7315722eb420e8453009d06ce04687bc836306cc0d848cf80ea252a465cae51136181a43cc80d159521965be8b7f12aa21944c44797811a17fc07a475392be19f4498474b8cfa1c4a3a3c95f12361c4a3a0c1ef11a51c2e4ae87d50bb9043e30687ff00820aa408780f88d1b257c2ad87e88c9b0a3c0f088ce8b332544040829914890e5e56a895115ca226c1cb44158ff6241a027c3db0b462dcc55c85db0b662b245d18599009e2a3c34d4261861e2d7c4af826111fa19c44d043ed8c1a0fae177844684c32d7c20a84bb0c9a013434682b10e820ff41f583e107da275c4ae89510e16255c4af88850e8e18ac48d86a308de195c3878131049e07bc130474196be1d04471474792be246c3a3885f0e7a26341af897d14262cb417a808d167a11523a0c74f12a225743a08a6f0c9a0ac4026841509761d1424a87990d461d2c5af895f09760d242bf8b668e970d7c4be82f115e51d065af895f12ae247c5b346b182621144214468d8c9a2d7c4af8415015e17c42f989510d1a0ff41f089d712ba1c2c4ab82b50c562cb448d81ef0ae61c3c298874116262b32346c9510be617c4057864d16be257c20a84950d620ad431587450d460dcc1b6846f0bf204c44658b5b09a21e5c346895c8d632d7c4ab85f312be17c418288d88d1b183421540d780ea035a326cb5f0c9a0f84471895c8c9b2d7c471864d16be060c20a895112be125435184bb069215fc5b3464d96be060c20a895112be125435184bb12ba19341a5857f16cd19360c1849512a21a8c1b683730ea617e42f7895f101a1fb4358803109760aac34682f505e221e4326890915311a361af857f0e961a343b885af0ae61e442b34b6792be251c44986568a9b148c2a64b65962629024a5c13312952cb64af84d116592d8e095822496c304ac15c4b5f918225420e2c4850582021c07d40a1814210a4051809b038915ee2bd842680e301c415c40a1819602840e24a5789a2295a038cabd110a01c230bc61709ad20fe41f82c496bb0d8c093835e8ee70bd43b9835e964f0aec5934ac182622b0239bc13d0e6d2a0e2f78a8296b7257c281870f03de24225acc479047d2d4e178857e96a3163c3b2448f891e2d3e1b886a2969b255c0f3853504a6091212ec36d06e609725a5c16b0f5207125a4c84b0cba0b0a5a3c6db0c36192a5a2c1a5000d0986298822484bb098412e4b4385ea05b25a0c6e90a911c1615a8704967f0cdc19c86b291ab24a446a4b3d8f361eea59dc2ef05812ce617a8446966f231c31783448a2b257c3388514966b257c33888fd142529062fc8a4105812cb648d865694df078c5374b2b8ffe110a517c95f0cfa28ba20ac41512a12c960bd82b90096152a4c4c1d50581054e0a98b36891b0ad42464415964a1054471c95f128e1942390c84b0cba1c8220dc04506c510564ae83e1164a257c20a867111fa268220ac4bb16562cd420a8799056a0134592895f12ba052416d864d14de221415c808b0b2a12141278b1312120924298867d0acd10565928b3d138a0b844ae83e1164a257c2f7880d0fda0f3c3a28b2b029210544ae83e10292106c47c8b39131207bc4994415882a25741f081490976) (ReplayFast.packedGroup 6 0x23bc046895709aa137431188cd0f3a1aa411983a889f300540068abd119d138e27184f709f22a8c4ad80770d7913e64d884f912a51af64ad83cd05ca0e9a352c8a70df913e627b80af03e6023403a855b0c7220d427184f90592246c39989570cfa25b408988f111ea1af43f389951436188c3e286a50de22e4c2a446bd92ae1ba435586bd141926c641a84e309ee13e448d88cf0ce22a8c4ad8077136223ba5dec0e104492eee130895a80f7008400c828f0bf201ec0f086de976b02b4156862a8fd3257c23a87e8976702b44b8482d92aa07744164b8192aa130c0a48825056a01345c0482d92aa0ad44164645807a00ec3224b9f92a22214242807d01a91e9e2ea880d0f71160605685808daf199436b87a68a97084c2a54b9b9092255254bc08111a10f765618a97139e0f721fbc3d7097e0fda471c5070296184436d8955009a2a8c4c6895b079a1e9417289a111c212ac235864b12ea238c0dd49f793ee256a2b6cb870cba15b2089c95b079a044a412c955009a130c4124b9792ba0bc45274b7b802a0b6c55546438c861922474c95101020f3414788e896f30c3c0bf8b9a8ae3247c2b8871296b30b9424a83e10af6153c2378a728d7f1afc12a8956931f2554026898e95ff07d457f4435886a08fa592cc8112b20dd43b04b1985c20b02540c46b173d27de1e680ee81a701d406949a78a86247c5ac497985720b2403a83050fee252a49fc835147523b641e8ac6838f25540b381c68b0b255c2c286f1168113b61fe854309da23b2491c9a70739160e4aa895d0d5e151409d85828e531ca44bc475f92ba0bbc227852480f3256c1c580788ebb1d743af89cf19190d7e02684bb06bd176e1ed85da904b25540a4893e84e32dcc55c426984e2095c134896a8d8f0c4c38d4609904a1d1a2d6c52d162515364ad85ad0ffa2c922a3c0770c1111862a38b18829f2a04242814f0749034606886c708c10abe48d88ee85430a8415789688323064408c854c850707841478282916b1d3c4ca8959059623ac15c48a3861e228a455cbc517b51ad626186b48b1b22ac2c6432d865a31aa3d3c6e90da9058e32e81628ed70f3c3f6469b932e26522b7c8ad0add0ffe34d83fe88b71b5c22d41c7827a071c0e0461f815a25422c6cb790956187a2c1c957029200a40c38b1f00c21e9a21dc9f712bd0ffe640892d191a1d7445a858f1526336c3b583d90eee33bc21889911a9e357c22e845f07fe160c21d8d5b1a9634e42c68ceb1246335a543c4ab093a227a529c95905e2294a32ac65512a9290e2ea880d047121de40688768e2f25540268955028a195626183268c3f2a1c5bd450192be14f428042d585e22612000c001123615cc34b8b9712b61c5c52182d515d510e630f8438839f073c32a8952917b256423784c3083622f25d4c46f05de08424efc9fd00ce277a5c1c53b098e0fda4f8c36d13e12dee2558b79067903be4ad80810a3e03ba05cc959190202e43b04a3d92be1a0c3a34a3592be1a14328492398e628f2393c2df17051c5634c85b10d35199e31e86668de71d3c4ca8adf14691b2649186f311861c52124c7270d92092230acb7b0c292e265c4895e93f707dc4fd4a3d947a330a5d3c36d06e6290a203c4070816088a0ccc953026606625d2c0ad12a1228e24a88a29743075c4b4457d902215f25cfc31706c52e762558495113d1f7e3ef83048f4b0f3401d87a49737125425d848a8a43256c29083bd07492e663518950972f03a438949bd8986257216bc2d715d500e601c89bc972b257c41a80fc9727204437e4b918a36258a22dc6eb06b5115e4ab8149086d04e63fe833c824b049409c436592aa0d9431c895287470e8c22b845b104d2c1e3a3895c93e30b7c1a1464393e2190a4c3c4450a861c4a259c02100462564187846f05de12cc4c246b5829210fa13ec26104f9136635a84a3160e0b0a029c0cb00a502ce059803109b107064aa81c1130e070a278c5d5125213c2120c7570eb2024e19785b5113d017e02f80930481058e425816310c92e3e0418454898325542608149004d27b633e89ec8e07084c31c895505560a1a230c92f0e061f4a17cc461104d0a4e14982f8971320ac5c4470d8e1a000c1ce47a78f4e04fc1604b8d85c6113c2154b8b81022d0a5c4c8fb0a0501ce03980870c1128be2988519145d2dbe182895e8347071c09781a2966f0b8c17e83a4964b1c7c04180ce955f254414787249533257429e83e313b122f645e82c0951f24243dc49b3936608fa27ec1ef09f927de48d80fd13ee1c4a4d8c3cd09a926be0f7828f135d1e0e2c6878319d9191e11a864689fb13f4389439387261ee24d7c0af0da20a1a326c64d135e245a345c95f10561a2a4c9c91f10562aba410c53d104121be14c886e925705ac44746b19326271435845438a8624ac4ae44c58b6213144ab45c38a36170c4af433186622df418e832316ae2d544d88b7e8c0b254408586048787256c3e683c2871b254401e838c94af0c3c59b49f9951e2562410c82112bd1076592895485530d2c4fc40eb839a0aa206ec0dd01d51006200841c89b3004426c48cd834e295a41fc40115311cde341883e891f0c3c24741378e6e2552007c00f026d0d961878364899707dc265458783ee2332280c95f0b0e1402476c8ed12bd07fe1c581fe8e631d6c5b746ad861a))) (q (ReplayFast.packedGroup 6 0x1f0c25185c50d0d1c8e3d589548e3f14d429d88c68e2b11bc380c0370fa51bce56d8a670aee1ba62d88648813b255402682b101391a5e55c880503711a5655a880509f91a4e0fb84bb113d04761fa82f102390df62e5837c8d0f256c486871e8d032554158898e8cd32d1c4a946638aea240a324cbb71569169e4b481190b4d190e25a8b4a8c670b8455b442d885a2714214462194ea15ec400461592ae2ee42d8861397822c3a307c95d02921abc4c341b9837228545b58b048ae313bc4278b9b16a90e1e39f8386866b15c42ba874305f60cd2305c75b0de51826414861487d70fac4ae445788ae2572163c29d058d17de6528a928baf329454a45b3994a1d8a2d1cca3152916864968c8e8b0b1ecc3ae45838f66323a1cfcbd9073d15de5ec8aac86630cc45d7400b8662002a18ec31d175d15d618e8bb08ae30c74005455f8f6e1a4a27ec7b70d2913be3db8bac87b70f6c33144e787b6168a0dcc1b90cc506461878b58831b06340c844e38b06255a200c4010e2913562b8895e89a3003457f44c9966e256a260c9ff0d0108de304895e840f2dc44af40b3862202ca075c20701d5059611b895e81e3059407840cd819a254224bc4c912bd11b60088b7a887320a421c4461901a2c8a213c3fd09f9003e0bc800e883319a43f743ff846631ac3a243878e860e1a19acac706690e1e476833486bf2e34314429d8372168a13ec957177216c4455423384660c8c18e829d04660c8c18e800b04fa2e8c5d787430eaa20f41ed8858853b255c5dc829d0b621d545ed8bc517620f6c42c42fb92ae2edc36788aa858b0bc4108427d85f6254c162889b04660c8c18e8a8315ca06e442c827d17621d543618bad15aa1eda193c665039a18cc30888cc85f708cc191831d07b6216413e8bb10eaa1b0c55f8bac85bb0b8435142c584660c8c18e8be30aea09f41ed8858846708cc4aa429d9772255c00585b10e9109f60058bb10e85098e25481a2846f20d43a9423384662d545ab884907b6168c18e800b120e2ec43a18755107a240c3618ba3175a16cc5b58a8315aa232a119c3db0b460c740058be30aea1d0c4838bb08387121406c417b8c86254a0a7c021004600742a1892907d904de29d811881eb05940a181c281e3051439a40d59a6a1d9c1ec881708d9017e076895512ae0adc0a484c100be1832039c07305810006000895080a70c5c0fb8955037626a44fd40018bde03541f4874f12b203d448d80af0eb6255402684bb092e09844a9895b0c7214642f885f309a208cc34180531292265c2bb8613029e02044ab814b026e192c32481e7056a0a7401e8b13064e250c000817a80a703d406a874f12b20fa4057875b12aa09844ad85f10be6134411986830a3212ec24b89530c72013448d805301aa1d3c4ac895504c2256c28c813501e1014e46682c512ae052c15a8a6f03760c9c11b817b01d20bcc4ba80f9090a014c05184288437086c391423784c205ec16e895a846717c44ca413792b20b2c18d89550976013446682c512ae052c15a8a6f105a0c9c09b82c102f603a44ba420b83ce2c4a0d3c35f12b1035606a89590e9d053e426893c81f303e4180897a81ab2b4406a895501ea1d6c0598a0681ab07b43ad85ef0416231445f81f70c7a1a0c1658955106a03d448d80af0e8a1f9c477853101aa20d4341863d040e07340d3869712b617dc4a985a10d36044c435895709de1a1c3dc40d581aa2a8c0a780e901660ae20a7c2370d061eac30588ef11ea14c4165862308c219d400180b305720b6c57582f30bf2098c2c2861c81ab20d434188ef0a62231431e8207039a069c4ad87a512a6035451c8899029621ac4ab87b914de0ad404685d711c503564ad87a512a60b941e688e10596044c04084ef08ea239c06a836d0206053c59681310c4608cc23040c7890a030c0634237809a255c53782b5162611bc59089f912f60f5c1ea80e5020e12145a68a33162908ce0708428841718f410381cd034e25542f7883501ea246c0578701113e1d6c0f6820b046602cc5034233906a1a0c477853109561d6c165823315461884350895b08320f344cd8475134108ce41a868311de14c4255875b0596081c0e681a7009a2c74119875b016508ce15c80e905b62bac35686a305e61c6c242855f0692183a105c207034e1a5c456895b0bee254a07ac3db0b460c742f78ad5120e2ec4119895b12360b242f984d112de2e8c41e800b0e860bec1058bb913860e7c1a684e3015e1f9c3f2895517720054006895b0592134455e80750e66139c27784fb0116226c5728cb9199e1f6c17682b513e608fc5a6824d02961d3c4ac804d01f6135413e80f502121f2c10d83d7046e0e1c3418a6905ce04d4519842684fb351467b82c909a225bc366874f0b6200540068abd17460b2427c837712a62d543a289950aee09f43db8c6b1a6a359c34a83fe89ab1d5c34b420b8bde0054006823312b6246c16485f309a225bc55e807505f61ccc273808b015e19f427c8b1312a61d6c3a7895912aa0ad402680fb0e8a03d44ca89e30212041c24283d70c461184170836d04a628cc35142098416082433a42fb8466256c48d82c90be613444ab896f12da14c427c8953059226543118737026a0a3c5784233906a01dc006801308ea0b2448d80af0fce26544f181ed0d060bec0ff83cd0a32) (q (ReplayFast.packedGroup 6 0x52457a402b8056014c31c863d0c7e254c042874f01ba179c4ea40dd8eb60372042c0530c7202144a940cd92ba0fec5cb82b880a705d401589570e9e25640668b8112ba208c01d82b50eae1d64336875b0522053407a895b154a0e0c52f83cf02961acc029856f150e087c0cb414d80561d3c066875b01b903d601d88a9079a03d4081807d0c3e036206ec95912ae00ec15a84a905ba071c5da80dc81eb00ec1e689f103fe2e044ae88230156013415a87a901ea080c15c858d11c20b4c44f813d00a503360ba874f0eae1d64336875b005622a44a98a490db6186c4568669042a09d44ae88230ade03342f785f10fce2b441c68a5f0b3e21ac43382bd043a0e4a066c175115200ac3ad87570eb21d3c4a988ad0cd209d44ae88230ade230c35286db0c3608543368a490daa08d406684150a920b542ff8592819b254c45686690db61d5c3ac866d0daa08d43ad874f12b2187c524803d115209d44ae88230ade230c34986a50c3608544ab895b079a1c9c16a83cd007a1d3c4ac804d0eae1d64336838d0b3e133c1678485019a1e1c041826f126a053216ac2350dee1be4183838c84eb25640268957056a05242618825037607544ac84c312ae14f40a482b503f205e40be849115ce0ae423782d4840707fc49c407392ae0aac13c84e2805700ac03989a1010b16644ad40738406021450180730cca1d3c4ca895914be01340a582b10ca9080e4ae8667005619944ca8ad114062694148895b0106291206ec48503950216015859912b501ce0b3802b92a62a0c33286db0c72187c30d88ad0c8a0c4c026808504ea254c189804d0c72199415886550296297c06e8953115a18e43348313009a130c13a82b109ae077438b86550c361b6c322861f005622a41e688eb0e9e080c3c5873500e601dc2a3836d05de2abc072836081bb256c5018994810b257441186670d261a6c3ad8ad114062694158895b010602141e689f1155e09bc06e42758cca254c36d86390c3e186c456864504ea199c34d8ad1140626944ad826f010909d6189817512a61b6c456861b0c72191426189531506013433286db0c72187c456861b042a19a439588a9056209bc1b2895b121a280c3a787570eb22654562838d14be19e42cf814b0946133428e81bb0a9a161c32c871104ea181426c436584de05f40bc8476862725643a741759152156c1b2817512ba1e641f9849d12560c4c4c6436582ea257427f875d0ab6255c4a98a830c3e0d940a282b1131d0d961f9836512a622b4130895b11d61e6415c82b10c851d764ac874e8c87254c130895b079a0134187861b0db6191433489f110ae07142428373119d13fe0ba895d096a0fcc29e8149136a1abc0bf864303ce0ad44ae853d0292092c27f464392822ca4160417590a6257c321875d02ea255c33389a70f320c3c3ee82d91319269e4ad8a031329268650189e2931b156c53e41758eba214c0ba895e8ebb1d7432148cb8cba1a623aec95304c2256c30d86db061e22b431c8645124d1b3e16487348c8725643a7420187ca1f540fa89a681e30804078461392ae2edc3678612892701dc06c43d18926149c1e8829280830104321469591362b9446586948eab1d7453b46dd9096197436e45a38b461d542eb403586e600d24c3cb6b0bb525b663f8959161225b20e5c46f03960b024bdc51b0d61098e148803b04c5116e338845a8ec70b244ca420f804600841c0420d841a083c3b1496f8032006c1c0496d96021ae42d048a992be19c45c447a590961b764d6886481bb0374574416991d61cd2055c1690155105636e88a908291ade01d83cd05ca1e944e58a7e8c4b255c33285cd0d6e1892304c82701f10e6e49485d30e510536336814d057e0aac304409d9b260e6a039c09d00e51a5e5b98696909b2ee442689568c2b0a74331866110922d5427786149293257c338865085130aac30f828890a719c44c64661909e1852139c27310a50b3e16781d50cc11a9e2e686a681ab28c465d858f1b2228c406a894399762c0249ecac30bad1cb64af85190e5924be58b83ec925b20b42778bc091f723ec4dc458784b2161a035c2e50a3201aa484c735120f256c1e68077114d240e58488588b4331cc2d048ed99c6339449183bf076e2e82426c84f1099238e4278ada8bef2eac30945a18b4217da467c1dd00c923361ba8b02875f256c1728519075d20a641487d0914f256c1728519074d20c60fc88309133281c217488f92ae17e448447238c1a1c8a1a0c957177216c41a048818a362d9242cc375160121365e0882d8b62299a400c5390a6625a23f7c3fd07c22c1a39cc0810e71123624689568fcb130c4aa41cb8396011403247db8c3e16222c1cc730b051f0e04183ac84b7255c29a825a8f6f07fc15c429f80760f4c14f80d88f6705fc4474047808e1ec23d0c95d087e276c221478b829205144ab847516ed03860708b2e8337255c54d8a6c82d7254c0b5849d03351d8e3c5837512b11d760b18ab48bef2c042fb8755939e322201fc2dd16c9009601f802503751d4e2fc8a6d011a2a3a39bccb90f4232ea054c08b009a121405485948e6b02cc15c473395861dfc42842dd86da0b72355c3c9125d122e2ad83e90915035e4a8828f01ad18963558b270d4d097e12f86248e470f8421543db87b628545b585da8d0f18e439145c59102) (ReplayFast.packedGroup 6 0x19445d2895703fe0ad431580b30eb6281c470894f028611ac4ba82c1027a06ec05180cb0851015e4ad874505ca0f34023867112ba2e9415880d507a205fc1c681c100ae1d3c4ac848f03a1070601580d5092a011c33883d105622e944ae895b05ca0f344ab8a2f085e15ec22784850e9e25640c880fb00fa070206ac2b112ba011c33880d5029209e41fe83e30e26080405989590e9d09e606a82b1174a25744ad874505ca0f34023867104f218ac145895d09861d7c00d8500851709d430689330d42128425281d084f325643a741d18c562574261804d04ea18342a185370a82117c29240d58c720ac40158ba512ba256c3a282e5008e19c436d8957123e28bc29985070d6e0134261828b15ca0a743a2895b0056011c4ae89570a66141c35b8b55037215d417d867114e20dd40268a2f123e359c1588ba507fe31ac13782790e9e0f2c6408761199e16343a5884303a212ac67b85ff020a0dd44ab86391ace257417286db0216040c306842d133a04d401e8215124603543378613109e299442588650dba17641778633077612243f941d1999e2b9414e857505f60dd4026802b12ba255c2998a2f05622e94172842f0af6112c22784850fb603ec18083d7011a33dc11c8163109e184c33780d513ca27340e8846f15950a2e31280a105162574158895b11d61c5c302428b8e962254420884311ee23cc4c187cf0de2135c2e384c3009a0ac45d2844b089e11342428ae907ae0f5414585fe8b8f10b435081350956185c32582150b8e1764161880304711816059895b08ea24222ffc7c3013917164ad83cd074e267c03b89108b1b05e4059895b11d611d448389108a670ff41f188d88a0f25643a74501815217fa27fc08d1039117e17a8608869f13fc43a845d082a117c1e3433b900a09c202bc03700ae1db2169c415078d0756661807283a323b400181d08383018c1d2404792be2304023407389b2335c1ec84ef0b1901ae4ad83cd114d011e4ad895f0a32011c2f780730e8a0f34172806b07160e243a789590eb61d643ab80b311c219b423a800f059626542e885010b2501ae015895b008e01cc3a282e5079a2a0c4ab863912be1b6c45383af00d6241c041834f06761adc255875b0eb21d5c15580b311c219b4396893504f226542da82cb0c22141c39a86450c96052c16981d5038114061fd83a5099221fa039ca8312ae257c2f7867312ba0f8c280874f12b2130c039404792b6257c28c83cd05ca011c03e8103074a1d3c0318959009a0d52023c95b0e8a0f344af804712ae07fc08983890e9e25643ad8143140e239c007846e86ab2e942d241438eb61d14015838912ae07fc17283cd0c72146436d894f0956003c237834311ce191423a87b1026a050c48883de801f003c39a433b85ca0f3428c833a869f25643a740478056256c023874505ca0f3431c895f0a321b6c332876f02260e2c1c4874f12b21d6c04e88e101061cd41d283f1001e11bc160834302b200f44ce433b81fe1884125c03706e60cea07fc2e507e2281c2aa899a813b2b444d28994808f256c4af851912ba044c1c4809d029214f415a8745079a0b941a7807d020602241d28ba501fe011c125434f8c3e256c17283cd12be257429e83e3069e130c54c8a4f07da23841a98970869f25643a7409d822618e46b38cf712b6257c28c86db174a0d5402687450d6e0f341728b5514e2027403e81030b3d0276015895f12ba0f8c4ad838b079a0b942ff86b718d614641a78c8119760ffc1ba87610b1e2b9414e8b55037215d417d802b12b60b944af8ccf12ba0f8c2bc8d470a3234d413a860d0a9e13a42998539085a128425284ab026a209c10a864b0b12248c1ea876514660f640ec809d16fa2c0442785c48b3f167c1d245ff809a25742618373006e23840828065067615542c481d7094a05141eb83d506a62caa2e2c6130cdd0d564ac874e869f0d3c470810506aa16221a7c95d07c609d4306854f0a6614e44ce84a1094a00f4413858906aa0d3c1a1421f8372201410f459f80c616922c6c777086222ba2c3c60d1339157e28e88ae88bf117c2a6c77b0a3a15e46a245479242117469c88748a4334e427f43bf98fe25643b086b90b0907466718ce5073a0efc1db81d089a3136466b83d909a21ddc21884cd14f20f1c6af845d093914764c8877889ff26446a844ef99ba33c226cccdb0ed1134666d8cf0899f1cfc3a4400b80161d0a266cd910ee912766c8869c8923364c3ba44559b261bfa20acd930d390fee041845487f300445cf418f8b8a256a0c6c18f0319098e0b3826280d701ac4ad42b7856e2e0a1f9c66b11f50fae418895687a30fa43f743a38e72256a05bc0b709a10e4e1f088a2871b154c1e843659366255a08ec11d12b90ce6183855e816700340594313920625b2183c3db09dd05360a6844485ab2574518816f0a8609d2167cae516aa06e456a892c82eb06e456a84ef17821dfc4658174839700ec228844f01da072a163c95d0292037c22684c30fd60dbc1b987b508ad0af603a8628845b04c4116427592ba130c4974235867222e210fc2c71571080e5018994827f25741d184c307d604fc06f41c792ba0fe45cb417583722b542778bc10efe1a6446f87a4829b150c58d852481eb17bc057862a81bb11bc463807d0a4100ae0158744810b29bc160405392ae))))) (q (q (q (ReplayFast.packedGroup 6 0xae0b4873519721ab458084f7005503fe28d817d02f215442ab81ed051e130c02682b1015a150c27480f90d5a0bd40388911042201d412e822d08dd03764ae83e30aa2155c05680e5027e13a435681f3122103464ae83e30986021c02682b1015a16244c58937021e0414083813f05e20bbc4008911038a0dc425081d28197152437285110c9500964ae83e309861d7c54c8024815725643a740959a8a29e2043c0ad07aa04242c4406180c22ada039c1b5036e10f2030c3b3077225a202fc7c10f760c0427f405d92b60b941e680dc80b3256c00382b1015a044c1c4838b12220a3c26f402980e600a46ab40359a6a0d3a012c0a90199001e003802504c225643a740078f560094003880d0bde1d5c3ac866d0bce278c4ca803512e60aac2da86c915a60e0c3fd87f5150619cc3e78a390d4a1bac253854904e624140a585930f8202344308248806b0094003875b07061ff43a2805f004a001c3a7895912ba130c0b785e70bde2654165875915a61d6c1c187fd150619cc5d28957055602cc54c81c7029214f452780590bde19cc54181490069016658f82b9117a115c237805906b2009c01b805c80bf254c254803b0522065c0978ba501a101763e38064806b14f41558ae6800f00d402f8bb5004a001c4ab87ab01fd001e5d28025006a017c04a8957143e257450180068057205c0314007815600ac012874f098605bc026810306aa1624043806100ba0f5c1ea829f0eb6265416582b905e20b6c1088371159e0a5c0e48006812b255c012895301fe017c0128035020600ac4ab874506ea0ffc6358ae5053a2d540dc857505f601341aa8ccf010e280c50f8cf70042007c44d8d670d9a34d44ae874f19021d843ac899514160b2c56a83070c2619bc585876507b2018c2188819160232e41e683f91169018e69a895d1a8e15e42af405f92b21d3a02bc51908a500d6012803512be287c28a8a31166a255c1fe854312ba05243f5805705aa2c5c26180df020a15fc226874f00bd015e3a78958806b015c0318745095200d43ad82dd04c60b02031c9590e9d015e012802b12a6015c02680630e8a025415a80cb060225f4046808b06a21d6c3ac80ff132a07e42da82cb1472187c2c480b317661cd40a581070212281c30582db049e090c29d8535146615ec5cc83710a1d032e67b8057012a333c15a895300c61d141ba83ff18d60094551804d15ca2d540dc889b1ace1b340158d350eb61d3c64087610c3e03fc5dc814313ba2b4456a8a71147218545b5814b0cde2c2c3b283d902ea02342ca897d020a041c08483d7154e032c29e8364819735143bb8491078e105422e8d5f14f210c440c8b0119720f340ff80cb169a28ca0bacc81199e31ac36684dd0f961c1c1bb840118e6206c64485d7103210c428e8491078e105422e8d5f14f235142cb81d4828700944a9806301fe1d643ab866d0c3e015c3a2837507fe1d3c64087610eb633dc04a8ccf18d62a8c0268ae516aa06e444d8d670d9a00ac69a87ed03f21f3c56a8a710ffa02cc30a866f16161d941ec8175011a1e5c2ca82ed07ae0f5408281071a8a2a9c3bb8491078e105422e8d5f14f210c440c8b01197214640ff80cb140e28cc0a185350a0905d607f8bb90db61d643ab866d0c3e1d3c66782b50e8a2a8c6b3835109ba26543e587910f26172430883771602120c5b585b1030e05d40e041d590e61ee20e0cd45029b206c0ea40ff8eb21d5c5018a08819703fc04bc519129d02560318953004a255c3b7820280c7015c012895d02de130c0318a4f15322d7c0a4853d0d5e0b0424287eb089a017c3a7406380ae00ac4a986db12ba255c3a7874506ea32041ff876118d633dc66786390c3e00945018ae5053a2d540dc857505f605bc2bc8d471136359c3668d350eb6080c3ac82cb0c22282c56a83070c2619bc585876507b21ddc24883c7082a11746af8a79086220645808cb90a320f344a784ab0c8a02cc147847680bf0ad40268745055200dc03281d700be0f5c1ea835312d20f4c3e9405f917a1d6a02bc9590e9d011e6ab8d5908d200a626c83d919ae13bc2188a790ef601cc2488d59078e221c20a870d0a8d00963d580470ce2009401483fd0e8e1d3c1f783f10c0a2562014c025005205fc02b84bb0eb61254245894880af25643a74029808e009448d8057101a17bc338895b0e9e18e441a86510d92256422d86a511de0b94059863b0eb21fb43ad82570052203416585ab13a900a623a860505e61872012c0470ce2256c4ae80cb004a0ff41f183e509ca14cc38989570a860ad40a4888d03ea1f5411f83cd05ca01dc02d83a6804b257406584c300ae011c2f7867112b62a0c5d287cf12ae0aec0a4888d00c614c4293852f126615fc06f805f079a0bc420b81f5086e1cbc0128029057209bc249406392ba015c54189570292011c33885ef0f9e0aec5d280cb098620344ad875903061fb43ad83cf05ca238406a860d00fa0e940318097012a142c23f854304d607ec3e187de81ab25740a4880d0c1e16dc0a640cb92b21d3a02bc0470ce2256c0158745079a0b9402b82670e9e256402680cb07a20c3c24a82dd009a256c17283cd0af6253c242807d0c3e167a065c0cb008e015c19386710c7220d4328889d0d4a000447b88f30f9e1b5c37884b70eb227543f685d304d21372065c639106a) (q (ReplayFast.packedGroup 6 0xf344ca82c90ba2164c3ad808112b60b94470895b079a1464172806b09920e941c483c1001e0b0202fc6ed0dea25aa02ec0ab0aa2155c4dd8025101a02544ae84c307c601744ab82ab029214f42a286af163e10dc046805f012a01744ab82ab015626ec4ae84c307c61634271405f808a257407682f512ae1d143df87cd058e00dc03281d70ffe0f2417483530fa501760038025101a257404a805d0e8a017c078803b0952018c2ef82ab000e02ac012809500be0a440b3895d07c615442ab84c30bbe0a8c51b806f0076072c35587fe80df032c2a18445035622da031c0af0162180c3f6855505b604e202fc0ad000e02ac02f89bb051e158202fc0ab012a02cc4ae83e30aa2155c261817904da09dc02f86af019a03b403a83ac80bf001c012809512ba0174055855b0e8a05e406d8cb904ee09b42738b5507b615d42e0805f18d608cc366857907c6130c6678be305f62b1c2c2858f0eca018c0a780ff138e29844328987109d018e02e8007004a02544ae80ab0ab620340bc80db19722f8c13b826d135606042e0805f06ea17541f185510aae130c3dc80730baa20343dc82f51486211c3668ccf0e8a31ac11984e716aa0f6c2ba82fb158e16142c7876512a6170467b8d6712ba1d3c3ab8759132a3204550866f16022064218840500c6193c52f80eb02960b0c3d0800301da01bc306407385ea24442aa874f0eae1d644ca86ad154213a40398a51088e10f410886a9089a03b40d286bb118d03fe63586cd19ee359c6a38ccf0b42206421884050eee12443a780f7878e206c204841481b702cc28c83cd05ca05a423a8077140a0ec43e68878819717543d3873b05ea052c3d0405d815a032c4ad895d07c6001c05585510aae26ec012880d012a130c15180db0a862c5c3a283cd05ca03dc02e814507be10f422287eb08220bd422680ed0ffe1a8c2d48353076e240207bc95b11d6181206dc007012a02ac06582a3004a21e43d382f512b625741f185510aae130c47583cd0c0a051421e87a109d21ffc1db83ae819725742c68094815707b4056800711a502564ac874e810f1d64182405f8eb2282a012c007056202b4012828f09bd016620f86a2804b001c3fc802501fe156c0c0874518d605f40bc805919ee1b3466780ab15ca2d540dc829d056202b45f183750466032c4ab8bb90cc62b1c2c2874f0eae1d64640866f16161d94068805f010e150c6b386cd199e254c44d88ad0bd6208c44f88691a8a036c65c8b01103210c4202877709220f1c20a845d1abe1e344908cd719860b3c40d4087812a162407d8301011a04bc26e405f80b2009407f87570eb203443a780ab019606043a28179015a04fc3ad80ab000e255c5da805901fe15442ad8025009a1fe44a980ad0c3622b4411889f0d4a1a4c46180dd0056017c04387311642041c07280f6827f02540978086812b01643668ccf01560dd46358233000e2f8c57287f916aa06e414e8663158e1614640866f16161d9467b8d3507b2255c5da8bb91136041455382cf012904be02c86cd199e02ac1ba8c6b0466001c5f18ae50ff22d540dc829d0cc62b1c2c28c810cde2c2c3b28cf71a6a0f644ab8bb51772009444d87cb06ee0b3c04acd3518d633dc2ad8d6718e6206c2d18819086200d428e8d39092224841e38cd7082a330c22e8cb91abe07fc0b4809481ef11bc38f83ea81bb1fec3738a1681b711d40ff89188197001c3fc8953004a03fc3a2817d02f202ac02c876f1252032c5da80db115a12ac3ad8995059210642e98735140e1f9c16d87b90d460bcc23784e10af5036e055800701962ed407f802500b2296449487f912a61dbc2ad81810e8a31ac119837502fa05e467b8d670d9a333c0268ae5053a2d540dc857511362f8c06e875b132a320416484190ba61d8439a8ad50fce0c1c10484dd0f721c8436187c90f8a2b1c3378b0b0eca036c3ad89291046043c349867501ee2c8206dcd35140e0b6c1ec82f308ea32e45808819086200d469c892119ae330c40d8b6b107d032e0128929000e1fe44a9876f01fe09b40be81790aa2155c0558059056202b406588ad116612ac3ad8995059210642e98735140e1f9c16d87b90d460bcc1b884e1113215ec17c846f14b62a7203ec3cd00ee01f404bc555140e025a065c00717c62b9414e87f916aa06e42ba82fb158e0cd407f802500b2296449489530ede02ac1ba817d02f2060467b855b1ace1b34667889b01ba1d6c3a287570eb226546408b2518d62a8416484190ba619bc39a8ad50fce036c58583070cea13743dc8765138e1f243e28c731036168c40c8431080a043c69a8035140e0b6c0658d38821f254c30d8823042a227c35286e50dce2cca07fc007056202b428640dd8736231412040d191fa20d42dd82ae819724841798cd708ea1e22043c2b10b1203ec18081b28057032c4a9402581560dd402c8007015a25743668ccf05620a3c26f817d02f214342a885571182359c67b8ae5053a1fe45aa81b90aea2f8c1f180250a36255c17d8335158e00ac0558007056202b44ae828f09be05f40bc802512ae146c1f1850d0aa2155c0f684c3010e01341f9874f01a21d6c06e80fb01fe157402d873505e21c2c108843d0ffe09745a2402b9a6a1d3c6408b2501a203743a2875b0eb203ec07f8c6b0cde2c2c3b283d900560b2402d8a0b0a09) (ReplayFast.packedGroup 6 0x19bc58084d11986206c4e3884f16fa2dfc458865d1096236c32f84b70b721ef203bc00f12be255c50f895b05ca0f3448f868b0cd614bc036895d00e6130c02e80ad05620134050828f0102298459f835e80e725643a7406f95ca226c19c406b85621c5a02ec00f00d6287c4ab895f0e8a05e4036851712ba01bc261875f00e621043a7805d003601141b98077079e2b6405489110aaa0b1203bc03706e61f4c3ad405d801e257c50f851712ae01b44ae84c302fa23f402e89ab08ae24cc33b899480e7003c50f895700da2574261817d12be23f402e81491356125c535857f047e0bc4045891080df25643a7406b801e01b46a3895d12be32ec4ad8ccf0e8a0ffc635800702fe359c5aa832317c60b9403583750af233dc037882b1a6a01f4039874f19021d842c780770a620e540318ce30eca0f643bb84cd078e127422e8d5f14f210c440c8b010cde2b1c1ed866280ef003c4af882b00da2574261895b05ca0f344d5817900ee021c3ac880d0bd20b2433b85d107f61d6c48880d5074a23841788451110615fc3de407792ba130c3af8bb5015a01dc25284a103a2006c47080a90aa901ce007895f0e8a01b4035806f1056256c0c0807280fb256c007899f0b8a2444298806310fa255a03bc24b0a9d01ce4af89570cd6247c297806300da257417283cd015a0a3c040869109a600bc1ab858680df2574261895b05ca0f340be89ab001e257c24b8543123e15fc4ab82f1029207d448880df047e115c03b805b0496103435e406d92be20d421d406b92b21d3a031ca1d12bd017e24e83c680bb257c0f781f516a6159a02cc05f06f5011e2898292806b108c02c402b815a1582014c33b07b500966b3845c801f001c00787f912a5003e3ab8047000e33dc012800f0e8a01bc02e880d03f2298c15586cd012a333c01481cd144a2b643a787c50e0e1ff43c887950f1e17243ad802b0bbe07f4055402b98d608cc1ba8c810ec2163c3b289290a86139c00382ab17c62d541ed8663158e19bc58088190862101401584ab05ba02b414785fb14c201b2015cb5507b624a4489891b1ace2f8c01580350426245a01ac8230c362154087818e805734d401a8d391242335c661881b109a2dac2ed402980ba011c4948543004a001c3a2806f101a003c0fc8a630eb22a7c155809506ea02cc66782bf059600a401280070e8a01bc406800f03f2298c3ac82bf059601740238929123633dc15580950166333c5f1802b0156177a015c7070f9a31ac11983750e9e32043b082bf0596139c6b386cd16aa00ac1ed88ad0956198c69a8073158e32e4337858f16021d9440c83d9086200d469c892119ae330c40d884d16d6176a014c593011a2c7c11f82451a8a04f40148b550156177a014c08d18d608cc3ac874f19021d8415f82cb1252246c2a184e719ee359c3668be307b6198c563866f16161d9403e88ad1a6a00a45b585da8053018c639881b0b4601ac014407d98d61d3c6408be309ce0f6c3318ac70cde0afc16585431ace024c42d8b6b1ab2176c0318c731036168c40c8431080a1ddc24883c7082a11746af878d124201ac66b406d95920b02035ccc3197211d4036891880c7213412886dc808f1d5c0038025001e33dc3a2806f101a07e4531875905560254059805d17c6018c04685d10baa2c7c15f82cb008e02ac2ef40478ba21d3c15f82cb1a8a175404680d1153e20343908d6706ea1b346678b5500fa0dd4635823309ce2d541ed8663158e16143a78c810cde2c2c15f82cb1a8a03446b387cd005622b42558b6b1a6a01cc2ed8cb9109a2c0440d806b1986011a03ec5af00fa22b425580cb197211d41e6807300da0e8404b40cb98d608cc27383db0cc62b1c2c28c810cde2c2c3b28d3507b22c0440c8431006a34e44908cd71986206c4268b6b0bb501f61ba8c6b0466139c1ed8663158e16142da874f190219bc5858765057e18441658d67012621743ad8b6b1ab2176c4268c731036168c40c8431080a1ddc24883c7082a11746af8a790f1a34d4490890d19ae215466182e7197211d40368a210571018e012874500de2034007875900ba034404a80b30e52164c3dc8063039a0b242e08ad90ffa1e443c785c90eb601f45aa8167007612a43d7833c80fb003c3668ccf0e8a31ac119809506ea32043b0858f0eca001c059806f03f2298c02e8a07004a2a7c406872109ce33dc5f183db0cc62b1c3378b01103210c420280cb115a12ac056828f122e146c530807d1221032e1ed8d6717c6032c2f588230c3621544318b6b1a8a176c3bb884d092203da065c3db1ace2f8c69a80351a72248466b8cc3103621345b585da80c7003c003874500de009440687590556025415f82cb019600ec03185de81970094003874500de203400781f914c61d6415f82cb00ba28246358233012a0dd43948c810ec2164c3e680d1153e1c842738cf71ace02cc3668ccf17c62d541ed8663158e19bc5858765005622b42558d3507b201cc65c8b01103210c401a8d391242335c661881b109a2dac2ed40ab8076018a03ec2db0c6d01ce23a83cd00fa015a015c2bf0c220cbc2da86a501260374461802a80df001c3fc806e80c712a4031406f92ae003c02e802512a61dbc27885c10eb20afa035cc6b0b420532007c09512b6017401280b3079a003c165860508ea03ba007c74512b6))) (q (ReplayFast.packedGroup 6 0x8e43de8b4902c608c458a86a9135e15aa0d3c04d04c2128c32687bd0bb2255a093c48712b2069c17a855b12be11f4243829114ca254413282f512be21244a988351476246c07e8531059a008409386dd12160872132c95d0da60bbc178860310ca01ec4ab891f0f4e0992166c291051e21244a98b8710ca058c5b289df1486255a106cba3041900360068015081d0b1e05785ef11a50a260bf8288857f0eac01789ef11fd0aee4ac874e851b19f444b425592b21d3a116c5a1045a2c0203ecba300f908b6116877e844f11bc473420d951a083414641b989ba2ce43df412f84aa04bc4ab409791c6025a086c227026210b2070c82b12ed028e4af891f0e95026e4ab85b117722e8c14e831d04fa06e2025c007051e02045a1891f0096026c05285311191026e0038081051e07bc0258b43123e0512025c007051e020448f81310a5a2a5c05180e1013607bc15f81eb0a5a25541fe8835021a257441989110986012a110c2bb12a9026e04f809b04410aee48f8951010214b415d84c312ba20d4163874a85772544147804d052214b44a8808101460aec4a689ab03750b1e4a88291051e07b405242c58be217cc182891f0e950aee04d82ba857f2e2c32b42bb8522027c29682208523001c4a840a381460a42154cc6b06ea08cc3b0413f9066258c15c407d812e04fc03e402d86ce00b44e84117851e254c08b81988547078438141b9837217da14fc007106625e214dc075005d0a5e474802f106622841604291819208820f4c1e91509025e5d18b0f012e01f213fc51b09f1089e05a8bbc81bf027c06f418b81020a6c295822682bf057c0c5827e842b2d4410a428d95660dd454641fd96a22c040fe428b89422d3a03bc921156a01da13fc15b12d1001e003895484f3257429e83e313b21c54133427781d20b6c444427396a216840fec3d9103210c40fdc95d1a8e15e410441c5927a07140fe81fa84df12a416e875a808f0f4c2528551008d09b600389548497092c579426b87c61ac2134c10504d107e666b8cb912b633dc0e084ef07b210c402d8a7912421dec6718ce513ca07443ec81f9078d09a601b837315ed099e4ec83ec80db257c2ad828f0d1a07b403642498bb60922036c06d04fd09962428588841b083c106822d0ea9098e533856d0489002e198800a84af2b841b1424990a2091647181bf905a19242bb404b809606fa116c20f12de0b3203bc07719ad087e4118a35147a26520fec81902721b340fe405b8862016a10ac81903f5016e202805a83f70f64218820880bf087c2908d450a9a15e402f41f3927a071c0f983d919761ddc36681fa80b7016c10a421f8f1a1dec0e583c7093a07544f08024842b34d410041b58d9a06d2104ca790a3a017a100c5210a9a074410083c683f30ddc0fc405f8396075402f4203913e1d642da4201882a075401285791a8a21120f9c93d151a071409c81f283fb32ec546416185de05820e2cccf038907ce1ec843103e5016e3c6877b03a20f1c20a805b03a907ee40c81d1086207ec1e341f394f214740f981d505a507ee53c81f983aa1052035c95502f201aa014c4e7005225520fac955053a1a5a012cd61004907ce6af845483ab357c01241d39ace1b120e8cd670921072e6b384cc8393359c31841c7961613620e2c5b309b107062c784d8836f2c2c3b241b58b661d9a0d9c84f0d8506ae1ee8cc483270da44a8406380c6257a049c0930c0106360c9818c816f005405b418f82d22dac3038571031e25520cbc34d077d063e56d8805067103be257838501dd061624a849b0f6506061f1827480c30b7c030417d898615fa0bac41f068905be4ab82ad12aa209444684c3009a05240bc80ed091a0ae20b4c21f12a905360bf83928133026438b414392be050c389400f92be247c407800e828b257c4158712808300740204143941e159a09fc84912a504f64908b3d0f0a1e0a09ccae309dd04be35f86c0812f239404b404180320102087c2f5061503fe33f80ea81ef006400d88bc81e31d4c4ab40ef8896128440f40ed92b20bc4186821081bb25645d482c0814f247c43c407f80fe09941de80a681b7125439140d593ae2562068c959009a262c49b8b3a8197205451140ab97462d541ed8bab12a60ce41848a6711ca2e8c3798a67012f131436e403982ce0a3409984a90072025a04ac55b0129028659087b8812f0a34099851b03da281c5558069163204c4194842c812b0fa45bc4093892a0c3c170836d0689021e640866e80fb2c3c374839e80ef1ccc661406d87120e2c0c24063860a135202dc5791401003e4af891f0acd001e003805b02ce003c15580ad09e5003e0078957143e256c031805b0d6e1d12031c9590e9d0176219843480b7016c007806c80b7003c02e83fd12be01dc02d8957092e0aac4ae81490166080202dc00f143e257402e807d0292003c1fe84970a86018c00383e707ca180c02d407d80ba0ff4007806312ad01de4ac874e80b70aac279811306ca016c488407386e629ca031c95f123e125a02ec063000e017448b4063801e257c4ab891f092e018c6b3889280c7003c4ab8a1f197601cc1ba895f07fe1d3c64087610b1e01dc635895312b60b941e6891f092e210c03188f711e61a2c69a806d12ba15e46a38cf7199e2d54191800717c626542e98b6b07b6176c2ba82fb158e) (q (ReplayFast.packedGroup 6 0x7b41418285058e02c40bc876b1222155450387d305ae251205bc2ab12a213dc07484fb05061eb430140658e8a2544118851b041601ec3a7895908de2034155828f03da0b1c166855709d613dc27a81790eb602dc01b80450fa6051403a80c31222019416d871b0e12069443d40b78462254428d828f03da2d9416b873500ea02da0a2c07b0a36082c23780370fa60f24023828f03da2844111824d04a6046451984b106fe0a2a01ec29b0e69002600481451056255c406803c801308fc4aa874f12b2002441a884312ba09ea004c25f12a225543d586390a3617bc4f6867d123e23bc478800912ba0f8c358817b10261fb43c880a682f708c44aa825f12a21eac31c85ef13da247c33e88ef11e200244ae86d30e9e2564059851b051e07b45d288a10db20994370857d102209643ac875b04ee22f439a829f060201d4578876b032605ea11fc2310a3625444ab820b03ce25543a285ef0e9e2564406876b0eb60a3c347846f0fa600dc5b2803d07fa20d45af403d84be25443a789590bde1d6c3a2823103ce251c147851b0ed6082c347846f0fa600dc5b282dd095600ec01e89550f5618e42358b9d04f2230c45f823f11e20024253864706b509ee36989510eb6265413b86ce84cb09ec40340098db218e42f780090d4a2a242534117822e254a07dc0fb0755097e4aa88c112a1028640684f10bda1fb2044c04d011a0224237890b0141096e4aa87050f321eda120c2db0d4503164a880c50182042408c86de847f20d41574231800e2542117c9eb04bd08763ad82f50ee2261210dc8151325082628d8007028601ec1058acc83bf001c03d860c83b3257408e841c82f704d40bd41cf91b60bf43e041af8be219320d6c1e316c506a60828964830307bc33e89a282fb006400f802114810546251821b0585051647c891f0519050e147842108460b6c4198aef05710156572889b02d10146028805501b104be2ea84a31435049e4ad847513ed00160028954822f09fc4a9846d022d042e0f6895f03de0784132814281f705441d1405d857e0e8a005c823125220dc3ad84c0800b2e1c532839d199e33dc148812712a20a3c5b58ba3066221245aa8953059e008410786dd154e13140c08ae503ea20f402e895b19760204171874f12b2320407d895f000a20d449f814d0e8a31ac15483cd08de236c0968159001625645328b87098603543ad400b9a8a002c2038d35042a042c580400b801611ac41b88ad0855002e4c2875a800b03ec4af874f19022564167805d12b60b8c65d829117462dac198818115ca07d441e884912a6008436e84c5041e2e1c532839d199e33dc093800b12ba183426182ef000a07bc0f08957176e173448f87f1084e051458784431a6a10ac1a6814b01721aa40fe82310cde235c635832d06421bea002c74f12b225745c382cf0042183407d895f19020a44093895100ba256c0408cbb17462dac198818115ca07d441e80ad056221244a986dd098a083c0028a65073a333c67b828f0cba2d545be86df025e05f420387451a6a31ac154810b03f905f64ae82ef098606a40d3817d08860a1c4ab814b0d4d042e3378ad500de2c3a07dc74f12b20b3c02e895b05c60a444a8828f010207a4296895112b60f344a8895b01020e9c059847480bb1d3c07d895f1092254c32e8b7f16fa073c2518b6b03022b940fa82b105220b3c01086dd098a2e1c553820f14ca0e746678cf7024e254432f8b55174622c44ac8c81021619445ca893f0e8a190448d883511e223d40a68c6b055234d425b84dd0c3a19d40468bb901361fc433781b707b206b4010860d10da017410e889e835b3514104843110322c0449e873710a21fb453386d117c5042e53282cf004225645c3895d098603543ad40fb8302049c4a880ad035a25645c382cf004221244a9865d16fe2df40e784a303be076436e80fb045e0c042c4810b0212200c405804d03da0ac44588a6508de011c068895d035e2564263855706c20adc17a88d512ad06be4b482f710221d6c1b3890b05ea07dc0d788d50482096c2df85e481f7254405682b1011a17345a680fb103a04241eb804712d106b60f6884912a619745bf8b7d039e128c4a88181015a0ac416780210dba0a3c0ef8b871012011c117808d0e3a14fc5a6823f12ae06b40d285950fae155c413422f89ba1efc3de895d05ea150c306822e830321244a982cf00421b744a88b7d16fe19740e78b87030225643a7422f87c617720c0c5cb004206042e5880d09460df42c987bd05ea25742a1860d098609d421f83e302920b4a0c0c18112b60b8c29680810b96203416a895f014e247c11785cf01950b564ab83cd11b6132409681590b261ef44ae85430d6906064ad852d0102203401083cd0992164c3de895d0a860602169c95f123e255a167c95110ca0a3c0568a60859b02bc2f784de835306940d484428513257c0f781e10cae099648f8956843b12ac22041a792ba130c3af414d8c72084c015400f83de0784007895680570a3c0154127824e23044a84127824e1d3c4ac8951051e069c2c08165029a25720d3c95703c20a220b1c71301461d02093c74f12a2049c18089590ab6257c23e8471090e15642a9817f1092254c32e829116fe2df40e781d903be299414780ad0562013434083d50b7a052c4b481a712b6020431389570bb2) (ReplayFast.packedGroup 6 0x71611081d1039501c644280708003071400081f284ab001c14b405d80ba25420b1c1f902c505be0b78958801300244a841c984aa25420a1c007028504fe003813e80db0004036405f8392017a01cc0070071070e0fc81c2832306444a841bd83f206f2029c01b00a5003e4dd800e835306a44a840cb83f2032a13dc0010fd109e6000846284ef162c50c426b8a7a289a025c9510096257a0f4c00703d109960038a1084bf07b40008a288373001c452407d852201f203dc00700f5048e00389be823f0a44091811f12ce14c40dc4259800e2e8c273831c812f2e8c04b4257870e2c9212ac95d03be14920eac77703a20754110c221078d08fe5b5829117460cc2003c00712a108e6003895084431274000841481d703ac4af41818302257a10dc22112bd0806162895e8197032c4af41f9923e257a0e9c00103f1016e000805a83a300040e841c980020802078c0f112bd070e447895e837313b44af41a5951e257a0ceca8b12bd066600087e2832720544af417b928e257a0b9c59b12bd05460008568829b000428441459082257a097c68512bd04a6415895e822f000422c411180021572087c84312bd0436341895e81ff2a3407040f989ce09f418e8291174503ae0008835146a28f44ca40e992b20b741b68a8117390396296891480e30ae403882bc80ef0c8c13887f119ee333c36685db00ed02c614780750162033a070cccf0d9a2ac2066c0a5161902de05281108153020428f828f168602b408840a7910a070a02ec95b01020172000c00112b625441188113071603a40f68081051e02865098a85057101a606a805380320074329400982060414579400192a208c40348117000222cc25580a1001202b414781ed0a361d6c44582dd12aa02cc026803d090a16242d289fd06020b042378003006e1a8c3e9896105ce0b6c3fe876b00a602344a882c9015211e44ca8957047203fc0a840538e6a24441658ad1005500f614781ed0a36029a000c23103da2544056828f0a362284000825f046200240f68059007a1d6c44f88370d1225440348745014202b4147851b019a000412f8951046200240f6805900d200f405086890eb6227c41b80ad051e146c4bf8325043a2614029851b12a2043427a80b680a7014c4a880ad062e246c4aa836301660ac40ce802b01f213dc27a81790186121407282d714560ae2029c95d04ee0bbc32980c706b225544a880ad0da60ac44988b5b00a50336024895d062e246c4aa82b1033a00ac27b84f502f204342378257043a1f4c07c80c1090a03941708aeb14561cd205bc8d312a9000612f823103da016401e875b113e20dc34480a112a201a4056828f0a3602dc3fe88a1064a033412f82310a3607b402c895100d200f441b875b016e028414780ad11420c94344898512fe2b4400082cb12ba09dc17780c701ae1cd44aa40cd88e60d8c18b804312ba09ac06a40b7846207b44a880ad051e146c450825f046200240f68059007a1d5c3ac85730eb6227c41b868912a201a43a280a1015a0a3c28d804912ba000415783171236255405982b1014e1d6c2378257043a242c23987910f81029e0868ad70149012628d83e30d6211bc38080d4807b0284034823103da2544056828f0a360ff441a8841108604344ae874f114200f44c18745016e1d8c3fe846f0a361d6c23982770ca6159400e8049014d02de05b82c9132902de41a895d07fa2544056851b016e155409581a9121d02de237851b12a209dc3e988e7006e029a01ec0a10462146c12f895103da01a41fe8009051e02b44508c81106a25742bc8d4711ba34d46678be3007a1ff405b8aa9117620ea01ec2310a3625440f6806907fa0434050846f12aa20d44ae83fd12a202b414781ed009a067426180ed09d600f205bccf712a20f3465c86cd06ea2e8c572829d063a226c56a8169070e1d845a883d90eee20f456380ab1612216440c843114f207540e483c703a6356c422892119ae2a344288c6b0e89029e5b0890e814325643a7406984aa23e403483f101c2255c3d6895480d3097c415823103da01644a88047051e146c3ad80a109562714250846b083e1a244528af100d2086c4ab820b049a094c23789f907ae0f544cc89e8814308c40f6875b0e8a23e44a8828f0a36029c3fe80a105ba1a8c1b98b6512ae086a053c23103da1d144a8828f0a361d6c10d82dd12ae2d94104837311cd0286173842315f501664a88955029a1eaa004c00912ae029c3e287c9101a097c05080b712a208c414781ed0a36205410d8117019a210c0758977025e255447a879100061fb405782c7114213ac27a82751086255c352862300b103363ab899515b21e4c2e740a1816e00244ab891f12a225543d586351122205413d899511de25742e7879f014100f6147895d04ea1b4c01e40b792b21d3a004c00912a901961478953033204a408b827f095205cc2aa82088013254414787ab001202b415140098e9e25643ad800904621d14406817b09ea1eb42ab895100f6146c105846f016602dc0878037028a1f4c03a876b019a1cd4032891b05b60bcc3d3410f801208c43a2880d02f613d43d684eb12a201ec28d820b08de02cc05b828f03da2d9413a82dd05c20b5c41a846b0572180c5788619082202340dc84db0f9a043a0bdc23112a201ec28d820b08de02cc05b82ab051e)))) (q (q (ReplayFast.packedGroup 6 0xb9446d828f005627bc2378955098600fc0fc808111c2242c06681cf043900fe4a8800b07fa256c296874514322574358895712aa01ec17283cd034e0b04470875a8057034c00583fd018a08e44ad852d0e8a28644ae86b119ee2544040800f17c6333c635823306ea0b941e68b5506462e8c18e8d35197607ac0f08555176e23841ce802b11562b1c2c281fd010e1d3a015cbcd11ca0814072402787b2043a007c28f03d1002e3a28951015a03144a988ad001e084c00581290eb225543ad8837113e26ac0bc8951051e256c1e6874f12b2020402e8957007e000c02888e1006e011401582d91262036410883010592009c17a814b029205cc4ae885b047500fe085875b05221d3c4ac8951051e00fc4ad405d8eae0374065403f810214b4468841f007d00ae4ac80510835003e02e8951051e1d3c4ac89550016003c033895500ba003c005895116ee00aa033c95705560a1c10f882512b901764aa800b12a20a3c3eb89570252058a017c85f00d1002e4ad813b01f6256c4a881d1051e07b408c861f12aa0a4428f8081018a254c31c88ad00ba00bc39280cf00ce0aec160874f026a0b2c3ad8745132a24942e9832b066601341d283bb025a002c4de821082770f344a8413592a20e2c1c487348233187c4ad851f12a20204062895301f622b44ab874f051e074409181350e8a0f3400b875b04aa256c4a883cd12b203144a9863913e204643658644822f0c04406897081f7045c4ad81cb0a3e254404081ed079a0ea407d80a8822f256c4aa895103da0e241c58911005504464ae82f10f41043e43881d481a7051408780d281bb06840de40d393060262062c59912b5027606e80778e9e1d144ac807704de254a03bc11112b625643ad80c504c601dc4ac874506da2d5401d84a9067d01de4ac80d3018a0264088895b0eb61d1408b8955027601dc4ac836d05de130c4c240779a8a2dac3668cb919020aa46678b5100422a7c36e86c90c720c043a28c6b0eae1d64107809904621fb403b87f50ff6279c49486ef0baa1b543de86d90f921e4c2a48811013a20e437e40c5818a255209dc95912ba0f8c5af412185de130c227844881a70264088875b022e034c09d823112b232044ad8cb90e8a14f44ae8d4512aa04841b6836705ea2d5436682a9199e2d44635820f00422dac062880d10ee0df436e80768277254c4aa81218222256c3a2895906da1d6c1b381211302098c06240d392b21d6c0a3811112b6045c4ac874506da1d6c04c81e703ee05544e4812106ba04ec175895d0d462b74255815d0c7220dc10183fd104609dc164851b094a05440698189071e0ae41c888e706060f3c13184cb02da1fb20aac95906da1d6c1b38954828f2d740268954822f04444ad895904c22552088c959079a0464088874506da1d6c4f88031130a02641e6851f01020b7c1b682ef025a25741d88475059626544aa80c512160e0c3ca8a248223046404c8959079a08c4040851f0eb61d144f88925006200ec199815d12a618e423583fd02220ec423a808103ce0a3c5c840d387fa051c41180d28223020428f81e707660ee41cc8117022205dc0b88b30823302644ac83cd0462020428f81e705be0e941d9812d07720464180875b0ad605ec4aa411981320f34040851f05be0e9409681550eb60d9c4aa40d3825610b2062c0dd0132031425d8261031a1d3a062c0dd0132070c3ad80dd004202641188ae51136008c10781650e8a1d3c64082a906da2a9c170851b0c720e74667804d03ce0b7414584ab094a034c263869307fa208c0b684c31a8a34d4635823117460a7418e8b6b03ea20f467b85b103ce1fb456a83cf031e0d0c58780c50cde06dc1ec81d514f210c440c8b01136e32e2069c2dd094a0b84145836d009a2614485836305d61fb41eb83d5079e0464526834311ce06b432288850572031406941c392ba0f8c5af418d8e0a256c0ff831b0a3e25d41c4825a82f70f341b68081124a26140ae84c7094a2cc20b6c51b0042008c180816d15be04ec096842d025622142c888270a6a06320b2c0dd12a61d1413740dd813208c414780d183ce220204cc09912a9013e572889b009d02663a78959009a1d140e1874f12b205ec4ab816512ba130c051810f07fa158c44a853116ea07e44a886b101321f843ac89d50eb602742e9879f12b60b943de88e111b60f0406e409982ca25745ba80a307fa001c3588959051e1fb41c183010eb6294c07b88bd056203444be8885013227f20e1c74f12b205ec4ab816512ba130c051810f0ac622540fc8951079e1d6c3f68773019602742e983cd0f761e6c4ad417b83c20ac44a880070e9e25640e183010eb615ac0bd87ed051e19441e7895d0986052412881cd049e1b7c0418b8f013a2db2128c9590986032c51185430bf62b9c14241c383860434097899483871d3c4ac865112ba130c0038951051e0a0c0e180f70eb5093e4ac8251049e0a16237870101b90a0e4ac82ef06da0d820e1c1c30b862d92136c9590632294a116c9590e9d01de5d18323063a09f43668ccf19ee255c2d88bb90bb601dc1388097156a016c3f8866f045a2062131c7fd0705092e0ed89988443093455d41858fe2098a093c24b12a102c636983e10309005e0088017024d004e0588950801b004c00641f383da0a220e8c28f000e2e2a0e5c26d12a1) (q (ReplayFast.packedGroup 6 0x174c4d280c10f261f143e4879b0dc21c645a086d4818313743b987ba81530024054409d8f56254203cc00b0ffa1fb203bc95503ee1d3c4ac895109862574411856f0f5501464cb89948007000c4ac874e8007255404e8957000601dc4a880790015000e02889570016254405785ef0be21b44026875713c6260c21c80c1000624ec08b84a314ba1652060c0510da217c44ab895113c61d6c05482310e8a1d3c411809f013a11bc0f382c101821fdc01a80e905ba08941ea84a1094a04da060c09d013e0b0402886d10be2255c4a889e30eae260c3ad80a90e8a1d3c15a882303ce03044ab8253049a254407482dd07aa0f5c51940c1848e052c41487aa80a3027c04e846f0152255c0f3895112ba14f42618149054e030405785ef04861234129805112e209a40d483d7049501461608b6706220b0417780508183257404e80a912ae079c00580770e9e0bb43ad80f708e603cc3fe81a8813b02a44ab81e7018202a4118895712a2208c04e86d10fee082a04ec01b013903064ae853d134502764ab809d12a101de04f895100ee0b02054c00b01321b443d1409f92a2040c147861f13e9020e00580d3145a254406980a30fee020c4ab400196120002048c1e702f9023e3668aec808b333c0224087927a06d2041c1330532292c4a5402780160e0436681b7127a009a012cc6b0049019e2f7809880b31904005404981020b940398a7a808f155412087348073001c13f8038804b254405680091a8a002c3668ccf19ee001c0f6828f0cde01141ec8851127a20642188a7903aa1dec6ab8d59038a11a42338025090a21140708a8d1972020409183cd150a02a4033840300ae00c413c84e904f500260f683e300b225ec043851b12a2011c04180dd0092040c0828009121e2714095809f04ca01d406180c10aaa1f4c3a2404992aa01244a880ad051e2982024c049011e254405683e30a36020c02c897b010e0b0401b826901de038c048844d133222e2048c951015a0a3c21682170759023e043804d12a20f8c28d808301ba099403a80c50e9d01260638951015a0f8c00580870a36008422782e105de2adc3e680c904ca01d4024819f032a0a941e183c501222554261804d0242061c047814f10f21692024c95107c6113c02c8441003a0084064808712f6146c487812b04ca01d42aa800b05c20bbc55b87cd0942011c02483c910022554177844f004200741f184c30562061c2ee80d5029e18b2024c951015a0f8c22780590882007401080c9019a021c4bd851b121e04ac13280750aaa002c17082ef156e1f34250808301ba011c4aa84c3009a0ac40c3804906d6053c316815f04e9033619b8234819300741f1805912f6146c010890f12a20a3c05682170759031e1188951015a021c1f1851b0106037402c8047051e25ec04083cd05ca2bf4392809f8012041c0848485094205844b44059810e146c4a883e30e9e07b404180dd00b2255c29e816e810707b42ab8539029901664a8808701b203744a88231010e1d143a7875b00b225fc01880cf00ea020c035808681070ae417889850986255202cc1ed12a20a3c3a2875b010e08c428d87d300b2031c06182dd083e088a02ccccf010e0dd44a8874518d608cc3a78c810ec2002c366875b0fa60f3465c8b51079e027c05688df15aa03240f682590462016444d828f17c6146c5d18cf707c60eb406b80830bfa0334306874f0eae1d6c56c882f106e035410e813110ee1e9c114854301bd03365728169107a2b1c3378b01103203344288a8d01c2016c6a38823113e255418b80c481bb011c28d825d03722b0413240d98566155c29c83f6819f07b4147851b1722088c0a18174819b226c5f189550ff202aa064c08712a21d3c0568105006e0dcc02180d712aa031626180ed0189027e0058087013e2b443f380c900060dcc0668679094616a410e84c312a90336043874f01920dcc4ab81e70a7a05ba064c231013e17bc4a8861f010e1d3c3ad851b019e187c3a7875b010e237c30680c9019a08c44a8809f0eae1d644f38ad1105e1a1c043851b02622bc406c88ad132e1f4441b89550296044406240d992a21eac4aa40cf92ae082c0668a6f12a903363f280d481930a3c4a8409f8c3e254414780c912a2027c04340c994c21d3c4a8800b00f21d6c04380d50986255204fc1310372027c06489550986013415881ba818b1b4c39a40b7997203fa043c9590e9d01a60438037020a01a403c408780160c3c11640798eb608b43a78745008609a41b98037020a1f4c1e7826308e60d8c30f81b112a901a605788b880cf02041e680d880a326143a7400190a20002025ccd7027901160db81c70d9a250a01fccbb199e0702015c9571772001455a85b10efd002e00589590e9d005e5aa895307b6176c0c2400b92a2256c11c80810a5a1d141e682e511b6002c00b8079005607b4147800f13de04fc2aa82268057002c4a881d112b5002e11c895112b6002c025895703c216b2005c00b005607bc38981f903c2255a015c23912a21d144ad82e5079a1d6c00588db0a5a020414780ad00b227bc05b846f124a04b4255846b0d122612009c0970cdd002e11c800b12a21d144ad83cd05ca236c296808107fa28644ae86b1051e003c01589ef024e00fc2aa831f002500fe00583fd0472256c2968745143225743588951079a) (ReplayFast.packedGroup 6 0xc48b81670e8a31ac6408be305222e8c11f800516d6139c138883d158e19bc4ac82a916aa33dc0058375009e176c69a88e3037e2144012893d07b2002c0278d3516d6176c02b8091000600145f18ba3199e023c218805f006200343ce834110f20e5a04bc85f12f902561eb810081130244044402392b20c3c0118021025a046a012c93d0049009e004802680b3002402c4091801212f2043c0090131020e00480ea80fb002408f40798012286203bc00901a50176004805c80eb00240c040718012086a037c009019501b600481f880d300240fe4067801203c2031c00900c50196004823680b70024103405780122e52028c00901f9013e00486408097002448e404780120672022c0090e25010e004874c807f00240c9403d8012159a01dc0090f4500e60048650806b00245b740338012158a016c009025d00a60048128802f0024389401580121c3a009c0090a050046004810c801b1e04008400992a20034004800b12b607b400a400d8012002c4aa879912a100264a88231174608fc5b5801715ca07d441e8955001a33dc002828f118202b41588003001217842868be31a8a2d542ab8387158e1d143a78b0518d62564640875b048a0dd406e866f006a214401986cd199e048c49e80310025005e118851b047e2dac4aa800d174633dc00b85ef0bd22f8c00281ed051e00a4163883d0ab6155c56380091a8a1d3c4ac8c8104ae0dd406e874518d619bc3ad8995006a0b2c0918af11972011c0078045011e12a402d8b55049200c200bc74f051e2554118851b001a256400b83f107de102c5788734802f005c4ac8039007a15442ab800d12aa00244ae8823051e07b4118851b16261eb403d874500ca02cc06e88ad0286203403c875b019e23841048035051601d452a80d108262e1439a870305d618cc0ad86930059005e01c803d0e8a20346408959055231ac11880030aae03744aa80b306ea1eac5db8957001235145f1823f16d600345d18cf700f21d6c06787d30052020401d883d19722d5400b8ac70bb621442c185a1041a021c09c80e100b500f601c800303da255405688d2807300e44ac874e807302544aa40338b0a160c0224031816e256a00ac28f0ab60fa400a4025836a00fa00ac23101022a140cc400f92b2320400740118356012a007cc6b119900363a7800d001e333c65c89511a6a08c45d1895919020dd40088959012a2552008c00300122f8c6a2895516d608fc0028745016631ac154803916aa0c8c2ed82710366238c03e82450626214454681d2801b003c4ad895d00122554006826112b21d3a006c00912a2156c0bf800d0161003e0078003007a004413089548023003c00183e90b3a04ac17284950856146c2f18951079a0204019801500220c54018834702ae029a00ac00f00060fa42ce812b05ca1254215851b0bc625441e68081006611d402b8159004a0054038402592a20f34040800f00060fa42ce812b08ea015c01e895905ca146c2f184950572126c36382f500060fa401982310a3625443e6873d147e0b440488956801f25440278081001e00944748474804b08c45d1895103da21bc5aa8323063a2f8c002804316d609c41c3883d158e1d14635858505ca0f340e8851b006634d44c483810e9e32042ed82450049013e056895080872544040800f0a360fa412f806d0712180a01ec95102262544118803d010200cc1c4838b014100f64a88081006607c401e8a1308e900f6089895080670a3c4a8402b86f2010c1ea8564802f0a445d180168027206402d40038056004c001809f12a208c413f82990266146c3a28955007611b4254877d0346270416082e1152210943a7815700662562015ccf70026000c69a800b12a203ac04c80d312ba1b442f7823101462b540418ae51746255c5dc80f90102226c2d884cf197205a43f88b0f12aa2dac5c08695032e1d14667877f18d61b3413940278016333c36682148027000c69a809f001625445aa823917461d146358233007a0e04009895d00120264033820115ca2b544ab8bb91136026c03784fd0b6216143bf858319ee1d3c6408851010e24f436683d903f610c4667881880271d3c00180eb001235144a982390a362dac4aa809f007a0e044a8874518d608cc5d18b5506460c7469a800b12b2320405c8005051e07b4059827119ee20f40098851004e0b0455386cd05c2333c2ed809711c619bc015804512520f640ea8a79086220645808cb901022a1423a805112a208e45d1800b0bb60c8c002827111c600ac3e6887915aa013a028c3cd0761009e3a2895912a2027c01e846f006e009c3a28c6b1902004c428800516d608e45aa800b12a2098c56a804e804f1f4c03489508027254c3a28951002600dc11c8ba316aa0c8c18e8b6b000a09c441e80eb19ee027c01e895908de31ac11980b9190200246a283810016333c36685db012e19bc043893d1032016c0708a8d19720f3417280690685004e4a9823917462d54191831d16d60014138883d01d633dc04f89510e8a31ac119803d0172320400180091a8a34d45538ccf0bb6004c013403d8e9e08e4001805101d625444aa8959016600f2028c23912a22574004809901a61b4410087f712ae07cc589400392aa01dc3a789590006002c04e8639115a1d6c054895d10460144352856f0be219ec461804d1252))) (q (ReplayFast.packedGroup 5 0xec366889b02d225746a38d35107a15e4563866f00d232e435b80ab000100164ac875b000a017400d876b002a242c4aa401b800a01744ac801b002b254400b836f06da0dc41b9800703c20a3c03d8b6508de14c42948523002a014415085430cb6257200dc017000a1d143ad8025059225644a8801712ba0784147800700f6239c3e987d5006e1d7c5b282670a6209aa002cad512a2005c4ac83fd00f200a400e80070eb61d144ae875f0036020465c889300161b3403d8d35039a32041548c6b0eae0dd46678ba3000a139c18e801f0ffa1dac05e80c319ee2b6418081171216274c57c806915ca01541338b69047a19bc41e86070cc1007e4a8801712b2257416487450eb6239c3e9803703920bc403582b8803b005c4a8807b0ebe257400381e1051e0dcc1b8836f08de2d940ef81c904ce04c4294814105ea0d241a585430a82169c0738461015a164200dc01712a2001c0f0828f0dbe29ec34f803706e61dac3e9401792a2006c003828f12ae01b400e895b0016020429680a503de005c449401d8036255c021813100da012c01f805d12ba00f41fe84510a6210b200dc74f12b2006c2378955009a25444ac8957009601bc4ae82c90189006e4a880ad11bd00664a883d30a520a4a001c00312a9004e4a883cd0049000e0018957006601b403b80448023254414a81d7022a0882004c47f011a00240d2400392a2004c0f7829100060ad400f895b01020f34010895d096a052400c8013002200b43a8401992b212cc187804d003a006400d803702d604140208053005617d4371826906e600bc2a583d7162207740ed8961093e126431782ff0c9500764a88959009a25742598149096a0a440408799056a00cc0f7801d033617e41fa826d05e20474076818b07ae149429b80b50456231a010c951003e256c1e68013002200b40118750803f004c0018011005a09844ac8750803b25440a482b5006607bc0cd8a6d00ea022c03e82b88027004c4ac874e802700740a4800304c2256c009801f004200e4155826112b601c42fd81e303ca0762010c003104224cc298819080272544001826112b602040098087015e17bc2fa8084803b00e44ae40138042000c25a8149003a01944a88821136a004c1fe83cd00b6256a010c95d0105004e4a889b502a60ff402d80130a62011c1d28159025a10fa00ec021003a0b8406d402592aa008e011895112b20034012864c804700344a88959009a1934130895b11b6008c0f08951061e125403985f90976193415a804d052201242d6818b052a022424282c100fe03d41da80310306025a018c951124e295c05f8094804b0b945dd400d92a2) (q (ReplayFast.packedGroup 3 0x5c4a8800300f600043a78959097212b43ad800703c20a3c24a847d0e8a120423d8019045e0a0436f80bd0176024c52381250c0500164a88017000e0204000875b03c20a3c3a7874512b20f342968a970b5a1b7c1728ba7049a0a2c47086a314f61294208800500262572002c9c9097e0182000c74f0eb61d643a280010eae018c002895d12b200d400a821d12aa005c4a88959130a0bbc15681e1009a242c0a4800900ce0d8c1268253006e03bc1eb800b93321f4a002c01712a2000c326800d12a9000600b895112b232043a282a918d60dd46678003000e2e8c5f18005035e17a410c825900162b9467b8ad50072) (ReplayFast.packedGroup 2 0xeb6000c5f18001000a32e4003874f0e8a00243a789590002130c4aa400992ba35140258955047e09f4563800f00b234d400b895112b201ec26384b1001232041548cf7004d002600b89511aae35645538465006e0dcc008800a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008840800000040001000000000000020044020000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008840800000040001000000000000020044020000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008840800000040001000000000000020044020000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 86, 90, 101, 156, 174, 203, 210, 215, 219, 235, 250] 0x400080008840800000040001000000000000020044020000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
