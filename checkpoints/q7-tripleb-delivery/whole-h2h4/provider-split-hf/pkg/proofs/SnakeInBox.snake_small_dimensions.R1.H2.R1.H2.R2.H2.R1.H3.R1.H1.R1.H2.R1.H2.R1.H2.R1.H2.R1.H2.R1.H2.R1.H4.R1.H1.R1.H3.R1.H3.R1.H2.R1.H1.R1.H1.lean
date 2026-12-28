import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xda1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344668c9)) (.fork (leaf 0x102175) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5a034)) (.fork (leaf 0x17a2b45582d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xde1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca1d432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xde19c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0x1021c434831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x6b056)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xde1a433827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2e45a895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x112a23) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x102159) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a839)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x104a07) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xe618c29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a2540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1b432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436869) (leaf 0x124818))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x10a177) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62cc49833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5602c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1a433863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10e1d9)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622a452889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433847) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x112a23)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722a453889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1121ef)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10d1c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043e879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0x1021c436851) (leaf 0x124898))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10f1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5702e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58447842bb81ba0aea179c78d0f222d62178cf7f089a3e020cccfdb03323f72177cbbd07350bae07e80ff0e890ba634c8be30d350b9637b817a85c7073c11d41a183422cfa170c8551681038e071810d02fd0b4e3338be30cc90b06073817e857f2cf43a38bed0e890af64e38b468577050c0bf429385262d1a15ccb4505722ec418742b986262d1215bc3c516890ad644788f285670b2c162817885632cf42d1878f0e9d04d64b5813512e10a9e0908436854b1e943d5828e848b09145d2823e8337066c59f42a387d20a8628684dc853f144457c8b42851f25e4147429b936626b45ac4299875e0e5414ac33d067e05e2149c28712920a3e4be817e81172d0c286808b03f90a36286850f10210a2e57384e48513244448a817a850f2d1c4a2814312910a1637b850d16850a0e18c831f02f90a067fe900c83f707ec71b427f83f638d213ec1fb1c6509ee0fd8e3084f307ec71741b383663512138c1b31a85098e0d98d4084b706cc69f4259836634f2092c1251a6d095e0928d34846f0494699422f824a34c2115c1251a5d077e0ef8d18844f077c68b422183be345210fc1df1a2508760ef8d108437002c684421983d632da10bc1eb196908560f58cb2842707ac658420f83ba32520f1c1e31909082e0f18c8283cb079463b41ed83ca31d20dccc6703da06e462c420983da3152103cb3b0df9081659b86ec84031e2c370874c83ff1ad435b8b5880af015c02980550d3221bc59f41fb9c56000471641f79a361ba468e41f59032206c40e881f02fe24144848b58832f065c59f41f3991a323c0f3c5f3168107863048b4883bf34340c68d0e824b34ac696812382461be40928b428247048c59f41bb9a362e3468e41b59a8e35240a5c14b02ae2cf43908b3e836734e40c88d3a835333ec67c8b8719a1036e06d8ce48017002c67a8ce5035e002c0f481eb19ea06a46538cb71992002c0f581dd19ea06a467b8cdd19be33446628cb503e632920d7ccbb170632f20d4cce5193a2ddc64f400b83ea06cc0f58cb903d232ac0f38c9b03c6322c0f081af036a06ec0ef81a90016402c8048c1a8017002c61441a9835230da0efc1df188106ee0dd8c4e836b06d462f41af835e31ba0f0c1e118f906ce0f581e903ba078c0f28ccd199e32f465b8ca71952327c64b8c8518ee07dc0dc81b318ae31646298c47011a31120fbcc670d02318a0fac1eb03d207746708ce319a207bc6648cb7195207ce64a8c8d16ea323a0f7ccd119762df465e41ed83da310c0c08c4483db06cc62341eb995a063c65741e983ba079c64c41dd83d207ac0ee81b9036631a46358c6318ae31646298c47011231120f5c1e518f107a60f18c8683cf079c0f281e118f5079e0f18c8883cb31c40018c7283c731fc0c58c8083c306bc0ee8c6c835f06d40d78c5c836b06ec0da8c4c8377077c0dd8c3e83bf077c0f09009200e30620f0c00b184d077e0d48c3483bb06bc0dc8c5a835f06d40d78c4a836b06ec0da8c3c837706ec0ee9007200a305a0eec00b184906ee0d48c32837306bc0d98c48835f06d40d78c3a836b06d40dc9005200630520dcc00b184506d60d48c30836706bc61c81b3036a40047ff8c10836b002c60f41b3835230b20d7c1af0366400c8008c128367002c61041af985e06a659c8c2a80172cd460e400980122f3400541a580122f2c005419980122f24005419580122f1c005419380122efc005400780122eac0054005800a2da40034191800a2d9c003418f800a2d940034003800a2d8c003400180022d84001418d80022d7c001418b80022d74001418180022d6c001417f96762cdc5aa417d96722cd45a9417b966e2cec5a84179966a2ce45a741779656002a0bacb27001505c6592800a82df2a3c005416b93c2002a0b4c8bb000d058e45c800682c322dc003414d916a001a0a1c8b3000d04e64588006826f22bc0034135915a001a099c8ab000d04c64548006825f221c001412d910a000a095c883000504a643f8002824f21f400141158e2a001a089c713000d04463888006821f1c3c003410d8e1a001a084c70b000d0416384800682071c1c00340ff8e0a001a07ec703000d03ee366800281f31b2400140f78d86000a076c61b000d039e30c800681c7185c00340dd8c2a001a06cc613000d034e3088006819f183400340cd8c16001a065c5d9000503262eb8002818f175400140a38ba6000a050c5cf000d027e2e68006813b172c003409b8b92001a04cc5c7000d025e2e28006812b170c00340938b82001a048c5bf000d023e2de8006811b162400140898b0e000a043c0070b0a0012041c0070b060012040c0070b02001203fc0070afe001203ec0070afa001203bc0070af6001203ac0030aee0002039c0030ae60002038c0030ae20002037c0030ade0002036c0030ada0002035c0090ad6002a034c0090ad2002a033c55f00110196293800880c7147c00440618962002202fc3cf0011017615f8004809b0a2c000404b85120002023c27d001101060998004807f03fc000403d81320012015c073000100a60388000804f0194002402580c60012011c0610009008602f8004803f00ac000401d8052000200dc025000100660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x44444195832a2a5222eca091695001600288bc88b706942ad4459831e187222ac94b168d114e4b98b48886b25b45a44433928e2d1a103c123040d10c60008290885f25245a3442d8006174220ac41516950f560c681008327064c1ea419183221c5a03cc18b00f110ae0c0802c833b067459f42c3800a0b0a20ec41d1695104e2098b4a883310645a54417882e2d2a20dc41b169510960ca84b28313062459e418383062cf20c2c1851679061e0c38b3c88470634369420384062d0a186c30d168910865068b4a883f1d2c59e44118e9a2cf2207c747167910365078b4a881706945944315862a2d12185c30b168910264b88b48880b25ac5a4440180122cca1ffc7f916810fae5028b4a8443137c5a642158316177a102c0090ac5079659e8b4b021603f407b8204835f2cf438f8a730e95011602285ab167902b611080ad1a0633e43578cfa815b0fac10a8ce5035e085467283eb015a079466b8cbf042607840f9820b03da0df41048c5116da314a0d7ccd119aa06bc0f240ad997602b465e401d9dde007477842d785ae0b7c0bc43fb817e02ec0bc43f9908e17c433543f7876a26c41cb43178b4a0c5a1facd7f0f2636021bec37d18c9085610a8cec86730ce47e843ed86723f3a1f5c21519dd07ce0f98c9083c3078465043e3968e226c4e4894487c31e0459f43d3968220743fe43d19f56128c7d643cf893a12445ab43cd968e0ed444d894c86433a6c1908e9c879737544108dd687933bbc4bf8ef0878f2cfc43685b10f110ef63d081c702fe00140be43bb9c2209ac70743b99bc637946ea8dd71b922e9c6e043b790162d0a1d5c39316f60e721d4c121087d0e9e0608547048d067e0cf8b3e87430e645da8392872325ec4bb8b58871f245c150c2a11699050624d814108d50e1e46383858b3a23ca1bfc7250e5605ea135c26b10ea2d0a197c24d0479086e126823d042f07640eb8178841f0f141e381ef8c0e1a620f5c097013e23c20f4c7390e7605ea0efc1810b21077639a872f02f506ee5a0880117d21ff20d9c6df0ff1049648e891902f5036e74d832f1d39002e0dd837f036604940f18d2903be085c107800b03ba07a40f58d0919f2342c65d81ef01b632f467d863f191d036e64a8ca901b632f467d8673193d036e65b8ca5196a332c66e80db19e1083e1078cc5043606a466c4217843606a410b8cdd19e6002c685437f836a354a0ddcd671aca0dfc6aa81bb1aad0dfe0f18d2504ae09c4113c1b51aa1078e113837f042a33cc0f1821719bd0dfe683821519da33946828cfb171233e210ac1e319b633640f781e5837233020f1c1b9041e331a0dcc21506fe0e140f181e506fa06e21c2c1f319250dfe0f08ca286fb2d141be8c630b6e31821becb3f18c6016c63040079c3a001c70f43799cae001472c4377968a399416e8e6686eb3ca418f8f2a86e73e8453a8fa286732d347e683391f950dc67f681a51fdd08667fa80091fed085e1078ccb043207840f48ca6841f085c1b881f3041d0dc60f08ca486df2d1472582af1c9107f60fe8b4286db1b9c3fc41e1993a078464f436b969604dc0988a0486d323d447d85a3026205fa1b3c9c5137e2d621b2c33909cd0d8e3ff8b4086c3187c310817a86bf29ac52d435d9efe113c7c0435b9682040c07e87fa86a72cfc3c18353014205fa1accb4b14162ffc506435792862d1a1aac7f7168107260e48b5686a72cfc09780ff0f050d4659f886f0dee04ba1a7ca5717e2297a19cc4f506722d2a1a6c4e316990d2e4368698869327ac4f6817a868f1d2459e4109967e03f4084878086732b945a042eb8d3a0bac189c6a902fd0c3e06083c5072d0bfe224844b02f902be05780b302f10bf6238847b16ad0be6481890d02fd0bae34e80cf0d310b8611e82471752210215fc945168d0aee5038b4a856b1e6c5ac412f8efe2cfa094c26d024f04f412240c988822e4421d40278f5e1eac5ac401f8f0e2f543c2401d931e26240bf401b803e006c00e80270571031e4b78b48806b0c3c5a240339b0a366a018c88f129500be44a817e804b25d45ef896e803b00c459e8033005e00d4001818114e60b8400e80c90e3e0c0200ec01d005e00c400f8033004e009401a80030036060419c812f167a29cc17082fd05d62d0c15e8b4905fe0be4303819b10ea2054063817b11820ad45a340c9863e2cf453982bd05f20aec17082bf1692049c094817b0c060324189897282531b6c5a0412796920aec09488c111e6222c093817f019a25ca188c94d168d04be59e82e1057a0be459e8a7305760c7c5a18b3f1692181c5a284a106220abc4b980c9025205ec39287470db62d02094c129025e23ca0d0c97517c225ca0cdcb3f03422e440cd42fd85fa2cf2069c0cd01a61a7a1a2cfb5032a3eda1a1cba104790ce600e801b004a0ce219dc26505c50ce659f812104ca068219bc17f066b22544a6433387b22d2a198cebf1da90cae79b81931e710c8e7eb8322864f20545a14313862617840bf419983323f82191c1991fbd0c7e4ee8b48860b0c1434f43179096188c3344313826204cc478430597aa1a820edcb4303b60c145a04303967a212c181430590362052181c72906032cf43a481090e8d0bfe59e87250daa1d1a15dc0dd05750bf6088810d0e890aee15d817e85d70bac59e42f9857a0b8416942bb8576)) (q (ReplayFast.packedGroup 6 0x15622b2c6a317be1a722b1cb3d0dc212ac40d8111168610440a5833a8ac3207c234455f94d6157644d855b91e6026c47d4337968e0a4c14785ef066d0cd65a38b43076e11a437a881d02fe0a3c19a455996922d0c30385348aaf1684354866c8aab0a3c0bf889508a915462a882928aa71a9c2fe869e8a5f073c2978b42805f2d1c2f889c71692073c5a186070d3e1aa429a8af906ca00bc2a8c35b03b5153623b81408a7f2d1c44d8ae3057d14f62d28a7b11e514ee3018214891f123c2354061938e16940304531968e17c4296885d050e19ac23c83ff0d52038a030c5f110aa199a02fcb45016e0eac1ca805f0a220ecc5a380611682124c1e2831f169a2d241508b430c0e083c34f809116920a7c1468531081114e638f8737065e2cf2030cb47078a0f0c18f80b7169a2d240e78b411686181c107869f012214d457c8365091600bc0ed86f502462cfc02d85370942019421b82ab042e054c069819d00c22d5a017cb47051e00ba29bc4a11692032421f82af0246114c0ed828e8a6b2d0c5a484090a6211a2069c24b04be0912017c2930622034c017453190360a3a297c6f503b514b65738b468a53027c04d866881b30ffc06c836287c71a9c2f5866a816b2d1c57183e2816302c405a81788a3305ec29481de8313073c28c4183967a060c5c581888a57166c0ef45298e621cb40bd43dd8b3a077a1edc3dd07b605e21f9c3f31699149e2f686a70cd514965a5840d0842225c372817e829b10840a682ba8a471b942384521908a1ca442040ed968e17bc23c80ed085d146605b85188a3f00dc05a813f0855147642081cf10d62d0a28dc1d503a605e21f8c3f107de05e228cc265049a04f412345178c660852288c9c9168d143e5a389b1057d142e7648ede899f3a8475b4007800e3a2a260ce771d150dde73b8e9084f309e41bb44bd9bb637ba25dcddb1be912e61b88dc4877b36bc6e243bb9b5e372a12cc2591b3506d60da8d7486f3356c6ba436f836a35ba10fcd5b1add082610483bb1d45082600383791d19001e1b78209043e001c720436f86de39e2104c3bd0412130470343bd86fa12f46f8437d86e612ec6ee437386e212e46e3437186e20df46d8437184b20dcc6ce4259845609646c3422b836a08ac6b841b5843a06d46ae402d801e00340c08053056600b21a2c799037e0ef20d2c857034a271453f8ae116510ce659186fe837306e426741ed837233a40f683711a0108760dc821d068a33aa13fc27f0671131613f84c48987130c26245079efa3e42280cf7b1f2113fe7be8f8e89fb3dec7c744fb9ea63da227ccf531ecd13de78a827a89eb3bb478144f39dd63c0a278ceed1e0113b67758f0089d33afc76b44e79d823b52272ce971d59138e74c8eac89c33a6475744df84b63a0a0fdcdfb03f513766fe81fa89b7374c6f344d99ba2379a26bcdd31bd1134e6d28dba83e707cc6c944d183e63642005cd91001635ea267cce9043906e626781b91985133e65f8cd684333f9410c44cb9fc60862138cfe51fd1095e7f18fe8815b02b46bc4227815a35da0f9c0ad001635f20f1c1f31abd02b6265822704e2095c05681e31a4d132e0f98d62899307cc6b042199fce08620cccfd903310ce67e48338898b3f1c19c43ed9f860fb213fcf9f04fd130e7ce827e84fb3e6c13e43759f3209f213dcf2704f5098e792826286573c8c19583751e610cae1958f3e87773a241bcc36f1ce9096e723825a846f391411b422f9c8608ba1bbce3f043d0dbe003837706f238f41b78e4c86f30de472d437786ee39a20fdce0d03f5084e70582128417382410542799c0a0822003c4c104f2001c70183bb1c25001e0038e20898337b425ecdd90977370c25ccdad06fb36641b9cd8304b335b4115c1b51ab1087667f81ec836b0dc40da82590456347c67e821c836b06d46a5437199ce0d1665f8cd283c3314c0f0428198a2078210cc28104320dc47f9421984323fea140c281068a0dc47f8434584323fe213fc27f1f660dcc7d4427f868a3ef213ec27d1f620dcc7d3427d868a3eea13dc27b06ea3cd213dc32b1e85098e13183751e65098e1958f4084b7096c131836f1ca9098e1bc8e6284b70ddc7384237846e096c1b78e5284b70de4730423786ee39ba117c22f046e0dbc728423786f2397a117c3771cd9087e10f822f06de393a117c3791cb9087e1bb8e6a83f707ec10f83bb1c35087e0038e28842709fc10983bb1c31084e0038e26841709f410583bb1c2d082e0038e24841309ec10483bb1c2908260038e2283e707cc13180ad1a4608da0f9c1b51a9d07b60f6825b045e087c69041ed836a35320f0c21303c207cc10581ed04120df225bc6eb16810ad64bd8977056a0a3a08dc8c311920adc1c94101831a054408d8100896b052419744b3831a0f7408381008523000414b83db052112c60c6814f023a04020edc1cf03b508061008b3c85470a8c5a6449999f61abc67c4009893200241e1853d0ac512be3348bd90cdd12b611e8b99048112ae5a0880117b61ffa254cb4d09ca2ef427044a7969a139c5d284e0826b04d45a444a58f062cfa24fc789167d125e2728b4c892713745a6448b89ce2d32241c813168511ee4078b4288f31ff45a044718ff62d02237c801168111a64088b4288cf20345a144658f0a2cfa231c787167d11863a78b3c88bf) (q (ReplayFast.packedGroup 6 0x8dc7bb8e7f1ec63a4c7a88ea90b1e098a0b8c531167a0cbc0a28179031605c459f808f012616bc47a88f9144a223c2c8846282e305c4512855b11ea223c15082e5168505c659f8b4102ee2d1c03e84a501321e7c47a8171056a17c4217406396920ac41568b45016e0e641d78511168e0ecc1d284930442018c5a6829f0ada0a843038b428b27207c5ac4591850a05ea2c7cebd1e223b442c6cee71df9162e4ab842e8b13028404a849e80f701ec03c45819dfa3c422bdcd1d0216346a1a9c07f00ee02541a942ad856200bc5a48b4d016e073c5a18361168a0e642b483a5076614441d58b47063e0f143038579089e23d42c083c5063e2d245a681cf1686181c2bc844f11f222741e18569016e157c2988b4b167a15ec20282ad0a3e085a2c0cb3f0b621a6c04e853794562894252451f80aa147a156c2ad0861113e04b808f0d350d8605b83af072a0b44166821685632d041b082b1092608845a48b4d053e02dc5a283990a2214b419b8b3f0542159a1b0c2b1044202dc5a283990a222d1c5a48b4d095a094c1268b41167a14b419b8a730ac50ac605b8b4507320ebc2888b49169a15a45a083ab05620c7c2278b3e85c70a3c20441ff84ce0b8a017c0b7005e0ebc1cc8b44805f00bc5a040cb881e0264208402f969202dc017853703fe2d141cc851101960c7c1c982db05aa1a145a68493053e08842968b470146124c5a68b47053e276c4ea82a116860edc2348819103e160459f86f70ab6223c1b040cb816e2d141cc8b4707660e9428881ff092608840318b49169a0a7c29b856d1692181c1508b42814712b4129824d0b0a2cf40c580cb014605e41ff814f0dd20cec1ea8123076d06be0d7858797ce0d1a172cb3f0132165c172849e8b0b094c1268b3d0b4629cc298855b0142223c1bf83468adb157c5a58b49080a10244bd8585167e14e42b6858700ce099c13083b716ae048c15783cf088a10f22c3c2410aee094c59e85a314e61e3c1a3456d967e16c42b6869a8b0b12b4129824d167a168c5398531014215e41a3826d029608ea2c1cf630aff3ddc7c541ff96922d340e78b430c0e2d1c5a681cf0a6e02dc5a283990a220e941d9856907560f141e181fe85f7130c1ba819907da095c19184ca83ff0c7c2bc8b431692157c5a58531167a15ec204840512f607fc5a1857b076e048c5a6813d01a60bec15784a10a0615fa17dcb4d091613ac17d41ff967e16c40ff8a83080116065328a6f16b115fe21e857d888a2d5a2bdc579169a2be45768af7091607fc27585b105f62cfa2bcc095013e1a6a17dc4a1027a034c5ab81ab088a120406482fb084907fe34d809711ea29940ff4571849a04a229bc537168915ae0e78b430ace2f842974559903a05fa2a8c81d08b114de05b83990a222d245a68b470a6e113c18f839305b60b5410b8221095a14b4129824d0ad60cda29bc0b7073214445a48b4d167e0ac42498221053e14b419b82a10acd113e5a380b707320ecc1d2851116922d342a8824d031204f411e8b4301a6091413785590c0e2be4245853706ca019419b8b5703b6113c22280fd1696226c53583ea8aa32d1c05b83990a222d245a68b3d14e615c40e78b43168e2d242ac860715f20d9425083370aa2076c0918437055e114c2d2893711e515c611084ad0a5a094c2b183368ad30b6c16a821687330e645db83948a771c6438e817a8a6b36cc6e445318b4629cc294c8f517f623da206c5e9042905a60b4845285832d243038409026a0b0434f435b8bde253a02fc6e107fd00be02f802f16890ac60e78b43168e0d6c0e782b116850d6e2b38337051e2f6c22a889502fe0cd640e85ff08d10ac657c8be106ca14bc19b41f18b4223d4294809f17ae19b2017c2db05aa00bc5db80b707322d0428880b705b62d3416a821716920cd42b481f104da12b411d8253049a2cf4539814b0ae907c62888b4d042e2cfc29c8569044214b424985b10ade0a845a3829f042e2d0c30383b708d20a140f885f50fda1fa4158832f049a0514120817901c201e20f8cb470a7615c415f402f96822d1c4e38b4d042e08845a4852d0be210345a389c70be214fc5a58061167a2d245a6821709260a7c11085790182030c0bc8531028a041c12181f1168e2d242f8802f17be155c5a385f1169a0d6c0e78b430aa214b4245829f08d2207440d855486b72d1c2f88b4d0926088414f852d0a620a4c121835b04ca0eda017cb47138e2d340178b47169a2d242498221053e14c412182651686181c34f86a90a6907c61ea8b3f03e2159a2bcc221168e271c29884ad167e0a842b3440d866e1684354866c821f0aec087840c8aef08ec5cb82408aeb168c47a857381420d1a2b8c88f02f515be2cb81de8adb2cfc2d88097013a027c25288f515022a0c0ffca6f03fd15a6110852d168e2d34249829f066e15a42568253049a15ae59e8a730ac515a659f82a10acf2d0c37a881b0905158608a810509050cd6110852d0a2202dc5a38b4d16920cd42568253049a2cf45398563066e168c47a8095013e159219ac511016e2d245a68493053e2cfc29c83350b62159c4ed89d517be1a8c04b809d0d6a027c25288f5150229bc1508b590ac22d0a2b3cb3f0b621a6430382a116850cd659f82210a5a14445a48b4d09260a7c2b38bdf05420cd22b3cb4716922d34249829f0542) (ReplayFast.packedGroup 6 0x2fd41aa40f585ba2d12078c2b101e203d417f4649968636fc1e58dc91bbd191659e85a50c89160e34685828ba317445a34463967e1e2c37a84628c3b2d0c2ed85850581170e4938605042911ce23985c2877337941dc8dbf1b9118661218b790475182605e842a88a311445ab41c59baa19a46eb41c1838207145ab410b82161ba459e45cf8d1a3d8a283c5ed02fd12de5a584b707d513e643583b689ef211c2f8866680632d1c4d88030891f228c21b446d914611021e8c26b090500165098004862709d40cb410b821612dc5a5416191f6156c0b0817e83a318740e88b42838f11b424741bf9afe36040df81c702f90bee353831285cb2cf43738a6d081d016e02d8b44855f0abc5a24281968e173c219426385023de4283864905f507de140861907a23a54270833109da13dc27c82e51ec63d441318f111dfa3b9c7688ebd0c123aaa0f1c1f71ad62cfc59e8d57035a078c6b98d888d3b0a04172469785020bea34ac61909ed0cae30c832a899307dc2644279856a09e2117c2b5045d08de15a823689bf0ad426f422783ee089a0f0c1f703c506d60f081f7036902b60fb80ac800f07840fb82b5000d12e60fb81e109710dce0fb81e106e508260f081f7056a082475b436f83c207dc1b7437d83c207dc1be8dee84b307dc0f08258845707dc0f0822a843b07dc0f0821c835307dc0f081a886e307dc0f083711b95134e0f984d289870a04261427f850209fa262c281098909f6140827c86eb0a041ba44fb87a213ea349c3d109f11a4630c826284f7186478b827a8d1f0f447a7468d87a23d42344c6290c5a05ea342c89d168d197e423865e8d07053c0a981788c43048410141df8c421cd40ef46818c421cd4295467f82b605740bc4679877236a46d9467594c629a45ac467380fe16c417546699056209c0bf46638636064c5ab465f90da1ccc420465788662fec21745d1936a1742166c2cd05a205e2329c145065d194667d86af19f1193665d86271979127e59f886d093d192e5a4897d019e1022324cf8d1ed63dca323cb3d0b32191642a840e863b07840fb822b006609641fa8d6a86370c6c18e8b568b730a0c15483148b5b16e45a445958b5a16540ef46439d0e2d147548eab0c830c84747863f9ce639ea31ccea51d4e0c8473984c08c2f0a047bc85bf0a0e13141ba819907da0c8c30b461f88ce2fd41db461d8f7a2d0230ac39d07320b54058405780ae10aa268c893057507ce0fb84d10c3a35a430d861503e5187611381f28c3706b46aa43d19e8a0fcc7a341f79a360f4468d8d1d0c3607dc5a0461b82162cf21e8cb4b096e3472140c3d1168907860f085a905010ad615a8b468c333c6c4e78f188c2f3fac10c461583c602b22aac555168d180631a86010429184e05481470bc518460a4860f892a11aa306c6390b660f7215cc2f90571182e1fa8d5688a7094c03183fe8267051c2ee404982660584229401b8092006c2154143828604c422946099d0e3a3a2fdca21143e05fa2fcc15502ae295a2b8c0a90ae117de0bd81dd0c7216cc0ef45f58c6a18e40bd40a381462d1a2f9c161026610d20d7cb3d0f1e1c7c0d7457b936215ea19ac3351685178e02985dc8bc32be424545df967a05ec1bf86db0195177601b842a8127024c04e869a811b1b6c2074089811a022434c45db8d3e024434c4169826e05a2292cb4b02fe149444b816311f5176635485a10aae175e5eb86688bab1aac3568b588ba72d1c44e85d18be20afa2e7cbd90621148e5a0881b0a45173653a88f4827323d409c88f28b9716a42d2842b0b93051c59e45c7967e015459f84a10242054c0cb410d87fe043423c405f9682215402f4431855610c21f0c03b08550ba630382e88207040c1f045c58d661ac45ac409b813623ea192c32502f9170e2368b568b831e2c0bf45bf85e23e2a0f6cf731f0d06de6bf81b71b0106e65a0881d0bde2d042388be708f106a60dc81a903d9018e1268063168116f673d8e8e887f35fc3d48d80835b35fc0d68d80804b00945a4443b88762ec421f45738b4615cc29845bb967a1b843d484108b7325f42fe84088b0f3d7c7b9441f8b0e107a2d5cd7f0f4236022cbcdab1b65164e59f8b430dea118c08883268b232cfc5a186f509060444231458f806e060a2c5c26d047d05d61bf81748b0b11a408183b686730c4406e82be840f081c19c86ee8afb098413982b08af722742ad456d8af214c22afc2db05aa05e20e6c1cb039a05e229bc24d027a08fa017cb41103600ba288c24d047d0d8e6bf87991b010b967b582f109fa3ddc7c582fa856b38e444e8e3a8563111c2be42ad888e05de128824b16ad05d636a842282e320642c940a3912a23ec0b0831081372f4c47c40638dce2cf2017cb4104a609341b186e11679002e5a680b71d662d2476c802f05620ab42498221053e2d141cc83af168e3b0c2888063063e0e4c16c82db05aa3e4c5a0852d00162d045a384ad014616142f4858b0819002e59f853902e235a45a6855f169636a45a08f5707a205dc78d83c91ce6124c14f8fd500fe3f047a28d971e0a37ac48680a1012a026c7438e9b0a6e156c7b5889d05420bc471c8b431b7e0f2c005817503ea2f7c234400b9b02002c26984d91c020d1c0fd857b09be089c2728d8d066236842768db709ee373427c8de309fa37dc17d82131f16)))) (q (q (ReplayFast.packedGroup 6 0xc763b4864d06391a763b8869c8d2f1dc434b44cf8ede133a274c76f09d10cc63b78330836b19340da40078c9a1da400344b98c9a1da425c43738c9a1da41b9436f8c9a0dba1bec64d0ed20df212cc64d0ed20962115c64d045506a632681a880671da401943718ed219341b844d38ed2134a0f9c76903e636946de41998ee20662191c77106451e5e3b78eba8f2b1da46d047918ed2367a390c76f1d7914fe4e3853e837706ec390478d883a109c2454789969a122c5d182208f0f188c17d86708f0b043414940e3850e038a3c1c3c501820e4a2acc81b0ab100b601d802c8f03041c1ea472188f212ac29687208eff00ec39f43ff82160ffa3bec3fb07251dee58f8631108108263b4876f0c9a3a1c10444b78216117460584b68ef30ef425dc4bb0415148643587b50a411dce2d1817e8ee33f4c28a8fd48edf2d1c7588b49122e3aca1dccdcf077119be0918515087508463358bd10cdd07ae41082111685027e0f5809f180223e2071c3ff01c611e23b6cb47121e26d4217476b968e22543a947699b2a07446cb4679968637046e686788ecf02dc1d783948ecb3a6c4818e9c8e9b2d343a68492843b19342b1839b19a208721cdc3af07351d8e2e78f7685370a6c18844bd897a09e2106cdd5041a375a3b0c267018215da3afc3c501560e5a1cdc3c501560e6a3aec34107251d6e3268ce50ca208aa3acc64d04391c966da8dc90e491d5e3478e928ea72d1c4e387528eab2d1c1ce89c90ea717c41ab474f9182231c0bd474d97860d323a5c7bf0f8205ea10ec65104391d265a389b106211836462860c8e0f0a3c4aa895d0bb512c61f884b08e0305440ac829489f70efc1d2839687a7082c6ef8df2808301040be421387a61c0208fc11f0965082e27d820a83f713ec26b8dcf03f6378c26f8df709ca084c198868f09da3a4c34a8ea909fa3af4383869684f313ec13c474789f6084a26ec4fb09b91d1627d81fa800f13ec003420989f608223a0c26504751cfe05f80510855110e09084428e7b016c2d9819689cf39ec74a86c109c23af42738ed109da3b9c34a8efd09fa1b2c2c186968d833a5432145978c46211c420459393da1b021e8cde307720f2c2cb4343847e0d0c1e840dd81ba24dc49981608a5716cc29545919686164c5f085908e6b2d0c43486b502f61cb637b83268e4f35fc3d88d808e4b37846d483bc8227032c08984108e4724ec49b83ea819b2d244be80cd08110c9674d8e9d01b60c92230c46117a61042390c4150217042c5a0471d80fe020c2aa4507968e141c14946ed968e25e43764719802e004414a47179d360be474e4715968a128402c830a8e27048c37b8b3f094210da349c4a116890a9e25082a68a4f1a4c5e7852688a7093459e8ae308a513ee70086e91bfd02b627d80ad0e2235ca056c0ad1b191c466bf8d811ad62e7c6b4452b8c5a14aa387c39f07660e945ab42a78a1a0a9a2f3c6330c6e05ea0d5cb4500b20f1418541a78356069c5ab42158bce0852386cb49080a301421a470b8a9605541234709842e0f941ea47079da23e2c7738f770e0b3bf436585ce8e07355c1bc8b3d1b12362c0d68d69043d0d0e1a1823e8e0304340bf46ff967e077409746fd90d6188c34f46fb84d6099423446f98c462102378cb3d0f161b8c20846ef90ca1aac35146ed91320a022dac5b500691a4e2f686a70cd9136e11e8b7f0485135e26d84d71baa375c6e68dc1174e36fa346cae31681158e672864d035102362ee8b3d030210ac0bd804501190cae2b18b4084f709ec195422f84f61a4a105c20b045d089e1138d8c89f702b46c7432b8d1a13ea15ac68d1ec9096e1958ef51e1d08de11b82b504b63a12375c2371d011a3e11b8e7e86570cac34746919e261a42361c0c30d8514565a48af90a2a2d0a251c4a316891ba642e8b408d9f2d1c4d8888f117e058401846c78f8a1ca4422851c8d8b0d243634681802a1b1232fc6230cbd15ae0e8856a81db03b45a04673938e1b3a237c46f1681183638e860c8bc701f433940a7814e178a129c24d04a6018c20745c9908e217442a85c9047d0d865d283608a731ccc29c41898a8e062228bc7c10bd2145a1d4c50d07511796463868088a301442f2435d9efe3e041ae84508caf195c5a34133816604ca36cc7bf0db61c8c211437989920de236ac26b10d6091230fc61f16851b4e46688cb02f51b465398138890b226c53588f288ff121423f8b56817307645a64079817201e2367c5f111362b8c4a741a183422d22366c18102f51b2e78886908d93015421546c782f6077437b87b70d811b161f884308d8703140bc42e5967a166417246c18dbe108a340c5b30d01077e2d981de88172b84205446f8dae206c23743e587ca0f9c0bc42dd96820b741ff44539682216437382dd08a519a659e8b4b0cd20b9439583488d7f19a45a546bd878a0e7a2d3c5a711e51a5634a86928bcb029c09f85dc86530ca42f28b568d7708ac12c8033035a35a22dbcb4907922d1a02dc05b0b6e2cfa35ccef90d6f1a3c786832a8b831e3c2e046b58f9e1f340bd4113822605fa358cadd081518ae3038b488b033b9c2c086908bcb3a6c2f28e9c86533a7474d832916890cb6194832d16ad17961968b448a5b14b45a041198896046421d45c38c5617943dc85c28d4305140a381788cd31b9c53682ba85bb) (ReplayFast.packedGroup 6 0x151c3d98b49168a2cfc39984a3138e2ec459f8b4b07b22d0443d8b4310d21ed426786070a322cfc4348091094a16c41cd86230d451466147833717b61aec43c876f0ee2115408384c7064e223c14a87130d99129659f886906a616c41a884a5013223e444785e70a311dee423877a8c772c7c31d86028daf2d0440d87b70dae11c2440c1d1092521864308b4090ff074c08f487d8a5a1e2243dcb4310d21ed42b348798a5a1e3243bc25f0e15023e04788f88d53085c407433995c60c462f786a882c30ce40b0831090eb01f42f146bd9df21a42055c0ab0d79219e3758e9290cb3bec34848638ffe36cc0fd48618be2211c086456796861bd440d856686b725f41ad485f97c20c9a42ece87168a39f43a48e8f1ce60c843fb4821830218bc10b882090b71ed42ac84aa90b317c442382dc90a70eec243484983a60a8a0eac1d50545200e3da85591005132e296822084af095c26548438bc61eba2b3c32717c2159a420c6490fcd20f64e3859b09ed11662f785ff08b11a4e46388c10d8a1a4a41dcbc5044120e616386bc906b21441c841b396821efc42381b2904706a410f47ef9d521ac23e3c33d067e1b0c41147c1852a0a823d9cb41096d165e3da85968f572d046d483cb0fdd1e567398748883b10745a547919dd23bf23bfcaf70f65070e6bf81c31b011d261bb873b1d0e1302045c1d501151d1e447845a8e8b26c43a4873197b61152045cb4304ea022a37fc6290f811a1e35082448c6b2cfc43786870c6a17d437b86fe8e4335fc3d58d808e130cf421844dd82fe0a3c22c42ef936a0bba009c01700261c22258c1d7002612c211bc4dd046d137e26e84de84e31d1426f4199833209c212bc19904ad13a639084e88e3b1c8476946b18e423b42113c2270f2902b605687948d0337e43a346059b161e4202fc28700bd17de36985f68a3b074428e45af810e1c72295c7310a5514ce00886808633247418c42558a66095229fc7b70f8d12de29f8b46813f12dc5a54097812e027a2b7c295092500b60a3802c8827104c5a544f98b5e15ba168cb430c0e13e209fc2d1027d1036302840c86fb272c358427986fa09e21cdc2c7075e0e6c5de875e827f04fc3bf43b190d21ed4420420383fa00f410142ef87620bbc3de48339bbe12ea243c4870e49178e03f85e290632d2c535889b05751e8e29680bc8c07276430145fd8bfa1162175c2fb0f460baa417c54703ae15a414a83aa8ffb271c53787fc905b0a3c339482980660eea187c2c7061d1ff642d840a8feb0bec22c47978a8e1e5a124c9b50c4a09223cbc1cf0ec11ce639c87fc830b061c5b5818483c7078c3c847038e061e4239dcea70f2d1ce653587390e761d3c3fa48258b9e1a7220ec2b108391f5639987d4890f20946ef42cd859a0f8220ec7690179105e0ee8a5a817b2d2c20e8b8b082d00b605e802c838307040be445b8a5a0afa12ac48709de0ecc12a845a88f314b40714215842a05ea1a1c3430dd211e2403c807013a1562413c5d5042120961e58dc090471a8411e48218dd208f240bccd11aae2cf467286510c9920565a681cf0a8e1d32409c2b51eed104e20c8bc30825204642881ba8f931f2433345638ac61d642b88cd0885b355c59e8b3f1ad606b43004093812610b2407c0b7065d20362508b3e8feb0d243fa47998f32060a405c5630eb233440728132900b158c3ac80a719a103ce07980f08c270b6c30948019bee1d1a349c693167d1ffe6c487908ffb29646058a548ff7051408f43198bd20c623fbcea50f2d180610f8032841737cc347820b09cd0c663dc860085870c6416147f594b62fcc52f47f3806636d23f8c03307791fbe1de84bc8fdb3a943cb8ecc8c7318e43cb47eb9afe36040df818f0f551fa6135809c8fcf37cc10547e5806636d46e4469799a2339432884b88aff13f42e7857f0d2d1f8e24a8b448fc314b435d8221020e0a52301c9b1118626aa1e6c3af14d62b8c05a83cd0bd21d3c06e451782f6133e3018516800f001c10484cf0fbf0c8473947dd8982133a3edc88f0fb31edc3dc817a8d5325f432b436d96822b8c1b641eb9baa07ac6eb40ed8122199202fcb4110aa017c076817e895f167c35484ae88471bdc21146f1967a1c7c53686f087ff107420c852d07fd1f5e24a8b448f9f0bec257435791360d5a3e0c7cf0f811f5658f886910811f4e13586188fa32d0457187cd8dce0b720ffc0c103fd1f2e59e878f0b3e0d1a3ddcd690f762cfa3e4c0970cd50f061e083a3072d06ce2f88ae303651f1e39786f70b251f1610b84928f8726d433347c18c0a08523ddc36f0f751ef64e789b5072d097612e82468a7f17c429f47bb8066182c32646399d0e2d1473e8e8f0c711ece4ed84008aa7154c0bf47af8dda141a3d6c893057d1eae3cc87a102fd1ea644982808f4b16cc0bd45e385f6178c2d887a397be1a8a124c6d313b226aa04ec0910cda023c04c84a48123024404e84a48213063c0bf410382120d5408881028487092412e824288cb0244232479d8f3e06523cdc29f051518be317859b0ccd1dc640e881b0aa91dbe296828b084e10721f6cb4d09d6140c245432387da0c8a282cb4d09d6141424b476989d613bc5ab46bb8a5a2b8c20a44e78ede1dc4273464d8ed2193435d41fb8ede1dc40fd42638ee2098a30bc7710c2d07de3b7877103ed)) (q (ReplayFast.packedGroup 6 0x1f8c7c980131e0a0f246ab81e11ad235cc59f8dbf015a07cc6f58b411b520f2c6db84d91b9a09c46f188010d1e271c2f885af1db23dac27387e70c9236cc3ff83630b561fac28384490f4507c63b884dc83bf0cd43cd83108377181c204406980d22d3407cc7b3066503b61a9850680d32d0c5a687b316820f2c6df8d5703c202b46d48db71b9a378c6b48d7300d233443ac821f0c0a36cc32486811692128c2a380ed1bd61f9c37581f309b208dc7618f5716963f043f18f9300263c141e48e871d26138432183310d6213c434a82191dfa1b2c2e7869c81db271c5a085f1167e21a439987b5108e06ec3b885a101d902763a7835e80271f8c4618b4309462d2459f801314ea027459e8b430fc61ecc5a68547167e2d2425180131d863f045a584891ce626c41ec8f571f260f246ab81e11ad235cc6df80ad03e62c7c4d48b0b162237ac5a08da9079617c46db84d91b9a09c46f188010d1e16bc07c852d017a112421387eb0516129c3ff81d903ae0e2c1c6833d1b661a840bc8ed90c921f9c73d86c11d2a1ac42708ee7066213cc77e822f0d3a173c3488ef91dc63b343a481990066087c3ac880b0a22334207ccb431682170c53a88c313622cfc2e8888f03ba296c07c87b70bca05ea07ccb3f03ba2d045a5848914ea2d0c0f88b3f168217c42d78b4b09122d0c12480f902f6166c0ef424996820b74238866103ea17320f8c1f1066e21bc2c8409d94b21cbc5a085c30491004e3f188c313622d0c3d98b4b169a0f642a384a31692355c0f08d691ae62cfc6df80ad03e62cf40348b411b5233441e585f10b8636dc3ac84d91b9a087c6f186051b661924340823709762d0c59f8fc11682170c4d88f93163e37ac3f386eb0736004c3db85d1111e17940bd4013963e2c4458589a9167e128c5a583d9168217c44d882f7148a28a404e8427085211340098b4b07b22d04251810b020e101c16e84710f1a206c1c68295066e1fa42e44013882a116c217888f12ee2d1420b8491002616bc5a085c3167e0d0c410880702f603e423843439682170c1ff85af16821bdc36b8343066e07d43ce817087ff05ec20e8820813b2d042f88b4b07b22cfc1ff841910a2042c217839108e21dc42d0809d0f3e19b45f5846485ef2c4458589a909462d2c1ec8b410b8617c446189b10b1e2c4458589a91682170c2f888c31362128c08582dd08e2214440d83370ba210bc17b839114ca07c22c7c41508b610bc44781dd14b62994473839110a2199a25dc7fd080212ec0e887b70ede1744217888f03ba05ec52c862f14ca20d225dcb4b07b22d042f889b10b5e3f045a183cb1b523e4c6df858f0a5a02f422487eb00660ef425d86eb0ade37ac1cd458f894610045a087fd0b8617c446189b116960f642e8888f03ba2964532842f12ee0e440b888108adf21a4399877a8803275c57b88710801004e06280130d8512460a38145042e15ba20ecb45082f0b54384439b96960f645a085f11eae0f2429680bd08923b0c2d78ed90fd600cc0cc8e7d0d823a5435884e11dce0cc42798efd045e1a742e786911df23b8c42e8ecc86a7225414042f7911e23a420b42199db23b9a0cccdbf0f562d0a099c1990431036e3d98b4b0fc62d2425183d9167a01a42448b3f0e662d0c4348b450f6a21ec0488dbf1aae078405681f3079613647618a7501b63c147398d6907923e4c7ab85471f823a1c76c8da91b6e37346f184df09ca0cc42768695026636cc32486810d1e3a4c75486b11dce3bf436585cf0d3904ce6ab81e11ae61ffc2d5828f0be2181c4e385af0aaa1dc43fa40db91862c7c52c409196863a7406d87650e2e0d4c2ac818f0bfe0cd419382ff0cdd01a61cd80b7167a09343d98b4b16822cfc5a18b490a8e0bdc5a28069016e09345a583d916822cfc5a182db0ad20e2c3f08539048209ac04886f50e9a1454303861e812309ac4d88b4109460cdc048858e80d301a45a583d90e1202dc126833f0d4208fc354826b014e04cc02d89d905d101a6023824104d601a437a86070c3e0a7c3a64069936202dc59e824d0f662d2c1ec8b41167e128c5a4854710f20cdc0238539048209ac048858e808f2d2c1ec87090922127405b8b3d04aa076410b86a10266011c184841d00d21c3a2c7cb3f0c0e27642d886a50d3618d42f88519911e143a17bcb43167a1ecc5a587e307b22d041e58dbf1aae07840568da91b6e37346f181f309b20e6c6f58801046e02dc12a8d691ae62d241e48f931eae151c7828b45093a124476182f709f63b6420e81c30ffe36cc32487e70dd63a1c74984e10c860cc435884ed0d2a1462023c0b7167a093411f86a9008e163a17bc0b71d86124424e8f05167a09346f58b4b04aa355c0f080ad1b5236dc5a083cb05e20f647ab81f3058e2edc17b85691ce63a1c74d86530f8e18541d2841d1f82070c76c8f6b10c514667e08ed9094b3b9c382869c87372cfc3f18b49167a1ecc5a0873316860f2c6df8d5703c202b46d48db71b9a378c0f984d91ad235cc2518f930a8e0e6c07a88c3118e23045a28e87093a124476c8b4b07b21c247828b3f10f62d0c12a83c91eae133c303817b0e6a06341a8881d0162016c38b84fb1f823b0c20e81c30ffe36cc3248681046e139419884ed0d2a1a742e786cb1dfa3b9c3588ea91d261a3c739813305310e6e5a4863b167a) (q (ReplayFast.packedGroup 6 0x2dc1fb84bb030216741ee85b5105e14a418081df05f10d7e5a4833f067a21140958457030216740bc848f081d06ce5a08b430f6a2d24303886b099e211416c854d093629cc39480a107560c7c1df83c3082e0fb40d98b4116861ed44358b49099e211431e863707320ed4213852d014612e41af442796922d0c303848b0bc20a342d6870d026a16140fa836883670554213846d08d601d4038888f0bc20ff40d944bb88ae223c22f855b12ca1614232448f821612c2095cb430f6a181c4358075111e117c15788a1035604ac2ac828d064e048c24744b980fa1296370885a86bf058419b888f0bbd05465a5889b14e62d0457186e7148e0aea065cb4106be0d0c1a082d90ece291c1a1834114e62d2448a89111682211439480a102a22d24303834305b21ca4252854d12220d041d5831f14e60f0c1df891516822114050853307da109c5a4860716821ed41a182d907560c7c422863d0bce0e6436c86db076a12ac065885b101222542f98a4f013505460a88b4286bf188c03041d5968217c4422836d05ca1d2a0a8c2d90a6621240ea80b102f205441af442790d60b6424d842702aa06c405b808d038e11cc10b817710ed12965a58b410dce2b8c536889b148e0aea210c1130841124642587ce88e30ac421e438590961be20d8c1550a9611aa027c1b102f900d60278034804f25dc14785a3004d02860508b4c84ef23141c240098a2609dc004446d863e0f1430e40a185b22d0434280a107e60f7c5a58ae30d7d02862a180a083db0abc15341599ed60bc40f640a182b2126c0508bad02aa11aa050c1590e5215345a48b41108a1a145398645138e169437086db068e23c405089c7070e0a24232c337051e1cc20d9cb430f6a133c3a781b308be0abc236843d053e048c16844578682133c0d9818d052a02c41afc055011906ce144851682b32d243428b4b14da2d043738ae30e5221140ac814106be032c14781b30be2191c144843282b32d2c3428a6d16821b9c57182bb138e292429e415182b20542226c7a70721112622b8424804f009c1a34443870e0d22095c5a30af2176c294812b0bcd10a62ca817a884f016c02c869883fb2d0c286812103f91076286844288332d0c2868620828311f40a044158dba0aea1ffc86b03dd0e8608b844b08750e6e1e2877c86bf2d2c04080870dc6044c1f5415182a205e21a9cda91b66214c5a043438a922d32192cae30dbe17c442387f8861321645a042f79bbe1a02124c07d0dca200a10ec62d1079001600284a116890866602875284273aa4274420b8d2e05ae25e83cb1681036e5a084b9079612f205ec0b70a6d024644d88f2808f226c47e40138dd209342f8862e800b2d342a38b43008e00143da8b40800b02440098b4d167e2d0c023886909462cf45a28733169216444878c05092a0d045a18b41013a00145a5848907b221e45a088690be2188c42385e30ed6084a04ec3c501820e82048c047168602443da8b408123011c59f8b45092a1ccc7c98fc11ce62d345a188690946004c6ab81e11ad235cc6df80ad03e62d046d483cb1b6e13646e68de309be027467281a9043e18146d986490d021a3c5a483c9121e16447828e871d2613840028b4b1eae0f640488ec31d520cc435884f11db21a5425240059686181c48a8911180a1ccc43484a3113614fc36286930e72179c2d98b13161a13e4351869902d6257c4b0833508d205fc0b88901000902765a08047167e2d1424a8733169a128c0098b431692245405e83f307b22d2c29f809c817b2d047438b491db2004c4878f05167e2d0c0238869168a125439984a30b2224544888c0507923e4c7e08e73169a0d0405e8b41167e036c5a140bd969602441058f571b7e355c0f080ad03e62d0c5a083cb09b236a46db8dcd1bc6137c2728ec3066213b434a8b4b1ad235cc59f8b3d084e145434e80bd066a173c29686cb1dfa3b9c3588ea91d261a3c34086491b661ffc3b587208417124c0fdc3c5018215a43ae41f78dee0a220ccc325031e1c5a07cc3a50561011e5a18b3f0026011c5a48b410f6e1794144404780262cfc5a1804716962d2448889151682036e2f286c4808f2cfc0098b4d0fae3f047c98547068237ac6ab81e11ad235cc6df8b43015a07cc59e82f107b2036c7ab8ec3168236a41e58db709b237346f18801046e2d241e48c051222245448781dd1e0a2d1474384171db2011c5a08ec31eae0f642a38deb09462cfc5a18d57167a109c28a80bd0a5a1dac4378f6b1e0a2d0c5a083cb1b7e07840568da91b6e37346f181f309b2200411b82f11ad235cc59f8567066a024439087ff1b6619240fd87e71ce61bac163821d03ee087c07c4047892612440eb8569042e1b0c02388050eba087c1e283090c0a205c1f087251ce63dac10540f99cfa00cc0cc40db80262d246028b4111362b8c3a940699b661922009cb430432004c3da8b4080272cf40348b4d0f662d2c2448b4304322d24739854701f21f8c7c980131aae07846b48d731b7e02b40f98b411b520f2c06d8db709b233446e687591bc6087c26f86051b661924340868f16822cfc5a188690e66128c2c88ec31eae2d2c7e08f0507922d1474380911d263b642718ea906621ac42768ee70d2a3bf436585cf0d39086659e8069169a1ecc5a584891ce62d0c2a38ec305e23d5c07c8fc11692) (ReplayFast.packedGroup 6 0x126c23544e38d4e25f42fe4459847211642718231169a031411a887f052a0a82271c0c116862d045a6845904721ed42f8886b046218f45a484e30a5a2184273835f0e0e0d0432b44e7816e2d0442385f1169a11645a18b4909c614b416e84270f6a08d411882d1024603dc3c086c3000208740bd44e3847208c42478b430f6a031411c823504620b440918781052a0882247c515092d116605b8458884318f458f890f08411136152844c88b32cf42478b408847166c2424421936a276446189aa883f0c7c31586fc868b36046bf8dd51bae07ac4158344883714ec211417d83d605f2184c32706e2119a106cb4b07b20ac420d408d80c221542f88be3011902462ce809082fb0f2c0e28b43000608340be4259967a1dcc08b410986121f4c30f40b38ab20a3c22c817e807302cc01c8258809f10fc084804e80d3073c5a08da900d1045e59e871f0b82107a020c041022e05f20a6cb3d16961b9c536814d06fe108226ec26b10d208fa267c1d70f0112ee5a18dbf07961de225cc2cf0ecd12c65a68217069905365a586e714da053208cc50d07b20462257c5b902f90cbe350832e86031ba412683008957181c044434d969a20ec1a64491824604841db448f8c460182071cb470c6226d442385f101c60fe20cfc759033d0c7618e864d1679119631185ed138e1a9c2d2884b0ce10c1631289d906090f3637488470479089e1138d7f015a07846ab8d55173a3602192c7bf06490a6e14d8b46804f009c59e42e1879a2d1a0efc2c703bd03b65a389c701d906ce0d98b3c82eb11945a3407380e605d212cc01105c1021612c8084837f01f40df44878aea2cf2009c9b10025110e60584428493021c1244483977a1f1a08ac90f0c050416082811483f72e940fd414185920502206c91508190c461888b4686730ce45a343858f6a15ba162c86b0b2d0a4607a8384814b0b14148407b814a01ea239cb4310be120a22fc2db0a3d105e1f7841688af245437f4427922a133a20ac00f0961103e5a58f5710490ff63a28b4686cb0b5416d81cd05aa157c350811e80470c54011830a81c71f24071429f853e0d921b8c1d1053e124a0cfc7bb06e101060cf802100810f76374884b04810d2e2208b9308790c0e59e8a730b4a0c0a079c7b1068d03c62d98637069503be07880f301de0bfa1e8cb3d0db61912095c3d70a960b6409541758de605d21dac90f0c7500860cf8021032d0b8e5a284a100b20b8c38a43a982f21a0c02a81a2870b0abc185429185560a421a7ca6b069d0dc66b48b3f167a35541fa860086bf0a7c2494317937217620f8c2ab06150286050817c810b07c43f3407b810a01ea184cb4310d6187a14dc39105350b8e5d9830c83eb2d2c46686d306921052065c0cb11fe07d2151c0af0aee07641514127849a049a159c17905660b8634186c8855b36cc33c8dcf07a10a8e126868684f32d0442a87cc830f29d4539818683e31d642648d730ffe36d41b88487168106fe03f85a10f0d06ee6e08278830b061459e41b7969227640dd404f9afe36040df8b3d07ea2cfc0db804e83a70f6c064417788fa1842095c4770c2104465a4829f0a1a2d0c30381d482032d242c282e280130b6400440cb82e224040fa409194f60242004c0091699028617f82a9088102364e385a50cc900260aa800903a20a8c1ef849b0a8611ac5a087b516860ea428683fd092d01264d8890f066e119443e8bdb112a07c45a1400980120c245a4400985460f7c065849b0a861ca42a6815508d6002423a89c71096169453a854307be0c5c1c28623020219dc33e886b0a3a22545a188f116920e3c0244009811a0a8c1ef854302aa071c24d872901962d0442285210d8e02dc5a182e109f60ea400482ac811b150c151849b07be0554235808d039e0ea428683fd092d0236151849b07be150c0aa846b08ea2d2439480a1082e29d45a088450c6e023422b888f11820d0431e8be50a9a032c088812b063e0fdc2ba846482572d0c46081a5108a2d240958a39025a1dfc0e9408d81420a8c1ef84170a861ca45a088450c7a13ec319849b02aa11ac23a8a75038e0eac1cc83c3076a0fb4239817704be1c2c10b8055011a10ac460888f0b4d0d6609a8558853f0a7c5a44309921e18ea160c29507350a8e1608b41108a2d2c2f8836d03a22b8c373830916862d342a1834105450b065a58b41096d07b619884ec83bf0ebc14a80aa83ab176c1604115822a217c2b041d3804e06820d9cb4b16821f443738ae30bde0d640a68112827335ac6b940cb969a2c7c065402792f6009a065c3e905b20d0c065849b027211d40aa846a82732d2c16c8343019605043948a4716820754571813882a32d0c35a82d08273224c35f41018c46212c180849081970b641a18a730e5205442a681391682211416c834302a215345a48a7301961ca45278b0d148e2c4c0d981df067a1c040f684570302167414a840f03a604020efc343019605445278b0d148e2c4c0d9878909d60b641d583c3077e0b640aa81c7016e073c13281de8273212c31189c70b4a12bc293830102fe293c09c4101821604020f6c88f03da117a0efc177048d04465a086e10822044425541b39682211416c854d1692126c5398729168621ac30387b503660cf4380835f063e077c18f833d16861ed4303886b0c7a18dc1fb84ba83bf))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2968341051224442f08048809b0bec05940498dee054201fcda9055900f63ac821e80532d1401480111aae078459e81cf03b22e943508147045a04f45a08069167e35a438187371ae61d6407287ff19a2037c312803f0092013401e404989462cfc1b18b49168600044ec85c30c0e014c33d8048807f1d6466880df0c4a073c5a18b3f10de00045a081d1014e016c5a489d90b86181c352865b0c9e195432c85f70dee0edc28a8719094e00fc23c40a785560f142b4830a80a72cfc43783510d4a19542fb403f921e2d1a014cb410052073c5a14029814e2d14014875919a200fc0088b3d03a20f143098569042e037c000809f0c4a2d1c59f83190be21f542f281dd01ca05ec1a8846f0cf6014a072cd5703c22cf4034856303c635a42d58238814f2d14014875919a200446ab81e1167a211c32c80690ac6078c6b48d730ffe0d8c2d5805383ae2e943ac8cd10c26037c5a482950c0e01260248b468067211c2f88ae3049100a63818225085a355c0148d69043e00cc59e801100a61c0c112842d00d20c5443480a680a7014c07282db1689039610b82d51689014e5a0805101ca085c2a383fb0b560d8c6bf8b4901d60d045a38053078a2d12029c397139e2d14029842b066e05d40b9816701d103ae1cd8b4481d31a1435d40e5867a2e943c18b4480a3003c00b821680531c0c034823101ca1c0c0348225085a073c07480e50e0601a4112842d039e2d0c43480a70466075c5a08847167a01440eb80290abe2d12028c393057a2d1c14a85f100a211442e582d281d32d0c43480a70466075c0ec80e91682211c11181d710d20a541a08051168e2d2407589c70be215ac0df86af0b5e02ca074c3930abe2d12072c3c51689012e31686290d8900fe01f81cf168500fe59e803f01ca00fc02581e3044a085c216875919a22d04000886b03a203a429d8b4881d3037c5a240e580d2085c381875919a202a4126824501d203942518b450ad207c206fc3c5105d012e01f80df042e012c20b8b4481bf00fc43480a7168a0f14251821705560c2c10b833d01be2e941c940c38a2a07e2053c73303a21dec5a0403f807e014c5a2403f807e2cf45a282db014e18245a085a9057a2d1c31184f6807f2cf403487030eb233443098b4480232cf401f8309001a004459f81e3044a10b40d4875919ca3344228855f168902c659f81210625004659e8309002201a438181a919ca1d641428cd080230fa41ec8b4b0612004400684d5099a00fc1f980b10e0606a467280c3056e0baa058cb49061202c416d8b44816300fc1848011044a0fcc1f483d916960d3c058818109aa13341c98395039e2d045a1887b0a7e0adc40b828281872c7c06140b187f602c440b434f963e030a18ac1cf16850c261f7821680d337ac03487e685d70fec1c9855f16890a163098b4485072d1c14482e0847335cc3ff423580d21a02112cb411b520d4c0e784ba81f30ecc07c42118b4a1b420fbc2c908e901c6038886f0bee276425541ef90de181c18441a390de181c30f416582ca068a098cdcd1bc5030e461834e80ff21bc0f7405d80422d22027c727009d0016342800480830bec098403d800a2d1a010cb45046208e422c807f16862d3415081f7044a08d401082310472116403f828307b62d2c31e80c1018500862508b4300420aa420e805d07120e0418a402196860484010841903fa00f402041f7967e18f4060807f050611641ed8b4b047208c40614131908e0842061c86d10ea2d0c5a3838f0d1a0a3c076409f968a0aac38a407f8c7a08c411a823907b62d2c22c82830a660314060807f168e030c1128421168a027c02d886b168e115c098805b168e115c37685270a5a132c2478b4d092e07e414a8197031a1e92098c2fb083e04c45718b4082632d340fb805b168e063428e8875026107de14a855f06be124c1ce81f9139e210c0cb41318b660a3c3d4817a813f21ac5a382eb0dda2b8c5a0407f968a08e45a3891708b208c45a6835f018221ac2998283046a089431e838f05a2048c0fb853304722d1c48b845904622d341af838f05a2048c5a2849307b62d2c265807f01062264142863d044a08d41ed828301822d1c22b8911180a08e422c82311696245c2658b4d06be2d14299838f05a204c44ed8123121e027c2a58a1910d6181c28b85650dde14dc33a837c813f2d1c1ed8b4b11320c7c5a282390462132c0618235013e0f542af8755168104c609186070dfa0ffc21a82fb026e04c422e854b02f50a16144818d050a1174361853d167d07de175805b032e16cc0fb41f9824607e41684197832e2cfa1becb0d109a0df22a5c5b3101a1cf222ecb4b13da03dc22e453d855612842fd843c826b181c4ec81348a77170c0f4877a8a6f284c50c81370baa276c38645338f6a2d02293cb47114225e4376852d091e009228fcb4310d6181c2c2428385062d0c303886b0a3e16143da8b408a3f08c411c84590a2a124c5a6834107b62d2c25b8b408a3b2cfc08e81978942065a141c45907b62d2c11c8231169a0a841a08282895f1f045a64283896e2d0201acb450506128401a84ae89c717b427145178d5a275434f45118dce1d4222cc0c3018a0fc45a643db8186116406283da8a0f223c3a542118bd60842275ca7b0dce1912243c48702fd11d623a860e88b311645a344e788ea) (ReplayFast.packedGroup 6 0x2d245a187b50a2a0b44303886b051a14242818b450942014419c8b4b001209545a3839900a60e940d388470c4617c406b80d5027a06fc0ce81830ab2083c02f813880fb01f41cd829480fb002422f833916960f645a4848b0a5a086420b822c80bf03d41d54051968a002422f82c706722d2c2a380b707360a62004cb471e0a151c028805f19ca2d147618b3d00123e4c5a187b510d62d2430388450e5201f46aa81a906722d2c1ec8e731f8207841e48ed91d0e031c1d081990841031e761807d16860f2c6df8d5503c20c7426c8343056e137c1e48515066a1c5c272833105061fbc3ab837d1b5236ca03ecb3d16861b8440d824901fe0c9a02fcb4506722d2c1ec8b43167a02dc2a38b4700a22d2403e801509422cf402c83c514e62d245a185470e522114303886b0f6a1454061828d05a2147c19a8819103e017c48b833f0236276c34589d50a422c341368683004e032c5ac8197018e1ddc12c82f3026e065208dc70d02020abc148853105f20c3203ec465122e01f4422811a88cb2cf4394884516861ed4245807d0a5a06e402f411b88ca046a210cfc116860f2c6df831d09b20d0c15b84df09ca0cc414187ef0eae0df46d48db2823717c44e381bf0aa9017e59e8a7300a6046c2104051875e2d0c59e8547016e2d141cc833d067e2d245a3891708da1ed419c8b4b07b2017c028817880bf0a2c02f446d875e2d245a38b43016e151c303886b0f6a14545a28399058e245c1cb862308d906d60da87fe87df0cc427841f987de07e2048c9cf075e0242248c1130e450ce65a482a6846725f42f783390466245c02941058dca04141f5408b968604840454487867e0a542af86c88737075c142437d968636fc1e5839a84c73d5c5a58fc1169a3b3c7748efd0d96173c1318f5f0d6e0df477c447f8a2a124202fc8450be2271c0df805e88fb14543a640418c46020402040db9b7e2d0c31c865101b5098e30b854904c501f6422807d010e12921d8c733076101de03b807d0e2d020e04180870e2d11be5a3828f08dd02565a183cb1b7e1fcc6e488331b521fc2047c095011d0df676c8ee286ef39cc3ca837706f900fe1a1803f046911d63658fc10afd11be2f489150cad0d6e571889b021e26c4487855d06b61492235c28b0bfe0a3221fc90f1059103e59e8d55087e103a230c47f0849067602d81230eea067222ec8290779087e10f8ecc876f35cc1db40418106010210ccb47138e1a1410c85d288b3219c1c044559cf611461b9840c86df07640eb82d681630e546b48b3f19ca3344328836f0161112659f878f078d0eee1dd8f5e87031fbc3208380835f168c0d74439921e0cda21ac5090a062d5a219ce7d1d0e18e47478ecd06fa3ba427a822f1dfa3bfc1e48edb1dc510b63a7848488570adc6d582ac88432cf409c8486883f151c1f3441d9cfa0dda11dc26b10d608ea202c439178a10f2066cb4900ee033414940a98152162a0dec1bd089102c667284990161077623e81dc86f310141bc441b861203946ab440f90461fc21cacd69072910361c084059d0e3a3a0bcc03902f106c616c849b03610ffe374884504790fee135886d04750f7e0ae801a81631fcc305830a813f15141ef846a802f1c6c0a580b0802b2d1400b80150abe027a184c3090ffe1814388803c87cf0304136823a877b36a45a083d306a20f2c6e087f081e7168c07943bb8d6e16dc77c43b78ffe186c0d443558dd2018c1aa439d968e2b8c21942c3807a1fc213ccb410be22b8c13c429d853a0b0a1cdcdc905ed06a60d487ff0c0a1c444114395857a35cc30280e51aae208a153c2a7168d0e262ce8348854f226c5718219096d017602e82a6836b0af40da43819d561ac21beceab0e390de675584e880531bac01443738dd63a521b1c68f00510d5e3478e9486a7378434043519bc21f9a113c2271b6d0d3e1138db883e7089c0f940ad815a36da1a1c0ad1b710c7605681f2862b0c741dd4313863a0ef2185c31d1b690c263ac837885ab1d6426441a983520de2165c08105a9050e0a18b48809b01345a6411f8d42047a111c7d90445038e0718b40846708cc5a3423184622d22055c2c7015504d609a8b4880eb0f9c2674039859600e2039c07500e50a1609d8284820b04145a142eb8f721032092cb470c1a049428c817a85b70a2c19b42d58b821b843a842bd8352132215bcb431b7e0f2c0984143968e050c4bc84548567207427142a78f6a21b431182a70686197a153c397041e2d22142c11d096505ae1b9816a85073d5c27886950b02103a124c461167906ee16c875e82d705ac0dd42058a260812119cae306ad08c630389d9080908b63e28b4c8347068c5a14225968217bc3e8422382f61b6c20d421f8e763a1c26040ab875e02aa108cb3f00b2128405841f985560a9a03fc9d900fd07c60bc803b0565078e3a587d9169a1e5c5a141dd859e150c235419f85920554273411f839a047c0bc41738bae19b20b3c6e9108a09020a8c2570a9e04ca0a3c341044104e64e3821081d73a1c5a2802909ca1f7c34740e982721ffa04fcb45078a027a072cb3f1ad20fd411c40a78d061d02029c9cf0731013628d82a08093067c1de402989c23a1c749401196820c540148ce503521c0c112842d00d2004443681cf174a188c5a48b470ad621d4147804d168e17c42f282bd0ed6)) (q (ReplayFast.packedGroup 6 0x40a983f1027a2cf41148b49039e2d0c30381d703a2002c5a28295082e1a1400c813d02ae2cf43738a6d0c8900665a580a5168e230c539890f063226c42bd83fd04ee23cc04d817512f605ec40d832b0dc201cc379884f10ae1d0c07d847b032221cc14f816f0535002e5a48b4500122d1c1e48ed91d8637ac6d48547016e002c256824d1aaa0784056801906760adc4008e8707ce33940d48db3108201f42c68189046e03ac19884ed1e0a1b2c13d8b430c0e1864137824b04a23dac0328009168e151c05b800b095a093400c833b168609e459e406596963d5c1ec82f10ec608647c580651f260b640e384fb086a1da4158848f0876048c084406586ea0a42027cb3d0d7e0e2433440198012151c05b800b095a2d140a78153052a035c1cc400b9d0e2d245a28009168e0f246d48ec3016e151c7828f6b1db237ac0e781d90ad20a645a18dbf09f639cc1e5819d04e2037c069800b03f60d043ae8ce507320f0c15e83b3015a0d7415b880101d60cc42768019168a002405b854700160d041cc83b30ad21d741e18053168e2d2448a891101be034c0e78b430c0e0a6427d81d903a21284539837f009e3554126845f0daa086c1f882ab082e1a141c3828900ca1b6c57184430b2620c4091847080cb2d2c15880e903a5013e5a48b4500122d1c1e48ed91d86073c5a183cb1b5236fc0ce8deb053239cc138800b03f6339415e80ad056e2004075833109da15a42a380b70eba0f0c06f80d309f60d041cc83b306ba3a1c7828f6b035201a403e858d0d9609ec27e804f168e073c13c8b42809f2d2c7ab83d90b0606ea00ccb3d0022117c73d807d04360fc4747858d05561b2c13d84fd00320ca43fb8ecd1dc61ae44098f8b05220dd47c982fd03610066281848b00ca0322005c009016e037c06981cf16860f2c6d48dbf033a37ac5a282991ce609c42a3856909f6075c7438b49168e0f247618f051ed63b640058b3d1aae00442b8845f024e0784672829504de02b40d48399056e08d41d980eb00fa0d7419881f30b1a1b2c13d84fd00320a9c5a4401996963d5c193400b801202dc06f80d30a8e2d140e78b43079636a46df819d1bd60a6473982711692181c2b484fb03b2075c0e88e87168e0f2476184a11db200640d68571049a117c0938ce50daa086c14a83f104de0af4005800105560e6405688c707660adc40080eb066213b402780b70a8e0e640e78b430ad22d1c0fb80b500d217a41918238809f2d2c15880e9088100660048b450532151c06f8a73016e034c0e78b43079636a46df819d1bd639cc138856903ae3a1c5a48b4707923b0c78284a11ed63b646aa81e1015a0adc40080eb0eae0cc42768019168e073c13c8b4280332d2c7ab83d905e21a5427e8327098e0a5424383a1003601140508019031e013c2c686cb0ec63e2c148837504fa3e4c0ac80d11ebe339435c81a91dc601a47668e7b1d1e1fdc17c808305bd03a623f843c809f35540f083810fde01a4041804f022e03a2193c2f107b202dc2a3856909f62d245a383c91d863c147b58ed907321e0c1d583b319ca0f0c0d4806900fa163436587631f1606ee1f6829116ae0dd40e38f9281a306ec06880a883ef39cc73d8e8f168e226c3738ae309f62d241e48ec31e0a0e6402983ab076602d41e185e9088620c41f6832916ae1fdc0e38f9303ed037e5a48b4500122d1c1e48ed91d86073c6d4813d1aaa078405682b702a6037c67281a9046a3a1c034807d0b1a2d0c1e58dbf033a37ac14c8e7304e200a419881f31e0a1b2c13d8155167a151c7c98f6b064e09e45a3432796963d5c178876304323e2c1ba829086471b146b542998ad2075c05b854700720a62066c6d501990c764ce83688523041414843159692243c5ac839115da06da0fbcf6b1db201f42c686cb04f63b3477181f6861b0d6437d40d981b2053207dc7d902f603ec193430b8bea10a2168c14f03ae1862166c9b310ae102a124c86504b6083a0fbc1f70d723d5440982f105a107de76c8f6b1dc607dc36587630a020b3412442f98c721fdc25e840f03310b7e08b8d6a85a313f413f42cd9ed63e347b983ba841f3d5c1074027967a009c53b839080132d1c00483b516910b2e2398335089619ba037c5bb00dd032e065809a856b186c11c424982720922148c0f304ad06d60d4861b0369083e7af820e850713b42c6869508e909fe09c8f8b049309fc12b4027967a009c370844d049104ce7c5813304ff0dd4079420f9eae2d2c10785bf06ea03cc12b827f05e20862037c06f02fd096e77c825a84670ad47bc42198b9e13fa107c5cf1ef107de7748efe83e73b9c27941bd863a13620d3c1f309b1067626984d8832f0c7426b419583e6135a0c4c4d309ad04e67e084c2820b3f0426240f39f820c8a066c1051695021e1198b4681030204066400d801a0b32038c087059501be0798b3c80db01b40378070826f0f5c0fb411b85be0f7a06ac4810379031e02f831480eb051403a4039801a00e203ec4591689017e184830a801300245a6405194e615ca004c00900a2062459e4051816e29cc3948845168a128400481f902420ce45a583d90a1a10ec0c481cf04ca2054254833f080e1a0c20a8487052a0ea402285c70f260d1a004c547016e0ce45a58009168a117c03e8009168a117c19c8b4b00a2131c142829480a3) (q (ReplayFast.packedGroup 6 0x355c3288b4907923c140698ed9054e3d5c3cb8ce500be372416a83090686065c1dc84df1bd620041b185471ed604ac1788ec31b523e4c198831305060d4422a40d396960a9a037cb49168e028c5a4804f0f2e2d041e58b47011a355c3288ce50a8e0f247398cd11e0a3b640698ec3054e3d5c16a83090686065c02f83b909be37ac400836306623dac09582f11b523e4c14180c700dd034e5a582a6809f013c5a380a31691013e06e8b4701a6151c02740d396822d2c095808d1679013e5a18b4101d2013c06c8b41168639cc6df8cd105aa0f2c0de8b4701d201846ab8309068610ac26f8b4907923e4c06e8f57169637ac400836301bd013e5a38b4101d22d0c5a482eb1f2603745a589c70be2013c42387c916861ed44e385f110d6181c069888f12220f6422d84970ee20a32027ce731b7e334416a8b4116860f2c0de80611aae0c241a1842b09be2cf459f81ad1ad600f43f9837d06c60f247ab8b4b1bd604f442083e71cf6082c1b983790f2a0ddc02740e98c462d043138b4716923e4c06e8f57169633446f580c901d236fc16a8b43079606f47398deb04e20f247c9857704da018c1a1842b10020d8c06f40e9811a2cf2027cf0505e23b64761858d1d9a1b2c02740df9ed637ac78282f11db23b0c198828308aa21046d48db2819336fc66882d516822d0c1e581bd1ce609c41e48f0519ca19440468e871aae3dac184805f05e20d0c215837d10820d8c3ab8e7b00e63b6476180c90505036642383b0819b226c57189c70be229ac06c80cd0576043c36f828f0e9e253c242859b051103765a48b41054d03662d0809702e5035e2ec855281a707a416240d189d62cf205fc1070419013e77184f10d721a5402740bb817602fc1f840cd938e27ac4f6817b0e9e108a058c65119ca33446d981b5016101ae0358b4681930d5c20640bd8d86029a05ac0c50d860a5405240af827a0b1c02a80c507c102a6163813f0581028e3128114814305b439f409b815a065a049c3bf072d023e285824880cb3344672806480e7084c1bc83210c7d01be1e9845480d70a3c07640658ca20822031c2d5083500260048b4c80a30f0c2a08204809f08647af8139046604ca022cf9304fd00e658582cc8057031c1e94027921e05d200cc2b50611002e7c983748013151c5a2800900322d1c0058b4304ca07e41688619054607f420c8683015e2cf40c5802b095a059c013801900122d140058b4303f209940fe86190d0600ac286874c804f2d2c571806314da009c15083f3029a17bc4158354805f2d2c571889b009d009e0288b4a8017002400c80270c3209b41358b4700160c645a4860713b202dc40784ad167a00bc01380190012203c59e80b7095a2d1c00583191692243c5a283d900ca14541af848f05160cf419f8039052a121c0bc8181008a26d44618a73062202d43ed88f280cb002400c80b7095a0944013880f167a186412f826f04da09941358b490c0e002c5a3890f13b22d1425081090e1a06dc09182af12fe1014223844501f203bc15883bf0cc6064c19688c314e626c4294809b00ca02243ed402f96962b8c3738a6d005e01464f584d0807304741ea84070875009e5a3800b0032055c09e814f1732054c59e803902a6053c00c83d9095e00640a7815307b2009c14a835e80732d2c5368b3d16961b9c5a4890f001202dc14a84ad02ce06cc229822507e60d7c0db81350921009e0a78153052a002400c80b7095a092c1288b99027a2cf40b38b471692181c00589d90e1a0abc4878135036e16b40ab8319168a12844618a7300de00e4028828f06561b8418087b7082216740bd82a501fe04b430f85f910e62c2c013403987b20ebc163839f07860efc15884410a0610d418d8460805f2cf41bf8b4b14da1b9c374825301121f641a480d880330024017824d0ae2002c01c8b4713622d244878b4503b2006446181cf1686181c0e889d9094202dc22f80bd0daa1aa41f882ab082e1a14035830d0a2a10dc09181db02e901ae2bc844f011e025c049406584d62d245a186070e1a16b418685850af20da2017c00b00722d1c00481cf16860c645a48b450032181c59e8073005e0f6426383a103ae2cf453989b11186073c5a181d1094202dc2b482950706121c00d818100aa0114050852911e6063c15c888f065605ec37486f30daa076a017c00b03a200240e78b4300722d1400c88c3168e2cf45398b49063201cc1ec89b1121e181c4ec80b70ad2034c032829f0bc20fb40dc80a309de01ac0548059078a00bc15c853102fd01ae05a823f0daa09bc03582b10cde076c2b6817e80cb00245a28569016e2d24005801900722d1c0e78b4306322cf4539890f1186181c0e889d909421c342d681b7055e06ac03282450dd20cac06e828f0d9e0dfc028406b80d60efc38740b5967a29cc05186e9005e05fc0b08051111e0dfa039ca731362230c5a5835b1136110a032c26b16922d0c30389d904620c3430e8585066a15e418e403983ae2d140ec817900722d2c19e80a48073002c0eb81d9168a05e401c8019039e07445a38ae31692243c0008b430c0e276405b8295082e077c052868500ca093436a82810be20afc291899d0e0e0752032cae316860c645a4890f0c0e276459e837f14da1b9c0dc86bf03ea0fac4f6816902260c2c37480cd02fd006600481d90d06) (ReplayFast.packedGroup 6 0x2d040e780ad056e137c5a480d306fa0d8c5a381d703b201840088e7b06e60de4040404180322d245a08b4b169a2d1c00381cf1686188c22b80cc8033001c00c81cf169900665a48b4116862d1c5a68019054e2d2c6f58e731b7e334416a83cb037a09c40038da9015a0adc40083631d860cc478281d7174a02e404680111db2020200ccb47168200644e385f100e100666f58e731b7e334416a8b4116860f2c0de8271000e2d245a38b4d1b5202b415b880106c63b0c19880190082027c7ab8b4b03ae2e9405c8f05079202347b5801105e2019473d84511f263b6414140819ed60bc40328f930101027e2f881d115c614fc291828f0ce61794144404196922d1c5a08019000e2d0c5a6890f0be2271c303886f0a5e0a3c020855480e318942ab406585ae032201ec5a510aa29cc38f80708033001c00c81cf169900660038b41013e02c45a6803d16920bc47828deb167e334416a8d6b00320d0c215880100d239cc73d8373032e09c41b18379174a3e4c7b58ed9010100f60038b41168e027c5a180b1169a37ac59f8cd105aa35ac00c8343085620040348e731cf60dcc0cb827106c60de46d48ba5079636fc7c981ad0be2271c0e88f6b16920f2404686251aae155c01e87f1097a1e541bb84f1019e3d5c06b80650182028409440d785e23b3c3c8822f09fa04e412b80f306ea3e2c3b186bd1db23b8a067c5f115c6148c21f40b196822d2c5a482a6813f2cfc24d813d000e2d340ec81d705ae027c5a08b4b16920a9a04fc477013d028659f813d0ad2016413680b10336028410b40c988ee0f5c30840c59742171c0e640bd99a2339432883128163128415581aa800f001c5a640558d060842027c5f10f85004e6688651002501062f586a70aa1001e0038b4100aa010402780b1169221ec4238549168e17c44e3821d0a1a0e3c254828b08b6141c08640b187b202c202acb3f017a2d145a08007169202c4020804f0a920c0c1428b470be2271c0378b430f6a031419f82950abe015442382d307b6172a062c0dd044102f61ec80b196962d045a482a680830104003804f0a9202c45a48b4700de2d02058cb4116960a9c5a440a3968e17c44e385af017a15640598293019e0a341454041809e001c41b883f01462d042a48b47138e0fe442385f10f9202c42968040817b2d1c14789c70be215540bf80d9028d01065a389c71682001c42385f10f92013c2a480411692155448b834c81632d1c4e385f116861ed4058855902fe039c067842f08d20d0423e40b1968e271c2f882870ed630145a440a396962d045a482a6811f042c1064007800e2cf45a0808d168d021637a81a2800f001c5a2812b16962d041538b48810339cc5a38ec3054e0f2422a8f57050500ae5a383d90a1a0e3c16d4007800e2d0459e808d168d004e22e83f5068a355c0154007809e15245a08007010a2d2c1ec8b47169217c44e380a3134626a45858b1100261434150828b067e0cf41c5838d0bb2195c19b86a1014e047c1fd897b079a209c1698a810b96016c08140139bd639cc66882d5009e15240428b4b07b22d1c5a080a3135201846ab83090686065c1388b490be2271c4d185af13420f2476c8ec31eae001c7438b451f262d0c6df82b7079621bc40083630eae0cc427680b1018236a42bb8db304da09cc13088411ad239ec1c0803d1d1e16341178081067e0cf435084db079a093c00987c90cd602f4254848f0a06192c047408196922d1c1e48ed91d862d2c1ec83ed069a0d7c29684ef0102023a05ec45b08f2223c0f1408f86521c843fb87f11d9a12f477187dd011d02c65a189c70be201b406b86f50ace068c3ec8747091d028e0278549010a2d2c1ec8b49168e0f244e38b410be23b0c7ab80071d0e2d147c98deb1ce6334416a8f0501461e5c28682a10a0a0e3c6728da9092e0a2c19f833d062216bc328808d015a026c05884ef0d42047c3908d5704e20ee4121887f018a031c3ad8801017a15dc1de83630eae35a41348073070205ac19486390fba10cc13140a3809e15240428b4b16922d1c1e48f57168a3e4c6f58b411ce6334416a8b431b7e03241e581bd018209c46d48577015a09b415b806310020d8c06f40859682028a003ce87168a3e4c6f5804f0a922d047398cd105aa2cfc6b580d3035a04f400c841f068633940cb83b90ca209c440083630eae03a44dc89a30c4a0c5c0038b4101d2013c4d184b6800f2d2c7ab83d9050a2d1c7618b491db217c41e4808d066216bc2768d57038a02141c0858d045e001c076833a800f33446f580851d0e2d146df80db1d9a3b8c35e820f04b6142c6d4800681db031425740e99ce63a1c6f580d319a20b5459f8d6b00320d0c1dc88010eae065c1388363027a107c3288ce5009e15240d68b451f262d0478280e91682028a074cf57168e3b0c5a48ed90792023419884ed1aae1a540428e7b07021634365820f0d723b8c76687491b5205aa06ec52d10c1013e0278b4481b314b43b540d3967e334416a8d6b003236a46d940a3854e2d22037c50d07b20a2c10e8847138e17c41c782bf111e1d2c0df8784809f028c0378b471682013c2a38b49043a211c4e385f10a1a0f6414584a9071e116c447874b037e1e12051cb4b16822d24153406f968e2d04037808d167901be5a48b47014601bc6e08e7319a22d1c5a0804f011a)))) (q (q (ReplayFast.packedGroup 6 0xf240478b4107963d5c5a58ec300c6334416a865119ca01941a181971aae08ac0198da9018e0bdc11b80eb1db207b400686230c4a37ac02f801300f900365a38b490792334416a80150ca2339403283431aae00cc0cb808f16820f2c0038b4d00c636a406382f7046e03ac761809b1db207b459e833d067e1a847438b45058e181c7ab8b4b001a00440eb821700fa02d401d805f13b2015a006c01500e621bc5a48875168e0f2466882d50ca2339403283431aae00cc0cb808f16820f2c5a680631b52031c17b823701d63b0c04d8ed903da0d041158e87056617c47ab8b4b00de0054039886f169221d45a3808f1682001c5a6806301360d0459e833d067e1a8430385f116960f644da89d9060a01b403f838d0286016c00682fb0ab2047c37a856708ce1f64247888f08b501be02f807d002637ac4e3806f10f6155204dccd105aa00543288ce500ca0d0c6ab8033032e023c5a083cb000e2d340318b47169236a406382f7046e01cc0758b3d1d0e0f245a583d91eae3b0c5a2809d19a2355c00a865119ca031c5a6801110660a8404d409d80fa0fbc02f890f0c4a276405282c70c0e0f6404281d903ae085c35080b50076015a042c86f09260d7c15080850221017e1788f6b1e0a1a5476c805e813736fc05e409384f22d1a047cb49054e2d02040c69500bd01ce5a38073168217c45a48607011a0202045c289052502065a68b4b07b22d0459f8063168a001c59e839b027a02bc05a8295014a01341168217096214541e6823b0a5a187c16e81e501fa03dc103407396920a9c5a040458a020112031c5471699017e27e80598b1a00e436582570ec6002c0794051893a09a40284055872a0af41db404b9f1a09f2020cf8b0209002e7c5800a80733e4c09c403380be0ee2007c54501150036007800c802f2c4400b402d83961fea00cca710071005e5418400802b2d1c00a8b41011a2cf200ac007169a2d140478033005a37ac00b8b4107962d1c2f88b4907923a1c7618cd105aa0b1c3cb80c11b5236fc056809b0262200411b80eb066200540318db3108201f400c8b4716920f2476c80331bd6334416a8007169a023c6d480ad002e2d041e587971b7e04c44008e871d862d14016801500c636cc420807d0b1a35a459f809b046e03ac19884ed058e0f1406087bd01163e4c2f88f6b121e0a9c5a58f5705e20204117857709fa04e412b80f306ea3e2c3b186bd1dc63b3431c85af097a010413982611696020424483d9018200b40a2829510720d341f683a3075a0b9c1768769079e15f4025841280830f34046862507c6355c39082c2803301cc0eb82a7008200645a5404b82be109200ac015027a085c20f4033802e2d045a385f1011e2d240038b45169a1ed44238055078a0b1c02c8b3f10d2030404e87bd0eba0cf419f802d042e0fc40198b4b023e21ec0df80a28067211c5a385f115c600cc04987af00961f2202cc055011e2d145a680070942016400a813f0152047409d826d042e10540b283a681272d1c57187ac80ab2d1c5a080170f6a2d244878385167e2d141e2800705c60aac0718ae3169614b40478b4d027e0154258408f8a8e2d32045c3e900c1004e6d48cd11aae0c246d98b3d00262d02020cb4715c614b42bb834d04c209cc0208b44810300b410b8297082d01ce01682950f0500660038489169a0f641788f570aee09cc1308b411ed63c1476c82831f26052400c82cf09b60f3424683c1049e0b743b4808e80ab04fc1cd829480832d2c244830f010200b41d680bf052900660a481dc802f2d245a08b4d0a8e2d1400b8b4d018201045a68b471686005c0e78b45078a001c16380550ec203043de8267167a0f740ff814b00322d0c5a68017039e1d845a380c1000e2d1416383c50f7a099c59e83dd03fe052c2868b4b07b20e3c1458a730125010659f80150081015648780a680832d0c59f808b00e500d60f5817d05fe0aa414e4017802e2d22010c2890d12085200bc0171689006659e8b4714da2b8c0494017969a2d0c010808b03f201545a18b4d039e2d340508007058e0f145a1802102422cf42508059002e02ec5a080191696143408c8275040600d200ccb470be22cf44258b4314da006457186e7018a0104378828f0ff21db43a580a7016102ee2a38b4c80430f1400382c701422cf44258b47169a2d0c2868b3f0e3602ec0668b4b16820f6401081cf05de0a2c1c78a73012503360508b3d167e1c6c1e28007058e212c5a68b4700420bbc5368b4100322b8c1928289012503160e8836c8177151c5a640b191260e72053c38f01761d72050c0a1169a2d0c2868b47000e0b1c0538b4b16820f6401681cf0ff60a2c1c782950f06220407140a7854e2d02050c5471699027e6bf8d8103860722020c8550081024e5a385f104021f2c1494081858e0e8c0494073967e031405340718cfe04da00ccb3d10aa006202ac055167d01960da806280c30b240bb40418f1e167c288403f82aa04da00cc72b05c9001e5a2800716822d1c0468b3c800f2d340038ba500322d345a08007039e2d0c03283850c46001c5a68ed916922d040e78e7319a20b546d4809b015a0adc26f81d703b201045a380611aae00441848e7b007e0dcc1b180731e0a0202032c0190c46001c5a6804100ca00645a483b5168d019676c8f051ce6334416a8da90136) (ReplayFast.packedGroup 6 0x2459f8b47004a008c3a68b4310de009c4618b49121e14e428a824101c2068c18c8231036e048c37a86f7055e0a3c00180150a5a26c403d807905fe079c2028125000a116a00ac32f000205ec2fa84f880233c14029839900221e0c2af807b04c22d141d280670a2a002459f8013169a09541ec85030afa0f3c21a802b087a048c0d14011801235a45a183cb1b7e069c1d78e7304e20e9428a8013169a09541e48b3f19ca068c1ca801f1ed61bd437b82b705e2140c4008da9013e0d8c29a81ed07a611542c686cb002209ec35c84fd1dc600e400a8257097a03cc3f8800b10461d8c6ab8f5714da226c1708387051100ae24082a905ea109406a81c0804f2d2448785151686068c4ec86f50c4a0442012c013169a008c12680b7039e194c241850d0e99008e5a48b4b054d00865a68b450ad2002459f853f016e21bc303856b0042014c1cc83610726007418f891505120224216402191362b8c48785f10a1d00760048b3f0a7e0b8200ccb47136215ac013401380122cfc59e803d001235a459e8d5503c203941a78023002601945a48b47169a0f641788a7300323c141e48ec3003a3dac1e58ed9168a00b459f871f016e181c0128f5700560d04488839900c20ebc6d48dbf1ce614d426f82f706c607b434a84fd0072095c079800b0ec61b2c2c6845507a637ac3da85e507a20082015c06500122cfc59e8b49168e29cc022802b17b600bc1598b46805f271c2aa402b967a29cc022806b169100960048b3d167e1c7c0684023968e2d240048b3f167a29cc022828f003201945a68b45016e2d2c29f86e7010e226c571883104b20fac237834906d6284c50c81630e9e00bc2ce8091008e213c1cc836706822bdc012401980122cfc59e80651692005c5a38a7300aa2b6c487804513622f6c14780310aaa16bc00c80b2803b2d340378b4707d22d240048b3f168a019405b801d0682014c25c80610046244448a8b3d14e62bdc14f83710372096444a83870512088c37b8a47149207bc0d280ca8047068c37b85e5051100760328b490c0e2d1405b82d9169a01bc27d8b4707d2002459f8b3d14e601140388051004601b4039801d097e0cf41e283f7066e2f6c2aa8771031e00aa00ec0091ad22cf46aa81e101ca0d3c5a282d9169a01bc0328b490c0e01c4009802d079602dc27d80511b7e339401a82f7046e208c59f8a73008a2d1c147801d07d2125416c80b700122cfc29f82e107320e5c19f833d063e19fc0d084090c1e0abc28a8032803b3d5c178886f1e0a3b0c1f4801d1ed63b641fa806d03a202e404a804d005207b434a84fd00e60cf402c8e7308aa1634365876300820544079803b0b0e1ae477187ed1d0e16f2011cb45169a02dc16c806f09f601945a4860700e201440048b3f167a29cc0228b47051e0fa424a81a308120094091831f055e10f41fb802305fe05d40c7889504b101ce029829f066d01b65a4806515da2bdc28a80b700122cfc59e8a73008a2d1c147871f09260a2c19f833d066e195c33f89c5137e0ffc179865d068d01461f482d9016e01440e7850d00c2141424b833f067a13bc0364071968e2cf4539806516922d1405b8009167e2d2c29f86e7010e226c57182e104b20fac1cb831f02d101be0048b3f167a29cc0228b49168e0a3c032801700aa26c448783fd15b62f6c44788950aaa0064059402b87d2123c0e8821702360bfc437866f08e5006e0e7802a8033006459f871f0c1a0c6435985c502f60bcc54086f7003501b633f8063038e2d5a032cb4300122cf45a48b3f169a073c539804500ca00ac4e38b4680cb002459e8b3f0e3e03445a5406384960972030c1cf0541017e5a3881d08d60c4202cc54500e101565398045009301245a34027804e2d1a027c55b02e901365a28b4300ee020c0cc87170ab20b2a025c54501920dbc25a403f89ba00fa024c9b10871003e27e800e808b06bc59e403f8ad608f201ac3951ad22cfc59e8d5507ea208c3f2403388061102016c34f0329007e02a834e80231b2c40980108037007c59f4015883a087a007c45500b1003657183330515001e5a08007167a02345a34007800e00345a6800f168900365a48b4d0a8e2d340068b430a1a00540e7803316963b643a6833d067e2d045a383d9071e001c01f8dc119a2194467280651b5214d4254852d0be20f247618b45058e3a1c7ab82d5068619e40cb86a1005a047c05a80af00360f34024865706a625e44bf823701d600d40f6883300fa017c31285d111d6013a01fcb41168e023459e403396820a9a008c27b008900360318b45001a2d341f4800700c22cf40088b4700662d2c5a0819f026e17c442a8b3f02b605745a480b5052a014c05282d3045a12c402685990b3e145429681a30dee1bd4045403380c62d3400683e9168e2d14003806104f22cf2008c015006621bc3128b490c0e145c4ec8063168a00345a683e9000e018459e8b47121e00440318b45001a2d341f4800700c2024c59e401196962d0409b801102ba029410b808480773e1c0254033801a001c0318b45169a0fa459f8141167a2d1c01f8279169500365a38b41011a0032009cda9055900465a68b470682005419e833f10aa1c7c30385f110de001c4da89d9060a005c1c6801902861aac18a82fb1502299c2b5846304020a140f8400d802a01cc5a48e87168e)) (q (ReplayFast.packedGroup 5 0x2d240048b3f10f600441ec804d168a004c09582f1168e0ed478283cb1d860cfc05b801915c63d5c0068dbf169236a400a400d872e15a42af800d018601d200ccb4d000a2d240048b3f0002003c43d834100d5005e5a68005168e00045a483b500122cfc007887b1686004c19e833f0d420d040018b45016e0ebc02182c70be20e5c18f80170b62017200bcb431692181c3da8b47051e040432b8515001a085c311805680232d241538b4a801f004c1268b4d000a0cf419f86a1016e073c123826900c62d1c5a4800300122cfc0008733168a14341da801104aa0f641b2811f09f600dc2ee82b100b610ec091812f093e128c1a5830707ee003c00d878b0f3100465a482a71695003e59f84490f42060a002cb49001e2d345a380171b520f640018009167e0004008887b168a02dc0028399075e2d0c3da804d002604ac1788f6b1ce63c1476180191686181c6b483cb1b7e089c15b891512222cfc1e4831f078a03c476c86c51eae002a00cc39301ea15a41af81a30dee14ac1444017968a02dc0028399075e014c0048b3f0002004443d8b4d001e0f640018b471d863c1473982f1002604ac5a18dbf07961ed4026801d1eae36a46b48227056e00541c98569044214b419b88470be206fa005cd69034e137c67283950a6a0bdc1b181ed0d2a13f401c825701e6002c3b186cb0b1a1fbc7438756802b35a40d384df07923dac1e28ce51db20e5429a82f706c607b434a84fd0072095c079800b0ec61b2c2c687ef1d0e1d5a008cb4d001e0f640e782a0801f2d241538b4a800b2d245a383b50001000e000800910da2cfa000cdeb169a2d14009824d016e00246b48b3f16923b645a383c9004600945a18dbf0796069c00181d703b215a46d48227056e200411b800106820cf414a8ec30d42184c2ee803f09ba339402d83951ed601a402582f1005207b40028b4913b20ba2002cf05000a0ebc00e8e731eae1154040400580b60e5c18f82e8800300940048d69169a000c6d48227056e2d0c1e58dbf034e37ac4008237168a15a40118b49168e0f2476c8013016e003c5a68b45000615a40028b49168e009400480ab00460764009861307ca085c00089b1121e2cfc218868507fa25dc5a1801711860744437860713b215ac00c804f0b62025c5328a6f0d4a05c439685f4801f3c141b087831d8600847398ce51eae0d8c1ca81ed1ed601a434a804b05e2003a002cb49168e008c5a68003004a00245a18b3f10de27642b5802707b2122c29680490b620ba2001c02500462d1c76c8b491bd62d345a28013049a02dc25a86530482120c3a680671d8600445a68013049a02dc3298483069a) (q (ReplayFast.packedGroup 3 0xc000800f16861ed45a68b4900122cfc43d801107b201345a2801302560bc47b58d6919ca007c15b800d169a00145a48009167e0004007887b16860d04009824d168a000c19f8b47067a1a8400c8015003a3d5c6b48ce5003e0adc73983b51e0a0f2c6df83c91d863b646d4800a80332cfc39980f50abe01d40838123078e16243d08099030e14a200ac009167e16c45a3800116920ed40078b4300ba2d12006cb4d00220f640028b4700022d241da800f1686181c21387b500122cfc43d834100062d1400689cf06f60cdc0ba8bdb111e15543b8805f0e6a0604417400d802e39cc0018001001e2d0c3da8b4d000a) (ReplayFast.packedGroup 2 0x5a080070002151c5a640018002003c0098b4d000a0cf419f86a1168e2d240018009167e1ccc5a2824d016e35a42138011002e002c30983c5052a063403a81070e9e048c6d48227056e003400c83c70b1211241fb87a1013217340c2400b802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408400000600000000000a000000000000080085000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408400000600000000000a000000000000080085000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408400000600000000000a000000000000080085000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 84, 86, 91, 103, 157, 159, 205, 206, 230, 235, 242] 0x408400000600000000000a000000000000080085000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
