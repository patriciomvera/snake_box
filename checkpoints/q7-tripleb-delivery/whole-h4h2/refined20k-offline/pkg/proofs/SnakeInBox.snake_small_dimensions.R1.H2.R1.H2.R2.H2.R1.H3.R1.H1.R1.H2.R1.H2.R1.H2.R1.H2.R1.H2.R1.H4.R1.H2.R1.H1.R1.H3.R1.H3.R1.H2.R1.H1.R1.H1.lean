import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111d3)) (.fork (leaf 0x10c16f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5d64234)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433863) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac738af)) (.fork (leaf 0x13225c4a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4d897) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16228448889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc738af)) (.fork (leaf 0x111197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc217c2d857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11318f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f85d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10216d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x72064)) (.fork (leaf 0x1822844e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde19c31847) (leaf 0x12681c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb255d2b8)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1111e9)) (.fork (leaf 0x11218f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239c53867)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45d89d)) (.fork (leaf 0xda19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6d05a)) (.fork (leaf 0x14227448821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b839)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432825) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba354668c5)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469853)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x12223c46889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d452895)) (.fork (leaf 0xba16c2681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x73066)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc53837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c871) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268c52242e985d22c2a180c0ef02d10bfe10c826c85fb24a40b441e783ce2c1217cc83d178a20d217bc0ff025a05b217ac3f316150bce40282b885e31ab45d686aa85df220458342ed96061e1c5dc878485d712045b7848285d32614173c35b07f50b8e09e816885c32004567883285bf268c52142dd867e2c2216cc1890b110b5e2148b0885a70a4413b42d1960621e43b48b030bfa295c3c342c995a220ca163c1730ff21c7c38b42c3960a1cf43de42c182e61c7c3b38716857f0f241e2816a8577078458242b9935226ac0b442b78ff22f0c0b489a9154d0ace4af82b2856b0df41bf8166856725840b642b18e7a26ac38b4111821e04440b542af923a24840b442ab86d20d940b342a986de0db40b342a79f4a3ed20ecc1d91c010a960ec8dfe854707646fe42a183b237ea14fc1d91bf106660cc8d14853b0664689429583323442144c1991a1d09ae0cc8d0c834f069c6834267834e3412131c1a71a0509860d38d0084b7069c67f41bf837e33a212cc1bf19cd095e0df8ce484a306fc671424d837e3382125c00b19b1070e0e18c828493070c6404247838631fa120c1c318f9068e0d18c60835306a462842378352313a0d6c1ad1885067e0d68c40833730cc0cd819f184908ae0cd8c2084532bfc308422795fe183a053cafd014d088e58080a3042710c4080420f86ea059a106c7cb0e4a1e32105c6fd0dfe2c6a101c105160107f67098e1503b70b9458441d99bea00046fb41d799d61cac67641d59082210c422884702da074648989171635073e0ee8b0480472c040808023020d07365348b0500b22c220e5c9ad135e05a20e4cc5918b6071e3268b06837f33740b98cde834f33ec67e81a58e8a2c3a0d0cceb16aa33b20cecd171a32062e0c5819716061d9458241999a1205dc68541919992331c5a78c9c8017321c00581c10386330c0c88c731906325400581c30346330c0c88cc5195232ac64e8c911902071c6384191996632c46348b3f18d5002e0e481cb038632140e08c77037e319c0d48c57034e06640ce81a1034a06440058fb31f622f9a005c00b17e906460c88c02834b069460641a18342306a0cec19d185506660cc8c3a834f069c62441cb9932321a0e4c1c30382068c6568caf193a321c64a8c8318ea071e6308c591672316a0cdc19b181e05bc608419b8336304a0e1cc7902ea31ea0e0c1a3037e31920d1c1c10386068c0cf819b186a30dc6178c23184a307c60980c11821070e0d68c44838306a462941bf837e06b40d38c46837f06a462a41ad987a000c61f41a9989605c462641a78332068c61c4199833a0664614419d8342067460c41a1834a068460541a5834a069c7d88faf17c9069e0058bf2834b064460041a38332067c6134199833a066460b419d8342067460441a18342068c7d78fad17c5068e0058bf0834306445ff419f8332066c60a4199833a0664603419d833a067c7d68fab17c1067e0058bee833b06445fe419b833230140cd819d1f523e9c5ee419d80162faa0cdc19117f106660cc819b1f563ea45ef419b80162fb20cccbfb03232bf45fb400b95f22fa2004c0091732002a0c6c009172e002a0c4c009172a002a0c2c0091726002a0bfc0091712002a003c00916da002a002c0051656001a0bbc0051652001a0bac005164e001a001c005164a001a000c0011646000a0b9c0011642000a0b8c001163e000a0b7c001163a000a0b6caff15f62c5a0b5cafd15f22c520b4cafb15fe2c4a0b3caf915fa2c420b2cadf0015058e540800a82c329ec005415f91c2001a0aec8df000d056646e800682af236c003415391b2001a0a8c8d7000d0526469800682872344003413f9166000a09ec8b1000504ee4578002827322b400141379156000a09ac759000d04ce3ab800682631d54003412f8ea6001a096c751000d04ae3a7800682531d3400341278e96001a092c749000d048e3a38006822f1c5400141158e22000a089c679000d03fe33a800681fb19cc00340fb8ce2001a07cc66d000d03de335800681eb19a400340ef8c6e000a076c6350005037e318800281bb18bc00140db8c52001a06cc627000d035e312800681ab188c00340d38c42001a068c61f000d033e30e8006819b186c00340cb8c32001a064c617000d031e2f38002818b179400140c38bc2000a060c5d9000502fe00385d7000902f600385d5000902ee00385d3000902e600385d1000902de00385cf000902d600385cd000902ce00185cb000102c600185c9000102be00185c7000102b600185c5000102ae00185c30001024600185c10001023e00485bf001502361798004810b0bc4002408185da001203fc2e9000901f615c800080f70a8c004407982ea001203bc16d000901d60b5800480e305a4002406f82ce0012036c13f000101ae09e800080d304ec000406782720002032c1350001018e099800080c304c4000405f81660012027c0b10009011e0578004808b02b4002404380fa0002020c079000100fe0388004807701bc002402f80da0012016c06b000900ae03480048053019c002402780ca0012012c0630009008e03080048043017c002401f8052000200ec0250001006e0028023000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c0a0ddc1bb160512260b98716855b001c156433986722c22243c9c3161911e64e28b0c88ef1e2c58144758f0a2c0a239c78d160511c63c38b0288df271c586446d831a2bc219bc337161111ae0048af688d3206c583410382062c02080c1011601119e0b8863a88cb1bac58044618dc62c0217cc6e51601095e00485b6848f210c17c41ad84ae091c6688191198e332466986f7196632dc65081ad190d091e1238461048e321c0d68ca31916090420681c9046e067c211822b183a2cbc60f4461993a328464381ac87cb3ad41f28eb6836b06d4581445f959e20041d3445d960a05540f581e688b735343e98d4e820f041c580433b96120cdc19d82d5007605aa22cca6908af290c5e68a3a8847108c618432186423de222ac3211eed091e1238cbc8393072462e440d881a31b2229ca611485114658386490891112e3df8b0488932c1c422881e888f2c3c7aa8a6b1ead0d2673283491ccd11166cf88491b41110e5838b1b086a211c40f44419b3e212c6d0443f8fb208440b6800502d510f66ed82971bb110ee6d68d9f16d636821f9c0a5014220ca031cb0b07e501860318061039d10e61ad8407075110de1b583f883cb0794582443595622ab458d443386b60fe2216c65d059110ae3b3876b02d10a5e14b88a11601109e13e826e8443088410f816680b72c143a0805a86b3034406c890084971de43bd8168838305bc2f541bf8eea1dbc0b441a7960e208c5d8881e80fb2c1c55a8723103501b6036807d02cd068e39c8843106d042e5808203167a042a0d0c3c707862c620ccce6506b2399a005c1a1084e06640d381a919f206fc0058c870346324412581911949002e1258191038232a4660800b19b5109e0ce8d22834334dc69a84271a4a06846934427835233d4133829d04b3067469041a984b2109c1238cc103520704655442799ae091c65d8cb1196633546648b51198d091e0d48ca7190e06b60cd8c8c8353066c0d18c928337091c213842b035206b4211819a8857072462f4427881a31ba211cb09084e108c5808c2f0c1630b2213cb05185e01746164423985a00d4617441f9bce001c6f444199c4200147114417961238bc585830f1c610d1e77383471dd110567a58a591e990c861908f7505de3dca190c321161909267ca818d1f2d070e7ce80091f3d07060d18c97038610340e08c728347092420a81c9034510562068c7088272c1c55a87291035104658281ef009a0aea206cc69014a31aa0f0ccc719921c2c382816c83bb1d0444882e080df2c140ee806f03c110160ba816a88072ad43f78aa487ef057c0b643f590422c1a1f8cf2f09b23cc21f7c67d0cfe05a21f6ca5114810fae161816887d3206458343b1813605aa1d3ca9d179e2a92107c371041d0dee51e8bbd14890d4656689a315390c5e58081cd04262c2218ac999133605a2179c78916050bbe5608b0685cb1bc40b642df9222246c0b641b3937e2c32082cf2f13de3cc206eca5111ce28f202dc7bd160900de3c181b916be06ca01ac05b161100ce386870f163500b63f087e71635007e5828b0906a21474194833703ba01fc037816a803b0ec401a8b03005a007c00e83a7006600dc18a83b0806f2c2419d8a570ec62bac5878a6f05bd00ce0198035160605bc00e801f006e00b41d883a7020a0b941778aeb1606295c5828b0906762c3c29589a30606290c4738767161605a42ce82e905e2037406f8acf15390b9618a83b0820b007401483a702120c5c580810516760dec052802d003e05bc58482dd06760b9453782f287cb25bc4b4816c87b7239c4d68a3c874f0e9c58443d596ae078a1e9c9f113ee2c6a07fc0ff05f203d407b86aa87a30bf454e43cf934e26940b443cd91ce240a1e0c33b16110ece6a98d688763007c1d8836e8213042458043b19612108458543af827204f448143ad9132195c4028310873b233c1ce40ff81fe03f435543ab89b62c62098c13116050e9e2108b0a873f2c0c091813110750e064868380873b2c3c56682b913b90e567af81851ec10e4e5b3826e871b0a2c17f43879d6a0f2c75b43839e5e3cc44fe89ff02d90e0637a898c86f7226444e820286f32c0459d810486df2c2c1fb8b8107e50db63b18a4085e72c3c3a08acf06220bcc4ec40a5814a197c58043659d123a721aecef302fe3bd21a5cf7f06950d56580829102090d0e585837307e50c5e5828343006a2c0c016801f003a05bc1ae8b0906a20cec2958b0f1346295c5758a43148a1d9c47381691616167418b80dd01be2b3c54e4317803a00a41a1831706a90d7600f8343003a00b416e801f06860ec417a4355960a2c04148810486a32c2428e833a869b24b417a431986323e221a5c3191f0d0d1e2198b08858f1d7439e82c6868b277c5874343961210845854341960621e41a142cf859e0d021a1c76902550d064638b0c82572c0c3c4812b0f0d0cd619a8b02826304c409687848247048c581433f88422c2219ec67d0c750cd6099812f0f090cce1fa8b0a86631fcc38b430995ae0c22195c3a516de0e9a194cb050a3a0aea193ca4117b628fa190cf730ac23dd218ec96b16350c667c181891f090c5e00f8033006e00d458182e905de0bc2092c8990621048e09181250f090c562d08b0a86270ae454e4311959e0c263a0883285fb24ac17e4305900a200c0b4430395d6) (ReplayFast.packedGroup 6 0x170e1498b188b830c34183822086672c2c1fc8b7b066516fe52b89048b7b295c2ddc905178e241a2dcc845107116de4228655107116d62fc89050afa03645d186b28b6718fc23345b19616102c1fc45af836604bc237427384da2d7c13945ad8bf6241406d82f2838317bc0e045ab8e6a210c41d45a9826a04a441d42f988ca2ea417c45a794a223142cdc90301aa242a2cac5f90de21aca2c9cb0d14a2263c2bb45898bfa2974481458592fe17f42c245878de20bda2c2c64b11021ab22c1c7410cba2b5c419458196020a34080457d81b2035435740fd88d203f41fa457b8dde19143584577961a15042b345758e7220ea2b9c2190a4d15be5258a44837b2c0c0db8b53037915ae16583c5075115a62f981c08acf2c34237847911821c9c0b6456388f205640d945618e4e12aa2acc993132a05a22abc8bd0941155643a85538ed221c22a7c651108a153641e8bb71071152e03c84828a9307d40fd82be8a8327ac4f6816c87ab2c141ea82ba8a7f14d4298808b065514e601c817d006114de0a581ba843b087410d81668a6b07ac0f782be8a67056c0a0453183d607bc0b5452f889e14b62ad85508a4f0a2c13e817b04f10bbe1778561161914965598997153d148e4cf89a102d104fe09f813b092914861c38ec08a3f3c3c79042a19e063b7c150451b9d763b2a28cce911d55145e7488ea48a2b39ac740451183fa3952286ce411ca9107e7208e5a882f107c20b44c59b4a36e2261cda51b7d130625b8d8e897f35ec6c744bd9af63652135c26b1ad106760ce8d44887b34ac6a24419833a34fa14fcd2b1a7d098613084c51d25098611b84c31d0508de11b843d1cd908de0fe84191cad07f60fe823704c20a7c70541fd83fa390a11bc4bb046e13046e844bb897612fc6dd44bb897212f46d344b9896e12ec6c844b7896e12e46be44b784d612dc6b5426b84b609ac6aa425b833a096c6a0419d849a0674696438192f605fc1c0443f8faa082421f43318eda26540b9873d0e460cc219ec92b0c7e05c43fd86590679133653b8614882b2b6c498439595b61992153c5a70a19066e0cd84cc8393066c65b81c9082a333a126c19b049a0a9c65c4321872a0c82264c3950991108e21184c88a1f3cb479e45099e563cf2281cf2d1e7514067958f3a89fb3c2478d44fb9e123c6227cced7054913de7598ec689eb3acc76244f39d623b12278ce891d3d13be7308e7689d7398c73c44e9852a39320eccdc503b1138e6e381d889ab36746d844d39b3636c2268cd9d1b65002e0058d60899f002c6af44cd996e09320cdc4cd0336323a266cc8b1945070e7c681c2853b3e2c0e142679f1a3e4212ccf8b1f2106a60d48d48845706a46a3400b8352002c6a541ad845634ba0d4c4cd04b20a7413381ad035233da266c22b1a65132e1158d3083873e3c0e143199f020c62190cf71064113267b7832088ab3db422a44c79ed611521cacf490729108e7a38394881b3d0c211435d9e821032152cee505490a8e77182a2868f3b841ae83471dd90d761ae8ef8898b39fc261ce69087b394c20cc1fd1c7d0a5670882948513383c14442639c1a098a20bce0904c107f614f84170832381c0fe8e16883310647124417882e38ca0eccdd703b109466ea82508483374c120441f9b9e08da14fc4c1053e107c6e6843d1bb9107e20f8dea898336dc25fcda3097b363425dcd790973359c25bcd5104d734f412dc19d1a51093666681c8833b10540ce826b04b633bc665824c833b067468d4415996a0a9e6458c9e833f307c0cf4249983a067a0e1c2a7038609247cd41c383863e8a153c2a7082a09247cc441583863e821cac3951eba10547a94395872a3d9a211c4231eb610547a84423872a3d92206c40d1eb210547a7440d872a3d8a152c2a5068e3bc2152c35d1df90a8e15183471ddd0a8e1ae8efa85430a841a38eea85430d7477b4295852a0a840fe8e1e854310647164295882e38ea144c289052a07f470e4295883238aa144c4171c71098e131828903fa386a144c4191c51098e20b8e3684c3098413181fd1c31098e20c8e2684c3105c71a41d983b2098421e8de484c3107c6f94251854a094421e8de284a3107c6f842418546090421e8de08483107c6f74237854208dc21e8dde846f107c6f6422b84560a540d68cf304c508ae0ce8d1e83930724144826104a233c20e4c19d1a39067e120840d039208dc0cf822b084512d63968b068967268439187f909110b5e47582d705e9020e0b880a101050d860b8808906c2020a258c171067912be5268a61148108361068b02856305cc158448199921bdc663408d84de2d841394081961a0204046848086f30de408442eb85d62c32163c9ab058d12b640f8b068957207458344a990462c1a003c0071151129e3e18b04894b1f1458244a38f1e2c0a250c0011169127e4e08b0c893b276c587449b93c62c3a24cc9dd161d125e0c48ae0892b2764587449393c22c3a0c6c18d0b5d0ff61fe8b0a87f70fec58543f987f22c2a248c1750cf5029e05280a6857b000415e448f814a2bfc330448d800618aa245c17f131911f623e8b0c828305cc0a0416f82e2020a018c16f0061078e0f18b04890b1214586447b88f62c3223fc47f1619120e2418b0c830b061429c41df83be2c120dec1bd160506de0db8b0280e7000c03941b98372))) (q (ReplayFast.packedGroup 6 0xd4c584435786ae2c22124c51b04911c5e58c851303e20aea2cfc59f16151c5641c8bb3106d1c4e3f6865b0b65061e580828d020d060e0c1818702cd1c4653481bf14750fa65e083e8861f0c3c5844085810a05aa387cd8b088a364c6d44691960617f434842c98cb62014164443b9b5e10ec6c58d928e1b150424945f582ce00c22aec55d0bea05b21d5cf2f1e620fc41d544b5857212d209ec13d0e562c0a374c4dd161e05ac4fe86e88dff1b6c78a46fd85aa0efa37ac2cb0de91bee40086f995a22aa21dcc3bb16e20ee237ac3a9166e0e8a2fdc8cf0bf51bce449883286532c3c24d8bb50931007e582801f16122c14028851d078200fc19446ed90ee192c35646eb8fee2adc55441dd814a028c0ee46e9800605b2373c8cf09411b9655a8aa8803f016400f46e394a2190a370c297107512d65668aa886032644370414d8146040a022c203008a040209ec14d096a2c32063c0c7027a0c02370cacd05fa2aa21b5cb0b08160dac199466b959e2a72324c98506b60ff22e4c35b084219222abcd4d1a9e0824108816a8a4b10c405183b485cb1bbc1724077836a01dc0db436181420d8202ec05d16110c4e567831289f3167429244cb8a46155a0ebc97b13062c6a0d6c1d71a762c145818d270c2a06b46a18d56888f111c2e442a18cd613e2124c2490cd60a821aec44706b90d1e3358346882f075c26541fd8bce105a0cfc1d70bce067c0fe8e5a84c7179c13142898bce0a22274c5e709d108ae0eb822a8dbf075c0d6419d833e075c0ce41a983ae06a2130c19f0bce075c1308ea48a23067c0eb85e70a2113060eb819f098112e60eb819f097108de0cf81d70bce08dc7404419833e075c20c44bb83ae067c25d426b83ae067c135425b83ae067c12d424d83ae067c126419183ae067c0c844b783ae067c25b8d948847111c2114321888e0c82264c44709911036223840c89fb092427e44fb849213ea151c66b05450a963358ed905491b761248f048db7092478346cb8d0a1a1c0b4446d930611b2364c6850d0e072a363c8770d5100ae0da802b03751b0e0c7819302cd139e2738a59064d1b0633f87750ad11af642c885502d91ae621082f4834f2c1c3f48845034d1aa644a877310e11a9e491892502d11a961ad82bf06551a8e4008ad1153910ce585840b08651a86567874110751a7e205832a8d2b332437b8cc683933a341c381c88d270a2c13a4691910211c2330cf2f0cc23cc2347c19f03ae096c1d9826b08b634ea346ce3d1c890b9e585840b05cd1a0e124866b1e1a39445848e471cb239d47438e991d5a3b0476982a31e0e3c5433c8f111e0a0d1c7678ebf1d523a54742867b9cde39c41a48e3d0a1919e62238f290c3e143c264840d0cd30c64263834b0cd119de41a8bc11065066e44987ff033519d63f88b068ce7295c2e84671908a194441b466f8b4a16741d3466588420d6c1da44cf94a22912005c1d7099e19bc69c866d0cca002a337c22b001519b630a8d2484933bfc4d88f0083af33ac1248ceb19da19b40eb8b068cdb05345814249961a12d4676419f833e17fc124466b9dba261476d46699f26070a332c1ad0351012e22d8d26803b012c00e80308cc7394472c4661941e28340b640f5960e211422480f51071197e0ca8197147914de0f585368cb3185c2b5816a8c9f2b3c4d18aa88c9b22dc46584a082a30544249464988160ffa2e7cb0d0e4e22f40d945cd960a17343a085cf037d0b060b483cf0e7e0b02230cb0302d210ac38f80d281af033406b84608c872c340b685671182057c485463d95a217922cac6f10bf2165431dcba30d5d16e632885b88c731bcc37a8b1a8c63071c325832a8ac318c45d185608093007402480308c6f108458446358cae12c2319c8810bfa0bc22b0cb0710861582318cb0710861c9c1fa42ed9606297439482ec8c5f2c0c2fe8a57085604aa0a9c90502a6240a106cb030ec608322efc169037e1cbc2ef462d91122204138817b160504b6234812d095918ae06c80d50d5505460a884948c531bec37c8b1a8c4f2c2c18580638842018a312c1a503c5188e567857489470d3c0b5420d96061f2c392820d173e128a310c7cb02d9187e79c8f1d1e45187632b81be8abf3c8c79942019a9a08046a7455d9b3e21346d042d98aba0b620c6c55f0319072674a8ea91d7d066e32b88328323066c0c881c88c3735343ee8d4e8c332c0c0bd86108c2f022c1e4832a8c2b35340f98d4e87af3ad41eb8eb68c232c0c0b58531007a06f22efc1cb0bbd183e5828737092604cc25245e39602028c08045cd8bc62c1223bc5cd08ed178612c829c80b72c1402d87410bc118266a687d91a9d18066bb8d7e8bf7076c1df45ef935a17ba2facd9f109e36822f8ca571479091e39a82468bdf22ec25045ed861a0c1c0b345eb842a085c0b345e99a9a1f546a745e79c060b3c702412795a219742168127107117965518bdb1541178e3a08a6900b6178606684a48bb721042ed4575908615d2097c12f07e917762ee8b008bbf05a438d84888bbb0a4408045db908e2c6a2ecce990baf3ab476045d588522c022e9c291032a09b229cc0570a710bfe14682fe81a711c406984728ba310ac51e45cf8cb620ca2e6cbaf05e5172e7938f3687c30f840b545c98846103418c84c704b20d2c14e45c7908a05b22e2c8450921) (q (ReplayFast.packedGroup 6 0x111e45284468a2b1e9428a419f9112321c2f3819e89e31e9427843658f4a0d920cecc87033909863d28c871112179c1304511990e222428844c1990e222426044b9990e222425c4419990e106225dcc87111212ea135cc87111209aa12dcc8704b506466438190876722241d944b79112321c25b400b9112002c6b88d888633229418c434b914a0d2a461c7a51d0922e64448d6e916b22246b648b38f4a3a1a35bc68105ca1ada458c42905e9171e42185c68283051c0a0428795ae1e0a04bc2870232025a334c425068508de44487a5190e394411b44c9914a132433448af93462c3a456c35f0f7922ae39181b28c07268c22c41c18c060702261c4c30481117e4d1845e915329444cb8a3c885f224c3f4855484af10bc12b48a7932e133a452cb0f1ef62b647be443b9b3210ea450c645113b0bdc2ea454995d2268c55241ff8a9207fc0d045d58d622e7435a413596161a042ea836e825f04d4097435986b203645e6890883031ddc0c08b0485ef11a417b84ac8a67051c29948899ac619d46b248859cca244473348838b4a1674553487b8dfe3c9a1b6ca5706d921d643e800690e71dcc22c486b961a27ac2374869898a07f2432c517049121861de8b41077d2176146827290b72c2c21483fa90b32c2428e830b066d215e6438b0119621a5412d424d849a321a42ac6dd1cb9213e585840b07f1213647388e902d1212e0b380a1076920d65868a5108dd093612681910d2a32ca418c65d12b90ffe21083fe905f29a44c78a40905b1de42444825868a2f2c24945839132160a411c2411b5236f2410c72f1e21207e1da8b7f076d205640a8a9c903b0724397481b8e822792096c44902590e860a3847c80bf0e8402f83a88483179c12041fd8bce07f2128c5e704a1138e2f384e283b3179c0ec45118bce144211bc5e7046d20665878acf0f0517d62f685f4902b2f0c553441d883a04840864761960e192c3b04053851609b2018c0530061202644c87410ca219da0c3c0a3030d1ff639d84b28feb127c2b1813502d91fc61df804707690ffe203835b07fd1f9e5878acf0e7e05423f2c5fd0d591f8e55b891f15411f7e58080590bb91f76340887710e11f6e4cd86c08c0336b421d84450c011c66580805902151b8613883930dc11af635e8b0688e735343f28d4e81a7034c38c84728fb32c3c24a8bd309391f5e44c8741107d147e7998f35020a3c3428f47d59e5e3cc44ff87a2894739947338199094504f609e8b068fa700140b647d18eb20a5c13a47cd832e0e323e5ca4b14c6291a3e3c7f90ff605a23e2cf110abd1f0e73282df1ccd1f0602c83368f7f1cfc244464f8fde193a270c52b09c2290a3dec37715391ee6177855b15491c1e38485f90d551c0638087070705179e6e587591b9106a62f381a90f62350a0d4c1a91ab51ec66a68d4f1a762d9469c47a59cfa0ddc73d47a39e5e0dd4798452b8a562c222b4c6870ad11e86165847a8a770bbc29d8aa4893f2c3424f8bc908f11a2e05281db12b610c41da46898d121a2c0b4479d9612016421483368f3307c40f68b1888cf19042334797948a2eec51d4023960210940114761960e2adc44087f90ec11e3e74c8f371d5a3c9c760875d0dfd1e36585835b08420ff21c9c39304e11e2e58584290bda0dba1fecb0b05f60ff2096c12d02d91e2656787ef0aea171c41d4787852e0a2c41c455395d2224c34085528f0b2ba412588930d0221c218ec9650639017653486210ec61f2201ac05d006a2c023c1cb0f0e8229a424a45d1839a073a1bbc37716150ff620383fc83ff07dc0ff82be89ab294c2e844d189aa13446cf8da11b2e2dac6c541b3961a2ad40d940fb960e2ad407e40118d5e03ec356400f801e004410782db08420ed236dca9f178a2a9a27ecb0b06e21ae227dce651232399a152c2a509f9098e15284fa84830904131422b8456356a2f3c1a91ab913f636d84fc868f1b6c78b4295868e3aec76842898512179c14a8e4e8f030a2472546dd851239221a3c3470db90a8e76a82a28a572c3c534852b16091d664448b068ea302dc3a84745862a1d6228dc8cb0a35132e05884ca8dd319d433546c78d021b1a307c60f161d13e62d284f88a6f14dc581462d9616108417d83fa8ac3158458345ef90ee18b22b9c8e70bdd152e2ce8572828b2c340a2854a8c0f23a4303443d81661d121bac4df0dd1020e10b83750105041e20b843c812f2c0404b81068eff2b34553477194ae054a3b6c8c514a2240a3b2c7f7153d1d8638f84688ebf2c1c325888108251d7676982a28ea31d44586475b80ae00c23acc169037e1cec3f586c08eaf295c2fe89028eab247c55b863d8fde18f23a6c91f0e991d4e0a9816c8ea31504393849e8d831c8c244466f934619ba303c6070d811d3e0a8816c8e9b072c55b86f98fde1be23a5c74502d11d26226844f02cd14b6296852f089a059a1f4cb0707d211a23a3c42907fd1d1605780ab0fd60b022c4c8c50b110426580810716620422150c2a109f51d0e0828b0e86af0d4c1ab8b188c17096c13583b30c2a34e202ec05d0c162c12398cebf0e5f1b7476783468e5b2814798402d9a9a00b46a7472b960201641aa471d8d622e6c35946218f9e188238cc13302d904766648cc7023a1a54580455987062c3a1abce6506ae399a28dc559117212821a9ce671cca) (ReplayFast.packedGroup 6 0xeaa24dc49b176e0d12379cad70de5280e36e85d98dfe39742ec4a0196020a443f5486f90da21bc51d49f78bf21bc435746ed8d0e1bb24f7c9251246092c4f749f58cba20e23a6cae90e9907ce0f9848c93e717e435749f190022b3c2a449ef95322a5422b49e9802a004c00b861093cb26141fd49e39ce613c24f0c8f5111321a42228b0684c3098444444c1960e1304222886893bf1d64325846893bb168458549db961e268c02d41519066054441d49d98c9209ca15ec3070579187644c8b0f0e8204fc30e883280b72c3c5678b050e820c44350805b02a303e40a84315918a25fc5288a41120617cc18a462d800a171a251c4a302ea1f0a207c40f0c59275e14b82728cdf2b3c33749d58fd6059a1f6c84d07d9263652283270eea072a2d4c6ff1e223c9c791861f1319054624981510b5205b2133ce591221070e13381c293a705a44e8c72307e9130e22284c2939f3afc151496185ca175241ec7330545112e4e8844a8bb339cc2ec46678cce1f0a39ac735108620f2323c64712c224fa4e6c0a50621271e110827d04f10a763a0815084b3096414e483d907a2eac2d5470f8e1e09024e2c5f302d11bb64bf85f30dd91d1e17d874686ff064414f437d9ce622e20c1c37d06fe060a4e1c09d02dd1a4e0bd869293830a5c13b49bf8fd21f724dace3d1165269e1af81a1077525d67578ec08cc7198c4a548b3883e230c3f9ce510a190d2e799834a88cf1a14233443f887e35321a1cb0b08420d0a042c085161519265858b6912e9154e43c85528a671924585451b934e1fcc29944e3815a02c428d428989c60a220ecc1d9051113a627184e88633076427442678632099a12cc31904b113c645984f0933b22cc74d48b991663a62115c22b117106a60d488b884a3370c12848b59ab222d24cacad9161d0ffe17d83fe8bbf1f1c2ef48f3937e2c2a412c9b516151fae4798b008ea302ec3a844cb815a132a10dc44f04351b064ca86c08cb71fac32d47ed8c7e1fb21acc825161d0346068835889c329642704573924615ca114c0350451183601a8aff0c19089e01a8226879f0f3c4ce49bf86ce213a4dec90f121a176a379c73f0de526d61b3840b0665234e4698f308de7197437941118222080a4d9c17d02f2059a499c9331e5d26ae44889a98fd221c23c7cda90985025e04b8b00888f1404739844711661e3a480c909179a24024d0c3050e7e10b24cfc73d0965172e28085ca933b213446f81689147228c23543b3876612f21fec36707f9263679987a5881a0d743d2498b881a0d2a3c1cb0f15ae233c4d2878293132b5c32e88990e8219da2ecc8b30bb21d720dcc1bb165a06e20d6c1ad1169230e73888c2926f29443bc877b109a24da4c1c4451b51221e5828d3b0c2a08da2f0cb0b06b6101c1fd446d95c62954443846c890b1cbc79b8f11081a3c8c1908f330632178222ac1810dc10d2e190835d06321154133834b038511fe586848516a611fa415c5c7105620a40a849818a9e15d40b6497d8e7e0fba4bcc5a50b3a2adc54f49778e462722042c30f010925d621085c1068525ce5d381a28dc31b843ac84ac8ccf05dc25144cd899a199a4a3c6390ba913164a38b0083fb13140fe44059e5e3cc41c184df09ba10124b8ca51105d23964728b008307060c137421b82f2086a4b5c299020125a626e848492cb0d1c793495f84f609e2262c92709891b063f586c092bb27cc31c495b93fe0dd24acc11b163124de18a893692af0d6c0d083be92ab072c4a8c1bf08ad253652c8936867f37041284085867e0d0a01fc03f0109212e6ab88b4841f083c425443f887e353a4a5ce6f1185252655b87fb153d251e14c8222928b0a7c1d9406396160dcc0318b0a861f0c3c585493b9d2a3aa249bca41177e291249aca51131e133c5df8a40926723bc79848f185421d74478493187663602496cb0119621a5425b45378a6e05aa493c3b3097d246e1ad83b1857e0ec22f0c5e106ba246622a834a87d72c140df83ea922339bc4618e94869f39941a78e668c83190446148f9800a07821d8c3bf07760b541d842419b7a090247acc9d160232c434a84c0857b0b6c15e44cf931e133a25dc4bb03f91d3e307874e91e7027c08048f18a021bfc2e5c5cb088d23be26e84df02d523b62fc89048e673a5c75483871d7d1b0639f86c08e37026408445338e361ccc416421b843614ca475cab70c9d239605181008a23144411b851511c70d2471e46eb93462ba456686ea91c3143428a48df91761b9a3b2cab70ec921266cf88491b4101ee136807b04dd1ffe146826c8aa720042a947db90061cec244412b960617f452b812a88cf1ffc23347cf961e1cdc4ff882487d31ca41f445f796061f3c2fb82f28cf734e433d8b048cb71dbc39d87da88cf196c233467b883219ea3d2c32108aa1e9233dc3b30096182a320ce511612391c72c867a88d7262423546358c8218d213ac75904e923760ba816c91b7083c17a46b986ee1ae246cc7ef159e179246bc33d1601235613d828104e9234e4fa89fb16350a1e1438b0e91a305442e348cd84f60a0c13a47ed8fda18d2463c27b050609c2452c84305c922261c382488f4b0c641a585e08a3f2c3c78e8f230a3d131e263834a8cd319a4585468f8a922c3a305c889190e182a33cc8a50cf11a0e45287a50d05179e4448c870d1d)))) (q (q (ReplayFast.packedGroup 6 0x1ca43484af18b5a05b247cc11d0c3623e40fc41fb83f62c62577c2ef0ab62482576c1ff0f0915462ad835f0af2154203ac07900ea2b8a53ac531057510e658281ef14e90b361668438857b0b1415e4533884214ca549c35b0ad511c62fe847094b71084584476d8be61db2371c6e3161925a6586855b11de25a4175814b02d527760ed881892d32c34165896891932c041bb8a6e8ebf022c52d429d853a2c3a27cc1d512091356582853515c503e641d80f9106511e646284790ff61fe4464447988f22c2c26a830f161213e4585842106dd13564ee8923124a265c57684d515261d7a576c9230ebe23a43e349dd93ba0ddc3138b0895d71614440864b175a0f3a4d2cb030bfa0bb200fc01f1611237e4d288de95c72c140f28b3503cd237630d88dd03f116462c8825695c31da43b1818b00a62c1256fc763134629a4521449b89362c3a56dc99715b511de58187630c4211da1f2c3e500060f82529cb07156e192c25640d396062c343948a53157a10ac069421f843e050256ec2fd0df52b6e55a8920836729740d94ad9800a14c2484cbc91211069e5838645034d2b560d2867695932c2c18583428f7f1cfc3df881110752b1e1b08166958b0bbc29e8aa495870dcc3de4ac1830214ac5de8506957b2c343948a530ac506ce0d98b0c8eff2b343bf8bc315392aee36c883694ab39147398e591172252c74a8a5495731cbc1c38ebe94d7265c2014a47960606043b981bd0a6a2c1250dc70111a5285e57481cb0be1283e43083bd014a224c17041e9853201640f44a0d8c7e1752485ca6b121526fe2b28a0e83732c0c0a581eb0371012602481668ecb1a9c3b2467b85fa0d42305c24d0cf5179e2f3860b160524be3ac887704dd08ae1158d4d03521b7c6938d2516c6353a1b1c363125d142e52c850a8f431e845864785942e2c12261c4c3160d18765de861c896f20043c2426b84d612da055c0ab1435264e1358a468d6f02dc35b45ad8b5a2c0a47dc0b11419060e5c281828e3f1fdc47d456981661c7a048c0910ad1017e02f8b0a8a0f141c58249838616260a373c9930dcd0ff61fe8b0a923b224c4df48df923a237a375c91f0dd524865528bd1153d1b6614b86d88a730c3429c446d956211b2233c92108cd0f861f08eb487a302b40598acd07a12ace00b801303f12abe00d801903f12aae582832f065a0b5429881e28adf29842b74aa7960a01340f3802f02192a8e2bf856d0f312a1615f88609507295c3b183269503265c4b6496393462c3a011cb010146008a4a2cb0d13222ad42bb417782ee0f9233dc67b12890e064b18987070103ee5838b0d0c861c8c07d48fb95d21b1a245c8fb09150d065818a570bfa0d0238fcb030856295c38f4a7f9746288253ec40908021e623d0c8ef0f4205aa1f0ceb707ae0f8253dc7f7156a2a9253ccb07156a158253bc169109a0fbc2f9815305ca1aba224c449160d29d602882ba94e72c1414884108e3f1c7c3484a6f961616845374a71960210a402c804494df0c2c4584a6b973a241a224c645089115a6474824b0ad10d365858b0908423cfc5858b09061616841a64159921a05644854a6582da0b7c4764a63961610a41fd4a1787aa07940288a16947f079401281ce921f243c51f47af8f5e297e5ae81de8d6321dc35786b10bf219142a04a5b87920e9202fc40b10b500fe02f803f07511aa657486a88be31da42f84a559d5e13dc15085010846070c263840d1e6e3c9c37f875d149f0e1c7604a4d816a02dc16f48b191622c2a4b6ca5106f5251669c8b051606349422d894492cf259c4b68b1a8dcf22f43734a498b322c2a523c4b704811b963fb86e49483140c793812e83671ca40d949bd8bb6125a1d0c3a116191f0658484310f81262e0f181a507aa147e4498676825f3c747898f230a3e3ce44c540fd81fa04bc0b6490f97ae28f2486c14902be12620eac90f121a0752096cb07095a26f40964a398eb209f43564a13960a05ec50946019afe36643004a358032004c04c82bf07750fa6583888107d128c6187836e945b192c4bf893e94572c040b38055008906ee52c8a570375260e18788a8896f093420b8d431096360425b8983160d10be206842e94532c0421487de944f224c093464792fe191a2eccf370dba17647934a2383b6255a4b5c0f70a991ade05c85f90d6d130e25c84c28e372c04087871a91a7234c7974557960202744b541b983722c0a264c1a503c910be57484c8840310bc0bd8b0283f335346a785571606116c582820103f11b6605286d9020119ae400866a8a0f07bc02883d4831b141c0c64651959e194441f4a21960e2ad42554a1f851a17ac1394497886a125a09acb0b061604d2487c5db121e07521e7c97f0bfa1aaa179c5fd05e50abe15783ce94370ae43df4a19878201fc19b49a9834a10b23d7c2970f5d0dc644989a8857b0dc415e4a1782aa05aa509c79903c9284630d847302d9170e14d82568b130a0c2e1447992fe1622069c0d308f1281e3fb8ab7140d07e60fc816a83eb07d458c48c992fe282224bc4971635128646484a08f5f06943d781ce830b135c0c248e59602016414c88e48e5b1cb479747f38fe61452507c5711631095e2b88256941b0ae43734111960201bc08848e5960210c44724a098bfa295c4268902940f2a8c5ec8a9e84a336a41284a058802) (q (ReplayFast.packedGroup 6 0x2a0d4c1a91b0517460d48d848b9306a400544bd8bce12f225fc5e7097d09362f38d80820f09340834417849a105a0c8c191020d109e05d8426809b013458240cd819a2c3a06bc0d71601163e3b48a468ad3272c58244c3801a270a135c26b098501862bc806083bf29a40ef4557861617222a3c30b12d914f6294858e889f29a42e8421f889e087a0d9c1b3161902ae40180aa87b30c3c1ec4527815a23ea28ac9250c6911ae573846a8a1b239c46f4091815a0242276c0af0ad1116605b86bc884f1884392879088231a9c4bc439b8b4a2c2a19bc92b0e25076619f81d88583064420b417d9b161114592414f8cba2b5c3eb411585fa1a8a033cae9134619aa030c9950d1d016e02d806111922c22026cb01084a1044026817902fa2752030c11505822c240308b0b0b3a2762030cb09022a2c2c02d8b01084a0b0454c8a95124a248c12589ef0a562c3c0e6845903be2c1419b817300ce01ac030814f0d4e21345918439147a2964040816b0e361bb4583408196120b540408338866f2c1458084250fd62c242f687c105b628ac19b8202804f009c0b5411580b62c041488b05051a0a5c54d8925124606fc4e5405b960e249454a805b1246092c48e405b80b62c2c2ce8b0900c5016e58382c116161674213817b15362f3c27682c100b605cc5478a9b06ee0454585859d161217042f6833304e60a5c1f9839b02dd13b62768649161113b64ef826e884f109c585859d16122b22213ca95124a248c58281bf0c062c3a02dca8f15322a6c2138b0f00b60b0449186a709d9016e582861d113229a402d44ed82f60fbc585859d160e192c276826f0c922c22276c97f0be628e2213cb0b0b3a109c5848ac8884f0b045858a95084e0864353859d09da181c35344ed960a1a4c3ac8b070c9625fc57d442784322c2c2ce84270a4e06045828603161d12e628a84c10a19120e25c888885832c0c4918925152a2a6458482c10ce61d8442643d98a5613b419343a9960629041a0877102d90b2e5808429090501fe29882cb00fe0f641f383a883bf07342958b0503be2d742e844e1960a0a5c0d287ae8587086c2f640cd960a0b0c39e84a5019a1d3a262c59d1049120e58080590aad017e187805f161102c605886811601103e2078b0a85832c2c1b98a490c4d02c656784c513462ba405886810d0a1a1c36587490e7e268c400817316162c242188ae900b20da439582910bba29c43f580a503ba17b441b86690a8e14f4583873f105a04f40b9824b15a60b044228b0d16060cdc29584e10906124a3a4c8731609120e4ad8482866f2c2419b833b05b601bc0be81668b172c2c2c5840907f102ce0d28140816321b45848b4300b228ec2958431098a268c5348ae9016202cc42685f107b6296406e89b306720cdc5818b0b061a2c3402c84310d020a4453887eb0bda1d240bc8147010229d24d9cb0300b2000421882d516161a041488a710fd614c44d982ba9687131457489a310e62c1251dca3b061e19a42ce8b0a9477131457489a310da28ea43fc98507f11bd632685c6878b0f1437a44c594922b2458443699602016426243619616108417383610bd9024e043809306d2085c0b7400790fe001a47dc0b305fa23ea5a0cea103910b8e06f82e28ea32c3455a8991128a05b45e4875081a317e406886aa948317f4008470d8fd2224c2a745bf8c2a2c121bcc84d0b7d00ee3868b0e804f009c01d83789187230c728850c85370a6c12b49db868e29024e5cb0f14d2276a418c9dd07691f26455884c8e77226439d842c8c6b201431a479995ae20c21efc8bd02d10f661ef83d90f31112e4e5844a8d670c1454e45c98b42172231dc63b0d65035e06b86050f911c6e58084250e35170e15f816b0b860efa59fc30f07f51af605f86bc938717ac4e14b3d92fe1dc252fca5f039d238e7288b0909d613bc47186dc92db0c3c4b649f595a227d203fc79d00fe0f0218ec31d09212c5e5828d3908b62cc24afcb0502f62c5a1e6ca51117a0f32253c8e70dcd04ce0998129094d0a164c28332804b0a144af4021804200940db4b158b2a2c52305c60b097d2cee58b85791675095e294825696770d7c1d84b39962e2c12435cb0d118221aa59bc1a509a913961878a5909ca0dea455c8ab161905de0bb83e092cf259c75a44eb89d6394472e447d8b8e153214fc24d053d042e167847c81cf039c0854b33821e026408649eb961a23044f5846e9663350c425446f88de2c322e1c2d51611163e2c785c2965f0c2c596cae91657268c4394187960210940c34b29960e1fbc4d18aee893b2c3c24c8bd709391dc62fe8770964f226432e8676964b365c6d642f394ae0bca20dc41b0786218257bc30b15ed2c8e125884d1151237623988dc950b0d6c5424b21829e079a58fc2e515e52c761858532903729a440d4835961a263c2a0816d118220d20cdc995034a08fc0cd4b1782aa07ac5714b15928a1bbc57945938382164a579c87715e52c4e0af890a96232304485447188e22c0a57fc16d0b8e195441f4afd960617f423a4afb8be60bc257cc84d14792bde1878934947f14ac5348a3e95eb06945714487909a2a02237c46f1762121a569c7790d810be617c8b0088d72b4c44b8a6708d5174629585d092cf259c75b491b8842246a29dc9950a7511ee0a5847a95e719142ea469194ba) (ReplayFast.packedGroup 6 0x2c341ad8b09112a2c0c00f82f508ae0c3c18385ed0a56077c487804d028e1f940358a59010205ac022401f9602007c022489596160bd4444c30b05811606580842501461602226c44d057920b6574805b11d5200e310847090031a9c50347e18006032c15f87e08fcb07ac59047e18c621ad2169cb030e520b4a3e0c6c1161d1ec63828af28c5b18b429847af819627ca064c0c90d691e764c88a7a8ea302dc05d80bf0ea11d1e05285dc89ff05b456c81e68953296427f837a85f734e458284a908320bea240c4a909011c261d3805b1551120669c8b051962327434a84190901101e1b384070e8d009e02280268e031c042ac870911a51e467508ea88f0304740fc477d90ee28323b0c401081229f458c851305751d3e0be8d770c01007e584830b003d17de5818a570bed0ede1db8b8307791d26585859915911c6658082910e311cce2ce82a68e3b1aac07b87148d671c1432286aa8083071c020892f05e11a8e14b889304d909d613a84488d1f23844b786668b0f12fc493811d087d0616103818488d312b423485870ba9138641c871509c220da240cb011962120417d448f81f2123c41945f19e5e282c79845e19d421cca285c9290d4513c622984f08993041c58b8d2683cb079458544a99a721a3a238c63508a7394472c422387ce2c2a02acb0100aa088a1f3c30b084216841b743bb852e225413643618af20dcc1dd42fb9262012c12642d396062974238411b9266046c1d542c1861e17c2083c107109622d43d8829e854f0a44136424394be2c12115cb07088a208a0fbcb01085207da0ffc5a1000d07de5808b09160a29c400f4007800e2c1a0a2cacf0d6503ae5828059052201ba06fcb0119621a5420c40078fde001a019c2fd0efd00b6210801705aa2a12003cacf14ae169456f8b05006600b4584859d0ece1dac33d83690842268c208828b110216342cb818b102a2b145528ab515622ab40f28b0d000e0d6c171874e800f1e5c2b7852b14ce001c0e380df02d204e40a2835b160a2a4c1d283c915d9001e1ad8b0506d2108405483fb061a0c1c2f58b0506d202a4549835b08420fec145858d0b2e062c0038b0506c2185c0ad80eb0f09001e319863912f6075c2ed888f000e1df425441cd861e0fea0a2c985141103ae0e781ff065e2182054c40b0e9100b644080330ed216747b4858d0b2e36d43b3876b0316295c2d28adf1612268c56787ef0cde100c40a8ac50f7a2a9433d8b0d15622ab47508421005a090c0a280df01de073469d800b1b1611142698b0903ca38f418c8421070e3c345868e8d1d922c147288f3f0e9e1e5c2b7852b14ce251c20583c504fa185c0fc8d751a4a08ac36f817d1a860cfc42588e310aa35fc1b28d9309e6208c150868310d2249c1bf8cb100b203ac05482ba839b2c04053871c828b00cc016824314ae169456f8b090ed616743f7866f0ece07944d18acf154a2ab45588403161a2b1440a818b109a05a43cb856f027214ac5338145014d02a60ff83a4814f14ac5848421160a2c04514872b00b2027c15d806f039a00bc1f386dc805b00cc3b4859d0b4a1d9c3b587ef0cf6268c5678aa5155a2ac4562866f1102062c52b8adf160a2c24053884d0f2e07dc4d185a500661d9c52b8adf03161da44408acf0fde1dac2ce866f158a19ec5528ab1155a029c426879714ce14ac40a8169027215bc58481e51c7a100c7868b0d1d921ef47b48d3b160a394479f86391412242c0a2898512f6075c0ea829704a600b400380a90efa0f2431884a883ef2c0451482d3013e114a0f2c42105f617820a2c639109a295c504890b03ae0754447800710761f8426440a99b6a002c6c5844509a60c641c38ea11d1a09dc1698297196216e416086671a8613bc42583650ba213cc0be82a1067e21541be8ead1d821d7437f86791e221cbc5a0894b1cb239144118d931aea35fa053cb09084216942ce84031e1a2c347468d3b0016362c22284d31d921ef440a8f690b1a165c6da8b051ca23cfc0b880df01de1d843a787970ade299c4a3840f08160b9c1e28e3d0c2e0c342f681f906321e045868617078a14ac582825300da01a40f281cf147e113c0ff853f065e19641de81f7028a029c28582a701511e0613b82d3052e32c42dc82c10cce1f546ba8d4309de3c74115884b06ca05f46bf833f1b2621544118a548ec303bc06f8171161210845828a5716020b4c229871c8e9f0c3c59f82e70e932614319471d948a2cfc02f89850fc9114e5828b0105222c2429581cd089e01a42f6433b924e19b425f403380662c1a0e6cb0908422c145808a290e561e740e6829101320b6c19d86c300dd00ce56785a514ae268c51e88e907b60c141ad8b090842290c533830f08a62b7c582874b087a16741fd8815154a0b9c4c280ef05c62ac455686330e3a00cc395414d96020a640a6451d8a561474521471b83de07ac48d415d86b619620abc15702ba241a389c8811349084e02c82128dbb0d6c352856b009e05aa35ecd9304a106460c8884b116a1ec41bf468f8582350c45a8b171a4e0dfa2dfc24d1262349c22d85bf1a4907662e485d109a205f40ec466996762c122c9c8e90b250676160819c8c6b39d445c46279cea2672278ce7509e118863c08e5e89d71b74275461d8dba397a120cdab0481179e6cb8dae845708ac6c1400b8456))) (q (q (ReplayFast.packedGroup 6 0x2c0c69381ad00160b0c30a845d0dbe1744750802d09a2111456789f108062c347868ec903ca01cc71e8c9d053e24c421d84e903be16341278195193a2c240168ea108420d6c72883871d1a21dc4c28b9d05d2013c3f0892d04a2238c42a836509e60a841358e6503320c6c542426b86fa3ab4760875d0dfe3c9c287842f02aa3cda0cac57b13ee0e0c0ca892d04a2238c42a836509e60a84280842f1e6e3c9c37f875d1d823ab41be8e6506a606641d88a8515460c8c1ea41df993a0a7c22286150d2a39445848e8d050a15ec4fb8d7507060ecc12888e310aa0d9427984f7054209ac2e58cb10dfe1b1436b875d0baa3b044098ead107e0df439c84a2832b00b4581842110ee1b1402786af080217fc0de8aa30e3505567978f3103be0e0a027c35b10ee00d436280a3021a1754027863102d600a42c740c996122c2c2108b0f006a0cc406488591346065458089dd05220552064c0a7161e2b3c3fb801f0c462c04585842106b621dc01a89a315d227c45358a2906aa0a4443988710aaa0bbc58680a50132065c58180e10a9a0b8414c8813034a032427f433196120da214cc7e9108a25ac5794227876608aa0efc9fd13fe2c7a053c7f71612029c3a440cf963a2c2a053c0a70b3a2c2a053cb0906be2c3c00f8877006a029c0b8863f0d0a0214585842103be0a140068b0d14a2263c4f580cf0cae1adc23e40cf806a2c043a384070a9a033c2e3400d86be21dc342828502e218fc0ef8421010a113436182990cae1adc2a685c7044e2c0c006821f00d2066c297429982e2113436184210d0a18fc1af88770e8e1ac4581800d043e0694170422787fa1dc2006c42102e2059c00685ed0a721d6c31f85ff05d21ab20efc42110ee08642bc846f1346077c210835f0a5e17b417a41df961a02045288ab50a9627ac23440a7961e02c405340f79e3a2c3c3e187d5088d030643b8b030682295c2fe8771019e171c0b6854d0c8a03dc35540a796122c2c210835f161e007c43b8035010a029c0ef808114a2263c49a817b066214ac1fe8433050a033c11480c1161e00d4584817b04522b4c1af8333080210842c58285068610cc1fe8acf0aea089c3868a771302150400288cb093a069410f81cf03c617b4141853503e214c44df80950771089e5848035044e133414c40c193d603042e3854d0d761d1a114c5790e360f520efcb091616029c43b801f010a10841af8b0f006a2c341fe843306860a143d789a30752077c56782290f661eec0a84229806a2c3c5848b0b10ee007c0538b0d06860214210843306be0a141fe87af0752077c5678575193a105c2e48d8b088a134c30a8e3d1d923c347508f3f1ca20e1c7468f1d1a76350c42585d102fa13a457488710aaa030c6938229053e184c49883951b260944471885506ca13cc15082990e1a15643e1850106fa3ab4760875d0dfe3c9c79b840d0642096448c835d1e663c8c788872f1682252c72c8e450f1e35d4493429982f610845808a01091e1e2c0d2821e84d3364c2e582511405077e0bd830d089a10842bc821b165e1c6c107832d07a9029e0538877003e0214210835f161e00d428d84330c920d0c19982850b161ebc566840104d20c341af89a302f602142108877078215e4145846f0a7a2ba42368b2f04f614b4235856f0e2e020c0c481de84d30fb42db816d04d222dc293426984962ba443840a7814e2c320efc1c7128d01fe5848ae9159a1e7458687f7000e0d444d18b0306ee24ac4948873158a092c3ee845704ba09a42c68597160229c429582bb085201fa013cb09160210a414c81df004d1ac62fe88f3050a1ab21f6cad70ae90cc63d687bb06620fb2053c367161e029c09a86b0814f2c3c00f8877014d1ac64c78a5110ee209414287af156a27ac44e86450aed029e05880a715d21de443840a795d22c8c05680a68bc72ba456d45b3817a2c7a27bce8d02063ab452784f711e1113e580817b10de28a414880a515aa113a28dcb0f160613b452b8769109a2ba44874489834a090a067c0cf11d90f0610c83c088df2c0414c85e288bf1ce441f43df8a26255a1e0c28b04f10e962228250803f217c00f42cb8596059a161c7790cf5040658084290bda04020fbc94b0c4d040602181008183263c52889eb10ee1ebc3578af30efa1ac4060816d08de146c1ef41df85960b0a035c94b0c822214035415596120c2c0fb4027960214ac0ef8a1907820554013431f961210a413485a10b1a165c22b852b00fe0aea180c82909110b460e5811483f712740d281de82ef1b642d941039c8a200a073c93111f20932065ceb51d6e05dc1f183dd03f5032606580c8814f2ad4180401f814e007c55a89f1161d007e00f859d1615029e44980a680e72c2c2108b0306b6102c30b816b007a01ca072c1a10d3d01ce581853102d6184415d80f101ca01cc18f83fa81c3039c07280e301c2163c1d240a790c6029a00ccb01084a006404c8103009f004c02786a4814f1edc585801f161e0b444d18297161a2ba45678ac50b4209a4053845685a32ba40bcc82d08bd007e449801f16160d6c5808ae91612218c585898311610206581872905a101ae0f084c0809b137c3f0401f961600d414b8b01084a1fac1ad8ae916122c3c4d188951606007c0bc85ed05e9007e3db8ae9161e268c01a829710c62c2c58084250fd6) (ReplayFast.packedGroup 6 0x362c79f8ea1014a195c25b884d0ade01bc295813f034a135457183bd03d60b5407b406f960601bc21c81cf057e06941de883b027e0b544098a6700e6251a0cdc4650a3e0b940d2800515c635d40f5892700e61e3c64e8e450976188434140f7865a01cc0d340e1814a195c1dc84b70a6a135415d81a50a5604fa047cae9004a2c0458780671d92093c7868179070e3a847468d270dbe32c40c885d102fa11146c585c909a62c0c30a871f1a760dfc4988d9304a20a2458481e51c7a13ac1b284f305423da434a8f3f04ba0dac64e88f50f1e040c7228ead1d821d7437f86791e221cbc0e489b51aea12ea006cb0f159e2ba44d187f7004a2c04340871f11262c0c0bd8b091616108445688770b3a07942c585b105ea0fe41428595061a00344c084b7116e023c002830d0b3a2c0c0bd8421048a0954149828301c210045818565137e29f428281b70bfe240448685130c49038629680e1014a02541f98531034a262c55583de81c30ee4296838902dd023e324825704f209ec3b0808f0aca269c4ab852d012a0fcc0d28aaa804b2c245858421161e1fdc5748059004a1b1c0ee85dc804b0a445848059160605ec585842115d21fdc58789a3159e22b407081a3004a1fdc58780e11126188c38687c315d21f743bc8b0916062c2c210817913462b3c45686811a4e1b7c0d685d102fa0a4402c817b1d1a21dc2228d8b0f7203dc7b4824f00ce27c47868ec903ca38f40cd81df0a563c7434081ad1a760a44581817b070e2b3c4d186151a4e2ba479f8ea1014a195c25b884d027e069426a83bd05aa0cb419881a683bf147c2a681a510262b8c0f581df000a0f144b041df8a6201cc04c81de83372c245748b0f0fee038444987dd01ee27c458189a3159e22b4585842103461de4340829100b205ec43b8a7301d6073c15f81a50336283c170883b109a0b5435f881306621752012cb0d049e1b942ce85650ae2151421b80250ec1077e2ea86f70219069e72882e903bd068e148817b146a068c29581a7014a1a2c1dc8b370929069e28f81a509aa0d0457141a3946a29cc07585c281ef0a445848059160605ec5858ae90fee2c3c4d18acf115a167412b864911620ccc012830d0ec20f1c2b283b9013e14b2070cb0916162ba43fb8b0f13462b3c4568877145202940d181a716122c2c5818b0f159e268c3fb80e10d0a02c4433886d13e2113c3df884c81c32c3c5678ae902f2268c3fb87b91a4e1b7c0d685d102fa11146c585c909a62c0c30a8d3b19660dfc4988d9304a20a245848b0b145202940d1829108420164022872b02f60e1c4568e8d1e7e3a84070829108420164500817b15d21fdc4d18acf115a167412b864906661e2c012852f0aca1d82070cf69049e27c47868ec903ca38f4275836509e60a84070886308ae14ac2708e51063e211442a80f681c32b3c574817913461fdc3dc88ad10ee21c42a6883301c2204c0d285d515c61c2c31641a7961a2ad412786e50162167420381a7106a2944042828506d616d21a7c70b0c750d0637e8530809317b40244331960609f40bd805908620a4459985310c220aec0a5852b03762912191c29511c10c6e016816a85872c0c29f81bc8573072441042999b4211646cf4295816a02dc3e1426b817a02fc3e142698fee178a127cacf0f3908063e981f883ef38f44da841f0c4d06661f686d9034506562f0872e826b3a341c3886481fb0a5412482a513b5032608e866681873cbc798872d0cc2282c31440c19296230c442834f014f2374260407f893e158c07e405f94b60fe2027ce5903ed002e0058b0f009e002c4168b0e809f2adc4f8404d956e247c49f40358842093a005c00b16122c2c01a85a1026900d6587800b0d022c241b48acf0d0e1a1415c8b01161610841ad801f006a213c02f8007089e2c0a01ac00b0d022c241b480a715d22c3c3438685057221cc3068613082a2b3c0338b0b003e00d4026800700fe2c0c1b188e7089d013600f8b0f16122c2c1ad842100161a041b481e50d0e1a1415c804d159e1fdc518844f0181013634086870d0a0ae45678b09130a21fc59f8007089e2c0a005cb091616108400585a1049d002e00f8b0f014e2c24585804f10ee1fdc57488710186079471e8ec905863a8406485531a4e1b7c35481ad0ba205f45818615159e29ac7868b0d13e20bbc69d820113461c3431187c3088a362c210835b1ca23da41c38e8d1e3a00d479f819504ba09a40648877014e1fdc5878f1d1d1a0e1c7b48b091ca22c2c1ad8421009e362c3868445003e188c3e186a91a76154c69381ad159e2ba45358f0d1606185443880c30dbe17440be82c31d42079471e8f3f032a09747648b0d13e20bbc10089a3006a26145ce856b039a002c29f819900e5002e1c3800b09a613a4277836509e60a8478e8b0f10ee327414f89311b26094442a837d1d5a3b043ae86ff1e4e143c2178f371e5e3cc4026838284d3077c1e2840b0a7e01cc0e68198849f0c2c1b741df8016134c27484ef06ca13cc1508c9d13ee0a7c1c189310a02364c21782510bb1066615d81b90a5625320cacec90016134c27484ef06ca13cc15082850b6232744fb829f070624c4134404f96122c2c1f380c916122c2c210835b1ca2029c3fb8f69070e3a3478e8b0f003e21dc01a8f3f13462ba4354828b10e2155469d80c3032e)) (q (ReplayFast.packedGroup 6 0x3458786eb08162ba43fb8351134605bc5868aef008e2c2401d828b06d61684439895f02b905fe58581ff06d500ee5848b0b011600345878ae90fee0d444d18b0306d61684160803a82ab0bcc581404781162ba43fb800d15a2011c449865d10722c3c2a489a306a20f44379880d1256092c0aa404796160034045875508162b4457487f702de2c345808b0f13460d441e88b290f7a24ac1258b09085201641b5885b008e07fc5978b0305220c7a087cad7033104260fe89b481172c242628b0a808f2c04087808b0212011c34f4179833a212a0b7c00d04d22c2c2ce800d04d22094584415b8b5e190a0aac68906e105360f182bb034a0a5c33b411981b611d207ecd8b088a1af207bc307061a0b2a072ca1b0e061c02071c5f9069d037639189c4801b003406e8b0916160c2c210835b05e903862f984f881bb00342d08b0a813f027c10940c990161f6a061c4cb02d1026e2e38650812b1cb42f8820b0185024e0e48484811f186c2398200810f1a0405d85b280cf3a84033407393320372038c94b1039019e29080671d5901be750838709e501ae534829c80cf114c313406193fe137c4fe81e1094612e202bcd8b0c82252c03584c101760322028c42507f100360068b0315d22c2c5848b0f13460b0401dc35b084201ba00cc09b07920ee2006c17b16162c2400687f715d2006436380728033019c01d8ae9001a0a2c585835b1612108403888770fee2ce433483b106360afc5428b0f132a01842b6857f05b6268c1d3879d15622ab458680190d021f7404988971116115c2958a6100a2251c21a80570c6205fc0b3840902b6284a039cb0100b21602033c03b15d200341458b0b06b62c242108071193a105c2e483870c2a39443fb8f3f1d421de43b487730ef6349c0d68d3b167219a414f85d107620c6c15f8a85161e3c747b48801126213444ca80610ada15fc746843b0f3a0bbc5868f0d1d92006434082cd1c7a13a40338059065e0c944968e65074a13bc42a836506fa13cc75682a11d821d7437f8f270a1e10bc79b815513ca1652033cb0b00762ba4006828b16121dcc59c82bf0ef62c3c3bc84210cd220043fb835b076201844ca879d161a0c6c2b6857f00321a044d18aad15622a140ed807110ee019c59c832d04860f540ad8a7d0bda021c352406780a212540d28ae314fa0fea028c52b14c2299c1ea8067128d00662108b0100b200640a681190ec100ee5858b09001a2ba4028807316122c2c0288ae9001a0a2c0f7800306b621dc3fb87731582079c58781a513460da404a800d16122c2c3b98071051607bc02881e706d210845608003034a15e40708681161e268c3fb89370c7e1df4377854100760d1454781db011e12c2070cb0d01c20c3418384210af208a410d832d041d03862ce836e812b224c567823f0cd60384468883e80e7160438f807312c5023e052866480e7141c295845680e32c2400687f715d205ec585842106b6102c58789a3011e003458488e50e3e2ba43fb817b05162ce45858b0f1346102c1ad84210ef21dec04a8ae916120034472817b0ed21c7c1458b3916162c3c3bd8779134600b4028807116122c2c1ad800d161e10842058ac115ee0fea038cb0d00e21d9403940958cd2246c18d87650a761d7a047c08f161a260c1fd408f88ae14ac43980710a0e023c1458b38811f102c1ad891b063626541d3861680e314e4226821b043a2b1a033ca7d0c610036584800d161e2ba40338b0108621fdc4d18acf115a2c2c160806f83fe0bd2033c7690fee2ba444987dc8083108417340258122285a006cb090fee2ba458789a3159e22b4585802516021a040478d270dbe009465881910ba205f42228d8b0b92134c581861516021c7c69d837f1262364c12882890fee2c3c574869516122c2c0bc838713462b3c4568e8d1e7e3a843dc800d00a2010403380411612003402b8b35161e2b3c574817913461fdc69386df004a32c40c885d102fa11146c585c909a62c0c30a8b010e3e34ec1bf89311b26094414488930c461c343e1869502f62c2c2108387115a3a3479f8ea1089a16742c88221138e3b240f2858b07f209e464e88f51aea38f42008e5111c63c7413d878f09760eac1b281031c8a22cc47084f31d5a0724290806e80cf3da412780671e1a3b240f28e3d09d60d9427982a100e2327447a878f020639147568ec10eba1bfc33c8f110e5e07244da8d750975023e586824f0dca16741b5828514a22c52038cb0302f609f420583c506d6196429f82c30b2e16340dc8ae301c603a42828071055a0392037c517054603f2020cb09001a014402b87f7161e009458088930c461a04581817b1616108457489a3159e22b4122825d04aa07140e9808f037a087c22685ff02ce20941ff82f5050a18ec020830f05ca05bc0028153012a296429b400d9a4e1b7c0128cb1032217440be84451b1617242698b030c2a2c0438f8d3b06fe24c46c9825105122ba43fb8893161e188c340869502f62c240bc83871d1a2b3c0058f3f1d4200347b4824f1e1a3b240f28e3d09d60d9427982a1011e066c0128b010e3e2c3c581800d011e3c745848ae902f21fdc44987dd00ce079471e8ec913e22ab4558824f1e1a3da469386df196206442e8817d0c461c343e187791a761a040bd8b0b08420e1c4d18acf115a3a3443b8615088a) (ReplayFast.packedGroup 6 0xe9e47784db09b2256201dc76700750e8e403892b1539066e786819a805300a40de4395870e13d417943239e3e0762166c5fd0b790a6618585a106dd07661cd81d884832c2c1b38b0314ae21e43b4859d050a0a6451886c904810abe28689a1055d0ae64a582b88533222417a421f96160d6c45841219d42295c2fe8e3d1e3a2c3c7288b091e1a2c343ea86671e6e1e947998f231e22065440e88e10b762cf4090886883a33c745878f0d161a1f543338911043d06667288b091d1a0662090cd9f1b4211042ae885103a1047e7978f3107e224cc26d811f024103962fc80e4848316b41d44191832235fc64e8d931046090414c82cc856b295c4d1873303fe0ad20fecf0d09ea0a8478e8b0f161a07f41b5832308090e0e2f684fc813f2c04148809e856b064c0c7865f056a0b5a1bfc96704d10dc60d4817e86db3a347868b0d04523cc44ff84df07ca13d4150836b9e1a25d428c875d0e6221ec78882218a12187c1104363961e180c3b7877505fa1e0c5878351100a03aa1aecb0b06160d5207fc79b01fd0b3e16781c7127a0e8a1aac42906dd0d3e49981b8812f3a8474a8067012d0d2e53483ad06932134541412182422c621a3c783161e160c3038304829f2c3c3c18305029d0cc669c8b05193a2c0c693829f009506667648f0d161a2c3c78e89a314d206e47978f310f9e137c25183e509ea0a840cc83310a310c6e64e8b0119620c6a0ccc1990eba3c345868f1d03723cbc43d87cf0401037e64e80de868b3324663811d0e0a199a0efc37d03bd0d064f184f106921a32198c8e10f1a38f2179cf0d1e3a1d7443d82a50a1205bc12c814d081a187c78883870e610a36585842106de0c3c1b641d38c0e15cc0b4404b924e012c1794187927609a204bcea903a5008e58084250046061c49980970235008e580828d00450cbe78f81dc85e73274179892686371a5411b42f38bd212fc2c380bd03c1072678981a3161e04140d381c885df1cc44b28743038907ae0d381ea85cf067428481051e3d0b86585835b00a10b360f084be85871bbc2ea40e591a603944bd86ae83b33b240ee419b89ea1cc4150819a83730e1c10f41ad9c8a3cfc786867b1d4201bc0338ec9070e3aa4150875d0585044620b84c880c72b443f140139612004c031828b063609f40bd8b0b04ee102c29c8215042e0aac2f6842107f503ae0df860280c7018c5848b0f159e04440758b0a82232c3455a8a6b11b20e6c1b540eb81d6018c58789a3065e0c7c58480130aae3cfc3f78acf0f7a2a9417783c50636102c29f8617102a108459f8a6b1e1a2ac45568e8d088a362c13e817b1b6a3b2420782f306d60b9c71e8d2713d2186436f8933029606e40c281bb09ca0c641818e510a560b84088817d03860cfc277885506ca0df410e8f1c81d7018c58789a3065e0c7c58480130aae3cfc3f78acf0f7a2a9417783c50636102c29f8617102a108459f83871d1a09f40bd86151b6a0dac1e8892b064a3b2420787111a4e27a430c8f1d1c7a34ec0d686df1266052c17081d9037605f4181833f0a5613ac075836519620dfc6ba82cc865f2c241cd8b0b084210ca0e1ce651cce0a5413584fb122a093c4c041b79e46070c79c81b6865b2c041488a70864b295c51e88150ece0b02190c33d0c0e072a10ecea1070e08720aec46302b90c7e55b87ef159e1c2218dcb0f16062c24179cb0b06b62c2c20581ff06650ba643d820085c335d40d442d5960622040aa41e389ea252c15081e2859b1fbc2228d8b1c7a35fc3878e45020613d44938869136a3a544ba875d054a14040b781c3029a103479b887b12ca3c343988adb0f210b2e440844883c7140474a816f12ea078a161c73104173c440d1861f081a0534105411196020a4402c84290221080628481c502de3cbc798825909be08040a642c1925624a44268672855b1ed459342a39c8a01bc03381dc841f3c440d1861f081a083a10ec4f30439074e4e7826303a5078e0e1875d03c508860b7822085131d74141c965054a071213cc175101219c42988af484d321ec79b840d09ea1cc41508f11034e3c8c1a5406380c6167458540f194d20db2031cb0900262c2c03183730b820234078833284cf204c3c3425d808e208a0fac1f5020d095e7288266817f14c405f424f911e227c58d424d824620da08cc129106d035606a8118848b295c23b421d85420872100c3e5040108a61c381fd89ea25d413181fc83d705bc0f54221836e070a10fc4f512ea0772105c20b038507d63368b308197032c00181f482f306443368178838b14240e4419b9e22069c0cd861f02de07120f1c87b03c508762eb81fc84271d742d4420f829a0964105c3210a123c72100c731081a3c4430f41f59d6a3adc1f083e307ba07d20fec5010eba05bc43d81eb8386078e79b81b683bf175c0eec2a10eba074e280887b039305bc79b81c584b206de206814c834f0d1c28141a3868e3ca20cec6ff0a05066e37f8f2883333abc76141858b92134a0bfc5c909a105be7b48422829b3da426340e7930a16941fc40bf87aa0532057c0bf084d01460288b0a806b0644073402d806a2c2a00dc01b005902ae2408b00811714140c24047802e12f201dc0af0155005e083824c802705bc586800d01161fdc5748b0f06a200ec0098015002e2c240bf8b0304fa186201dcb0b0116))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc15085d70eba21ec2848e3d1c8a362c5868e8d193a394472c80571d2a2074754812f04d209247978f3100c2145a046c5fd11021acc38c4045800a2c140bd859d071a3a3471e80051b6a327420b8b051a7607d42e8861502f61ccc06f893108760cfc583870f020639142ce808d00622c3c0bf831909d60d9478e8b011d423cfc76480b11a4e10f40598b071e7e00140188ea11a762c1430a817b011a1ccc2ce8b0d0ab62c3c78e8e8d1b6a38f464e841703ea17440bf831901be24c421d833f09d60d943f78acf0e1e39140818ec90162349c52b85fd06be268c58088cd08421e5c295828504e609bc351858b0c661d5c3b88905052601141678981149a150c1e481a10006022c2e140b387be213431f863281630e1c2798f0d0bae098c3ae887b0a1211146c58db51d1a38f44f089b5103a04bc12485171aea0c6a046cb0b000a2c140bd859d00a63b245838b0f156a193c0028b0502f61ccc580859d016223a41ef808d1a4e00ec171863281632c3c58387ef000a2c140bd873316022ad4236898f114e22a42b78a67011a349c4408729001625ec2ed83f4811b38f458380051b6a2c1430a8c9d082e34ec0fa817b0e66037c498870f1c8a394472c8b0f020a3c7401883871d423a342e8843b067e040c2eb817f063213ac1b284f30eba0a9428084451b1632c479f8057103a259409782490a2e35d418d403180622c2a039c62b02d901160d781b102161d5a018c005160e16742368045160a00c45878acd1346180c53487770ede1dd417f82fd16020cf445181bf109a263429388cf0c9a23fc47b88fd0652125409483a90f4e1e4c246892f010d00c60228b050b3a0d9c58387ef15a201cc0028045160e1fbc2ce89d7006215a2039cb03110217f43b18a57015e05542fb807316020b5c1428a830ee21e6c3cf8afe810f05b432282f080e7226403940818ee20782039c7ef08da0cf419086070e7627d4426845705fa211c42087cb14da1be40eb85db101a204c0394031800a16740228b0513ae2b4458387ef00622c343bb8bbd0eea02043b7877505fa2ef456887ef08da0cf419089f51146213437c884710820dec40688131496110c0eb807281032c040408b0f0f060a7435085cd0b8d02064d881cb02e20b24059878a80e70e0438385c6808b00142ce8367160e01cc022817b071a2b440398005160e05ec3998b0101020c84156845681033a340028db51c7a362c64e8417160e11140c2831902f61ccc6588b010d2a05e42e8874f067e13ac1b28ec90cba1674466861515a21fbc039846d06ce00c47868b0d1e7e34ec06f85bf0e1e3914081808d04da1a8c199827f05261e1c09385b9080235d442087c30756249c4348b0f1e3a26d44d18e511d2a115c47083f114ce298428c8080808b2c0c44085fd14ae04ac043833d008a268c587408796020a4421482d700b2080c14286b307a902063ae837e80e700142ce87cd160e00140cb873316020cf42ce83670fde2b4432e80731d1a00146da8e3d193a105c0cb873319622c0434a81790ba205fc18c874f067e13ac1b2865d15a22c1c3f784451b163b242ce836700623c345868f3f119a023413686a3066609fc14981270cee16e42008d7507561ea43e18d7f1a761c3c1dc8e45020621a41f689b505423a541f8875d033a3c7443d8e511e6e23843d283f30f8901ce58184ed0ed60bf40e586f9050a09b41338632808b2c0c2768a5715f100c65858b070b3a01cc0028b0700620114582859d0f9901ce454898306aa2c0419e884d0d822c3a022c59d0eee1dbc24382ff11ad00c600283670b3a2c1c55a89970df224a449581bf160a065c3998b01037e2c140cb8b070fde2944142892f0d4629e4216811714ed009e3488b02801717f431983cd0c7e10aa002cb07001600145828b2b161d002e0068b0516562c3a002cb071616001458383ff004e002c1b44027960e1dec3bc82fd0fee2c2c1b38ad1010e2c04214859d10c621b4514872b050a0b5c19b80a501c6092c0e588390dea2c3a002c00514a2265c1fb851d156a020448e807315ba2c04259805905221222002cb0d123a2c0421480590482001458789a3004e115a002cb0b06ce16740bd8285000a02c4587400595a221dc585891d160210a402c85dd014a0a4402289ab161e268c1fe8457000a14ac05f400b961a1da4581821b03021dec3bc82fd08da1fdc585836710ee1a0419e824b109a072c0008863161e002c25a846b0ade2ab431c894705f200c40e384c2810f1dec3bc82fd0fee2c2c43b8681144e0cf404384b7109a072c2ce82850b2a05b445b84a087ff1dec3bc82fd132e2ad437d407390ee26ac32d8072806317b42ea863f02d200040b38a63006226142ff863a87fb2c043f48203021e1ec4071816c87ef1dec4748a3c87e7146455c42df85be2c4453243f1870e25d21f6c38709e90f9e4bf88c514a2169c1fb890a87bb2c3c0828f1d10f63cdc27a87310542069c1ee43e592fe26644cd816907c721343b643e1960a22642b443df861e14cc58440ab96021a546588c9d1afe05e405543dd8f4a3c441e2407380e61b2a1eac77115e10f165878f1d020a157a1e0cd25160638f428888e1155e186c251403b8e4200ea1d4c2e513f20ea21dccc9d1962037c19d43b18c3a11c20efcf0d0ab21f0c0ef43a992ba0b9215cce590571) (q (ReplayFast.packedGroup 6 0x3ccc7918f11032a3944470404d8f862c046c58e3d0b2a15640b680870a02349c4f088e11d2e0fc43ae887b1e6e1e947998f231e220fcc746864b0566013203dc1d50bb6058c246406b80d62c3a01dcb07000a167c5438a9715162c0410d803b00fa2c3c0ad87c31e3a3c3454a87ed0d2a32c47648b0b1e7e36d471e8445193a105c6c5818506322a4433f82730d4624bc03d818d0ab60d9c6ba81a9015605f4387833f1c8a13ac31089e301160d1c1578b051a762c247288e8d05260ee41998e59020621a4200894b07da23841d58e9505420fcc28083f10425022e585808b0c6e21fa045cec9161e056c3e18e3d088a327420b8d8b030a0c640d4817d067e13ac722862113c601bc15083871d422c2c0c68f1d0d2a2b942368f3f01162c3c32683ef0e7e1f9c4868a15121605640a18498811705b42fc82f10c963a3408185d70eba21ec284808b143a295c1f086371a4e0a4c1fc84bf080221a41d58092811705b42fc8003120a29942cd81d5059e2c2435083c707860afc582808b0b11024e4da80928117144c045407d800a2c0454b807d02f606041f0407d960e001454a8b010fda2c3c03e8a330d82213203ecb07000a167c5808a9700762c3c0aa815b1616294454a87ed15222a1c06e8b07000a167c54b815502b62944572846d15162a4454a8a8700fa1a8c49781270bf20702093c7ed02da1504271812681bb0374101421b8b720a5c13a420386ce2c2414240dd8b6a05b42a088c102a6138c06e89c88383166c48289bb025f07541fa403b800a2c2c5838a8b15222a5c543859f161a29441b38203007609cc16b8297052216dc5828735048a17e45848285079a1734587403b84062c34528800515ca2c1c2368a8b152e2a5458087ed0cba00ec0bd8181160a1ff430387150e8a213410d403b960e001454a820316021fb40978e8d0d2a32c45868a511e163b2479f8db51c7a111464e84171b16061418c8a970b3e29e45878f1d068e129c0828155128a2c1469d81510f8618540bc870f1b2639442e88e450bce0944277885509e20ec472c83ed12960a8474a850107e21d7443d8f370f4a0f1478883f311c21304693803b08561d2c42683ef0381092632282c2848b2c342b3816d11822c4a120cb0d14a223b43714203800a2a5c2cf820304e60a5c1488241030215a2120cb07040600142cf8b0b04e60a4454b829715162c142d58b0d06ce01444c2808514a22b942368a91150e24bc22486e30bf224140ea86a1161d080e5838005152a2c043f68b0b161a2944572846d15222a5c543859f040605ec0c083e08407080c12083df00fa349c0d988bd161e10ac0aa85930e95090658380050b3e2a5c5868b0104063b241c38ea11b6a327420b81070ba232c434a801708760cfc71e870f12fe3a3408185d70eba11146c58185063213ac722862109e23c2c79f8b0f07ba1d440aa8ea90f863a544a58e511cb101f65d686990d3a01f4256821b917a07544854203800a2b945458a91152e2a1c2cf8b070406165410d857b0fa216e210dcb0d14a215dc5874203961a2944236892f0d4602142dc8a790c8617e41e6890507de07544e84133974204cc249405b80b62c12043c5fd11021dc404340f181e22c120fcc757059e18ca0c6c40904fe06320d8c22708b62124693825c835f05ec029419d9602362c31a81f71d1a27845758d26830f1bb4233874c80fb175433f807c80ff2c3453f807e82e3261417041618caa211438a415b8fde2b3c4b9862282ab153c3514005800a2c220a8cb05193a105c69d81f51aea35fa097cb0d118a265c52887c912fe2c3455f88c514a2169c1f2864702b5016e0c58732800b2c1c0028ab700b6193c587404d917e013208ecc9d02220bec4988cc9198e0474382843e81371d0444c809a800b00145854129960617f43b88244824f29442ba898114ee23044bb407d8f8e01f41f741178b8e117a085c645108a1c7207cc5f90b6a15f448440e3961a2c3c5288944800b0014210859906160d9c17a400b9606002c0134057960610ac01340458e262c0a018c24b123900165838045000a2c2c5818a570b3a02fc5868551136202145708a3c800b2c2c58380451606295c69280311d4200146da8f3f193a015c002859d160e1fbc23680451606295c2fe888105da0b4c3948ab5160a062c57e87331602002c4bd83df114e05845878a670bb60fd202bcb0f1e3a2b7c5828d3b056a0a7c5808cb10d2a00d43878ec9070e3a3471e8c9d082e041c2e8874f067e040c2eb875d1c8a3c34586817f063213ac1b28d8b1ca2015c72c8ab308e603042028186817f1674581888105a62b82059cb030bfa220416983cd085501160228b0a8163353c304879502a101863d589cd0fbd01160228031070e0d7c75080051b6a3cfc7468e3d193a105c2ce8061161a3c345878f1d14d2268c22b81810ec6349c08385d102fe0c64058885d0af2006400d88d5160232c40fc8695002e0e3421d8d3904e60e4c19f8993051e09fc6ba84eb1c8a040c24183650bae26d474a8ea9139e3b241998a0504d102c602280050b3a0184586855b00620d7c58789a314d2108458389d70e822b3c14e8495092619dc0ed80a50cca0edc1e487ef0f12150c07c862300060dd44b4847f09520e140e64061884216740228a51132e0dec5184045808a2c2a02bcf0d070e) (ReplayFast.packedGroup 6 0x239c3e38aa5132a2a7c2368f0b1c7a327420b8d8b088a196c3a289dd159e2b2c0c2808505c603b41df8f1f06323a3431983cb1a4e041c00b85d1087603f438784eb02060d9410e80950b8a1982042c97f0db61454041c3e30d4d00460a98010807702d405e88a0803304b4485400580322ba4002403793ee260200cc019000a2a5c5438b070156001400c803b15162a442cf885d160200dc0bd8181160a2c3c5348084806f2c1c002859f150e2a5c548803b00322174580803715162c3c0298b050c0e29a439b849500fe020c58440ab960622042fe872514ae04c41fa40858e6e04cc307407f867a233c2ef4037817602dc586872714a21fd403f401980322c245858421053100665848b07000a2c2c00c8037160613b42cf80ab006e02140c58b07000a2c2c00c803b0b3e064c0c780b3055213b419e884d01160a12059cb0101ee0d52055cb0506ce2c3c5348a83061e213445888d681172c0c52b88810b5a021a042cb07000a2a4400c803709da2c0c01d859f05fe2c0419e884d161e03c4002803b0b3e014a01bcb09160e001454a80190076167c585885d16020cf4055817b160a181c0458ae5161e024c534855b16be060c0c0846d15162a4454b8273050a0a5c05981690e7a0ac40668493094a04f40ba86450dde194c0b18037000a167c0424037864e139c05f80370bfe0bc443e880b063902fe10882090f4102ce0bd8783160902ae01d80050b3e2c2c42e8b01160e2a4454580ab0c0e006419e8ae508da2a5c543892f00a60eec1b38b0f050a29a40598783037d02ce3c183eb02d21cf40668493094a1914377857b02c61aac25686cf10a6059408980851636122c19340ab960a014a049c4a7037e02aa045cb07161a006401d80050b3e2174580833d152a022c582860701262c3c25380ab933e05a2049cb0d152a28cc0df86e7161d022e01d80050b3e06ba00cc005161600ec2cf8b070116001401d859f0032020c584401980322c22045c0bf161a2c24041cb0b08420dcc2bc852f06660d0c2f6808301420e241b04019961a00142cf8b0b084200640bd8181160a2c3c5188970803300ec002859f16162c345458a91003210842bc89dd103e08e4139401991aa10842bc83730032006c582828b0d260a6c38d827f0f0a2b8c2958513034a288c3ec4011802216d40b6405b920a240c0ea88bd13a501464be842c807700ec3a48b0880772c1c585803b160622040458051041a016c0954051960e00ec0028b0b01162c0c52b8881152e2a1c2cf837300a202144c2877101262204224409382da04a402d85ac8117022c01d8b0314ae17f45838881000a2a2c54b8b010cba024c098824c81272c045838005152200ec54a87ed01862c0c2ad8b0b06ce13b40458ae5152e167c58780ab0fda213452b85fd110211b448281f9010e29dc0ea83cb0b6a233c4fa86d30f31022e01d8b0314ae17f45838881000a2a2c5488b0f011604ac19a8739144a124a045c0050b3e2c2c583803b16062204045808514ae0dcc0288985161e1dc4049829704da062c2d6832702da021c5848a69011a2c12049c0050b3e2a5c5858b0700762c0c440808b08da2b942fe808514ae0dcc0288985120a07545878a8b10721a840528b0505221ccc0cb85ad064e021c18b408b960e2c04587815b000a167c01d8b03160e2c045488a950fda13b44268b0b06e63b245728a8b1b6a022c44c888f1a76024c05a8087050a2c22049cf1d161e2c0c5808aeb0fda030c2ad83871d423a3471e8c9d082e349408385d102fa0cfc42b8695196216fc38781030bae11146c58185063213ac1b2806f0eba0a9472284ed109a0dcc2368f3f0166034a045c03b16062c1c58084ed161e0d2c002859f00762c0c5838b0115d62a1c5488881152a1fb454b8a8b0b72024c78e855b070e3a847468e3d1b6a327420b8d25020e17440be833f10ae1a5465885bf0e1e040c2eb84451b16061418c84eb06ca01bc764875d054a3914585837315ca11b479f8d3b0166022a069c7ed14ae17f4236816d010e055c326897b08560f4c25789bc81872c0c58681b3117a015a059c47311ea27844da881d12ca14240558b0309da213405981f907920482055c2851611024e5818b0d036622f4069408b960e001401d8b0309da2a543f6884d16160dcc2cf808716120a1201dc03b000a167c0458a9704e60a5c14881810ad1022e5838005152e167c01d8273052e2a2c1488b050b562b942368a91150e24bc07a808b0b3e0212045cb0f0ad201ac3508a1d02da07542fc8905130a0b8203ec2851611017e528865b1182054c48585f30292030a026ca51038100ee0028a97160200ec0bd818107c100ee002859f010a2c1c002859f150e2a5c5458b01043601f4786869519623b245858f3f1b6a38f42228c9d082e362c0c28319161e3c740ad87c30076017c1b38347160a34ec0a88b091ca218540bc870f1b2613bc2e88e450bce09443108e5913c6252c0ce83ed05420134142405f960e0014580859f150e2a5c545821b00fa2c3c0ad803b1e1a3b245858f3f152236d41b983870116261402f8b0a81173a843e18f1d16021a546588e3d088a327420b8d8b030a0c642ca855902da021c6938107002e17443878d9302fa3914128862109d6278c03782a10a0201ac5828d3b0c2a27840fb89b50bae1d7443d8f370f4a))) (q (ReplayFast.packedGroup 6 0x17440be833f0c2a037c498870f1c7a05fc18c84eb1c8a1884278806f05422c0434a8cb1088a362c1dc88691166019c3ae820f004f1a542228d8b1d4238f464e881d032a2bac693888680332c2c0028019004e011455a839b0b4224843fd805e808b001400c804f004e01140698b0101262c3a02fcab512421fe4243404594a211b40228ab50fde2b4432d863d14d6275c0b0837712560bf45728735109a17cc03e8153120624140b689b91226245c0ea80d901b61c544a08875092d009e00c80270736001455a87ef1241009e582802700be014a038c929094d017e582800500321fbc55a8ad1154224841c380631d1a36d471e8c9d082e34ec0fa85d102fe0c640be833f09d60d94013839b054e2c0434a80df196216fc387810307da39141a684451b163b247288e59161e056c0aa87c312963a541f8875d054a3c74177851911c221a46ba833a80330064002839b08062b3c587401996162c2400c835b05090066585801901a62c0402f800b1612108413989dd047208ec40f405f80322c14013805280332c2401680bd160205c405e8b0100e20114139829113ae1fbc00c87770ad100665848071161610841b7854715ca0c3c528846d0fde2ad4027892f14f2112402685f90be605b402f88c10c7e006202fcab50fde112453c8b09161610841b7854715ca0c3c528846d00b61d142fc88bd02da242c02f814902be2a2440d8b0e809b29440268752817b00140388ab50c0e2c3c40c88d9075a04ec3a240858fde2c3c567806b130101c679f8db51c7a362c64e8417088a061418c80051612394475087431d922c1469d8027054e07d406f8b011962174434a817d0b7e0cfc38784eb10aa39141a08e5900de021457280bd01e200146da8b051a76009c1538b01196238f464e841703ea037c34a85bf0e1e39142e8817d067e2c246c58445030a0c642758e5110aa0d0403780851cb23cfc3f78ea10e863b2430a80e300e2009c1538b011e7e1fbc7508ab50e863b244748a33161e3c740ad88d902aa1b043e186a712962074033828880e303dc4bf83870bae1d741528b0f1e3a07140ad815512ca1f0c03840f7960a34ec0028db5004e0a9c5808cb11c7a327420b81f501be1a542df870f1c8a17440be833f1612362c2228185063213ac7288855068201bc0428ae5017a165430a8e591e7e1fbc3a18ec9161e3c740ad8155010e1f0c693894b13c2019c470875d032a0a0a078cb031a4a16140608067103a1d7415281a702de09640a6840d1e6e259478e40bd9b6a327420b81f50ba205f419f802716160a9c06f8cb116021a542df870f1c7a2c246c58445030a0c642758e5110aa0d0403784211d92001433f867d06de24bc18780bd1c7a36d464e841703ea16fc3878e451cb217440be833f10aa29442368f3f0fde11146c58ea1156a18546ba8a790892249c3e18869129623840338195107a0a940e482611a4e17f41f4869900b502f6005835b050902162018acf161d013e0028b0d156a2c2c05e85a50b42265c0278a8111d2239c3e38aa50241013e5868005161602f42d28085009e1fbc56d404f961a265c0278b0881270cf4303809312520bf40df899e817b0014586899714a202140698b01156a1fbc05e88990cb6181c58788190ea22b3c46c886b02760b941f787450cae1f5c23286050b8d02f65868085160a0a2c013826c810b2c2c00280850b4a03da042cb09161a02f40228b0b13ae00144cb87ef010a0d542a38ae514f202d2042cb0b08420d6c0428f3f06160bd2042cb0b08420d6c042830b05e902166da8b0d017a01140028b0b13ae2c0430380f1132e10840428ae5016903c6586899714a22ad42e785df0cae091a042cb0d132e3b245858a8107be021205ecb09161a2c140138db51c7a111464e84171b16061418c8d3b03ea17440be833f09d600143f78b0b156a29444cb80bd1242018c568863d0b4a3a341a6892b054e0d940618b011962037c30a86950cba16fc3878e4501c60fb40788b0f012a05541f887c304ad03c605b80bb108604642b340bd96160d6c21080bd0b420c2c17a40bd800a2c2c05e85a501e902f679f8005161a2c144cb83871d42009c6da8e3d088a327420b8d8b030a0c6469d81f50ba205f419f84eb1d923c2c05e82a7160232c406f869501e216fc30a870f1c8a038c31084f107da175c5878f1d020a0772013c19702f6009a090cacf161d044e1be81e2809f013c3a88b0e809f2c1458583691b6a38f464e84171a7607d42e8817f06320a2c2d08b0d1e7e16947648f0b01e218540bd8b391aea128c6bf8601161e3c7419f8007020a13ac6938e51053e215411383411c8a013c10e40f7961a29ac5678b0e810b2c3432d8ab50db60ddc3f78921160232c4059808481eb2c345358acf161d038e20b8b051a7607d42e8817d067e38f472286211b16040c0fb8e8d098211e469340bd961a2ad43f7856081372c3c07180bd013503c65868ab51606030c4408abd0c7e19f44b040dd956a18f4494874481a721743ff818b004d03365868a510af627dc371816d109a1c8c2b1409b8fde026a05fc6450dde171205ac7ef161a196c2368ab5161e29a43a086a106222b3c46c849302ca211442081d501da279c0eb884d048102ce2fc8595079a0fba055c5b5048902567858b0d161e3c7408281d8810b1a545868ab511d2) (q (ReplayFast.packedGroup 6 0x6b2029cb0900f62c0c440805300c613b43b1820d017a0d74580833d109a033c04540bd80a601ec581806316162c3c534807f15060cf41878355160101ee01687ef00f501fe53480c680f7014c0028063017a21745878a69159a2c04303846d067a275c32e82870f0601ac1b1814f0e8201fc0df8aff15ca0d6417285f90c0a035c4c3807a818f0b1c1a440bd80a6018c05e80631616275c0298ad10fde16ac58783470f0601ac184874115fe029451485cc817b2c0c2fe87ef15a2058452b847700d5014e03180531606088c5878a69051902e63cf80fe80e7161455b897f0c961fbc56788d9018e01ca029cb0b06b6018c029842113ba09cc04ec23904760ed2029cdb51c7a327420b8053022217440bf83191a722c2c21080630032013c0028d8b02fa1fbc4eb833f09d62c3c3508741159e0c443118845014a27742b48a6900d602a43b180b103c22c046598d270982264c722862109e222cc04e8f3f146e2b0c53740a9961e0eb456787410fde20642b48a69010a1dbc0df84930bf21814426813f026e112c40a80db143a241a039c8810bfa0b3459e810b00e5017664e89b510d2182c1a2866280a705ec0298db51c7a327420b8b0b02f60a9c5808695196205e42e8817f0632013c2108063003200146c5817d088a1fbc4eb89dd067e13ac5878085024a1d040aa80b90c0a029402e8d2704b6005c3878e450c4213c40548cb11b6a26d44348d75009502a604e8f3f0059027672286211e3a2c3c7868ec916160a8c3ea835b07920ef2031c063161101f61f9820a80c72c2c04e85a1000a0e6c03e80bd013a001403e8b050032013c0bd8063051609dc1b48db51c7a327420b8b051a7607d42e8817f06322c2c6ba8601067e13ac6bf827b0516257c30a85a108da3cfc2cb858d07363b2434a8b0f03fe1dfc693891f053e3a3411383650206391406c8483196210a402c80a91ca239644a58acd1cca399c14a826b09f6128c1ab89150312254c3f7824f022d03667648f0d07da0a8478e8f3f1c7a22cc74a8229070e0eac1b583531ca22382031cb050c2a2c2c04e85a11e7e165c2c68005073601f46da8e3d193a105c69d81f50ba205fc18c80191e1a3b240278d8b02fa11143f78063067e248474684eb06ca03646da8e3d193a105c5828d3b03ea17440bf831902fa0cfc2758e8d06ca00145568ad10fde11146c58615161616842368f3f07363c347648d751afe1c3c7228103161e3c740ff81c31a4e0a7c493886911663a541148f2f06da394447040d996020cb42148d750e5635fc08f870f1c8a040c5878f1d03fe08a46938e95053e042205ecb0309da0b04568881481533c747868e950452028c1d5841d0236043204ecb0901522c1404e807d01b213b45828b0b067a213405e80a9160a014a04ecb0b160228a43ff809d031e1e2a056cb0314ae17f4091862f066a02b41ce40bd960622040cb812b0179036658280a9051609ca069cec904922c2c0dc855900061bc42ca85d5130a071c35240a9961202a205ec1970326063c04582ab050902a60548005017a2c04585835b08422c3c0ad805e817b2c0c52b85fd1102001403e8ad1160a2c2c2e982a7085228c419281970326063c09582ab01ce02f43b885ad0e561acc0b640a981523cfc01640a99d92006478680050fde01f40318db51c7a327420b8b051a7607d42e8817f063205f419f84eb1d1a0d940bd82a716021a5406f8cb10b7e1c3c08183ed054239142228d8b009e2c3c78e815b02aa1f0c7288e5912963a541f8875d10f6080428c88e110d235d419d407d960a02a41458b0b00fa168479f85970b1a00141cd8ea11b6a38f464e84171a7607d42e8817f063200647868ec9009e2c3c0ff8b031a4e05ec30a829f04ee35d449883b304f6180411383a51c8a13ac31084f100de0a8478e80d300fa2c3c1cd831e81a73a341c38103043a175c1d5875d06a621ec1108e51057102a6585807d0b42036403e80191e1a001464e8b050c2a36d471e84171a7607d42e8817f063205f419f84eb0fde11146c58b0b0b423cfc1cd8ea11d9235d46bf870f1c8a1884278806f0542034c74683870206175c587875d03fe349c14f892710d202a206ccb03000e2c3a069c66f161d024e34a8db51c7a327420b8b051a7607d42e8817f063205f419f84eb1b162c2c2d08f3f07363a847648cb101be16fc3878e450c4213c403782a101263a341c381030bae1d7458781ff1a4e2784054c8b3103a3c440d18f1d0441024e3f78b0b0cde2c3a03ecb09012602a45828b0b084201f4580835b01a6065c05e40d3960a014a05ecb03110204ac5188285011502a6582828b04e5029e1248ea11d922c2c1c3835b03be000c2fc86f10b2a0afc35a89850c61024e00c8b09160a2c2c02780050842024c0538f3f0059029e6da8b0502f60a9c0028f0d1d9235d4022409380fa019c79f830b06b60bd203ecb0311022c2c1ad82d7054e087c1428197031e04ac2f6808b013d019e6928b031b6a38f464e8417160a34ec0fa85d102fe0c640be833f09d6362c7508f0d1d922c04658869515d6005c746870f070e0d940818e4509e6175c5878f1d05e607747548f2f1e623a5426e89b513fa029a02fcb0314ae17f44408b0b14620ccc142808b120a02a43ab80870ed618fc23080d50272205c46c4045993a105c5828d3b03ea) (ReplayFast.packedGroup 6 0x24140c881d50206288406789b71e62076478f89710e822b3c22a409b800a19d45868a7915ca2c1c55a899714a23c2c2368f3f1c7a11243e18245048239442fc859b0c56075442a83cd0c7e0fd41be81bf136e033c4178f310645025601d8b0b160e2c3455a899714a2001433a809501360d54187830d060e287c31e8ad114f20ddc0b082850155026e5868b07012a00ec5808607067a037204ac03b16162c1c5868ab5005a265c5288db51e7e3a3400286751c7a327420b8ea1070e026c187830d060e151c2f58d8b1aea29e422281a906e22c9418c833f09d60d94279805b02e216d4122864507d2349c0838d7f0e1e040c067809481372c2c01d8355161614cc5838b010b2a026a02dcb07161a265c5728b01113202d201dcb0b160e2c3455a899714a211b40028675160a027456d8ae501ae0c3c5bd863d06ee24a4495803b10fe03145868ab50cfe0fbc391805b0d361a5c48281d50955016e5868a79156a016c2fc80fa818b2c041488059020205cc03482fd048603141ec403b960e02745868ab501ae001431e83770cea29e41878b05132e29440668333052226142f780f900760912066cec91d1a36d471e8c9d082e2c1469d81f50ba205fc18c8b0b01ae0c3400283070bd61d3c19f84eb06ca2c1c6ba8d7f0e1e040c1f68e45005a02745868ab50c7a0ddc33a8a791b16185479f80cd0509035e585842106dd0336580865d160e2c3455a863d067a265c5288595019a22045d18d2713c226d474a83f101b61bbc4228943092102766da8e3d193a105c5828d3b03ea17440bf83190c2a3b245858f0b161a00b479f8e8d000a027410a82171aea17b46bf8601161e3c741aa833f020a037c275822706ca01bc06b409d961610841ad83871d4236d471e8c9d082e2c1469d81f50ba205fc18c86151d922c1c5868ab5005a3c2c79f8e8d000a19d46c5874f067e13ac1b284f3054203c443f8a311aea29e46bf870f1c8a040c067875d013a0a442f784490f86394472c894b1d2a3aa41ee409d9aea2c1c2228ea11a762c3455a8a511e1611b400286751c7a2c0403d867f0cfa21a44da881d039202740128ae50636349c2fe888100b503c67648f0b070e3a847468db51c7a327420b8b051a7607d42e8817f06321d3c19f84eb06ca13cc1508b07088a362c30a802d161a294479f80050cea03dc1878d7514f235fc3878e450206033c3ae80f101b61f0c2da817100f621a44da881d03921fcc01240f7961610841b740f19aea2c1c2228ea11d922ad46da80050cea38f464e864500760fa4693829f124e21a44da881d0392009418d80e3852217ba06dcf0b161a19844a2832e81b3295c58388810bfa0bc431f8a76806722640198084805b00b458540d783ba040c067cea1070e175a063c233046220c2016c5a10059024664e8b0119621a5425f407b9a762c145808695077100c603d80ea804b3a8409a4019961e07ec24d4005960e0064002800d160a00c45748b2b161d0016584801900622ba40028b2b161d0016002801900622c1c585801f960a1fdc43b8ae9018e2c042148059019e2c140638b01004a2b443fb8ae912420e8c285824b0522177422b80a50a56090c0d2823d106e19dc408801f0122209c1808114819f1b244d789ad066e05a41258091003e21c2063cae9123a0cf43bc877b05a100963fb8ae9160613b43b48a5707b61b2c0128555125605da012c7f715d22c0c2768555109a007c01240bd80d61d0a018cb09161600c4214830b017900c60028019160e2c04018871f160900c6340800d066e2ba4457850b006102f658585a106dd027678881a303d60b9c082816f1e3e06da00cc019160d018e7288b091c7a0bbc0318eb51d6e0f5c34783f280f70c140a280ed062101ae3ae82a500c725940e2839b03d5014e585842111b5013e38388d2803300644d18b0e80671fbc30381cb0fda195c546883280332c2458580530b4200141cd806300322c3c011c6030ede1dd401940199616014c2d0809d00f62c2c02985a11e7e165c2c680050736018c00c8f0d1d92013c6da8e3d193a105c05e8d39022217440bf8319004601ec58580530b4200141cd806306b62c3c301818100d5008e6598023161e3c740ff8d271aea0a7c6bf80c707360c7a063c6011d1a0cfc00d84eb06ca087408182270f0206c204ecb03000e2c3a035c76f08421fbc4ee8acf0e82226440c806b013a2a7409d8277037e0fbc3ac863f0cae1754452883e811710840458b0e817b01ec5858421000a014c2d08f3f0b2e16341cd806300323c340278db51c7a327420b817b0c2a0a2c587836904ee35d40ff827b03520dc46938319020e35fc300833f09d6022c746835b018e089c42b89dd08361494430823f154602f40d040c79c8a1884278810313ba2c2c1ad8ec908360eac10e8f1c817b144c0f4408b8b420e6c301876f0c0e2adc20886a711061fec3e3899503a622ec1ad85fb079628b203dcb0b00a6168405e8db51c7a362c64e8417088a061418c80050fde2c2c02985a10736018c00c808b196601ec3f78b0b084216841cd8b0f00c2180a03dcd39022217440be833f09d62c3c0ff8603063e349c3b787751d1a0a7c1b2811d0e1e3914310807a817b2c0c0038b0e8117018c58580530b42181c00287ef07362c3c53483ad159e1d044a88313027d01ee6ba805d1d2a)))) (q (q (ReplayFast.packedGroup 6 0x46004805f160e2c2c5688b051606295c44085fd000a19d40348059085201ec1c38db5160a327420b8d3b03ea17443a7833f1c7a3a34583802d00be2c2c004817f063213ac1b280691aea35fc38781031c8a2c0c52b85fd085228c4482877105223b242228d8b1102349479f81e10022013203dc12302622aec1cf4011960e2c0c4408a570bfa004448280050cea18cc04386d501aa203c4fa4069960e2b445818a57110217f427680050cea2c0419e8633109a0de4587815b00cf021c06c80d5075e205c2f2405f80be2c2c1ad828480bf2c2c582802d007600240338e8d1b6a38f464e84171a7607d42e8817f06321d3c19f84eb06ca3a841c384f3160e3cfc00286751d9235d46bf870f0206033c02f80b7017629e42ac8f0d03ba3c7202fcdb5160a327420b8d3b03ea17443a7833f1c7a3a34583802d00120d6c16b8d751afe1c3c0818e451d922c0c52b85fd120a1dc42108291070e05fc18c84eb06ca11146c588811a4a3cfc0f0804d160e017c58740679e7e2c1c580800b00cd01366598a71011a023c0b6819f01aa1ca40e84009800a00245858215042e17b41ad842105e900265828b07000a19d404a807b00b22c2c2148009021e2c3a004c07b161605c40348b05009a025403d8ec900b20a447468db51c7a327420b8d3b03ea17440bf83190e9e0cfc2758365160e11146c5861502f600ec5858355061e231c13885ef1aea35fc3878e450206002458380050cea17f452b81ab0022079c36a89a88013349c14f892710d226d474a8f1d160e2c141488b0b0bde06340bd800908020b82004cf0d0cba2c1402c8ad1005a2c1c2368f3f000a19d40dc8f2f1e620eac587807513fa0024294806f01a60b9427082bb0bf21b440ea81f280d332cc582804d00f63b241488e8d1b6a38f464e84171a7607d42e8817f06321d3c19f84eb06ca2c1c2228d8b1e1a18540bd803b005a3cfc0028429145229c45188d75008602046bf89270e1e21a47228103136a3a543c5806915c63c740f7834e80f7025c6da8b05193a105c69d81f50ba21d3c19f8e3d1d1a2c1c580869501be32c42df870f02063914764817f063213ac1b284451b160134786802d1e7e02dc05d815b0ab23c7c0dc8e95116621a46ba807a812f025401d8b0716023b240268f0d1d1a36d471e8c9d082e2c1469d81f50ba205fc18c874f067e13ac1b2869501be32c42df870f02060fb40168f3f1c8a11146c58d7500f621a44da8e9507e22c3c23680050cea3c743ae82a115a2077443d8f2f1e6208044fd851903861fca037cf2f1e6201bc2ac4095809a3c346da802d1e7e2c1c04a81711d9235d402240959d1a38f464e804d1e1a00b479f8b07012a02dc05d8559160a36d420b8d3b03ea17440bf83190e9e0cfc27583651d420e1c2798f1d1aea35fc3878103019e3b240ee409596162c1404a805905223a346da8e3d193a105c69d81f50ba205fc18c874f067e13ac1b28ea1070e13cc0268f0d02f600ec0168f3f160e06341ad88c70bde35d46bf870f1c8a040c31080cf1e3a025c764833303ba10045878f2f07562b3c03a8529014e073c36686d515a9025e04a835b1e3a36d45828c9d082e34ec0fa85d10e9e0cfc5838d751afe1c3c71e8e450c4200b416b803b031a10c4746817f063213ac1b28ea1070e13cc2228d8b009a3c3430a817b1e7e32cc395832d0102249c43489b5012e24cc08f852914e5020664e829f0832020469340959b6a01347868b07005a3cfc6ba8ec9008901be26e8278809b00145858095042a085c2f68533160a001404a8675160e01bc5858215042e17b41aa8b01067a2d9c56d8ae5156a294401d846d0c7a29e449485ef009a29dc51987c0812b001433a8b0700de2c2c56d8ab50c7a0ddc04a8b7b01ce001433a8b0700de025453c830f156a18f4495892915b62b94582803b08da01340718e8d1b6a38f464e8417160a34ec0fa85d102fe0c643a7833f09d60d9458380050cea00b40378d751afe1c3c08183ed1c8a29e42228d8b1d922ad43a186151e7e01ec43489b51d2a0fc43ae82a5013614640318f1c809b2944224804d0bf217cc0b6816911821c8c097890a813735d45838445000a19d471e831b00b60b2c6934095960e01bc5858ab50c7a0ddc21082f480df2c2c7508b07156a1d0c6da8e3d193a105c5828d3b03ea17440bf8319005a3cfc74680050cea026c18683070bd61d3c6ba8a79067e35fc275870f06ca39140378103019e3b2404a82910bde11243e18e511cb2252c40e8f1d00d5026e210836e812b2c1464e84171a7607d42e8874f067e38f47468b071aea35fc3878103019e05fc18c84eb06ca01bc3ae82a51c8a001433a8a79088a362c55a8f3f160232c403d869510d226d401381c9004a221c69388810892016e71e87c30fe500ee58380050cea2c344cb8095160e2c3455a899708da001433a8b0b0076016c56d8ae501360c3c18683070bd618f45688a7906ee0584142824103aa254c38a409b961610841b740959606030c440863f0825016e04a803b16162c1c5868ab5005a265c5288f0b08da36d479f8e8d000a19d471e8c9d082e3a841c3835b08420a1417a8a31061a0c1c2a385eb15ca362c6ba844514f206a41b88b2500b60c6419f84eb06ca13cc04d8b0d132e2c1c36a80b4813732cc04d88810d361a5c693890302a6) (q (ReplayFast.packedGroup 6 0x4fc49880eb00621c3c07780ed113622340818837043a20ac40680e4801700240028b690736000c0168b0700162c3c007c9a30045002e002800b00062c3c4d18b0b06b61084063400b801200145b4839b000600b45838b0f14d21d0430189a3159e1dd43d58815006204fa001c009000a09945858017085200140018215042e17b40048b6904be2c3c0ff8b03160e002c1cd867506a20ddc1fd8adb161a2b342cb858d1346094c4a7800e803300bc014400f88522c1402c80a3021a08bc112823300322a9c57184d503da29f41d382d88017000c004800504a6005c12f8b0f03fe2c0c4af8215042e17b4214858d160a0d6c05183fb0802002c1168aa315c5002e00780491235000e5858009005a009400b84290012165c2c68e8d193a105c5828d3b03ea17440bf8e3d1b6a0c643a7833f09d60d9458384451b1600145b4839b005a3cfc33a86151d92002c00f8adb1e1a2c3c0ff8d27053e24c43878e450206009c004800516d22c3c1cd8675003e268c1e8801700061b54028400380120014129825f002e2da400f8ad1073619d40168b0f1346248432e8f1d160e2ab423681c31b6a2c1464e84171a7607d42e8874f067e18540ff8d27053e24c43878e3d1c8a1884374800b165210a402c810f15b63c347648e8d02fe0c6427583651e7e0e1c4a180bf1ca239640898f2f00de1e8c03a80030b2a02644c286dd0219009e196872b023e3c741148e95116621a46ba8926804b2c0c0038b0e803f00b4004800516d20e6c7648b050c2a3a3464e84171a7607d42e8817f1c7a36d418c874f067e13ac1b28b07088a362c79f8ea1070e13cc78e8b0f159e07fc5358d271e1a0a7c15089310e1e391408180cf0eba21ec1108f11103a22cc4348d75124d005e5858009005a007c7648db5193a105c5828d3b03ea174458086951962037c2df843b067e38f47468005002e35d430a82270206391400485970b1a05fc18c84eb06ca2da41cd825f04a600b479f8b070cea08bc1198ae303e207bc38d80cb15b62c3c0ff8d27090626d474a8e5103f9007e5818007161d005e004802d002e2c0c5858007161d005e5858d751b6a327420b8b051a7607d42e88b010d2a32c406f85bf08760cfc71e8e8d160e1c3c0818e45088a362c1dc8869136a3a541f880090c2a05fc18c84eb06ca0fb40028b69073600b479f86751d921d74152801715b63c3458781ff1a4e08dc03e40179d9238f45838b010d2a32746588b05082e34ec0fa80df0b7e36d43878e45088a362c1dc8869136a18540028b690736009c0498f0d14d602f45678f1e80172c1c07a4009801200b40058ae916562c3a008c5c106a9002e00586490009002e004802d160e2c14006801f1615002600480050c9100260028009042a085c58585ed16160d6c21082f480133a346da8e3d1b16327420b8b07088a061418c802d00162c2c00b803b00120d540028d75035205f419f84eb06ca0094659842914623cfc33a8171002204446bf870f1c8a040c02e8e95006a2c3c53489a3051a0cc44348198806b2b442368a51156a2b6c32d863d15ca254c17e80e10e2900960058009068d005e005800916020d1a005cb07001200b400b8b0b1d4236d471e8d8b193a105c5838445030a0c64004803b005a3cfc746800506b6002c0b882d71d920d546ba81a902fa0cfc2758365004a2c1c0048899006a002444c800b000a05c45838675052217bc5878a6913460494567829d0d9a00da01acb0f134602a2012ccb3002234e40888d7f0e1e3914081805d019e3a5440e8ea9072a0e1c7508e8d1b6a38f46c58c9d082e2c1c2228185063235d40d4817d067e13ac1b284f30eba0a9479f80050cea1d0c55a8a79039201ac04080251e3e012c3a08acf12e221a40c0805b0c8a21143704017960617f4440876316160b541ad8017005a2c1c58184ed06962c3a00bcb0102e20b5c09480b915050046186835b05ae05c4210867505220164514809f14e217bc08080a500da01940088b0f14d21d044d18061159e20dc2498327108a256c52c82ea802329444cb8ab514f2277422482df06720f640308b0e80170d6c1428ec900122c0444c8695196210841ad83871d4236d471e8d8b193a105c5838445030a0c6401d802d1e7e3a3400286750016349c0838857002e17443a7870f01fa391408184eb019e0d943ae801116022c1c00489971132196c059808480232c3c4d1812502b6153c4ee80a5077a0f243d1819b1d523a5445988691aea012a005cb070c6618fc03f8b0e80132c2c00580050022085c10a8009160e2c0c44085ed161e2b341aa8b01067a02b42998b0709da21345818a57110217f400286750c66019c1bc400b96163a346da8e3d193a105c5828d3b03ea17440bf8319000a00446ba8601067e13ac1b28217042a00240168f3f0bda14cc1aa8ea1193a34945818b0709da38f45808cb10d2a002c31980470c8a18fc115884d1c8a040c3b880cf1422120c4da8e951d523b241ca4011802205c4016800900be3b245838e8d1b6a38f464e8417160a34ec0fa85d102fe0c643a7833f09d60d942228d8b1a4a0a7c581803b1e7e2c046588695006a39443878e45020639641f680c11d2a0fc43ae82a51aea024443483c10a3201340ad8b0e809b2c1c580833d1a4a0244434804d1e1a0ba478e404d8e86018c02b80711e3d) (ReplayFast.packedGroup 5 0x26540ed83b5014208d40a085ed02ce00e400e80771235007e21085a1000e2c0c13e839b0c061ddc4d18a690816006c0e684cf06062c3452c82bd0c2e0064008816a80332c340a582eb00f206ea00bc59d0b420e6c0028951124625e2005cb0d14a22a044cb88c511d2239c002800a80232c0c01e840b04fa12a422b8777003200ac01080f3028e02242fa400d96162c2421084328017148c45581688007000c0f28b0880130e6c5624005924a2522001cb091616000c0048b030b42001c587400380060014324400380122c1c0018b0315d6002c0028217042a2d9c02a85eb07062c2a005c00900062c1c55b8b0315d6220432583cf0bfa001458584ed14ae002c58084290cea1cac10f870b061e2cf417b400b960a1d8c0578073161d0026001800b160e061c004400b960e00240028b0b04ca09540068b050cea1c7c0058215042e01542f68052801700345828773112215a2004c0050016000c5838219156e19d4004891f15a21792004c00500162c1c00180091616108410b82150bda2d9c1ad8b0f07f6268c1c5886105b617ac1b7808b00a9002e0028b0700060024005875516d22c2c0088b0113122c3a005c0050c922c3c00180050cea2c2c3378003160e2adc0028675161e2b3c4d18aa1124a002449181bf13ba29a41bb8b0b084224e40058925124606fc5878741160e192c4bf80050cea181c44c80330d4e1a8406480d080172c041ae835505c20b5c193830d07160e5c1cc831514b20ef402185ed00da0e82004c009000a000c5838b0f042e085433a8219161617b455b88d90cde1ae2004cb0b000a00242e08b69068500265858009160e11b40018ab70eaa36d471e8c9d082e2c1469d81f50ba205fc18c874f067e13ac2228d8b1e7e1854325897f000a19d476480170b4a2b945878f1d11b20ddc0058f0d003e0a4416b85ef1aea294c2288d7f1082075438782cd1c8a349c31084f1053e249c43489b50546013c2ac401f800a19d458380030012005c5878ab711b2002c78685a51d921d546da8f3f1aea0112005cbdb156e192c4628a5100161c8c36089c9146627b41f388451441005e0018b07161e268c18f400b92fe24940414009800a192400485a300062c1c0028675156e28bc5878acf15422c2c18586b88013000c5838b0f13460c7a001c005001209940018009005a2c1c0028b690736002c0078b0e80170014001800b161e2c2c4d1835b0842031a005cdb51c7a327420b800b022217440bf83191a7200240028b69073600b4583846d00063cfc74686750e9e0cfc2758365161e29a430189a30e822b3c3b187750dd23b245358aa51a4e3c3414f8f1d0162))) (q (q (ReplayFast.packedGroup 3 0x2c2c00685a10736004c5828b0f1612108400e8007160609f430187770016268c534840b039a12a400f8015002200f40158021060e0b6c16281bd08c600fc16e401f80262c14585800d073616842c6859d161e29a44d18007001e180c3bb801d1612108420581cd06062c0c2cb827d0952185c00d800b003e05ac0a581bb040a081c0d080e90655007e205807702ba06d200ecb0b001a16841cd8013160a2c3c5348b0d099e0c3c0208b0880172c2c1ad8b0b001a167458789a300262c1453485a10736001c0078b2d0c062c0c3bb87750ede09f45848421003e002c00280170d4e25544268675056e00042b984a904ee) (ReplayFast.packedGroup 2 0x68419583bd0112029403689c106210006585835b00262c145858b0f001a16742d0839b0c06001c581801d04fa1dbc3ba8777165a003c4d18a690b2e163458484210016001400b86a701d6121c4268675056e00042b98277132a076c2fd82810fe22c0c2548421003600444ab8391071e05ac26b847a8017)) (q (ReplayFast.packedGroup 1 0xc7c56787bd080600242058b0d000e003c596860316061ddc13e8a930ebe2c2421089dd167e0fec18184a9061a0c1c008816b029600640dd8205040e) (ReplayFast.packedGroup 0 0x2c1c0018013160a2c2c006839b0b3a16842c68597161e29a44d180010fde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400600000800000200000000000004000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400600000800000200000000000004000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400600000800000200000000000004000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 102, 157, 183, 205, 206, 218, 235, 243] 0x808000400600000800000200000000000004000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
