import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea35469895)) (.fork (leaf 0x106a0b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x5a09406805)) (.fork (leaf 0x1161a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605408))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1622b454891) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x20230458841)) (.fork (leaf 0xde19c31847) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe210418829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e21c436851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x117183) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba56d2d8)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 0 1 5 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc216410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1c43782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1021fc30841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb4561234)) (.fork (leaf 0x16e2d459833) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x17626c4981b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1021fc3886f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x70060)) (.fork (leaf 0x16e2a453887) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1922a444887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbed7623a)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x120890))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x19e23c4580f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d434839) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x109145) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1021fc3e871) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf21c434865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2023e4748d9)) (.fork (leaf 0x13a26c4988b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x54028)) (.fork (leaf 0x10f1a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x18e23c44887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbc571238)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 19 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xea19431845) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a25449885) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe21a418829)) (.fork (leaf 0x1762b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc34851) (leaf 0x128820))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e438861) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11b886)) (.fork (leaf 0x16a2cc52895) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b837) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18220420839) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x115189) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742c821) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xb20e40c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc34839) (leaf 0xf35df258))) (.fork (.fork (leaf 0xca15422805) (leaf 0x11e22c0780b)) (.fork (leaf 0x15229c52829) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1b234464849)) (.fork (leaf 0xfa1c43684d) (leaf 0x12689c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x119802)) (.fork (leaf 0x1822c456831) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434867) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1ec2e83d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe21a428849)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e220438831) (leaf 0x129822))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e460881)) (.fork (leaf 0x16a2b452885) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3105208c11021441004) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xbb56f238)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 28, 44] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 30] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1a432863) (leaf 0xce595242))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1b632c4584b)) (.fork (leaf 0x10716f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021f438861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb5d642c6)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x107169) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1ea394718a5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15229444885)) (.fork (leaf 0x17e2c45788f) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234464851)) (.fork (leaf 0x10a175) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15229c43827) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [109, 69, 37] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x1a22c44888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f22043c859) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452829) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1c43786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1021fc3c861) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1161b1) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x19a32462845)) (.fork (leaf 0xd219424829) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d88b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d639c71863)) (.fork (leaf 0x1fa1f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1021fc3085f)) (.fork (leaf 0x1622b45282d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12a824))) (.fork (.fork (leaf 0x10413f) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14e25c47887) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc50841)) (.fork (leaf 0xee1a433863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2d44a885) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3546689d)) (.fork (leaf 0x10c17b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e21c437851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c42883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb85692d0)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10b139) (leaf 0x110a1f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1dc3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a20c02803)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23bc768b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc3d8023c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 2 3 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xc6585308))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b458871)) (.fork (leaf 0x19a27446885) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0x12c828))) (.fork (.fork (leaf 0xca13422805) (leaf 0x11e21c07807)) (.fork (leaf 0x15229c52889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b232462849)) (.fork (leaf 0xe21b43284d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023e47b879)) (.fork (leaf 0x16e25c43817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19231c24847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3105209411822042804) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11c888)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1de1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021f43c861) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x1762d459893) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x19a31442845)) (.fork (leaf 0x104169) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1da394718a5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622bc5588f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x103175) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15222442809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbfd7823a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1f21e43a859) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a452889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1021fc3e841) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13a26c4981b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639471863)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x5d03a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x1822fc58841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13a25442815) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10617b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x10614b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1e21c437869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1021c430841) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xb7d68236)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x105139) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1b634c49853)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1201c02803)) (.fork (leaf 0x16e29c43827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x10915f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc216428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x11e22c4380f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1f43886d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x108609264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb0559232)) (.fork (leaf 0x1e2304588a9) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a433829) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x2023e47a879)) (.fork (leaf 0x17627c4e89b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1622b4558a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4c018)) (.fork (leaf 0x1ca2d452885) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e23c44887) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd70238)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1171bf)) (.fork (leaf 0xd219431825) (leaf 0xcf597242))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc14827)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21bc36851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2022043e871) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb6d662ca)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0x12581a))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a31446885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfe1e43b867) (leaf 0x12b826))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16e29c51887) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 1 7 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f236464859)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x16e25c1b817)) (.fork (leaf 0x1d22a452829) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1c437867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23a454869)) (.fork (leaf 0x1021fc38861) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21c434829) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d638c51863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x16fed85ae))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1181ed)) (.fork (leaf 0x15222443885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x202304588a1)) (.fork (leaf 0xd219c31827) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e25c49817) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa2043e87b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762ac5188b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2a452885) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3043085109211421841802) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e2304588af) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11221404805)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13a23445885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xc458123c)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a27446885) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x108177) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x9a11406805)) (.fork (leaf 0x1622a4538a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0xfa1c436865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023f47687d)) (.fork (leaf 0x1ba2744681d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e4788e9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x20230450841)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xa213424845)) (.fork (leaf 0x1762ac4582b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a428831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2a452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18a29442805) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c31823) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1921a424845) (leaf 0xf21641c819)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43c871) (leaf 0x133836))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb45612c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ca33462845)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1da394718c5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1021f43c875)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464891)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x380400610bc17028020) (leaf 0xc958b240))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x14224447889) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43a869) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x19e23c2780f)) (.fork (leaf 0x1d22a453829) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e46c879)) (.fork (leaf 0x1762744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d42e83d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x5b036)) (.fork (leaf 0x15e2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0xd0599244))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x104a07) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x10314b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21bc34831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e430841) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7567236)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce32463887)) (.fork (leaf 0xf61ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18210418821) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1ce2dc53887) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15623c4688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc217428821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e234458871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1b235c69897)) (.fork (leaf 0x1f21e43b869) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x132834))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x119882)) (.fork (leaf 0x1822c454891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x114197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x10f1ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1be3446788f)) (.fork (leaf 0x1e21c428831) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3105209411822042882) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xbb56f2dc)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xd219431845) (leaf 0xced96242))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1c628c31823)) (.fork (leaf 0x1762bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da344668cb)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021f438841) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb65652c8)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19e32463847)) (.fork (leaf 0x10a169) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422744d81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x19231444885)) (.fork (leaf 0x1de2c45788f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0x10c175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ce2a453827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc157b2f4)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c619c32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e434839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x720dc0c817)) (.fork (leaf 0x15229444829) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1f23a464869)) (.fork (leaf 0x1021fc3c841) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1e43a865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10b13f) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x10f1ed)) (.fork (leaf 0x18e29c47887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023045f841)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16e25c49887) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x820fc1c837)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3346288d)) (.fork (leaf 0x1e21c437831) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14621441803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb8d6a2d2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x9211404805)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23bc76871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc3d802fe)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742c851) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc3a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x720a40c809)) (.fork (leaf 0x1d22a4538a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b234464889)) (.fork (leaf 0xe21b43282d) (leaf 0x12681c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d239c648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1e2304588ad) (leaf 0x181efc5f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1702c050040)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc216428849)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c434831) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e4788c1)) (.fork (leaf 0x15229442825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3105209411821441004) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbad6e238)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xda1a432863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a626c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1021f43c841) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb55632c4)) (.fork (leaf 0x1762d459833) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0x105169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ea394718c5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0x108175) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453887) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a448889) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xc057923a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622844888f) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43a839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1021fc3c871) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1101b1) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x19a32462885)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca38c51863)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1021f43085d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x60040)) (.fork (leaf 0x15229c51887) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3345686d)) (.fork (leaf 0x18e23c43883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 6 (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1181f7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62b45582b) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1da374668c5)) (.fork (leaf 0xe21bc28831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14621c42883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19231c43847)) (.fork (leaf 0xfa1c43686b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x108139) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2a04c02803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x380400610b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e23c4580f) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1be35c69897)) (.fork (leaf 0x1f21e43b839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622a453829) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b42682d) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021fc3e879) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1822c454831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23d46c879)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1151df)) (.fork (leaf 0xfa1d43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1021c430851)) (.fork (leaf 0x1622b45582d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4e01c)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e23c44887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x118a2f)) (.fork (leaf 0xea1b432863) (leaf 0x122814))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x15229c14827)) (.fork (leaf 0x15a2ac5182b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xe21bc36831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1021f430841) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11b806)) (.fork (leaf 0x1141b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ae32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2744d895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x16a2944a885)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e29c51827) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x820e410819)) (.fork (leaf 0x1d22c454829) (leaf 0x15a6ad558))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43784f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc38841) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb3d60234)) (.fork (leaf 0x16e2d459893) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2944682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1f43c875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x6604c)) (.fork (leaf 0x15e2a453827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19222443885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbe57523a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822c450841)) (.fork (leaf 0xee1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1762ac5182b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b428831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2a452885) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x110a1f) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822c4568a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x105177) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3a05406805)) (.fork (leaf 0x1131a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9166368245964e31ba120cc5f18d108ce6448233990e08ce6178233963230c2016c22d005b00b461f422d845a08ce11e8c28845b08b4119c22f183108b6115822d845a3022012c0ff004908ae07f822b84562fda07fc0ff046707ac5f140ff81fe08ce0158233845208ce5e68233979e08ce5e18233978a08ce5da8233974208ce5cd823395fa2e72012c025046708ac119c22d046700b4119c23d046708bc119cc850467317c119cc690467320c119cc6f046731b4119cbf704673024119cc19046730a4119cc3f0467315c119cc39046730ec119cc2f046730c4119cc270467305c119cc0704672fd4119cbed04672fbc119c137046719b4567402d805a08ce11e8c2a805b00b4119c22f183500b6116802d805a302a116c22b045b09045fd422b845608b60f58be4845703fc115c23317a503fe01580ff845a2eda015cbaf005707a45d84025804a00ae62f8c6a804b00ac012c241004b00b4012c23d004b08bc012c1eb004b08b4012cc59004b316c012cc45004b311c012c22b004b2f94012cbfb004b302c012cc1b004b30ac012cc3d004b30fc012cc2f004b30a4012cc19004b3024012cbf7004b2f8c012c02501ff2edc07fcbcd01ff2f0c07fc0ff159900965d78025804a2ec2115c233045708b4115cbd104572f4c115cbc504572edc115c0db176100ae115802b847a00ae117802b805a00ae120802b83d600ae119802b845a00ae114802b988200ae621802b985e00ae615802b983600ae605802b97f200ae5fd802b97da00ae5f2802b97a200ae5e9802b978600ae5dc802b805609165cd8ba0848307ac120c24117cd07ae5ed81eb83d62f72115c23d045708ac616423d983e08f60018c20845708bc115c22b183908be607822f83da3042115c02d045708ac606402d848e00b6120802d97fa00b65ff802d97da00b65f3802d97b600b60168bdc845708ac117c247180108ae117822b84562faa117c23d045f08bc5ec423d848a08f611e8bc0848b0924122c245175909267db82499f6a2e62123c22b048f09045f4422b845e08ae1158bd6845f08f4117c22f177d08f6122823d847a2eaa122cfb5048b3ecc5cb4241845609061198bd4845708bc115c22b177908be11e822f845e2ea211ecfb3047b3ec45ca4233845608ce1168bba845708bc115c22b174d08be7d8822f9f5e2e4a116c22b045b08a45d2422b9f5e08ae7d68b9084533eb4114cfab171d08961128f6e844f3db4112cae31ed5002e0058e288447002c713421180163892105c00b1c45081e710800b95b23872004c00900172d7c00542038012080e5ae800a800f0024003cb5b00150016002800796aa001a0ffc00503ff2d4c00341fd800a07f65a8800683f300240fccb2b0015000e0028003962a001a000c00100072c4c00141f5800207d6588800283e700040f9cb0f000507b600081ed961a000a0f5c00103d72c2400141e9800207a6582800283cb2b940f2cadb15e5078e57181e395b22bc20f0cadb03c32b9457741df95b2077e5718aec83bb26c400541d7935e002a0eac9ad001507464d5800a839326a400541c5934e002a0e1c9a5001506ee4d1800a8373268400541b792f6002a0dac979001506ce4bb800a836325d400541af92de002a0d6c96b001506964b3800a83472594005419992c2002a0cac95f0015064e005819392ba00220bfc00b02ff256c004417d801605f64ac800882f7002c0bdc957001105e6005817992aa00220bbc00b02ef254c0044175925a001a0b9c92b000d05c6494800682df249c003416d924a001a0b5c923000d057e490800682b3247c0034155922a001a0a9c913000d05464888006829f243c003414d9216001a0a5c909000d051e483800682832414003413b9202001a09cc8fd000d04c647d8006825b23dc0034129800e04a647a8004824f001c093c8f300090496003812591de0012091c007024723b40024121800e04864758004823f235c001411d8eda000a08dc767000504663b28002822f1ac400541158d5e002a089c6ab00150446354800a821b1a9c00541058d4a002a07dc6a3001503e634b800281eb18ac00340f38c52001a076c627000d03ae312800681d3188c00340e78c42001a071c61d000d037e2fd800281bb176400140db8b9a000a065c473001103262388008818f11bc00440c588da0022061c43d0011030621d8008817f10e400440bd886e002205dc433001102e62188008816b10bc00440b3885a0022058c42b001102be2148008815b109c00440ab801202ae20f800a81530024054c41b0015029e1d78004814b0eb400240a3874e0012050c38b0009027e1c48004813b0e1c002409b870a0012048c3810009022e1bf8004810f0dec002408586f20012041c00501070dc40034081800a02061b7800680ff001403fc36d000d01f6002807d86d6001a03dc00500f70da40034079800a01e61b3800680ef0d0c0004075845a0002036c17d001101860bc800880ab054c000405382a20002028c14f0001013e0628004809b0304002404b81720012024c001009302b400140478002011e0558002808b0004022c0a90005010600080418146000a01bc001006f027c0014033810a0002018c083000100be0408000805b01f4000402980aa0002012c0530001008e02680008043012c000401f80920002009c0450001) (ReplayFast.packedGroup 6 0x3543e043ff95960ffe30283ff90ae17121fec9e507fb27840f243f9876a0fe628f83f98b260fe61c083f79672158a1aac3550999062e0c583f78d862b421facad307eb2b541fac79b07eb0b241fac733100d0fce11c83f389160fce2d584cc87c3061c1f0c18b07c32b2c1eec6330f7107060c081c183820f661bb84d487ab0d3457042c995a60b2616487de87a328643dc43cf8c660f3e35f87c0879b0abc1e6c239079b122c10b4215842a0f361098564878324741e0c3a515b90eee56583bb960600f601e8aca84cf2b7c133cadd04cf216413343af875e3b521d6c3ad1e690ee61d78ed6876f0ebc76c43b1875a3cda1d7cecf075f07fc76843ad9e5e0eb61018f3087570dbc1d5c1e107531e7c3e0432d8e660cb21d3c3d7074f0ed420a43a395a60e8e16183a395aa0e8e3cd87dc87372b4c1cdc80d07371e6c1cdc65b07370dbc1cdc14d0737052c3ee433986723bb21cbc3391ddd0e4619c8ef08717100c1c5c57b09a10e2677f838987d63c021c3cf57070f128c7ac4385899a0e162688385815e0dda1c1cac307070ed41c1cac907072af41c1cae70707122c1c1c51f0ac10e061da83818b260e0628f856686ff2b3c1bfc36f06ff07841bfc6530d0d0dee16f837b944a0dee1b38ae686f3001c21a416982d2043a1bbc49b06ef125c0f14375902621321b9c59315cd0dc64028ad486df18bc1b7c63703c10db64cc836d93360db6568836d846a07321b5c93f06d70f4456f436783fe0d9a1b4c65d15a90d9e1ef838c86c3135c1b0cb3109a10d7e509835f943215721adcae106b70d5c1adc59d08250d66406884c869f0e7456e42c5858a0d3e52a834f835e0d3e4c481e4869b0e641a6c39303bd0d2e56b834b957a0d2640d884c84a72b0c1294347923a043a1a2ca13068b28642af43438dca2b4a19ccee70673001477442cd8e7e0b3219bc18b0f710cce49983339272078211bc23706671e3c568433195622b9a196c72d03c90cae3cd87be865304fc190c08f15950c7e52c831f970e295218ec79b0f7d05b6573816d955a05b60b68ab2862f181445f431192360c4648c81e080d301a4188c5e515950276116809d881e027604e83118146077a186c0e303c10c2e0a781e085930b2417dc6e303c90bc631e87dc85d7122c174c23509990b8e1b28ae085bf28bc569416982d22b8216dc3c705b70f0c16dcacf05b7182c56f42d78d960b5e35b81e485a7064410b42d18a460b4653a8ae6859f162457342cd8e8a0b360ed82cd83ca0b3610181e28597161c57342c995a60b2636a82c98f3a1f7a163c84515ad0b1652d82c597062962160cfa91f710afe7d38fb88493092475442bd84923a9a15dc2491d490ae61248ea2848309046af42b78482357215ac2411ab50aae1208d58855309046ab42a784823552012c02519d503f607e8cd4854b03f466942a381fa3342150c0fd199d0a7e07e8ccc846708cc656429d846632aa14dc23319510a661198ca6852f08cc652402d805a326a14ac02d193104d609a8c7c852704d463d413382663142148c133189d036606c8c34851f0364619423d847a3092146c23d184508be1178c14851708bc60940ff81fe301204cc09917e50a2604c8bf083d707ac5f0428783d62f7a015c02b17690a160158bb2845308a45d1428384522e82140cfab171909fe571852e84fb2b8c27d427b95c6138a134cad90661099e56c830c84cb2b2c132c03904cb2bd401d42638ac2098e2d582638b5a09864268ad68087010c565425f88b6096a12ec6bb0f71096e1ae825b8916096e11c84cc84b32b4c12ccad504b31e6c3de42579426297212ac98f14b9094e5098a548117103c045c08b0825094656a82518cb609465358800849f1b64127c6eb03c9093656e824d85ee09361a9832484971264125c49d03c5092674e824980023a7a120cd51048307d46a9422d88222b82016c135005b3204016c02d048108ae07b822b95a608ae0ef822b8c8e08ae0fe81e0826b04cc09ac22b026900b6115802d805a315a099c0d9026704cc61b422b826608ae1168c3a81b330bc06ccc3101ab035406ccacf01b318d406ccacd01b3036456540d581aa2b3209acc53026b317c6334133826604d611e8c26826704cc09ac22f182d04ce07f81338456301a07fc09901ff03fc5fa409997da02665f780958132025656780958c0e025604a8aca804b03f4012c02519ad03f666480fd83f2332a012c02501fb00b407ec22d01fb331407eccb101fb317c07ec13301fb31a407ecc5501fb315c07ecc4501fb30e407ecc2f01fb03f45664133846604ce012813381fe04ce1158133845e04ce1168133847a04ce662813398be04ce6638133995a04ce1238133993204ce63f8133826a04ce5fa8133980e04ce0998249982e09266138c3a848f32cc123ccb1048f321c123cb29191104ce07f8133845604ce1178133847a04ce6598133996204ce63f8133990204ce636813398de04ce633813398a604ce09a813397ea04ce6038133982e04ce6138133986e04ce6178133986204ce09982478cca2b3a09acc6f026b31b409accb3026b32c409acbed026b2fbc09ac135048f199c5674025846600960128cae84673284119c1f3194500960128233845a08ce0168233993a08ce64f8233990e08ce64482338466091e61c824798ae091e120824798fe)) (q (ReplayFast.packedGroup 6 0x38ac0c8c8591c59058672181619c8a058643b816190d62baa09fca1314b504de1ae813795ba04de1ab813786ca04de0e1813783ba04de0eb8137827e04de26b813789de04de5658137826e058626f816195ae05865698470826f04fc09bc1c3026f0d5c09bcadf026f077409bc365026f182c09bc46d026f0d7409bcadd026f04dc0b0ca1902c311cc0b0c25d02c31ef40b0cad302c324cc0b0c79f02c30ccc0b0c31102c328b452d413f826e04fe567813f82c204fe50c813f832204fe567813f856604fe1e3813f86ba04fe56e813f86ca04fe0e1813f83ba04fe24e813f88de04fa0c8c73315a904de1ae813795ba04de1ab813786ca04de0e1813783ba04de0eb8137826e064626b819189de0646565819195aa0646399819189be064656b819188e22b4a0a1c0cf0287035c2234137826e050e5a78143959e050e1e381438566050e245835e826f04dc0a1cb4f0287050c0c8cad50323122c0c8c191046f2b3c11bc3c7046f0acc2ae4191838606463998191891606463a2819186ba064656e819186ae06461b2819183ba064627781919596064626f819195ae064623981918f7a06463dc81918fca06460c88237909a08de11b821c88e719cc239c67508d9050e1ab814395be050e1ae814395ba050e0ee814386ca050e0e18143812a050e462814390ae050e565814383ae050e56a81438e66050e26f8143893a050e56b8143959e050e26b814388e22b4a09bc1d7026f070c09bc35d026f2b7409bc357026f2b7c09bc365026f077409bca13026f2a2c09bc93b026f24f409bcacf026f058409bc2b3026f04dc0a1c49d084d04de0ee8137838604de1b2813786ae04de1ae813795ba04de5678137856604de0a18137826e11ce237847389322b32237c0d508df0acc237c46f08e711cc278c18b0f7113b63ee8ad2898f178c5654499959e126656f849981a21266263849884bb097456644bb950e157217ac2f515ad097612e84bb959e12ee0b084bb89da12ee0ee84bb838612ee1b284bb86ba12ee56e84bb959e12ee1e384bb856612ee23784bb893a12ee25d84f1884e13c611f84f188e613c611a84f181a213c656884f1959613c62f184f18d8e13c64cc872089db1ccc56a44c7959e131e04a84c78c12131e21384c781a22b2a12ec35704bb0d9412ec1c304bb077412ec1d704bb135c12ec25d098f0abc263cad7098f2b4c23844bf95be12fe46484bf8cf22312238cad508e32034263425d83ba09760e1825d86ca09761ab825d86ba097656e825d89de0976565825d959a097656f825d89da0976278825d84ba11c604a84718c1611c6339847189ba11c62378471846e11c62398471832211c62388ad484bb13c412ec1dd04bb070c12ecacd04bb13b412ec36504bb0d5c12ecadf04bb2d3c12ec46d04bb0dac12ec93b04bb19d412ec25d097f12fc279c55d09e72864279c4f309eb2b4427ac78f09eb1ef427ac84d09eb1f9456a44f384de2b3212ec1dd04bb070c12ec35704bb0d9412ec46d04bb19d412ecadf04bb24ec12ec36b04bb2b3412ec35d04bb2b7412ec4ef04bb2b2c12ecb4f04bb137412ec26f04bb097456844dd88de137212ec25d09e72864279c48b0ab913c61368acc89df2b7c277c60509df215c46244ed84da2b5a25dc2b3097513a600281e089cf0614273c18f06ed138e35d87c089bf0abc26fc46f09bf08e426ec48b043d135e33384d78cd211b20a1cacf02872b7c0a1c14309af051426bc09509af2bfc24c44c99f363e7a263c79b06e1130e7b884c394323dca0cdc79b0889065e0cd8197832e2ba2194c7bd06531efc194c0d506532dbc19444c1833a13060d581e28977122c25dc36509770d7425dc21b0977127456e44ad895a2b9a25cc4d1097302f426644b599da12d63728cee889f1b84575421f889e087a24ec0970939118623084b593362b72259cadf0967230c259cb7d118112be2e28aca895b289425244a994761292253c1eb013112965598ae6863338ac18cc8651c590c4e72183139c8a0c4e189831986322ba224ecadf093b025424ec08f0933231424cc85715950e561ca8499876a12661df8499888e12660ef838f871e08b21cac413072b103c1cac395088d11f61e3847d89161582239c21908e72cdc110423b847611ce11b8ad6847f08fc239c48b043511c642684718fca1f02237c74515a911b64618ade88d72abc5734469933611a64cc846985d62b42233ce351c9511661da855c88af178c390433f95be0cfe19e833f96060cfa227cb010435111e1eb844787be077a1eec6bf07b90e9e2c983a6888b2b4c222c80d0fbd110e44c844391462baa220c81515a90b0e161844195ae110640e8ad2887f219c21fc86f082110f6409884a86770cec56f443b8d1e2b3a21cc08f08730f1c09f4437819e10de06b81de886b1054570404f873e2b82025cacb0097012c027c04f007510ce044804288632474214442f8d762b42216c187042d10ae573842b957a10ae512842b90362aca214c99314a9109e09f8ace81a7123c10b40cd81a6033606681de884b1ae4212c7a30f85108e56984238f36108e41287de864b0c9456e4421959e1086345842196e61a3a20fc4950ac110764f1841d93be079220dc9e9083727b40f244118c9a104632b8aea881b2b3c206c36f081b0784206c6530d150bee36a82fa8803) (ReplayFast.packedGroup 6 0x9066a68240894f353c120428d9a960a3224ecd4905190a2e6a3828a88df351414542899a860a22202cd4105110a1e2028286850b34f414340ff81fe0a12202cd3f01ff03fc69143cb9a4e03fe07f8d088773343407fc0ff19e10ede67a80ff81fe33721d8c0ff19c10a9665e82a4854732ec15142a187620a8211eccb7054103fe07f823c876303fc65c429d992e0a721d7cc9505390a6e648829a85330ebc14c422f991a0a6207fc22f01fd0ebe647822f845e31c2099c22f18e90266099809885230a4404c422f98c208be1178c48875b08bc626402b8056129a15fcfa3057d0e5e7d282be85032e24140439197160a02112c2250a1d089e113846e844b08942904227844e130a19cc3390a510b06160849c86730ce429542c1858212ea19cc33907610b0616083ac86733c8c29642c19e42135a15bc2b70a5d0ad615a853485570aac1e542b7856e0e4215ac2b5072d0aae1558338856f0adc77242b5856a3b8a155c2ab1dc10ade15b83b6856b0ad41dc42ab85560eba15bcec10a6d0ad675f853885573af426f42a98a7e1492153c5410a750a7e2a1853c852f15ec2b9428f8afe13ba120c2410a4d0a3615b856c85170ad42b7428985561622143c2a90b190a1627882859a760a9a11eccb5053d03fe645829681b303fc06c422f845e0a3a07fc0ff047908be142828c81ff03fc117428585160a16601828585120a165e3828685030a14140c281173d07067d081c1858207067ce81c19f3607067cc81c1857e07067d281c196ce3e8a0dfc1bf03810e2e202838a813b027457043218d760c82234c99308d110f621e8ad68b4f0d6456b446388c2118a12dc5af04b5097e2d3825e8c1f213456b43bb8776010a1d3c3a715c1015e0f4805688eb002423a45838b062b9a306c80915a918264258ad68c0f213c56b41f383e61a6a301c80115a917f64018ad4864f0c9c56e45fb955a2b9a2fcc68b159d00fe01f8aca807700ec56541cd839a2b422fbc7d915a517d64038ad48be71f8456945e58fbe2b4a2efc7db15a517763438ace8003000446c45db918e2b7a2ecc005125d175e001862c845703941154203840625f22eac88f15b90e360ff838c8b0b1614573458b8b162b9a13ec2df04f9174e4628ade8ba3225456e41ed800e25b205bc1ed016d173e3938ad08833106457045cd8e462b422e5c72915a117263908ad08b8f1c9456845c58d122b3a2e1c685159d17062e48aca8117022c570410f821e2b320a2c145159d0cf619e8ade881f103c570437d83fa0df201cc039159516fe0f6861a8b7b223456e45bb91222b722dcc88b15b904460e88110859b079c16645b78b5216de1ab84cc80e301c456645b3942a16ce4c48a5c8b4322fc56f42d185a22b522cdc9910b37261c0f240a583fa240a051c0a3014b029419f4111836204422cccad10b330bec393459795c2165e1e1859586ae103a2c7c7330b1f26fc3b1402b80562f22278c4f11ac916362788d668b1313c46b445879b7a37022c0cdbd1b8515fe6f28de88af737946f544ef89de37e22b9c4ef1bf5137e26f8ec887970f2c77c44d789ae3caa25dc4bb1e7d127624e8f488987130c7ba446f88de3df224cc4991f1915be2788d6a8adb13c46b6456b9b7a37122b1cdbd1b8d153e6de8dc88a8737946f645419bca37ba29fcde51be114f62778dfc8a7713bc6ff453989be3b2a29bc4df1d9914d61e58efa8a5f0f2c77e452d89ae3cb2295c4bb1e8114a624e8f4a8a4f13c46b7452589de3802291c4991f1d00b60168ce68a43130c7bb450f88de3dfa012c0251a0514363c3850d8f121332283c7370a0f1cbc0f245058d7e141635d85059596141604782d282832b9c0a0c1410a0b052c55844ff8d9a13fe35c81e487430e8457043218d860c8635f832186420f321d0c3a1159913f65128a5c89f71efc27dc0e70f7113e60b28acc89ef297427bca2515cd13ce49d84f2874b0e9427bc35d15c113d64ca84f5933a1332279c9c71515044608881e4874b14f41d2c54b074b2b341d2c3a509e72b84279c165081d105e35f84178d76105e36184179596105e0478218882b196c1b844138f82104e1e784138d76104e1698aca852b1e743e040eb81d203ae075837085071e6c3e042478ca6091e32d81e0846720a4569422988262b820f5cacb03d700e40f5caf7007d04065708101882e04065a7841481fb0bec3ef409998be3192012c025005b03f4016cacd005b08a4016c133005b0364016c23d005b08bc016c0ff005b0264016c1eb005b00ac016cbc9005b2f0c016c02d02033304080ccb102030a44080c101188908a61148233826a08ce62f8c64845300b4114ccc304530a74114ccc10453091c64a402b805608a61148233850208ce5c58233971208ce1418233973608ce57c8b9c805b08cc016c02d052b0a4c14acc6f052b31b414ac29509e7321c279cb27191113c66b084f18476358a277cad509df13bc278cae709e337d4278c8271be513be6fa84ef858637ca26fcec309bf07f476243cb95c20f2e26f83cb959e0f2e77a83cb87963bca26fcef509bf0dac77944d79e4a135e0038f2689773cec25dc4611e7112767a1849d80123d1224ccad509333e2c24cc2d11f1111be7bc846f85be3dea12ec1e304bb0ddc12ec44d099d08de1bb82ce834f286425d419f834e067e0cf8ae88323))) (q (q (ReplayFast.packedGroup 6 0x347a1f7ceff07df3c041f7c3f107df0fbc0ef46c38d86103a36fcd9309bd1b7673986dd969639c21b4c53306d331b41b446db9c561b6e42d8e2c8db31e740f245cb95a2172e2cc85cb85f6172e5b885ca8daf392c730422b8c7a08aa05ec0bd019303240f146d3884e1b4e59381488da31b04368c6b503c91b3641186c7944a1792362cc450d8b18f462346b39b261aca0cfcad3033f0b240cfc693033d1b0e1b586c3927a1b0e56786c395c21b0e1e28ade8d7b289452e46b389be1ace295820a8b1b0a3c2c6ce670b1b3a042c6c53d0b1b13bc2c6ce630b1b39f42c646b18d922b2a357c97f0d5b28ac52e435588be0d52355c66b15b91aa607b81de8d4f0bec352ca2b0bc91a8e4cc8adc846708cc57344e98c8e13a627481de8cbf1bdc32f469b9452079234cccef0d33130467642d982de0b6234bceff0d2f3c0434bc3db0d2f0f8c0ef465f8dde079219ec0c70679195632f86558caa07822cfc59f15ad19662a785228c9f193c32cc65915d50be671582f985f238b234acb1f05e9167e11c859f8b3e0bd2315c9990c551a4e3ce86938d6a1efa071c0e701c5113e36d844e81c7038c27646918db61a463708410888b2b4c222cad5088b0564222c79b088b0444222468f86ee1a3e125842a8d1b1d14346c73f03c901ae035824c8d170b0c57345079a42141e2838d1e85e70bcc1634689959e1a2612384208d0f16a4343c45f0d0f0d74175468597861a160388bc48d073d64341c24b1ead1a0673986819ce21a0633e868191362baa1fecf5907fb0ff47ab441b83f2106a27ac99909eb18ac27a467d9ce619f64538e708cf72b9c33dcac70cf7289433dc42b0cf727f452e4467821a119e07d85e48617150c185c40506173c5c185cd7b061715ac185cd9306173acc185c4df061714ec185c52b061739f4185c20b0617119c73042d981d20c2a13fc2d904fd19e608985f68cdb289427645f1812a17c2335c9830cd726340f246618c2a098232bca150caf263432bc85503d912a64fe84a888a31124228c45103c519464db81e48c733bfc31cc61f1e0118d67ac863588363d5a257c095095f025c257c08f095d06be52a81af835e296a257c4af0c5b215c56f462b86ba2b7230fc9490c3d18a65708629886a18a65a3822889cb0bfc1bc42d989ca0b620cfca2b03c9065e0cb819f833e078a313ca210c4f260c52b462590e618964348aea8c47260c310ca2b14b1056656a815985a2056630a81588c3f25140f043ed95aa0fb616685f487cf0f9c1f6c3ed15d11876739861d914239c230bce550c2f394430bc5870c2d186e44e81e08c330d7430cc45f0999185e73486179cca185e73f86179cf6185e29e858d8a76163675a858d9d6616362c686178ad6185e78b85428c2b203456a41cf839e078a309c51d0c232b9c308c81315a917c63af821682b31e6c2fa412d8b4204b62e9812d825a05660ac81e08bdf2b4c2f7c5f30bdf1e6c56a41bb8bb606ee0dd85a08adb180457544ef9c62391a147ce311c99081e147820689af363c27744c39b1e135a143c2871aed0a161428d7686530ca469244bb9a1634921e5c3291a550ee66858d2a876f337c679423d99be33e206cc0d9047908be117823c81ff03fc1dbc4c3076f12ec143c28707630f2c194c29907710a861948ace85330edc14cc299076106fe0c481be85330a8406cc133053100ae01580d8852300ac148409980560262299c02b0c2103fe01580fe898700ac26144bb805612ea143c02b050d0f2e01583ca877300ac1dc43b780560eda1d8c02b07610a8601582a0853300ac14c43ad80560eb2099c02b026514c6015856c8a0325442f844eb93ee17ba255ca790da10b7616e84ea861f12ac18742758a0209d2272c5330a6104be299812e826b14cc2724099813204d2308c09918ed15b604c861085230a442b643ad875a31ca06cc0d918e518461d68c788adb036463c413381b204ca291c5231f2908967b082248a9f3d7c2a7433986723d522a1c5431ea90ade15b856c8a8315042b6458d856e3c2a2c4c5411e15092674282488a7f3a1429f45879d0614fa2c0ce591cd915fe72b8e6c8af73964737400b8016390229cc00b1c7d14a629c8e3e855314a415445358a5214d2293c5270a6915ce6c38d9e8adf361c6d042419a6a0902253cd3704810ebe69b84a6804b009468e429d804a346a149c293053904d609a83ae875b0eb463140d981b2318a2b1cf991f3d0a065ce828087232e741c842c185823d4a15ac2b50ac515b615a8f0c8ad70ad478342ab85563c122b1c2ab1e11036606c8c4a8133036404c43ad81b20eb2291cf850a4512667c18498844b3da4112454f9ece0892113cf65044d0ce678e83388a873c6c19c42b79d720ada2a0ceb7056d092674d82488a7f3a6412442bd9d2e0af229ece9505790aee74982ba8a773a4415d42b99d1a0ae2005ce1b001514e670c800a8447385c11145379c2a088a108ce110421082e706820a840f382410342a99bc60aa229acde105510a9e6ef82a68a5f3774153429f9bb60a7a296cdd9053d0a5e6eb82968a57375414b428f9ba20a3a294cdbb0a9d149e6dc854e8a4b36dc2b145219b6a158a287cdb30ad513c66d8856a89df36bc2c044df9b5a160207fc0ff0b0d135e6d4858681ff36ac07fc0ff1b19130e6c880ff81fe35d225dc0ff1af1) (ReplayFast.packedGroup 6 0x1334121c50d0487090c56b47f995ae1fe640686088fef266452a47f5903618223f9c0930439134e26984cc861b0554186c30d0be51fc611d87f18a1a134e5b084d28fdf0e843f7c39f14a91216230848586d22952055c0ab090b11542424479892e11e623c836089df396c277c6e909dd0af673e82bd857a1fbe15d87e88fdb075425946a58cbe1a923f5c3e515d117562ea87eb96fa16f23f4c7af0fd3106c3f4ceb30f3119e65698679944a19e633c866c8d8f1b1c56947e588c21f961b48a5687c70af41f1c79907c73acc15dc53b05770aec1f1c6dd1ced0f6e1f183da8cdb19b456943db87b61f9630f87e58006077a035c06b15b90ba624782e8862f2b7c18bc857062d1f8657087e186ba1f861ce840e82ab17940aac1550be50d96570836586ca103a15bc00903c50ad62c382b59cfe0ad629e82b59d6a0ad673d82b58a760ad675982b5856e0ad673b82b585720ad675882b5856a1f8619c87e19e2e1f8678c87e19e1e1f861c482aa8fbf197456a47dd9e2a1f6e1608f5a80372b2c00dc2810037006c1c847d9988a1f660728c468f430a8c3ba47359a421cd639a8d1e8f333ad43ccc2b70f3315ac3ec478f8f1e3912349c7a115a5016e3498ad2807f016c01fc00f007d0ece1d9879995c21e661de8799869a1e621d9c3b315c11e3e43a8e4289f313e457043b387661e3e1eb8228877b2b841dec1df077b0d341dec3bd081d028e57080a395be028e051878e8fab284c3ea43078d920c1e31987b885f30c1c17cc2f915951f6678b85428fab29543eac9830fab0b5c3ea47d799de1f5e32f8cec8d63019435847a79ae21e9e6b987a78f4e2b523eaca550fab19ac3e8c79d0f7d1f3639a8ad48f931e8c3df47c5855a14123ddca1d0f791ebe7b187af870e153a0f6c99103db286c0f647ad9c8a1eb64388e428f572b4c3d5c79b0be51e861958ad4895f023c257cacb095f1afc257479987be08b23cbc44704591e5626887958ae215823c9c2fb0b8d0f161e284268f1f0ecc1144485899e12162668485890a0dda3b8c7710b851e260498aca8ee31dc421d4783891a13323c0c64f0eef0ccc2e245b7891216da36dc9990db718ac1924685959a1a162078685821e1a16171868580d216f230bc4610c2f144c52a45e995be17a647085e9896617a62d085e982e617a642981e08b1b23a420743f787ee159a23fc51d08ff11fc2b343698efe0da622e8ad086171b6c185c685061501ce03983688a631a14298c6db0b190ec634283b18db6185a15ac6db056903fe2f480ff80e603fa14cc073053317a41d842418bd209060398298804b009412044a7804a129a1d7c025075d00ae039802a852301cc14843ad80e60eb2099c07302650f2e0398530854b01cc152c5e9079508f62f4823c81b301cc06c409981320a92299c0730a65150636d8540856f1b6c15b43398d0a0ce21dbc5e9076d150e342854285831a1416045898db616222b5c6db0ad50aae36d82aa865301cc194c5e906510a1e03982878bd20a1a3bac5e919c51dce2f48ce4805b00b4680477181d21dc60af81e08c271e6c1e7407188ee01c6309856480d301a4038c07115a11dbe161876f95ce1dbe4098ad485e30bc4569476d80d21db603285cc8e6308cc398c4230e6317cc398c3710e63055412342d5959e0b5612385f884ff238413fc8e50999015602a827f814e09fe13f82d48e571cc4395c72b15d51dae16f876b944a0b3a3b4c89f0ed3225c575476795ce1d9e51285fa85a71aec16947658c661d9635f87c28ec703d43b1c4e506ed1d7e1358acc8eb702543adc60b042d1d360328acc8603126c180c44d09a9074e18081d390b22b720e7c1d3039d1d2e739874b914a39c23a3c7470ac91d2626e8aca8b072b9c2c1c5830e9316143a4c0bf0e8f14740f1402f807600be132802f805e2ba230dc61b0965139622984e4853b060414ec18903c50a4e42980a4848b1ef4122c79b15a900960168025853a009668380259a0a0096012824599da09165978cee813301cc04cc099048b3224122cc87048b091414946dd9d0e1b7636e8e888db73b6c36dc3a11db91a167a78685891a3d32016c02d0bd333642f4c18b19b501ce5e2807380e617a656e85e98d0a17a656885e98bd22f0a039cbc500e72b34039c0731785009667f8024852714cc14942f985f21b6e36d8adc8e8b288c0f04741849612922cacae10b2b0e7c2ca43f187e22b5239fc2d10ac91cf6715873d860238b239bc0c703c5145628a8a54846f08dc573453198be14c2399c2f70071093e12785ce8e5f2b84397c3a10b291cb62ca8ae0819312e4064c0c909a116561e2859488b7116c394c35d09991a0e1bb84d081eb134407acb4909a903b607680f581ea0dc2185cd3906170fc4185c683061734a4185c30b0a9d1c9e0fc83768e4b2b54392c32d0be91c8e32f85e48e432974390cb7f14b51c7e27a8ae084670b0c119471d859a183238dca2b14ad0f061e0822c8e2711ec0f1471190e6080a386c1310e1b053412347058f360b2237fc36f0dff0eac37fc1310f711bae3758ad08df33d6437cc24b1ead1bbe07081de8dd71aec2e5441b9d5a106e1718eaa8497106c12546e99c8a1ba65a28e42860f38ac183c3071c591b9635a87c086d314cc1b4cc6f06d11976637865d8cba31b2370cd7b1b250fc669083f1859a)) (q (ReplayFast.packedGroup 6 0x834005c4f500173e04005c2b3001707dc005cd1f0017362c005c20f0017062c005cf9100170cd4005c18f00170614005c4e7001703d4005c4d100171354005cadd0017396c005c8e500170c44005c52300170094005c00b017f286405fc7bf017f1e6c569402595ba009642a8025942a00962e8802582a22962005cad1001732cc005c2b30017321c005cad500171974005c53300170a6c005c2a300171dd4005c59d00170e24005c00b004b0fec012c549004b160c012c58b004b0b0c012c2df004b02fc012c2b707d5002e6e5800b8f4e002e69c800b9966002e04c800b8ee6002e016800b99fa002e68c800b9a62002e24e800b9b06002e6cd800b9a0a002e689800b9a5a002e237800b9afe002e6cb800b8a4a002e297800b804a002e2b9800b8a6a002e701800b8a6e002e00580c18322030671d80c18b02030620d80c195a2030656a80c19ec6030656b80c19d0e030656f80c18ace030623f80c185a203060f180c181860306060830b99da0c2e721830b99ee0c2e729830b9a1e0c2e734830b9a520c2e29f830b880a0c2e6bd830b9b260c2e287830b8a5a0c2e108830b9c6e0c2e727830b9cca0c2e740830b8a7a0c2e75a830b8b120c2e3f4830b86160f6629d83d99b4a0f6673d83d9901a0f6623883d982b20f6673983d99ce20f6630383d98c9a0f6608c83d9914a0f663c583d887932b5c1e4cabd08790cd657083358b3a0cd6565833584d20cd631983358ffa0cd656e833587a20cd61e4833586ba0cd607a83358ace0cd62b88335959a0cd61ce841884eb0acc13ac59d04eb080413ac20d04eb061c13ac30104eb0a7413ac3e104eb2b2c13aca1304eb286413ac7fd04eb0f2423f41478b3a051e0a3827584ea2b420a3c59d028f08340a3c201028f116c0a3cadd028f1fec0a3cad5028f2b5c0a3c18b028f09a40a3c18f028f06140a3c4e7028f13440a3c4d5028f23940a3c449028f078c0a3c335028f21540a3c14708bb1174284c70b08eb2b4c23ac80d1005117656b845d8c0e11764068ad2828f16ec0a3c1470b710cd628e833580120cd656b8335866a117655e843c87d71c145694335866a0fae16183eb900a2b4a1eccad107b3106c1ecc19107b33d8c1ecce8707b32b7c1ecc52d07b308441ecce3707b3393c1ecce6507b33a041ecc53d07b33ad41ecc7e907b316241ecc53b07b30c2c1ecce7b07b336941ecc68107b30bec1ecc5e10b8d09d622e83d88167062c059c2b301672b54059c27501672b44059c18701672b2c059c63301672b5c059c0b307d718241f5cb750c0d09d656b8275958e1ffa059c42101671f9c3e0403195be00c64998031806202ce15780b395ae02ce15980b38ffa02ce56580b3830e02ce56880b3958e1ffa018cadf006324cc018cae1006302cc018c2af006102ce2ce80b3840202ce10680b381ea02ce27380b3959602ce15987fc80632b84018c59d00630804018c20d0063062c018cadf00632b74018c03101671334059c4d1016702cc13ac37704eb139c13ac18104e90cd628482ce84eb2b44134cacb04d318cc134c5e307fd00c656b803195c200c656f8031926600c67888031856600c63fe803195aa00c632d8031806209a6134827582e209d62388ad284d307dc134cacb04d30804134cae104d31674134c20d04d3139c134c4d504d30614134c18f04d32b54134c18b04d309a413ac275066b0cd41f5c2d107d711d41f5c1e307d702fc1f5c58b07d70fec1f5c56707d728641f5c7bf07d71e6c569433595ae0cd62388ad284eb29ac13ac54d04eb176413ac47504eb0fac13ac1e304eb02fc2c5403195be00c64998031856600c63fe803195aa00c632d803195ae00c66598031914200c61348031806209d6535827588e22b4a134c43d04d329cc134ca950bb100c656f8031914200c656a80318cb600c656b8031800a00c6018826985a209a62388ad280631674018c2bf00631324018cf91006339cc018cc5f00632b2c018c18700633414018cad500631974018cdcb00630acc018cc8700630d44018cadd0063106c018c1910063396c018ce0300630e24018c7a70063083c018cd39006307dc018cd1f0063362c018ce870063142c018cf810063148c018c7af00632024018c281006300c4134c26904eb0cd413ac27504e1202601288098ae6202604c88098ee6202601688099a2e20266988809893a20266c188099b36202629a88098a52202629988098536202615188098eea202667e88099a262026696880988de20266bf88099b2e202629288098a5e202629b88099c7620262c08809875a20261178809847a202668788099a52202620288099af620266c988098a1e202629688098422202671b88098762202671a880984162026295880989be368a285c2010a171674285c20d0a172b2c285c4e70a171354285c1850a17063c285c4490a17078c285c5130a17142c404c47f100f0fec2c5480585f6200e3cd815488b716c422d47ff8ffe2b5a0f6c9cf03db21540f648019c9e200672588019cca200673088019d020af23ffc78d058d1ff631987fd8c0a170a3fdc4610ff708043fdc20d0ff7062c3fdc4d50ff70f643fdc4e70ff72b443fdcacb0ff72dc43fdc63307fd064617c819183222b7a1ecc23507b306041ecc18907b308341ec450d848e1436344850d8b8a1436499836e8487) (ReplayFast.packedGroup 6 0x2b32430c0d110c32b74430c3a510c32184431ca5510c71184431c25b15c121861368acc88731e6c3de43d381260f4a068c84d01a32b34068c26b01a32c7c068cad501a32b4c068c79b01a32b44068c99901a32b34068c2d101a32184068c6bf01a32b2c068cae101a3034421cc7bd087310e4431c63710c70c7c431ca5910c72b9c431ca2d10c71fa4431c23310c720342cf443995c210e6068843995aa10e6168843995a610e648c8439923610e63f484398472212a068cacf01a3034421c486195aa218656988618f361efa15ece65057b392c15ece81057b398415ec2490579217e199884690bb0f1c0a4485b8f3e1ef2427ca19109f284c2b2484d84da2b323d7c7af0a45212e119884b901a0bd2424ca7b0e7d07260ea81c983921292423c89d09650a5635a8294908b0b8c422c357108b2b7c422c60b08d909a656582698d7e09a23f4cad50fd31e6c3f4c24706e10076140801d803a0e42374c8250dd320bc374ce7f0dd314f4374c53f0dd33944374c3870dd33d8c374c54f0dd31fa4374c3b10dd314ec374ce5b0dd339ec374c6e9108b392c73346638cc62b523c9cad10f27166c3c9482f9caa20be734882f9cd620be72d882f8dd2393a416cd9709e112a641d84a8905708e43e247dd8ad61f7615587dd9e2e1f72414c8570259209e23b88278906078a382cacf0e0b24ec38248259d5a20961718eaa90431e34428481f945a2b4a2c6c8e10b1b163440fcadf103b0f0c5704819932620664ca881995ba20660378ad0902f392c40bc53b102f399c73d4815855e1942127c24f15a1202611a8809892e13522eccad30bb305f42ec480785a20dc227ec01903c5074655d84fc838b07440e2c1c50be92016567880588ea1432030c06106ed200e199829287ff01a41ffc06507ff1d341ffcacb07ff1b241ff445d95c211761c9845c8ffb2b543fec80d0ffb1e6c3fec47103af075c306465793a6195a3fdc75b15bd1fc657087f1876a1f82356c9850d591dbe570876f86ba1dbe1ce876f8b521dbe1e3840e8d63265452e44d988be13661ae84d989161362277c48b01e90bce0ae82f384760bca23ec32d02b10d4e1a9840e88bb2b8422ec59308bb0f7c21a444988ba13ba1b9c373089311f4570442f80ca10be2178448817f0f1c05fc3c3017f2b3c05fcadf017f1d3405fcacd017f1ac405f46db8db61302173c2e70edf08ec3b7c76f04c11a2e173868b84761a2e163868b8c0e1a2e5bd868a8e9b18cc3a6c74d15950ece57083b38b3a0eca3baca2d14ad1dce570877387421dce566877382b6103a2eac5d515b91c961cc837c8e472b84391c2290e47103c391c399088d1c4e3bf82608e0b182c2e140d3812e034a2b6c5ff0ad90f4e11c80d286d70dac1e9c3d3159d1b6e004865e827b025409e46cd8e462b4a09ec36b027b04f42e146c786d61b1e16d86c7878e170a351ce5d0d471ba472d46a194d21c92328c4950c2f0f0c2ae441595aa105653584148c230e7c56645f190ca2b2a0aec15d1599176651582c88b93070c2e4c1dd0965142e2858ad28b070b442c1c3710a9b147c308450b8c8e13b2284c1c5066113be0ef84ef81ee19b20d5c1ab0d8d0dce55e837386e62b82254c23305e911fe13a8adc88bb0394336444980ca11260338449889211763518ad088930194224c0690b910b5656782d586d60b52160c3770583133c160c0f50583112c389422585820892016c02d1a3108ae0168d16813302643b94167988a059e623816784562b4a0aec15d02cf2b3c0b3c6a102cf059c56b40558aee015220dca49095102fe03280be87b31ff456743358f0e1fc201fc03f15950c2e23086da85871b3456941ed8d8207b215bca190c2d0a8e0c585f0814b18dc052ca17014909d62308275932a096a106c9c30ca1002e005820d8c6e08360c5820d942e1ee2005c18b0017002c106c62f041b1f04106c7a515a9002e570800b95aa002e0c5800b80160836568820d830e0836565820d8c6608363e0820d8f362b4a100ce610403398c100c4ef1cb903067c080c1942603067c8852280170abc005cad700170304005cae70017002c100c18b04032b54100c81304032b4c100c79b04032894100c7c104031efc100c66504032854100c471040329c41f541f795ae07de3c681f7957e183a060c00b01830abc060cad701832b54060c20d0183062c060c593018303040fbcad303ef1e6c0fbc80d03ef1f040fbc7bf03ef19940fbca1903ef11c40fbc60d03ef0b440fbca7b03ef075c0fbc56703ef2b4c0fbc61303ef2b2c0fbcad703ef062c0fbc79b03ef1efc0fbc80d03ef08040fbc20d03ef051c0fbca1503ef0fac0fbc4e703ef0b7c0fbca2503ef201c268414795ae051e3c68147958e183a060cad50183062c060cad10183061c060cacb018318cc060c7c101831e6c56940bf80d202fe03780bf87fe2b72059c8e1062d002e56a800b855e002e00580b387922b9a018ce73006339c4018ce450063390c018c8a1006321c40f0400b8062002e0f0800b855e002e570800b8402002e106800b95be002e56b800b8166002e2ce800b828e002e13a800b95a2002e27a800b801602fe50980bf958602fe129802582962972005cae100172b7c005c0b300171674005c2bf00173c44005cad50017051c005c27500172b44005c3c900171324005c2010017)))) (q (q (q (ReplayFast.packedGroup 6 0x2176237885d902e21766ce885d98be21761d6885d845e21761db885d9a222176694885d880a2176436885d9b322176292885d8a5e217629b885d8e7a217625d885d850a21766ca885d8a1e2176296885d842221763b2885d87622176433885d84162176295885d89be368a2c4c22f0b111cce0338732905333bc414c6db19d91b6614d82748ce3260c38d45bd8ba216f65b585bc8abf2d942af4383988a0e0e623838381ee0e0a318c6d90f7d180e56b860390361822274ca250e410f8e56f83e38c6220a21c1cc450707311c1c1c6c507071f642744373845e225a025cad70097012c1b9cabd15cd012e56b804b87c6012e570804b8b52012e1e3804b959a012e0ad804b8566012e22e804b95aa012e561804b8916012e1b9804b8706012e1af804b8aba012e168804b8096180e1958ad280972b54025c3c700972b34025c15b00970354025c18b00971afc025c7b100971b04025c5050097105c025c2a1009707c4025c67100972174025c60300970b34025c0b90097138402543e395c20f8e1e383e3959a0f8e0ad83e385660f8e56b83e395a20f8e56183e391320f8e3d883e38f6e0f8e5b783e395960f8e24583e386e60f8e15083e3885a0f8e16883e38ce20f8a44cc2b311332b5444ccae1113316a444cc3c71133122c44cc35f11330cac5694897840e16261db85898b12130a44ac65d0055224e1b088918ae2159a29dc53b0e61223e11783b6911b285418e418d831a153a249c44708310cee690833b83b6347a182cadf060b124c182c3050675221625d888584162216142888590ce221626188859ca222161038884911702e401c46b38d66219a0e0cf9303812226105888990ce222672882008e8b11ac3a2c5fb0e8b29cc3a2488795a6221e3cd866c885b023c21648859cd608023b7c15b0edd22060f2888185ae1f4232bc6cb0cad0a3e565828f87220a3e140828f80220a3e00b8ae884030a3c100ce670403080443fce811101007600e8aca857b2b7415ec82f057b3d8c15ec387057b153c15ece51057b0ec415ec2bd10fd2206124838e90ff18740f0487d800e078a216c235085921ee15c886290f313b443cc1b50f551ebe3d784c890eb135c43a487784221d92174c35705d1129e69084a78d1a347a0b0cadd02c3396c0b0c161094d0af656e82bd9cb60af63d682bc894f399425347eb87d21faa298c4c30a63081c298c53110ef0a3c43bc6a310ef399c0c64825880a21b23e4c8671c9516ee10885bb841616ee3b28824836706cc2dd46b58d6a1f2243ac52b10e3082c433486f82e212ca412c867076119863308c6c8f4f0ee43d3c4050f4f21b43d3cd930f4f137c3d3c29f0f4f08443d3c7650f4f0ec43d3c8670f4f082c3d0c52b1b95162625d828484b30a3c12cce6704b3080412cce7b04b30aec12cce7704b31cc412cc2b904b315ac12cc86304b33c5c12cc2ab04b33c5412cc22504b30e1c3ed40c5818a0962100c0c5040109d613a87a0856b209415a4531818a14c6412853081ff1e9c07fc27501fd0a6613a8298848309d412042a584ea0a9206cc27501b108be13a822e8a73031429c4541904a1502147c0c5051d15ce4128588865309d41944529818a14a2143c275050f1e9c14342858f4e0a12115c22b0ae71e9c2b9456f8f4e15be115856e90db1e9c6bd4867818a38d2431c8251d6100b60168d308133026467e4861805a34ca40bc7a71afd1e663d38d828ecb031471b473d818a38ea398c8251d651b864128eb48d37026467d466394321efa1f1c7510c05063674083e28307060c0c6c18d03c5198663786628097012c0ef46298cc22b5a2bbca1310b50ec641283b19caa0ec672883b19cd60ec673f83b18a7a0ec612483b18f320ec61d885779d6615de35188168a970d5c2a5c59d08f1151e0b681e0894f392c1f1ce61071f20941c743af85c60ebe1b5840e871f39f41f142f987be0e3a07ec0fd15a508ae016822b875e08ae56a822b894e08ae39a8d38805b2b4c016c099005b00b4115ccfb045708ac0c8c4b51a0d03160c880c595ba031617c80c5818a2b7a1d7cd31075d0c6636582e1942a1ee204cc09904eb32cc13ac15d1961097e35d831c84b3209412cc7a704b3362c12ccd2904b30a2c12ccd7f04b3365c12cc4f104b314b412cc21104b338dc12cc3b104b338d412cc20b04b314ac12cc4bb04b3137c12cc2890dc1015602a8ae0818b0c64062c73d1595015611c805480eb187403ac74b00eb1a6c0f0405581a2015656e805580aa01d61778075957a01d6563807595ce01d607a807586ba01d62b88075845a01d61ce8acc80ab015403ac2f500eb2c7c566405581a2015656e80558ebe0156568805584ea0156168805585c20156119805584b2015657380559576015612f805581ea01561ae8055863e0156062805580ea01561d08055845a015212ccad304b308cc12cc2e104b30b4412cc0d104b32b7412cc57704b32b5412cc62904b31e6c12cc3c704b32b3c12cc2590a8f1d942a3c6370a8f1efc2a3c5f50a8f2b2c2a3c7310a8f1aec2a3c6c10a8f087c2a3c6e30d190e9606883a595ba0e962a583a58a8e0e961d288619582218611c886181ea218655b886195ce21862b888618c52218658f8acc874b03441d2cadd074b0e94430c86110c7218c433c26d1599218e52a8863932a218e568886384d6) (ReplayFast.packedGroup 6 0x2d60d980b5836a02d625480b58d2602d656a80b595a202d605a821b95a6086e0c5821b8d7e086e360821b8f36086e565821b833e086e047821b94d2086e1f68220805f0acc017c02f043706cc10dcad10437284c10dc2390437154410cc7c50d2506d60d981b595a206d650981b590561a4a0d9c26b159901463cd87bc805f284c017c721005f1554017cae1005f00bc028c05103670e840d9c431036719f40d9c2b703671fdc0d9cad10367034c0d9cadf03670c5c0d9cadf0367284c0d9c2a10367109c0d9c0950367023c0d9cacb0367215c0d9c12b036716840d9c2e305d5014601780518a8a01462aa805194260146390805180a206ce56881b38fee06ce20781b3829606ce17181b38e5a06ce56f81b3825e06ce21381b3927606ce54581b38aa206ce0d981b58a0a06d63dc81b58cfe06d6437836e83670b7c0d9cad7036708ec0d9c2e7036712dc0d9c65904c104be047812f898e06d2028c02f00a31554028cae100a3284c028c72100a30144097c1b3025f2b7c097ca13025f0a84097c427025f0254097c08f025f2b2c097c365025f215c097c5a1025724dc095c93102572b4c03bca2d00ef1e7c0f04051846a034a017cae1005f284c017c721005f00bc028c3a100a319f4028c7f700a32b44028c0d300a32b7c028c9bb07c500be246802f8aaa00be570802f942600be390802f812e00be568802f8fee00be21a802f881e00be171802f80ee00be1ae802f86ae00be56f802f84e200be1b1802f84ee00be13c802f84e600be187802f85ba00be097802f817200be01780518a0a01463df805189f601461888051800a014608b80518292014636980518436014610b805180a204ae019812b817604ae13d812b80fa04aa08bc095022f023c08bcacb022f178c08b402f95a200be4cc802f847600be118802f878a00be163802f884e00be0a4802f87ba00be33b802f80a200be1e8802f805e086205cc0b904cf021413343c584760f1656883c5811e0f160f883c595960f1620b8456812f284c04bc721012f025c1e2cadf078b26ec1f14097891a025e5098097878a025e04b842d87c210b611a821687c712341f1ca1307c710b41f1cad307c72b2c1f1ca2b07c713fc1f1c7d111310c5e49d83178aa20c5e216831784fe0c5e18b8aca836b02540dac08f036b12bc0dac3e3159506ce2a881b3885a06ce2e98aca81a7034c0d9c3e10789045e42b8117822e06ce4c181b2822f2b2c08bc9bb022f045c44c4113822606d208bc4ff022f045c2e0467d874219f63fb867d846a2b4232cca99059d174e1b28816899721642e9434995720d220eec1dd0be9063632c8562813f2b7404fc82f013f092404fce5b013f394404fc3b1013f399404fc67d013f3a040b0409b9e22026e570809b813e026e04d818d9c860636116818d9c9606361ae818d89960636733818d9cb606367b1818c8cf3206c33c44e9957a13a2430c37710c30d84430c47704b915ce5638428876f14dc1db42bf8ae60afa264c4c9057d158e2b182be8c4326143104487899e121e2668487890e0dda40bcadf102f24ec18b47d994561a320dac1b511311ebe43e868c872f1fdc56e42bf857e0e5e2d683968f3334b4146473399ee0262353cad30d4f05f435346a9988a1aa662386a98fb21aa238dc78d058d15ce3d78ae68a87261438d444b86ee112e0f1844b8896133a2a0c73315950ce62a08338893b15cc2a1428d90c20a32016c02d09391cf6430849c8133026468a469b8132344a11ec69b1a25036606c823c845f08bc11e422384461cf2146c28d0f31127624e879885170a2c40b446f88de205a02ac5ad00a9136611a84d89007048440147dd8fba2b5a1e2c3c5159d0be617c8ae08bb305dc2ec47138e262b5a1e8c18b07a11b3e0c586ce866f286419b4867890e225a3b7c76f15c112a62d684a8834f0dac0d3427b943209ea27bc5ad09ef16c427bc59d09ed218e690886383ce347a3eec80d04c10aee6c982bb9a1e0aea3e4ceff0f930f6c78047679cd21d9e4178e5c85130a2443643c5812e0f123b2c45309a514265738509944a142628487668dc30f6c08042758c6a09d60f2827584ea153a29ec53d0dc114de29b873c8e63392c398ce530e6339ac398ce650dbb398443f453f911e12ea1d6cc5f075912b657384ad94e212b657384ad904612b2124c53f0493092436ec6dd1cfd1b16362873183c2191e62286478c8e311a1a4c34915ad0aee6948824857339dc15cc2bb05730ae4398c7310ecb218c3ee46458b522b82320c61d02cd101650987b8876f16043d3429b95aa0a6e6e5829b894e0a6e295888484eb1d2c1d842118a561f22105c02d04171274105c7990417366c105c22b04171484105c2a9041714a4105c69b041714cc105c29b041709d4105ccf704173454105cd2d041711bc105c8170417365c105c4f1041714b4105c21104171d94105ce55041715ec105cd0f041734a4105c405041721b4105cd930417137c105c52b0417082c1dbc867076f39441dbc3b1076f39ac1dbc201076f081c1dbc4c3076f0a141dbc4bb076f0edc320c22f0c8300ac320cc450c83311c320c6410c8b1914340437380560dca44cc9bb1133273c0f247c984161f2244bc18f09c92176016885d893a21763cc885d8d362176299885d8536217613a885d99ee217668a885d9a5a)) (q (ReplayFast.packedGroup 6 0x42e08584188a73039c29cc1290a73049429cc5f30a730c3429cc0e90bb9039e073853981e6177204fcd21013f347c04fc735013f1cec04fcd39013d0ece57083b386ae0eca282c2070a0b0a5c44444fb95c213ee1a68796898f157c2ae449f959e127e327849e898333b4260c699098306f423bc49708ef11dc26a441f8786107a1f1c3e3159d0dce14883738db20dce34d83739a5a0dce23783739b2e0dce27883738a5a0dce43b837399ee0dce68783739a520dce41283739b260dce26f83738a560dce43883739ca20dce01683739b360dce29083738a5e0dce29b837384560dce29a83738a520dce72a83738af60dce213837384020dce3ef837287c7091c3bb433f87c60cfa257c1750b89115e0198457959e115e49d845795be115e57084578b62115e1ab84568953058c254c15715d1127e2b685c488f711ec404447d8b4211f642a82fa86871f5c569419d833a0d0e1a18ad080332b2c00cc065003300641dd445795c2115e0ae84578c221b0a132c85704cb216413244398f1610e62f3843991c610e630085be885b00b4216cd9b085b321c216cacf085b1974216c533085b1b64216c733085b34b4216c46f085b365c216c525085b14bc216c537085b2b4c216c20b1b45027e412809f8d66027a1a8c351085b127c26843e987d210d2213ce550ecd105e56187dc87cf0e241f3cf110dd102ce0598ade87c712e41f1c73709a10f160258ad6876f14a41db42b38f4a175a0adc75502b71fb416b404b8566012e0ad804b80960f1624583c580660f1657083c5878e0f162d683c58aba0f1656a83c584ea2b4a1cbc77f072f07cc1cbc4e915a5056e159815b95c2056e1e3815b95a6056e2d4815b8916056e1af815b82b62b520dac3a1036b0e7c0dac39d072d056e159815b95c2056e1e3815b959a056e0ad81b4875311dc1d4c51d0acd0e3e56a838f8ce211f21a4ca190f790c5e4068820855b187412c42a195ce0a863ce82a18f3e0a8620e854684ef236c2d041ad94321ee2096c1ad025909d650c8050843728f427641f195ce07c630f8744828b18d40a2c54f028b20bc0a2ce51028b39940a2ce81028b09240a2c275028b05141c741af9a5206be4478d10828b1e3c36b40cd89820336003865e816f018c05b40338066033650980cd95a6033618e8ad480672b34019c033019b284c066cae1019b16a4066c15b019b00bc066cac3019b1dbc066cadd019b1c84066c6cb019b2b4c066ca2b019b0b5c13b40338066033650980cd95a603361958ad4806700cc066cacd019b03340a2c26f15a1033624580cd8566033619080cd8a0a033611d80cd86922b4a019cacd006700cc066c26f15a100ce570803395ce00ce1e3803382b600ce1cf8033820200ce1f480338b5200ce207803386a200ce1b18033874e00ce22e8033819a00ce2ca803395be00ce3b7803395ba00ce2458033856600ce0c580338d7e00ce2828033882e00ce0a28033959600ce118803383e200ce01981af84362ba20caca13032b094c0cac1af032b06540f2427795aa09de40682778f361a82139c1530ba9099e26f826789ae099e6d28267850a099e25a853e84433c44110cae104432b9c110c2bf04430e2404f4149874205261cf8252828b05240a2c1450443023c134421b80b2086e087821b8042010a10cc02d0433366c10cc521043314bc10cc69b043334b410cc46f0433365c10cc4f1043314b410cc223043308ac10cc527043314e410cc8770433395410cc57b043308bc10ccd0f043334a410cc8250433364c10cc4df043314ac10cc8710433394410cc3b1043339ac10cc20104331d2c10cc20704331f5c2c441f384de2b42071c0e3075106ce42c85da83371ecc0cdc7030bc905ae3d186e482271dec089412f94ce2a2a095c79d02571ae43e04117830a045e0c781e28227203c13040d39dfe034e1f38f00816b066c56940978b7a2b72017c02f012f035410c402f805e025e04b80b595a202d656b80b5847202d624580b4812f06cc56b402f805e025e56680978fc2025e1e38ae0805f2b0c017c02f012f284c04bcadd012f025c069cae101a70f1c069c0d302272b44089c7f702272464089c77302270b8c089c72f02272b7c089c12f02270acc11040d38566034e04b80d39586034e50980d395ba034e57080d3878e034e39080d3805e034e11a80d381a6044e56f81138436044e49d811382560a8204bc2b3012f123404bca13012f2b0c04bcadd012f1c8404bc09702272b44089c7f702272664089c3a102271cbc089cadf02272e04089c26702270d94089c27302271414089c7b902271efc089c4fb0227045c089c3110227109c089c6d3022719dc089c67f0227044c0b5c5cf02d7171c0b5c77b02d71e2c0b5c5e102d7220c0b5c5db02d72b4c0b5c76902d705ac0f9c7c703e71f3c0f9427395a209ce4cc8273891a09ce5618273942609ce11d8273847209ce1e28273858e09ce1308273884e09ce33b82738f7a09ce3e38ad284cf0f1c57040979586025e56e8097812e2b82110c427044324ec10dca8b0437122c10dc2d10ad10866509821995aa086621c8ad2816b2b5c05aca13043100be05a802f8aaa00be570802f805e086e56e821b959a086e1ce821b86ba103a0dac79b036b1fe40dac7bd036b19dc15040b5942602d656180b595ae02d615680b58472) (ReplayFast.packedGroup 6 0x72634e81c981c607263c381c98b3a072641e81c9906207263bc81c98f0a072611d81c9801207264df81c98966072622181c9913a07263ac81c98756072624581c9945a072632181c9860207263f281c98bee072637a81c9853a07320bacae102eb0f0c0bacadf02eb195c0bac77f02eb0b6c0bac36b02eb20fc0bac3c502eb2b3c0bac83d02eb05d40e4c881039326fc0e4c4b3039322740e4c1c903e707cc15bca5b056f28b415bc2d9056f0dbc3de41c986562b520d9cae103670f0c0d9cadf03670b6c0d9c36b036720f40d9c77f03672b440d9ca13036727540d9c4b303672a2c0d9c1d5036709bc3ea415b95a6056e41f815b878a056e567815b8f0e056e570815b907a056e11d815b8366056e509815b890a056e2db815b82ea056e56f815b8c16056e32b815b9276056e4ea815b8966056e545815b83aa056e0ad863083672b4c0d9c83f03670f140d9cacf03671e1c0d9cae1036720f40d9c77f036708ec0d9c1b3039328640e4c2b7039316dc0e4c17503932b7c0e4c60b039307241b2c75706cb07cc1b2c2d706cb296c1b2ca2d06cb0b641b2c34906cb19d41b2c84706dd0b6656f82d98f3e0b663d882d990060b66199861a839328640e4c32b15a906ce56981b3907e06ce1e281b3959e06ce07181b395c206ce2ce81b38eb206ce30083f682eb1dfc0bacad102eb20f40bac26f0ce105b60ac816d95aa05b618e816d942a0cb2088ca230223246452b40e381c604463ab81118eaa0446088816d86d205b6230816d907e05b61e2816d959e05b634e816d95c205b630f816d95ce05b641e816d906205b60ae816d8efe05b6568816d8ef205b63c2816d8d9205b61cb816d8f6605b63db816d959605b650c816d942e05b6032816d8c8a05b6569816d8cda05b6512816d94ae05b62f2816d8bae05b61d0816d827e05b60ba816d85ae05b60d8816d82da06ce2fd81b3862206ce16c81b38c7a06ce2ee81b382d206ce1b581b381ae1b820bacadf02eb2b840bacae702eb05740bac44302eb14240bac4b302eb0dac0bac3af02eb04040bac4bf02eb0f6c0bac85906f9038e08880e386d2038e30f80e395ce038e071817589d22b4a071c11101c72b9c071c83d01c7038c0bac3a102eb1f940baca2515a5038e41880e3907e038e1e280e3959e038e32280e38222038e1b480e38d3a038e30f80e395ce038e41e80e382ba038e3bf80e395a2038e3bc80e38f0a038e09f80e395be038e30580e387fe038e0718175944a2b4a071cadf01c7285c071ca1901c71184071cacf01c72b84071cae701c70574071ca5701c72464071cad301c7038c0bac3ab02eb0ccc0bac00502eb05bc0bac5dd02eb03540bac63302eb1ed40bac10f02eb2b2c0bac44902eb175c0bac3bf02eb0df40bac76902eb0d940d9416f82de05d60ba8330827f19142cb411195c204463c3811184760446088813f8b6e2b7a088cad302232b84088c6450223187c088c6570223044409fcae7027f20f409fc39f027f0e8409fc4e9027f289409fc13f039328640e4c48b03570e840d5c83d0357090c0d5c4070357159c1c74111907e04461e28111959e044657081118c3e04465738111907a0446418811182ba04463bf811195a204463c381118476044632781118b6e044656f81118cae04461ff81118356044606a81118c6e04463328111821e0446569811189d2044651281118f6e04463da81118bca04462858111875604460b68111822218320d5c77f03572b440d5c61f035720fc0d5c3c503572b3c0d5c787035708ec0d5cae1035716dc0d5cadf03570ffc0d5c60b0357195c0d5c64f035720c40d5c64503572b9c0d5c83d03572b4c0d5c4e9035728940d5ca19035719540d5c18b03571d5c0d5c7b3035707340d5c5e5035706ac0e4c6cd03931b6c0e4c19d0393209c0e4c1c9099709fc265c4cb06f11956569865585062b52327c77f0c9f09bc56840e381c62b4a30fc7870c3f1dfc30fcad10c3f2b7430fc68715c118462d486188c030b44300c4710c032b54300c665050517ce50c85f395aa17ce13a85f38656179e33285e78ffa1b4214dcdcb053714ac14dc8710537394414dc2010537081c14dc4c305370a1414dc4bb0537347c14dc2490537134c14dc0c90537001c14dc4530535178e0258ad68baf17942ebc0dd0cd9157e637855f8caa31b214dc55f05350c1604983048ba70c0c2e9c0d70071171e14885c78db2171e67b85c79a1e171e1dc85c7911e171e44a8ad48b8314b46e545bf9ca616fe72585bf9cd21b722ddc23d0b770a442ddc6d90b7733dc2ddcd0f0b7734bc2ddc28d0b77366c2ddc5210b770a2c2ddcd970b7713c42ddc2a70b7714dc2ddc8250b77364c2ddc4df0b770a7c2ddc7a10b750df606b837c8b7b399c2dece650b7b1a8c72545b182ba10d22aac3890aab1f2457342b394e60dc2121c787048503ae56a80eb81da03ae07582b3848e0aca1d4cacf07531c141d4c6c7075112265708489891215561ab8555878615522cacacf0b2b1a242cac3330527285c149458982ba16260b286068abf2b742afce5b0abf1e3c4004555912614fa2a3c5330a8f1b642a3c69b0a8f34b42a3c46f0a8f33dc2a3cd0f0a8f34a42a3c8250a8f36642a3c4f11b45151651685459232296229fc4190a7f2c84114410b95c2042e1ab810b8786042e3ca810b86b6))) (q (q (ReplayFast.packedGroup 6 0x90e2768243829e00020e4c21b039321040e4c5e3039302fc0e4cacf0393182c0e4c5c3039324e40e4c80515a905b610d816d908205b62f1816d959e05b6419816d817e05b63c3816d847605b62db816d95be05b6305816d95a605b60e4816d845205b6516816d82da090e05a8ad484532b3c114c5c3045324e4114cad304530ccc114c77104531e7c114c7bd045328e4276416d847605b60e4816d8efe05b6568816d959a05b6569816d960e05b60b68229839a08a60c5822985062b520b6c21b02db21040b6c5e302db2b3c0b6c0bf02db07240b6c6c702db0c640b6c77f02db2b440b6cad302db16b40b6c6db02db1bdc0b6c48302db1d640b6c16d0451072610d81c98efe072656881c9959a072613781c9960e072611d81c9906607260d981c984ba07260e681c9853a072656e81c98392090e3ac8242856f2b3c15bc62f056f391415bce43056f1eb415bc86b056f1e041b741c995a6072637b81c98c46072651581c8853b1dfc14ecad1053b1e1c34342438436090e3bf824395a2090e566824395a6090e3c382438476090e2db824395be090e0b68243960e090e42082438bc6090e56782438c6e090e06a82438c16090e41982438b5a090e05f82438916090e121829d95aa0a76195829d8a1a0a763cd829d94720a76110829d8a160a76203829d8816043a12ec77f04bb086c12ec84104bb178c12ecacf04bb2b4412ec63304bb061c565404b8562012a114c7b904432864110ca130acd086e566821b8efe086e568821b84d6086e569821b817e086e3fc8ad4836706cc10dc21b04430d74570421b817e086e566821b8efe086e568821b84d6086e569821b8356086e3c3821b8366086e573821b8b22086e22f82ea83672b740d9cacd03671dfc0d9cad1036709ac0d9cad3036706cc10dc21b04431e6c56a421b9432086e3ac87be83672b840d9c0bf036706ac0d9cae703670f140d9cacf0367246c0d9c91903672b340d9c77f03672b440d9c787036716a40d9c1b304372b0c10dc48904372b7c10dc60b0437143456a41f3923207ce18881f386de216a0d9c0bf03671fe456a41ab957a180a0bac4af151502ae23c80ab81560972071c77f01c72b44071c78701c708ec071c0e310c104fe570813f87ae04fe1da822881c71dfc071c17515a102fe56680bf8efe02fe0ae80bf907e02fe1e280bf959e02fe05f80e38442038e56880e39062038e1d080e3827e038e56f80e38356038e1ff80e39232038e07181b3874e06ce34e81b395c206ce41e81b38ef206ce3c281b395a606ce0d981f38eba07ce0f9821b86d6086e33a821b9266086e199821b88ba086e37f821b8006086e3cf821b8d92086e0ef821b8f7a086e565821b81ae086e51e821b85e205a20f9cacf03e7182c0f9c21b03e707cc422422184de2b4210dc91904372b3c10dc31104370dbc10dc0e70437177410dc7bd043703a410d41f395a607ce32b81f3959e07ce30581f3913a07ce3b481f383e608860bf82218f3a088637682219102088651e85e483672b4c0d9c77f036720fc0d9c3c5036702fc0d9c1ab03672b3c0d9c787036705740d9c83103670e840d9c13f03672b7c0d9c65703672b440d9cb7f0367182c0d9c0e303670e9c0d9c69d03672b840d9c59d036720f40d9c77903671e140d9c23b0367103c0d9c36b03670efc0d9c26f036713ec0d9c00303670c440d9c1b304431154110c861044307e4110c1f304431d7425941f395a607ce44e81f382e607ce3b481f383ca07ce2ee81f3945607ce37981f38e4207263da85e483672b7c0d9c77f03672b440d9c78703671de40d9c785036708ec0d9c33503671e0c0d9c4cf036711dc0d9c483036712cc0d9c4a3036709740d9c89d03671da40d9c1f9036707940d9ca2b03671bcc38841ab8f0e06ae57081ab8efe06ae56881ab8d0e2b720bac45502eb120c19a415b891a056e4df815b93a6056e3c1815b86c2056e0f2815b88aa1c9a05fc77f017f2b8405fc787017f2b4405fc0bf02b71a1c56e40bf95c202fe3c380bf8efe02fe56880bf8d0e02fe56980bf9b1602fe11580bf8efe02fe68380bf907e02fe1e280bf990e02fe56780bf80e602fe36c80bf8d3602fe6d180bf95c202fe70180bf907a02fe56880bf9cb602fe0ad80bf878602fe05f8175876a05d61df817595be05d674381758cae05d60d9817582ea06ae50c81ab839206ae1a181ab99ee06ae68781ab9a5e06ae14681ab9b3606ae29081ab855206ae29481ab83e606ae33881ab8a0e06ae0f281ab9a5206ae0fc81ab8f3a06ae14581ab9b2e06ae27881ab854e06ae29b81ab8b0206ae0d5822184420a7616b87c084431e1c110c83f04430f14110cacf044307cc110cf8104433e44110c6a90443317c110c69d0443321c110ce03044320c4110c77f0443341c110c77904431e14110c0d504431994110cc6f044300ac110c88f044312ec110c2890443364c110c4df04430a7c110c877044305a4110c4490443088414ec871053b14ac6e541ab95c206ae07181ab8f0e06ae2ce81ab8efe06ae56881ab83e606ae1e181ab95be06ae32b81ab847606ae20381ab90c206ae22a81ab890606aa0f9c77f03e709bc56841c995a607260ad81c982ea072650b81c995c207261e181c995be07263bf81c995a2072605f81c985b607261b581c9907e07261e281c9959e) (ReplayFast.packedGroup 6 0x5f41a143979ca216f21cacae7072b1074256437588520dd63388375942a0792075c62f01d50d3e1ba8ae084bb0d3c56b4069959a01a603485ea8137171c2dd40918122026a047c08f04b903ae09280ea871f143456743758b260e521b4c7f515ad06ae0d58ad686cb174c5654359873e2b321a7c0bf06e90d260bb86a6866f16a426c416982d22b3216bc5ad05ad0cd634f8438863314fc5704307882e2b5a182ca1910910bc61ac8ad683231a6c0c8c1910e650ade0f382b6805f16ac017406b873a01aa086c7b9021b04343de402f942600ba16ccadf05b33a1c16cc61d0b7504be15383b6805f00bc097c26d159900be560802f959a00be135802f963e00be568802f95a600be4ca802f80b600be358802f8d5e00be52a802f857600be0a5802f85b200be3de802f8f7e00be35d802f8da200be017812f959e04be097836e85b31e6c56a42bb936a0aea097c935025d0b5e28c82d78742295215dc9c103c906be27881af8a1e06be6d281af9b2606be25a81af835e2092156c22f055b0aec133429b95be0a6e74382ac82c30c1456f40ad9b9602b629580ad90e202b672880ad8b7a02b674080ad849202b656a80ad95ce02b61c480ad899202b615f80ad8a4602b610080ad840e02b626180ad850a02b625d80ad9a4202b668f80ad90c602b619d80ad8e7602b63a180ad82c202b61ae80ad889602b624380ad815a0a6a15bc1db0f5d075e0eb8370853b2b8414ec15707d1097604a825d812609761f18ade84870cac121c5e700a1086e118821b894213520d9c2d1036718540d9c4710367199430341838bb21b420b6c0d502db18cc0b6c3bb02db2b2c0b6c06d0fe5057e319828281f30c043a340e388620d3a05fcae1017f2b4c05fc21b017f2af405fcac3017f3e4405fc787017f05b405fc369017f3e0405fc2bf017f1dfc05fcad1017f117c05fce5b017f2b7405fc455017f113405fc461017f2b9c05fc389017f3c4405fcd8b017f08ac05fc841017f178c05fcc87017f2b3c05fce03017f20cc05fc5ad017f06cc05fcacd017f02fc071cd0701c71de4071c78501c7057c071c0d501c71d34071c63301c701cc071c6d901c71a6c071c18301c72b7c071ce8701c7182c071c65701c720a4071ccf701c7343c071cd2f01c70a34071cd9b01c70724071ca3901c71ed4071c0e301f30dac07cc5c501f3368c07cc4ed01f3179407cc52101f3037407cc0f904870aa4121c2b704871a04121c529048715fc121c5870487056c121cd2904873484121c7cd1a3d056e145815b9b2e056e278815b854e056e29b815b9ca6056e734815b9cfe056e29e815b893a056e78b815b8ad6056e29d815b9cf6056e732815b9c9e056e43b815b8a5a372a071c1b301c7086c071c84101c7178c071cacf01c705b4071c46101c70da4071c78701c71dfc071cad101c7117c071cadd01c7057c071cacd01c716b4071cabd01c72b9c071c44d01c70354071c74d01c718cc071c18301c72b7c071c65701c70724071c15b01c712f407141c995be072630581c98c5e072631181c98a8a072644081c986de072619981c9937e211a0adc21b02b716b40adc22102b71d3c0ac40e38efe038e10d80e39082038e2f180e3959e038e0af80e395a2038e3c380e382da038e22f80e395ba038e56680e38b5a038e55e80e395ce038e22680e381aa038e3a680e38c66038e0c180e395be038e32b80e386d2038e23080e38366038e11d80e381c6056e29f815b83f2056e0ad81c9891607261b081b18ae208820adcadf02b7182c0adc62f02b7188c0adc54502b7056c0d8c1e50363217c1b741839596060e11d818386ae060e24a81838786060e2a581838156060e1b0818386a2060e0c181b1894206c600c81b1877606c639181b1802a06c600784a882bf05b40afc36902bf11840afc21b02bf2af40afcae702bf2b0c0afc84102bf178c0afcacf02bf16b40afc1b302bf2b340afc0bf02bf1dfc0afcad102bf1e1c0afc23b02bf1b1c0afc1b102bf2b7c0afc35702bf12240afc0ab02bf14fc0afca1902bf0cdc0afc1ad02bf0d240afc30702bf29640afc75502bf2b2c0afc5c302bf10ec0afc14302bf057c0e4c019039301dc0e4c1fd088d06c610d81b1908206c62f181b1959e06c605f81b18c1606c621081b18efe06c656881b182da06c622f81b195ba06c656681b187fe06c622a81b1889a06c61b481b188c206c655e81b195ce06c641981b18b5a06c60d981b18ef206c63c281b1837a06c611481b1945a06c62a281b1943206c61d481b183c606c60fc81b1839206c60d8824382fa090e56a82438506090e3cd8243887e090e364824389da090e2ea82438c86090e37d82438bda090e280870083631dfc0d8cad1036305b40d8c455036311340d8c21b03632af40d8cae7036316b40d8c8410363178c0d8c0bf036311840d8c3690363117c0d8cadd036320cc0d8cacf0363182c0d8c229036315140d8ca1903630ea40d8c1e3036307e40d8c42103630c640d8c77903631e140d8c1e5036306dc0d8c1b104871bcc121c24304bb236c12ec41115a9090e3bf824395a2090e0b682438436090e42082438bc6090e05f824388c2090e22f82439066090e56782438c16090e1148243945a090e2e182438842090e0d982438ef2090e3c282438ba2090e456824395aa090e3cd82438822)) (q (ReplayFast.packedGroup 6 0x2b32114cad30c29034657080d187fe034656980d18452034622280d181a209a656e826984b609a618b8ad481a308a4068c44d01a316bc068c2af01a3122c068c3e301a3121c068c44d01a308a4068c4f901a31174068c5af01a30344134c2af04d309a423fc3f308ff165c23fc78d08ff163423fc47f15bd121e1908487860a121e50b84878c2a1fa21f1c9190ee909a6190826986ae09a656f826984d20f8e17183e389160f8e11483e3889a0f8e15783e385da0f8e52a83e38d5a0f8e22e83e38a8a0f8e27483e392360f8e0f983e3959a0f8e57383e392660f8e1f18487906a121e3e384878fa6121e3df848784d6121e15184878da2121e2e68487910606ea1f1c32107c7012c1f1c35707c72b7c1f1c12907c7122c1f1c5af07c711141f1c2af07c70bb41f1c82107c713541f1c4e707c71d6c1f1c3e315a908a61908229809608a622682298b5e08a62228229855e08a61768229907608a655e8229958e08a623c822995ce08a612d822995be08a6245822995ba08a626a822984d208a627382298eb608a624382298b8608a60d3822995a608a62a28228890f012c243c321090f2b7c243c269090f16bc243c62f090f18dc243cad3090f1214243c545090f0f8c56a448595a61216245848590761216157848585da121651c8485860a121650a8485909e12163da848581fa12161fa848589ba0562068c0d115a511e656384798b6e2b82068c2af01a311e4068c5ad01a32b1c068cac301a30fcc068cae101a3122c068c35d01a3101c068cadd01a31584068c35f01a111e65708479874211e62268479891611e623c848587fe295223cc5af08f3111423cc2af08f30d7c23cc61508f3101c23cc82107e511165698445864211161ff8445908611165708445889a111641f84459072111623c8445890a111652b84458b5e11161578445942e111650a8445891611161828445909e11162438445888a128e12d84a395ba128e48c87e8888b2b54222c159088b1114251c3eb0947070c50644878642121e41c848787fe121e019848795c2121e23c8487890a121e2d78487855e121e50c84878ca2121e56f84878916121e18284878d3e121e171848787e6121e46e848795aa121e23884878d2202d2242cae1090b0abc242c48b090b0c84242ca17090b16bc242c305090b2b4c242ca2d0fd1120e190848395aa120e515824288ff0b9423fc0d108ff016c23fcad308ff1dac23fca2508ff28ac23fcae708ff083423fc4a3141911e61908479908611e61ff81ea889b2654226445d8e42117623f8a5c889b18ac1f944238642108e569842395aa108e2f984238dc6108a225c5a30897122c26a444980a22b52071c39f01c510be0288ad2884b0c84212cacb084b18cc212c05115a90f1e57083c78b52165a1e2c5a5078b164c1e2c4e915cd0ede0258c8686432b3c025c3c500972b34025c26b00970f14025c5ab00972b44025c04b06430f1c57042e18d360b8639e82e18ade0b866cd82e18a6a0b8629482e1845e0b8668782e19a5e0b8612682e19b2e0b8629282e18a5e0b8629b82e18b020b8627882e18a5a0b861db82e190ee0b8644782e187620b861d482e190e20b8625382e1855a14aa158cad7056302fc13040bb8176222a0bdc0bf085d012e0bd804b8562012e0258ad6858b1b04170417b891605ee56a817b86be05ee1e2817b864205ee1958ad282f305ec0bcc179058b2854162441784da2b321ffc26d1599029609080a5824a029619980a590a6029648d80a4879b062c1e6c6bb079b1afc1e6c78907990aee56982bb945a142a126c46f049b0a2c126cd39049b1cd46944033942600ce019824d959e093656181eb95aa07ae3af81eb95a207ae56981eb8d5a090a0afc3bf02bf0ed40ef40ff90e21cc207dcd0f01f7344407dcd0701f712d444740b1959602c604980b1822e02c60f580b1808602c605884fc80df08e4277402d805a01be299806f8db201be015806f845e01be04c806f9a5a01be237806f9b3a01be120806f9a2201be694806f904a01be6cc806f8a4a01be297806f8a6e01be2b7806f8a6a01be294806f897601be142806f9b2a01be287806f8a5a01be43b806f9caa01be2bd806f884e01be156806f8a0a01be120806f897601be142806f898601be07f806f896a3692035c18b00d7061c035c15f159500be012802f92fe00be4c4802f805e01ae3d1806b857601ae1ff81e4805f2b34017c025005f2654017cad1005f2624017c97f005f1184017c02f00d72b3c035cae100d701ac037cadf00df13cc037ca6900df0794037cad300df28b4037ca5b00df0534037c5df00df03ec3df406b95ba01ae037806b873a01ae035824d849a105e3e184179596105e2128417882e13fa035cadd00d718cc035cacd00d701ac5654025804a2952221c311085110ee509843b84ae10ee3e387be887328643de43e994320fa2218c7f708630e842cb435395c20d4e1ce8352882f0aec1ffca6915150d3e067834e87d30e8428a4255942a09521edc1e507b713fc17042fb8b1e16620d2c13b034b2b4c0d2c5a1034b11b40d2c1a505f7077417dc2fb07b70c341edc17107b705cc1b841dd83aa07721d7ca15075f2b441d7cad3075f16641d7ca3b059100be01783af80662b5a074c4ed01d303a41d7c31114ad0676676819d833a33ba1d4c1770753) (ReplayFast.packedGroup 6 0x142e3f5850b81c2142e02c810e8a130164284c4370a13077c284c0e102d1141e43888008a0b21a4282c8730821140611d850185da0b1a1dbcadf076f3a1c10c42b395aa0ace0f382b286432b5c190c0bf058d0b861db82e080d701ac19043dd87ba0c82016c3b7005903ee1db80fa855b0edc156416d82da0c820d9c1b3064113fe30083208487090c19041c98be60c820d7c1c9064105d61db81ae8097012c0ba42d9876e0b620f9c1f30641039e02580e6866b0cd419040eb81d60c82059c0b30641026e190809b876e026a27ec3b70a8d13e619084f9876e171a279c04b0b290dce1908373876e0dca216c04b085913ae2af832084cf0edc1334219876e086226ec3b7111d08be1db822e89b30edc36c44cf876e2172105c3b70415132e3f48320897f012c40244bd8ada0c82257c74d064104f609e83208017002c19042d580960b521c7c04b071d0f6602583d8882b105419044ad8fbe0c82252c75b0641128e3098320893f012c2e144878e1a0c82039c0730641121632e83208903012c3444299876e0a62120c3b704810a961db82a486530edc1944287876e0a1a1f0c3e1064111fe1ee832088e711cc1904247848e0c8221fc43f064111761ee8320879f0f3c190442180961082206c04b08191046208832087370e6c19043ab87560c821bfc04b06fd0dbe1b7832088b317fc190445192720c82226c04b0bf10946128832086670ccc190444580961772209c93306410ffe5b9832087a7182c19043a592760c8219ec60506410cc631b8320862f19cc19042ef8cea0c82172c69f06410b4e34e8320859f18bc19042898c660c82136c64d064109563338320848b19a419042298cde0c820f5c6650641079e32d8320836b194c19041a7809617120b7c32102df061c0b7c6331595050656f814189020cf208fc38915c1036e41280db8512036e69c80db8e6a12ea068cae101a316a43f040a58096029619080a586d602961e180a58ff6177202dcacd00b700cc02dc26b15a100ce11480338b5600ce2458033855e00ce0528033860a00ce0d3803380b600ce57380338066034642080d181a2036e23080db87fe036e06d811f94ae047e5128ad281b70c8406dc04b01b70bbc06dcae701b7210406dc78b01b71dec06dc83f01b716ac06dc3a101b7050406dca3d01b7129406dc33101b7047c06dcad301b7066c06dc6ff01b705bc06dc94301b717e406dc59701b71ed406dcadf01b7175c24f40a580b6029657380a58066029642080a581a2029623080a587fe029652e80a5944a2b4a034c1e700d3076c228405b8916016e019805b85da016e157805b80b601a650c806981a201a641f8069845201a6230806995a601a61ff806995aa01a6169805080b700cc02dc84100b708a402dc5ab00b7122c02dc0d100b7118402dc2af00b70ffc02dc05b00d32954034c30500d3285c034cad300d30c84034c7750fd1016e190805b8096016e1ff805b85ca016e052805b8066016e420805b907e016e05f805b8452016e2d5805b8916016e068805b88c2016e157805b85da016e569805b81b6016e40f805b9456016e512805b947a016e1ee805b80b601a65658069836a01a61d280698ad201a6167806986d601a6273806980d207ae10b81eb87a607ae1b781eb812a07ae56f81eb913205d20dacad3036b0bb40dac55d036b0dac0dac2d300d1036e19080db95a6036e42080db94ba036e18280db8336036e23880db95aa036e1cd8282814b0c84052c033014b2104052c0bf014b08a4052c5ab014b122c052c0d1014b1184052c2af014b0bb4052c2df014b0ffc052ca5d014b0954052c84f014b2b54052cad3014b184c052c3eb014b1d240ac4069809601a62e1806985461ee2019c04b006707ac019cae1006708a4019c5ab0067122c019c2af006700cc034c85100d32b0c034c55d00d31594034c81500d30dac034cadf00d30f64034cacb00d32b4c034cad500d316ac034c48b00d30abc034c2ed00d31e6c034c069014b121402a4069864201a609e841280670c84019c1eb00672b84019c229006716ac019c48b00670344019c46100670abc019cacd0067210c019c26d006700cc034cad300d31cfc034c069014b0e84052c1b5014b1dd4052ca170fd101a603480a5959a029656980a58dc602962d580a583d6029613680a58066029615780a5891602962b280a5848a029656580a585da029605280db8d76036e36880db89ba0562052c3210c0101a60258069864201a611480698b5601a6570806983d601a6566806984da01a60198069902a01a656f8069855e01a624580698aba01a61df806986d601a622c80698e7e01a6569806981a201a60e58069848a01a656580698d3e01a634e806982ba01a6230806985da01a62e780698bde01a62e680698eda01a6151806981b601a629c806981ca01a60ff806981ee01a632480698c9601a6275806980d2029605287e881cb077c072c43701cb039408742458642091656982458c262b520f5c32103d709140f5c84303d72b340f5ca1903d709b40f5424595a609161148245943209160688245891609162308245855e0916176824587fe091612282d386420b4e31b82d38c5e0b4e1ee82d395960b4e56a82d386560b4e3cd82d385a60c5e0c18317811e0c5e3fe8317945a0c5e1cd8a58848b2864122426982ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x103e56f840f8512103e095840f867a103e432840f8376103e35283da878b28241d5c05b07570bc456a439580b60e563c68628805f04c4017ca13005f016c017c02f072b29fc28c4193878a2b82017c131005f284c017c05b005f1464017c069005f04c4017ca13005f1124017cad5005f0cc4017c2cf005f29ac017c1e1005f110c0174131891604c209cca25027320c409cc2d302731df409cc79102732b7c09cc9ff0273107409cc67902731e7409cc4670273053409cc5d702731f0409cc3ab02731da4239413180d204c609c8131931204c6570813195aa04c650a813182f204c6012813183a204c6098819395ce064e12381938b26151a09cc55102732b8409cc1390327064c1cac069072b2b541cac395081f164c207c567081f0574207cacd081f155c207c255081f0914207c1e7081f0564207c137081f103c2a9c3a10aa70e742a9cadd0aa7264c2a9c7750aa7154c1bf45578ffa04e656a813980b604e62a8813995c204e631481398f1a04e65688139906204e611d8139959a04e603581398272155e230855792fe155e40c855783ca155e0e685578f52155e32f85578d9a155e16185579476155e5738557885e155e2c9855783d6151a09cc551027301a409cc05b02732b8409cc629027320c409cc1390aaf295c2abc7750aaf154c2abca2b0aaf28942abc2470aaf07942abcae70aaf1ea42abc5930aaf201c2b341398aa204e602d813995c204e63148139906204e609881398272155e2c985578ace155e16885578a32155e26585578f36155e51e8557829a13b209cc0690273016c09cc55102732b8409cc629027320c409ccae70273074409cc8870273121c09cc5a90a8d04c609c8131826211222a9ca1714a9154602d85518ff22b52249cae10927164c249444b8e42112e22581e48a970e842a5c39d0a97188c56e45478ace151e16884708a7f0ed429fc5830acd14e600d802c8a0b2b4c282c26b0695136e30a84db89fe181a246cabd04b911f67c081cb949a01a20e3c1c70397072c269445795be115e32b81ae889f0dbc086444b94562b4a0d6c69515ad06961e1835283371a1c5704199862e066615181ac81bf1f9c303406995a601a602d806980d2037e3fc8ad480d3122c034cad500d314fc034c05b00d32b4c034c48d00d31e34034c79b00d32b34034c04f00d308ec034cae100d3116c034cadd00d320c4034c19900d30b94034c2d300d301a406fc31701bf0bbc06f40698a7e01a620a806980b601a6569806980d2066e246819b8f1a066e3cd819b8a72066e38b819b8e2a066e566819b809e066e56f819b8476066e570819b88b6066e56e819b8ef6066e0ae819b8b4a066e1cf819b881e066e172819b8872066e3de819b87ee066e168819b82b2066e238819b826e066e368819b8a0a066e52785d480d32b4c034c53f00d30664034cae100d31694034c2e500d30b4c034c05b00d30dac034c3c300d32b7c034c54b00d32b54034c4a300d3044c034c79b00d32034034c2f100d32b2c034c2b100d31e34034c45b00d32b74034c4db00d3112c034c00b00d301a40cdc21d033702540cdc4b3033707740cdc0df03370a540cdc7bd03370a0c0cdc4450337166c0cdc71503371c0c0cdc6d103371eac0cdc5050337121c2ea40df8966037e56f80df8662037e0f580df86e2037e30680df82e2037e06f819b861a066e381819b889e066e3df819b91b60692034cae100d31e34034c45b00d32b74034c80d00d31e6c034cadf00d3066c034c33100d307ac034c31700d31ff4034c37100d31834034c4b300d301a422bc17108af09fc22bc47d0619066e406819b8f36066e3de819b8506066e2a3819a88972b84225c45b08972b74225cadf08971694225c4150897087c225c56508971cfc225c159089711c4225c0690897076c225c255089707ac225c44b08af09fc22bc28308af1a3c22bc5a108af062c22b44db8946136e56584db901a136e3cd84db89b6154613a85518aa61546331855183d6154610f85518d821c722a5cad30a97016c2a5c23b0a970bc456a453f959a14fe1378ad0891b0bc456a419983322b5207bc0f701c9066602d819995a60666570819985e2066611d8199891a066629f81998f1a066622d819995ba06660cc854b816a151e51f8482833320340ccc79b03331c3c0ccc70303331b540ccc70b03330cac0ccc7c1033306642a3c1eb0a8f1e4c2a3c1c30a8f06e4405453f959a14fe1378ad08a732b8429cc5a50a73105429cc6630a731f0429cc3f70a7307ac29cc2d108e1146656a85198a1a1fe220ac41515a9115e0e98378882b105422bc4570a330cac569445788ae2b4a226c609089b1f9c226445794f6115e5408457882a115e02d84578506115e3fc845783d611c220acad5082b105422bc4570a330c5c28cc2550a332b4c28cc0510a3329ec23842178aae085e2a8821688af2b5422bcac308af016c22bc7f915a5105656a84159586105602d8415882a115e3fc8ad2882b146420acad5082b2b0c20ac05b082b14e420ac60f082b1c0c20ac457082b2b4c20ac475082b1e6c20ac4150a7f0dfc29fc36f0f7514e656a8539901a2b4a28ccacd0a3309bc568404f82ba013e02783c68a2b2b5428ac2ed0a2b08ec28ac80d0a2b1434303450b8a162b82286cad50a1b11c4286c1eb00a1142e27d850b8286) (ReplayFast.packedGroup 6 0x5f61c4817d80b605f6788817d95aa05f656f817d98be05f6053817d9b9605f6701817d9d0e05f6360817d8ea205f635f817d9a7205f6033817d95ba05f672d817d933205f619a817d84ce05f60be83d98e720f6625383d995a60f6625a842c84cf1214133c53304cf1364133c22f04cf0264133cd0504cf343c133cd2f04cf0a34133c24d04cf3674133cd9704cf1494133c52f04cf14dc133c22b04cf14d4133c52904cf1604133c6c104cf3a1c133cadf04cf1b44133c34304cf1e3c133c3d904cf1374133ce5304cf036c133ce6904cf364c133c24904cf143c133c52d04cf21dc133ce4f04cf3994133ce8104cf16fc133c53d04cf21c4133c49d04cf14ac133cf1704cf099c1edc56b07b7347c1edc53b07b71cec1edc6811cf50be602d82f98c0e0be60f582f995a60be63cd82f985f20f6e3df83db942a0f6e51c83db8ffa0b2217ccad305f31e6c17cc34905f31edc12140678b52019e5658067959a019e1ce806780ce0be61ae82f987b60be60ae82f9906e0be63f082f985f2103e09f840f877e103e072840f95a6103e3cd840f89da103e51c848287b7016c1edc60707b7203456943d98dce0f662f085cc878b34e401643bd80b6183a1bcc05b06f32b1c1bcc2f115a50dd6509837580b60dd623e83759f220dd656982e986960ba640682e9828e0afa0b9cadd02e72b440b9c99902e72b4c0b9c28302e71e6c0b9c80d02e716640b9c60702e707ac0eb40a785a6029e408860681172b84045c3c3011716a4045c35701170fdc045c08b014f0c64053c0a7077903a656380e9878a03a656380e9875603a614480e9958e03a656680e985d203a641880e981d205ce0178173943205ce21c817394ba05ce3e781738f9617ba074c83101d30a24074c12b01d32b1c074cacd01d30ba4074cae101d30574074c36b01d30f0c074c3b501d30efc074cb5701d32b7c074c34d01d3077c074c33d01d31114074c0e701d32b74074c0e902e72b840b9c1d102e72b9c0b9c35d05f103a60ff80e9942e03a61238ad481cf0a24073cadf01cf0cf4073c44501cf02cc073c58d01cf215c073c9b701cf0834073c5db01cf0dd4073ca2b01cf05cc073c31101cf039c074418d9ec6063615f818d8c6a06362be818c86c31afc1b0c28906c32b541b0c28315a50ba613782e983960ba61ee8ad08377025c0ddc1cb0377285c0ddca13037728640ddc2890377016c0ddcad3037720340ddc79b037704ac0ddc7f903772b840ddc1b70377091c0ddc255037709140ddca2d037713b40ddc1bb05d3121c174cadd05d3295c174c3c50d0d06ee1f181bb88c206ee4c981bb8cd606ee17481bb8c5a06ea0dbc807036f0fdc0dbc36b036f0f0c0dbc445036f0cf456f4097942e025e14480979472025e52480979496025e570809795aa025e1b0809785c6025e1ae8097812e06de56981b7901a06de3cd81b7825606de05a81b789da06de0db837982a60de61ed8379848e075a1b0c37906c3284c1b0ca1906c32b541b0c48506c32af41b0cae706c32b841b0c3f906c316b41b0cac706c32b341b0c36107b30efc1ecc6a907b3317c1ecc02b07b30f0c1ecce8707b32b7c1ecc53307b313641ecc38907b3372c1eccf1107b33e441ecc47d07b30afc1ecca1507b30a241eccd8b07b3016c1ecce0307b32b441eccd0707b32b4c1ecc2eb07b30a0c1eccda307b311541ecc6c907b30fc41eccd3904310d862d68361957a0d865738361958e0d86245836183620d861b083d995a20de656a837989462b4a149c36b05270f0c149c3d915bd06c60d8831881b70ee406d425986620a4a0bcc4ef02f30d740bcc5710631055651681558f36055652c8155865605560a681558e061f8a096c395025b2b44096c06b025b0eac096c23b025b0734096ca0b025b00bc096c05b025b1fe4096cae1025b0f0c096cadf025b1e6c096c395025b2b44096c06b025b0f14096c3ab025b0dac096c069025b0de4096c155025b270c096c5b3025b2854096c179025b28b4096c7bd025b0cac096c2cf025b0c5c096415580b6055670181559b160556039815589b205560c881558756055605f81559a72055639e81559b36055662f8155890a0556017815595c205561df8155959a05561da81558d5205560158155845e055607d81559a5e055623781559b2e055629281559b4605562788155854e055629b81558456055615481558a5205562e0815590ee055672a81558af6055621381558786055674381558712055678881558f3605561ca815595a205560358155901a05567c881559a0e05561b5815580d205567c0815587e2055641481558db60556694815589ba0556161815582aa096641282598976096626482599b26096614282598a46096626f8259898609663d0825990e209667288259872e096674082598a7a096612c840f86de103e245841c84b3209412ccd9304b3137c12cc7a104b321c412cce8704b32b7c12cc61d04b30b6412cc259081f081c6e5437995be0de63cd8379901a0de602d83798ff20de60348379800e0de6248837986f2103e2078473959611ce17f847383a611ce56e847387c611ce20e8473866211ce18b847386de11ce2ed847382e2132a20ec79b083b203420ec0bf083b08ec20ec051083b285c20ec247083b111420ec095083b087420ec7fd083b183420ec7d90d99)) (q (ReplayFast.packedGroup 6 0x3674027c22b009f365c027c525009f0aa4027c529009f0f24027cae7009f00ec027c2c7009f1824027c7f9009f044c027cc5f009f1e2c027c811009f3694027c241009f1a04027c4f1009f036c027c2a7009f1704027cd93009f14dc027c877009f137c027ce53009f109c027c7a1009f15ec027c871009f392c027c397009f0ad4027ce61009f3974027c3e715c1009650c802588fe0096565802580b6009601d8025891600961e4802595ce00962c880259586009619080258a0200962778025809e00962738025866200961678025842e009604780258e3e0092064c05b01932b34064c11f01932b44064c03b0193122c064c3c901932b9c064c5910193017c064c0c901ff035407fc28901ff0cc407fc2cf01ff2b2c07fc13501ff03fc0cdc4150337284c0cdcac303371efc0cdc2c7033714040cdc18b03371c5c0cdc763033700940cdc00f0337023c02140ff80b603fe70180ff890a03fe29980ff89b203fe56680ff823e03fe68280ff8d3603fe05780ff809203fe02280ff808e03fe01b80ff819203fe14480ff851e03fe62f80ff81b203fe12080ff9a2203fe69780ff851a03fe12680ff9b3a03fe06d80ff9b3203fe29280ff9b1603fe6c980ff8a1e03fe15380ff8a6e03fe11580ff855203fe29480ff808203fe18980ff9ca603fe2bd80ff95a203fe01d80ff959603fe43380ff859e03fe19880ff81ea03fe06a80ff891603fe1e480ff95ce03fe02f80ff9f2203fe6e580ff8a5a03fe43b80ff9c9e03fe0cd80ff80ce03fe57080ff9e2203fe07f81c78476071e30381c7901a2b4a0d2c3b1034b16fc0d2c681034b0cd472e40ff809203fe02280ff808e03fe01b80ff851e03fe56580ff891603fe57380ff8b2203fe02080ff862603fe22d80ff89de03fe39480ff9f0203fe27380ff86ee03fe15f80ff833a03fe00780ff850e03fe01e80ff89ae03fe19180ff8a5603fe72e80fe8337016c0cdc7f915a504d63cd8ad28193032409ac79b15a5032608f80c995a203266e580c8823f016c08fcad3023f1fe408fcac70335032601f80c995be032621080c98f7a032650b80c9942603267c880c9836a032607a80c98f8203260c580c988fa032650a80c9890a032602d80c9807603261e480c9879e032635d80c9857e032656580c99a72032624580c989ca03261f880c995c2032602d80c98076032670180c9959a032634380c99a0a032602480c9808a032602380c9806e032614780c99b16032605780c99e22032662f802c80cf2b84033c35d00cf16b4033cad500cf0cec033cd1f00cf019c064c23b01931d9406440f5823e03d631c8ae6818f368c10c40af988a02be0788c4680db317c036ce8700db2b7c036c4cf00db1904016404f9426013e1d2804f8f7a013e2268ad4807f013c01fc235007f00fc568404f80da013e247804f809e02be2d680af86aa02be568803f95c200fe1e1803e80db2b1c027c05b009f013c036cacd00db01b4057cad3015f1fe456a406d82ba01b60d28ae0809f16a4570403f8b5200fe01f804f86a62b3201fc5a9007f057401fc48f007f0d7401fc04f007f2b2c01fc2f7007f024c01fc341007f01b401fc2f3007f09a401fc7ff007f12e401fc0f5007f1ca401fc0c7007f114c01fc03f03c501b655e806d95ce01b60088acc809f099c027c45d009f0574027c48f009f0d74027cacd009f0bcc027c269009f1ffc027c0f5009f06c4027cae7009f0f2456a403f822e00fa01dcac70e35004601d801180da00462d68011958e00465618011891600461e1801184ce0046008804f9b16013e01d804f8476013e56a804f890a013e1ab804f802e013e682804f8632013e1eb804f9b96013e02d804f9c06013e788804f9f22013e55e804f8712013e354804f815e013e17c804f840a013e69c804f95a6013e406804f8c0e013e027813598be04d67c08135805a0afa057cac3015f122c057c3c3015f16b4057c03b015f107c057c35f015f0b44057c51515a501b656a806d847601b603e806d876601b62c4806d901a2b4a01dcac300770f0c01dc5ad00772b1c01dc35700770c6401dc3d700770f7c01dc0170077122c01dc4790077134401dc4b900771e5401dc57100770fdc01dc26700770e1401dc0af0077144c01dcacb0077061401dc0930077050c01dc5410077071c01dc4630077087401dc465007701b401dc135007700ec107c08504f5071e56581c78126071e56381c78916071e2d681c782f6071e10281c7841e071e23c81c789a2071e25c81c786ca071e24b81c78162077a00bcac7002f122c0e34011959600461ab8011863200460a1801187ca00461eb801187be004600e8011803600461c88011850200461d9801183be00460088017802e08c61818231895208c6392823184620e1217cc48b05f3347c17cc33b05f307bc17cc4d105f30e14448408b9b96022e561808b84ce022e033808b95ba022e02d808b9c06022e245808b9e22022e2d6808b959a022e6c5808b8712022e242808b95a6022e3cd808b901a022e1a4808b8c0e022e2c4808b85f2022e0e4808b8486022e162808b82d6022e3e0808b89c6022e1fc808b8a8e022e62f808b9472022e1ba808b894e022e0f2808b9a72022e12a808b848a022e0f3808b816a022e2e4808b82ce022e384808b81160f66682853884cf025c1ee417d9a0a) (ReplayFast.packedGroup 6 0x15e01f80579596015e0c38057801a015e0218057807a015e04a805783a6176a01fcadf007f04ac01fc20d016500d65698027958e009e02d80278ff22b52012cacd004b0094013c84d004f09bc013c03b15a10096566802584de00965688025909a00960a38025906e01a2011c0bf0dd5003e566800f80be003e01f800f80b6003e007802382ba008e5708023873a008e0838023804600960c580258016009608980258916009606880258b5200961ae80258fe200961df8025804a009e0b4802781aa009e1e880278f72009e20280278e7e009e2b28027942a009e064802795a2009e1b080279596009e5808027804e00d601a8057886e015e1858057862a015e02b8071865e01c60618071822e01c6004807180e2032e0658135849e04d6389823e81932b9c064c06901932b84064c687019303242824113959a044e007811395c2044e1ce811382ba044e1d381138b26044e01f8113820e044e01181138016044e0c5811380be044e0208113806e044e02381138916044e068811386ba044e1df8113845a044e01281138a16044e0b481139596044e06a811386c2044e1e88113880a044e56881138aca044e2b88336820f2b34083c00f020f2b84083c39d020f0574083c041020f00dc083c047020f16b4083cabd020f2b1c083cae7020f1a1c083c3a7020f0344083c35d020f2b44083c3bf020f08b4083c267020f142c5654023959a008e5708023873a008e02f8023807e008e56f802380d2008e011810795a2041e343810795a6041e24581078b52041e1ae8107846a041e22f8107839a041e0d481078052041e193810788d2041e13f810787c6041e083811395ce044e40d8113944a044e0e881138b66044e2f28113942e0a82083cacd020f003c083cae1020f0e74083c15d020f16a4083c0d1020f0efc083c35d020f08b4083c3b5020f2b44083cad3020f0104083c037020f011c083c50b020f2b2c083c425020f06ec56a40ff85a203fe18280ff96ae0d12064cad301932b9c064ca25019316cc064c831019319ec064c41b019310ac064ca170193295c064c9f90271013e07786ee8047122c011c047004700dc011c00f00470d84011cacb00472b34011cae100470e74011c15d0047016c011c04100470344011c5a900470d74011c3bf00470ed4011c22d0047142c011cae70047008c027c23b009f183c027c81315a9008e007802395c2008e566802382ba008e0688023876a008e1b080239596008e1ce80238b52008e1ae8023877e008e01b8023808e008e0208023845a008e285802395ce008e02d80238046013e0fb804f90262b52011c00f00472b84011cacd00470574011c0d100470efc011c36100472b2c011c05f00470e74011c5a900470d74011c025004705a4011c0cf00471a5c011c0d500470b14011c0370047011c011c04100470ed4011c22d0047142c011c56300472b9c011c04900470114011c28f004701a4011cf810047317c011cf110047016c011ce030047362c011c0af00473d8c011c68700471334011cd050047114c011c3f100471be4011c023009f156c027cf91009f2b54027cdcb009f148c027c485009f0974027c3c50a9d008e007802395c2008e2d4802386ba008e266802388a6008e566802380be008e1ce802382ba008e0688023877e008e012802382d2008e06a8023858a008e1f880238d0e008e682802389de008e1b080239596008e06780238d2e008e01b8023808e008e0208023876a008e11680238a16008e573802386d6008e0248023808a008e147802380d2008e7c0802398be008e788802385ca008e02d80239c06008e6c58023815e008e01f802395be008e0f48023894a008e56a80239b96008e24280238226008e12e80239026008e0b580239a72008e0168022804b038404e402395ce008e2228023858a008e20880238496008e0c680239296008e235802394ca3e42007cad5001f016c007cacd001f362c007c0af001f00fc007ce87001f2b7c007c041001f00dc007c045001f011c007c313001f07a4007c049001f047c007cad1001f3414007c03b001f0f24007cae7001f1324007c48b001f0324007ca19001f145c007c47f001f3e04007cacb001f0a3c007c025001f3e44007c2bf001f148c007c04f001f019c007c00f004703fc011c18b00470cac569400f95c2003e1c4800f86ba003e788800f80b6003e701800f890a003e299800f89b2003e34d800f875a003e117800f9a1e003e697800f851a003e126800f9b3a003e6c5800f8456003e6cb800f8a4a003e154800f8a52003e245800f8b22003e057800f807e003e743800f95be003e020800f806e003e022800f808e003e189800f83d2003e00780238046041e1c2810799da041e11d810789ba041e3038107814e041e62f810781b6041e4068107901e041e14381079b26041e6d2810789ae041e26181078a1e041e14f8107852e041e15381078446041e43b810790e2041e7298107872e041e2bd81a481ff2b3407fc05b01ff047c07fcad101ff0f2407fcae701ff032407fca1901ff11fc07fcacb01ff145c07fcae101ff0d7407fc0ff020f017c083c03d020f0bfc083c2fd020f09ec083c2dd020f09e413840ff820e0d3a027ce03009f1214027c533009f1364027c69b009f0eb4027c22f009f343c027cd2f009f0a34027c24d009f))) (q (q (ReplayFast.packedGroup 6 0x284c038c32b15a9017e509805f80be01c61958ad480bf284c02fc7f700bf07cc02fc72100bf28ac02fc6d100bf299c02fc05b0a3100be009802f801e00be56e802f831600be013802f95be00be017805f9426017e202805f874a017e390805f87c2017e3df805f8662017e515805f80ee017e568805f8f3a017e0f6805f9132017e0f2805f94ce2a2a017c00f005f2b74017c013005f009c017c00b005f122c017c02f00bf2b9c02fc59100bf017c038cad100e308d4038c3e100e30604038c18900e3286407c405f801e017e56e805f8026017e013805f8016017e0c5805f9332017e1f1805f806a017e1958ad4806b164401ac48b006b285c01ac305006b1854265402f802600be245802f80b600be007802f95ba00be013802f801600be0c5802f89d200be1b4802f95c200be2d4802f909e13fa013c027005f2b44017c06b15a9009e24780278316009e4cc80278042009e5658027830a009e0c78027804e00be509802f887600be274802f877a00be570802f95ce00be11d802f86ae00be27b8682804f2664013c05b004f009c017cae7005f2894017c369005f295c017c15d005f0e841e3402780b6009e4cc802787c6009e2c88027804a009e39080278862009e3df80278f8e009e0ae8608804b1644012c48f004b2864012ca17004b2b54012c247004b20742a3402189462b52009c00f00272b74009c02500272b34009c03500270084009c013004f03bc013c0e1004f2b4c013c05f004f2b44013c071004f0f84013cae1004f2b1c013c429004f00bc013c1f3004f0014013c1df004f021c013c085004f00f4013c0e9004d01c65708071958e01c65668071806a01c65698071943201c6070807181de00be0af802e80bf2b4c02bcac700af1e3402bc3bd00af203456a4035806a015e56880578f1a015e56a8378807f2b1c1ca4035804a00d65638035801e00d656e8035806a00fe01f8057824a015e09180578276110a01fc03f00af2b4c02bcac700af2b3402bc26b00af1fe456a403f806a00fe0b7803f81aa00fe012803f958e00fe566803f80ba00fe007803f95ba00fe4c9803f83d200fe169803f85ca00fe177803f862e00fe0b4803f95c200fe1f4803f95a600fe0a4803f851200fe167803f87c600fe098803f959600fe0f0803f878600fe1da803f875600fe56f803f869a00fe3be803f91c200fe3b4803f801a00fe2ed803f83a600f201acad3006b00d401fcae1007f0b9401fc2d3007f2b1c01fcacd007f017401fc057007f05a401fc03f00bf017c038c3c300e300bc038c27515a9017e169805f85ca017e570805f80ae017e012805f958e017e007805f95ba017e4c9805f82ba017e56f805f80be01c65658071825601c61d58071906201c6038809b805e026e50c809b8326026e0f9809b8826039a038c99300e30dac038cb5701cd017e169805f85ca017e570805f80ae017e012805f801e017e56e805f82ba017e038805f86d6017e007805f95ba017e012805f82ba017e169805f85ca017e570805f80ae017e038805f959a017e067805f80be03a2038cae100e32b1c038cacd00e3264c038c02f00e32864038c1d100e3064c038cae700e3050c21a405f804a017e563805f959a017e057805f801e017e56e805f9326017e1f1805f9236017e275805f98be017e024805f808a017e023805f806e017e147805f8482017e570805f81ae017e2aa805f819e017e0c3805f9d0e017e56f805f80b6017e701805f9b16017e148805f89b2017e0c8805f8056017e117805f81f6017e697805f851a017e6cd805f8456017e6d1805f8a42017e154805f8a52017e788805f85ca017e169805f82ba017e02e805f9cb6017e0f4805f96ae017e1da805f80e2017e1d5805f817e017e3be805f8f1a017e69c805f8d02017e683805f88de017e1dc805f80be026e6cb809b904a026e0bf809b82ee026e1d4809b8d5e026e3c7809b89e2026e6c9809b87fa026e50c809b8afe026e153809b8b82026e26f809b8136029629b80a590ee02963d080a5884e029672780a590e2029673f80a59cca029672580a58a7a029673d80a59cc2029629d80a59cee02962b580a590f6029678b80a58556029678a80a58fb6029611280a5818202962b180a589f6029626280a5825a2b52038cadf00e31564038c55b00e3271c038c23500e31014038c57700e30a8c038c5e90149017e02f8071885e2b5202fcac700bf0eac02fc78d00bf07a402fc77d00bf02fc02fc83100bf28f402fc05f00e306a4038c0b515a9017e50a805f95aa017e141805f816a017e233805f8df6017e367805f89561bf201fc025007f2b1c01fcacd007f017401fc035007f0b4c01fc2e5007f2b8401fcad3007f003c01fcadd007f057401fc057007f05a401fc993007f15cc01fca57007f19c401fc253007f286401fc2df007f289401fc131007f0eac01fcae7007f0dac01fcb57007f0f0c01fc3b5007f08ec01fc78d007f00fc02fcacb00bf061c02fc14300bf10dc02fc22d00bf0e3402fc02900bf13140e64057804a015e5638057801e015e56e80579326015e1f18057959a015e02e805783d2015e1d080578726015e084805787d2015e07180578732015e3388057805e015e50b80578756015e1b580578786015e1da80578efa015e56f805783be015e47080578006015e0f080578ed2) (ReplayFast.packedGroup 6 0xd60348035801e00d656e80358ce200d65668035805e00d60778035810200d603f803595c200d61ea8035806a021e1bd8087803e021e04380b38fee02ce52a80b395a202ce1f0836c810f01a4043c02f010f07fc043ca13010f285c043ca15010f2b54043c80d010f1e6c043c247010f02cc043c0870f8100d60348035805e00d60ff8035959a00d6007803595ba00d6390803594ae00d601a80d79332035e00580d195a2034602e836c819f2b34067c02f019f03bc067c081019f01fc067c1ff019f00a4067c0cf01a3285c068ca1501a32b54068cae101a30f54068c80d01a31e6c068c24701a30dec068c7fd0d99033e01480cf80d2033e56680cf805e033e07780cf801e033e56e80cf8e42033e16f80cf8102033e03f80cf95c2033e1ea836681970e84065c37b15c1032614880c989b2032667b80c99a1e032669780c9851a032627c80c9851603266ce80c99b2e032629280c9904a03266c980c98a1e032615380c98a6e032672980c99cd2032612480c98186032626f80c990ee03263d08506818f33bc063cced018f12d4063c1a915a1030e14880c389b2030e67b80c389f2030e68780c39a5e030e2e080c3851620b202fce4500bf0c6c721402f80d200ba025cf1100973d8c025c56300970704025c38700970ecc025c49900972b7c025ce870097089c025c681057100be025802f80be00be01780c39456030e51680c38166030e56a80c3901a030e02880c38506030e3cd80c3942e030e50a80c3848e021e30680878ffa021e08281e4805f2b54017c04b005f021c017c81b005f003c017cadd005f1c84017ca17005f2864017cae1005f16a4017c48b005f00bc061cacd01871e6c061c0c3018f0f8c063ca57018f091c063c53f018f151c063c3bf018f077c063c003018f0acc18840c3801e030e56e80c39332030e56880c3960e030e1b680c383520b0a043c00f010f2b74043c721010f2854043ca17010f2864043c04b010f017c043cadf010f2b84043c04f010f004c043cf11010f3a1c043c05b010f380c043cf91010f362c043cf81010f317c043cacd010f02bc043c291010f1364043cae7010f0afc043c389010f2b54043cdcb010f1214043c80d010f1fe4043c02b010f0ac4043cd39010f021c061c6710187295c061c4a701872664061cd07018d021e56a80878f36021e406808787f2021e2d480878916021e007808795ba021e1d080879232021e12380878a8e021e0db8087877e021e2848aca809f003c027cadd009f1c84027c7b5009f2864027cacd009f0a24027cacb009f0164027c0d5009f122c027c05b009f16a4027c087009f2b9c027c369009f0574027c1eb009f14fc02740878b52021e007808795ba021e39080879432021e56680878512021e565808780b2021e06a80878916021e02d808787f2021e56a80878ff2021e0ae808783d6013e2a3804f877e013e027808782d2021e1a38087880e021a059cacd016702bc059c04901670114059c047016700dc059c28901670a3c059c33101670b3c059c0f501673a1c059cadf0167004c059c00f0167396c059cadd01672894059ca2d016713ac059c36f01671874038cf1100e3317c038c24100e33e44038cf8100e31324038c52300e30afc038cae700e3362c038c29100e31364038c19100e304cc038c22f00e303ec038cd2f00e30a34038cd9b00e3016c038ce0300e308ac038c07101670ac4059cd390167368c059c0a5016711bc059c5210167341c059cd9701670aa4059c4b5016713c4059c52901670a94059c2a701671704059c825016714dc059c8770167364c059c58101671ba4059c4df016721c4059c52b1b95029611580a58772029614580a59b2e029629280a58552029641280a59b260296287812e80e3203456a405f8096017e017805f959a017e009805f801e017e56e805f80e2017e568805f80ba017e052805f945a017e03b805e814b2b34052c721014b2864052c09b014b2b9c052c5910911026e02d809b86d2026e0ae809b95c2026e1e3809b86ae026e2d4809b8742021e2348a5680e3012c038c05b00e300bc038cacd00e3003c038cadd00e32664038c02100e30f8c038cacb00e30164038c07700e3017c038c72100e3295c038c02500e30e84038cae700e30f1c038c15d06d1017e512805f945a017e573805f804a017e3de805f8f96017e3e3805f8f9e17ba025c02f00972b34025c00f00972b74025ca1300971c84025ca2d0097017c025cad100970174025c04b00e32b7c038c07100ef035403bc28900ef0dbc03bc3bb00ef2b2c03bc00500ef003403bc09300ef0d940ef4071942601c60288ad48097003c025cadd0097284c025c05f00972b44025c07100972b34025c05d00971c84025ca2d009728ac025c4e900972b9c025c3a5009701dc025c09b0097021c025c44900972b34025c0d500970a24025c36f00970eec025cacb0097012c052c00d014b05741d9409b9132026e086809b8f3a026e082809b86de094203bc00f00ef2b7403bca1300ef01c403bc72100ef28b403bca2b00ef01dc04dc8990137043404dc79d0137041404dc36f04a101de1d2807780e201de50980778e4201de5168077951601de0438077896601de0b88077889e01da043c05b010f1124043cad5010f0c5c3fc4077942601de0b8807783aa01de0f9819480e3)) (q (ReplayFast.packedGroup 6 0x160403bc0c500ef34e403bc61d00ef0b6c03bc0e500ef07fc1bf405f803e017e025805f957a017e573805f95a2017e014805f88aa017e009805f86ee017e258805f88c2017e569805f8916017e2d6805f837e017e02e805f815e017e1c4805f9586017e683805f9e22017e007805f95ba017e56a805f809e017e1e1805f8912017e18c805f8362017e13a805f87be017e2a28076809f2b4c027c0c7009f2b54027c485009f14cc027c4d9009f33dc027cd0f009f003c027ce5b009f016c027ce03009f007c027cd8b009f08f4027c33b009f1e64027cd9b009f08ac027cda3009f1484027c2a9009f14a4027cdcb009f14bc027c537009f1604027c80d009f34b4027c1f9009f3e04027cac3009f3e44027c013009f2af4027c2bf009f2b74027c1e9009f0124027c045009f00dc027c047009f2b7c027ce87009f0104027ca39009f2854027c097009f02d4027c28f009f0eb4027c4dd009f0864027c0c5009f34e4027c74b009f02fc027c1e5009f181c027c0a7009f1bc4027c2e50d010106743804195be010656a8041890a0106299804189b2010667b80419a1e01066c58041847a01063cc80419b36010611580418a42010615480418a5201066e580418a5e010629b80418b020106696804180a201062a2804198be01061b780418056010630e804189ba0312014cd070053007c014c04b00532af4014cae700532b44014cad30053031c014c23d0053368c014c0130053122c014c5ad005306fc014c05d005302bc014cac300533e44014cf8100531324014c52300530e24014c05b0053380c014c23500533c44014cd8b005308ac014c00f0053396c014cadd00530124014c04500530104014c037005311e4014c47700530734014c029009f06a4027c197009f390c027c007009f2b54027cdcb009f02d4027c527009f2904027ca43009f28e4027c529009f0144027c57f009f317c027c1af009f34e4064404b95a2012e1378acc806b003c01ac703006b00d4025c095097d00d656e8035831600d638b80358e2a00d613285b8805f045c10e401f803e2b4a012cad5004b036c012c6df0159007e62f801f959a007e057801f8522007e26c801f8026007e7b1801f801e007e72d801f95ba007e0f4801f8092007e022801f806e007e023801f8322007e017801f83fe007e03c801f8102007e02f801f80d2007e7c0801f818e007e67b801f803e009640d802589d200965128025877a009605f80259a72009639e80258ade00965098025942e009650a80259b1600967c8802589d600966cd802580b6009604d80258056009670180258c12009656f80259d0e009607d802582ba0096169802585ca009657080259e22009669780258d2e0096027802588de00966cb80258a4a009615480258a5200962bf8025804a00d61b08035852a00d63bd8035851e00d631a80358d0200d615280358b0e00d641280359b2600d62878035854e00d629b80359ca600d673480359cfe00d629e8035804e00d66828035853200d6142803589ae00d614f803590ee00d672780359cca00d673d80358a7600d62b580359e2e00d619c80358a9e00d62918035809600d673080359b960842013c70f004f02d456a402589d20096509802580b60096701802598be0096148802589b200960c88025817e009669c80258e7a00966c580259b3600962b780258a4a009615480258a5200962bf8025959a009640d80259e220096172802585a600960ae8025942a009651280259f0200967b180259a0e009627c80259b46009641280258186009627880259b26009643b8025854e009626f80259c9e009611180258f4200967328025884e009643880259d02009672580258a7a009673080259cfa009601280278182009e0a280278f3a009e23387c0804b3e44012c04b004b046c012c0b515a9007e573801f805e007e040801f80f2007e02d801f8b22007e012801f8742007e570801f888e007e00f80278b62009e3048614803f01a400fc00f003f2b7400fcae7003f009400fcb7f003f007c013c257004d007e573801f804a007e570801f805e007e03c801f8102007e01a801f8816007e1d0801f959a007e077801f947a007e065801f803e01fe087807f81aa1122013c069004f3e04013c013004f3e44013c2bf004f003c013cadd004f2b9c013c025004f2b84013c02f004f01e4013c081004f0e84013c02700ff3a1c03fcadf00ff362c03fcc5f00ff2b3403fc0af00ff0a4403fc4d900ff064403fc0c700ff33dc03fc1ff00ff246c03fc4eb00ff00ac03fc0fb00ff34bc03fc28d00ff366c03fcf1100ff08ac03fc05b00ff380c03fc59100ff0fbc03fc05f00ff396c03fc1e900ff012403fc04500ff00dc03fc04700ff1c8403fc04f00ff286403fcad500ff372c03fc80d00ff1e6c03fc7f900ff0bc403fc24700ff093403fc53500ff0b4c03fc2e500ff183403fc1b700ff365c03fc52900ff046403fc28f00ff149403fc57f00ff1a0403fc2a500ff161c03fc15b1b4500d65708035888e00d62c8803580b600d65668035878200d60ae80358ff22b52013cae1004f0204013c079004f0d5c013c3c3092500960348025805e00960ff802580260096007802595ba00960678025806a0096013802580fe0096509802480ff01a403fcacd00ff003c03fcadd00ff1fdc03fc0d114a9) (ReplayFast.packedGroup 6 0x8e3cd80238056008e07d802389ba008e6978023849a008e14680239b3a008e6cb80238a4a008e15480238a52008e6e580238a5e008e29b80238b02008e01a80238712008e55e80238022008e56f80239d0e008e01b8023873e008e7c08023857e008e6d180238692008e12180239472008e50a8023816a008e1648023894e008e3fe8023804601260f580498e120a0a023c0d5008f10dc023c27507f1011616884ca806f003c01bcadd006f004c01bc01f006f00a401bcacd006f003401bcad5006f00d401bcabd006f2b0c01bcf91006f00dc022cf81008b0afc022c0af008b031c022c4a3008b372c022c011008b3a1c022cadf008b0e24022ce5b008b016c022ce03008b317c022c291008b1364022c191008b33dc022c485008b00ac022c0fb008b34bc022c28d008b0934022cd9d008b362c022c22b008b365c022c525008b0aa4022c529008b14bc022c537008b1604022cacb008b0164022c4dd008b1e6c022c837008b3c44022cda3008b0d24022c243008b28e4022ca15008b02d4022c4ed008b129c022c0f1008b008c022c169008b1c242004037803e00de0148037801a00de56a80378f3600de41b8037949a00de12185d8806b007c01acabd15cd003600f800d801a00d655e8ae6801b007c006cabd001b2b4c006cacd001b007c006c00f001b00a4006c013001b003401ac357006b2b7c01ace87006b132401ac389006b02bc01acac3006b3e4401ac05b006b380c01acf11006b362c01ac22b006b396c01ac1e9006b012401ac045006b00dc01ac047006b031c01acad5006b372c01ac485006b203401ac4a3006b14cc01ac607006b0a3c01ac4d9006b02fc01ac3ad006b064401accf7006b34e401ac4dd006b03ec01ac73d006b34bc01ac24d006b366c01acd97006b14d401ac525006b14a401ac52f006b14dc01ac581006b012c01ac0d5006b0cc401ac2cf006b317c01ac2a5006b209401acd93006b143c01ac52d006b21dc01ac035009f148c027c2bd009f21c4027c52b009f137c6d14035803e00d602d8035901a00d63038035805200d61ab803595be00d617180359f0200d623e803594a600d601a832a8097362c025cac300972b54025c485009714cc025c4d900970644025c05b00972034025c607009702fc025cd3900971cf4025cd9b009734bc025c77b00972b74025c33500970e24025cf910097380c025ce5b00971084025c28300970144025c26d00971c64025c47d00971a04025cd0500970afc025c0a51b45010606a810e801b1324006cacd001b02bc006c01f001b2b0c006cf91001b016c006c013001b00a4006cf11001b003c006c049001b0114006c037001b011c006c041001b0f0c006c3b5001b0efc006c293001b2b7c006ce87001b0a3c006c04b001b3e04006c017001b148c006cad3001b031c006c04f001b1124006c13d001b2b2c006c059001b285c006cad5001b0b54006c283001b07fc006c18b001b077c006c437001b0034021404f9b16013e1e5804f89b2013e682804f8d36013e67b804f9a1e013e697804f851a013e6cd804f8712013e701804f8456013e72d804f8662013e167804f98be013e27c804f8266013e145804f89ba013e6cb804f8a4a013e154804f8a52013e56a804f9b96013e242804f81b6013e406804f8a5e013e14c804f9b26013e303804f8a6e013e287804f817e013e2c0804f8a5a013e69c804f90ee013e142804f90ea0af2025cad30097004c025cad50097122c025c05b00972034025c607009708ec025c51b09a5010602580418082013e009804f8916013e00f804f9586013e56a804f890a013e299804f89b2013e6e5804f8b5a013e566804f8632013e1eb804f8712013e7c8804f80b6013e701804f8052013e788804f9b16013e115804f801e013e72d804f8092013e022804f806e013e023804f9f02013e133804f802e013e15f804f851e013e682804f875a013e34d804f845e013e687804f9a5e013e126804f851a013e6ce804f9b2e013e29a804f8a4a013e294804f8a5e013e29b804f8b02013e569804f818e013e406804f8c0e013e11d804f817e013e3ca804f9a72013e17c806c80972b54025c05b0097012c027c23b009f181c027c80d15a5012e009804b8916012e00f804b9586012e2d6804b959a012e18c804b89a6012e268804b8ae2012e28885668083007c020cacd0083004401440239a0a008e34d80239a5e008e6c580238432008e06280239a72008e3a5802280532b34014c01f005316b4014cad10053004c014c2350053122c014c04b00532af4014cae700530c04014c38900533e04014cac300533e44014c2bf0053016c014ce030053341c014cf110053362c014c22b0053003c014ce5b00532b74014c04900530114014c0370053011c014c0af00530174014cad30053368c014c0c7005308f4014c02900831184020c4550083017c020c4d100830d5c020cadf00833a1c020cad50083372c020c04f00831214020c79b00832034020c5270083078c020c533008314a4020c86300831474020c4d9008334b4020c7990083010403bccf700ef366c03bca1900ef28e403bca1700ef285403bc09700ef088403bcd0f00ef148403bc38100ef13b403bcacb00ef0a3c03bc36b00ef0efc03bc40700ef102c03bc52f00ef0eb403bc53700ef137403bc21900ef)))) (q (q (q (ReplayFast.packedGroup 6 0x17f4017c333005f1a34017c137005f1114017c4b9005f0254017400386b2000e56b8003807e000e38980039a72000e1d0800380fa000e52b800387d2000e0a3800384a6000e01d80038b52000e56680038732000e1ce800395ba000e02c80038aaa000e788800386c2000e2458003895a000e72d800398be000e16280039b16000e7c880039c06000e7c0800395ce000e15f80038702000e56a80039b96000e1ea80038d52000e0b580038006018e00d806380ea018e03180719a0a01c624480719d0e01c60388ad280c700b4031c4a700c7150c569403f95ae00fe009803f906e00fe418803f80ba2b4a01dc5a90077380c01dc35900772b5c01dc07d00770e8401dc25300772b3401dc48b00773e4401dc2c50077317c01dc39300770e6401dcb2100770d8401dc0230077006401dc03f15a50066565801995be00660498019878600667888019895a00666c58019801a00667c080198b6e00661ab801989a2006625c8019814600660b080198282006618c801983be00663548019886e00661f88019867e006608b801980360066058801983f2006600c803b80c600ee0bd803b831a00ee682803b9a7200ee10e803b839e00ee0ec803b9b9601ea009cad700272b34009c48b002700ec009c5a90027008c009c07f0027004c040cadf01030d5c040c3c301031344040cad501030f24040c1b115cd004e56b80138842004e5668013873a004e56e8013866a004e03f8013942e004e03e80138742004e56a80138902004e0098081887e02062ea80808027004c56b408195ae020656a80818102020e3e080838e2a020e3038083901a2b4a040cad501031e6c569407f80fa01fe1ac807f874201fe56b807f959a01fe1ce807f95ba01fe52a807f863e01fe52c807f8f7201fe3de807f95ce01fe008807f95be01fe210807f81e601fe03f808182a202062ea80818e2a020606f8ad480ff13cc56a407d933201f656e807d873a2b3203dc0d3005901e62bd80798b0201e63518e5280ef2b7403bcae700ef0e2403bc2bf00ef167403bc37300ef1864682406d8d8a2b4a02fc1d30be1008e5698023846a008e568802395ae008e02f8023804601b656a806d839201b6406806d8f36176202fcad700bf08ec02fc60700bf203456a405988a20962011c02315a5013e570804f80fa013e1df8722806f2af401bc8130779008e11d802395ae008e01b802395c2008e6c580238456008e7c080238046013e701804f8696013e02780599a72016602c805f9f22017e02e805f958e017e15f805f95aa017e6e5805f8916017e11a805f890a017e406805f95a2017e682805f8a66017e303805f86c2017e25a805f89b2017e0ae805f959a017e399805f99ee017e62f805f808a017e39e805f9a1e017e015805f89f2017e6cd805f9a5e017e126805f904a017e29a805f9b2e017e6c9805f8a52017e292805f8a1e017e297805f8a5a017e29b805f90ee017e213805f9caa017e2bd805f8492017e036805f87ee017e1df805e80db2b5c036cae100db2b44036c34b00db2b9c036cacd00db0044036cd8b00db136c036c17d02b1017e015805f8a66017e26c805f846a017e682805f95a2017e573805f870e017e01b805f9f02017e264805f9f22017e291805f95c2017e1c4805f9e22017e6c5805f8046017e701805f8aca017e0f7805f9a3e017e016805f855a017e00d805f8a56017e0ef805f888e017e27d805f90e2017e25b805f9ca2017e048858a80bb0bc456a4059847601661838ad4809f08ec027c209009f0814027c04b009f0c1c56a404b95ae012e2b2804b89b6012e3a88158808b191c022c167008b1aa4022c123008b0efc022c3f7008901263718242806f2b5c01bc23b006f00dc024c60700932b54024c80d15a500de56b8037959a00de569803784de00de568803780d200de41b8037949a00de56a8037848600de3cd85d8806b0dac01ac245006b201c1fb4015802a010a014c3cb00531364014ccf70053343c014ce0300531984014c61d00530eb4014c4dd0f4d008e11d802395ae008e0118029805200d6130803590262b52014cad700532af4011cae1004708ec011cad70047008c014c083005301ec014cae70053111c014c029006b1a2c01ac585006b2b3401acae1006b0ed401ac083006b01ec01ac447006b12dc18c402995c200a6041802980f600a65738029888e00a61da8029847600a656b8029804600a60ae8029827e00a60148035958600d61fb8035846a00d625b803595a200d62c280358b1600d616f842280532b5c014c2e7005312dc2c2402395ae008e28f80238a9a008e5738023957a183a00fc1eb0c0d00360068ae08027203c009c77b0c0d00360068ad2801f396c007c291001f1364007c733001f33dc007c485001f00ac007c4dd001f3444007cd2f001f0a34007c24d001f3674007c22b001f1484007c2a9001f14a4007cd97001f13c4007c2a7001f14dc007c581001f036c007cd93001f137c007c29f001f21dc007c427001f0924007c2a5001f14ac007c09f001f21c4007c287001f3944298400d959a0036057800d801a003e62f800f8522003e26c800f803e003e41b800f9586003e7c8800f80b6003e701800f8052003e788800f9b16003e115800f8026003e00780239cb6008e56e8023818e008e0c8802399ee008e56a8023890a) (ReplayFast.packedGroup 6 0x8e40094019872e00662df801980620ec2009c00300270abc009c5af002701f4009c01300332b7c00cc4950033205400cc41f0033286400cc05507d1004e1d080138026006602c801995ba00661ce8acc80272b54009c00300270abc009c5af0027004c00ccad3002f0d6400bc3a1002f01f400bca59002f000c00bc033002f1e6c00bc621002f28b400bc247002f1efc00bc6d1002f075c00bc233002f06b4566401395aa004e0018013855e004e2d780138066004e50a80138916004e07f801386be004e204801385ea004e119801395a6004e26580138f36004e2518013945a004e2ec80138bea004e565801387ea004e346821e800b2b4c002c79b000b075c1f5400395aa000e00b80038026000e69c8003800600165668005872600161cc8005895a0016299800589b2001656b800586b2001603e80058742001612980058916001616780058662001607a80058512001662f80059b16001611580059f22001670180059f02001600280198032007e50c801f942a007e3da801f8702007e0ef801f8d52007e6e5801f8036007e015801f95a6007e6d1801f8a4e007e06c801f896a007e0c8801f901a007e02b801f8a52007e07d801f8e7a007e2ec801f9a5e007e126801f854a007e6cd801f9e22007e253801f9b2e007e412801f8a42007e194801f89e2007e6c9801f8a5e007e142801f8a5a007e26f801f8a6e007e261801f90ee007e295801f80f2007e103801f884e007e438801f9ca2007e100801f85d2007e15f801f8e1e0b0a00ccad700330e8400cca5900332b4c00cc80d00330cac00cc48300331c64303400580fa00161ac80058742001656b800584a6001600b80058026001669c8005800600165668005873a001656e8005873200161c980059f22001670180058032001652a80058ae6001618f800594b20016008800595be001674380059b96001635a80059b1600166828005800a007e360801f86562b4a002cadd000b3c44002cf81000b0afc002c4ad000b14cc002c4d9000b396c002c2cf000b0cc4002c0f5000b317c002cacd000b0a24002c075000b007c002c005006f0dbc01bc06d006f151401bc02b006f3694170401f895a007e0ef801f8d52007e00d802e80332b5c00cc359003301f400cc00300332b3400cc39d00332b7400cc7b50033006400fcabd003f204c00fc111003f0acc1b740199a0a006600f801995ae006603e801986b200661d0801984a600660018019959a00661ce80198916006600b8019943200666e58019851200661c98019873200661c0801983be006600d80198d52006650a80198b26006601180198026006669c8019895a00665908019859e0066198801981ea006662f80199b1600667c880199c0600667c08019806e00663c68019857e00667888019803200ee016803b805e00ee743803b878600ee1ab803b85f20d6a01bcad7006f000c01bcacd006f0e7401bc7b7006f28540b9401f95ae007e03e801f86b2007e1d0801f84a6007e001801f959a007e1ce801f8916007e00b801f9432007e6e5801f8512007e1c9801f8732007e1c0801f83be007e00d801f8d52007e50a801f8b26007e011801f8026007e69c801f895a007e62f801f8662007e167801f9b16007e7c8801f9c06007e7c0801f898e007e30b801f8aca007e203801f95be007e743801f9e22007e00f8037805e00de3c68378805f1324017c523005f14cc017c4d9005f1a6c017c0d9005f343c017cd2f005f0934017cd97005f0904017c0db005f364c017c50f005f14b4017c877005f1cf4017cd9b005f08ac017c525005f0aa4017c529005f0a9c017c537005f01e4017c0f5005f0afc017c2bd005f00b4017c871005f129c017c52b005f0ea4017c4d7005f0a64142401f8aea007e01b801f8f1a134200bcad7002f0d6400bc07d002f0e8400bc003002f2b3400bc39d002f2b7400bcae7002f0c7c00bcabd002f1ed400bc111002f0dbc00bcad5002f204c159401395ae004e05f80138026005e5738017806e2b52009cad500272b5c009c593002702fc009c6bb0027122c009c013002f2b4c00bc05d002f097c00bc4db002f005c00fc4070441004e56b8013817e004e35d80138006004e5668013873a004e56e801395a6004e44680138b96004e4068013803e1ff2001cad50007000c009cd3900271aec009c28315a5003e00d800e80072b5c001c359000701f4001c3a10007094c001c013000716a4001c003005f2b54017cabd005f2b9c017c83d005f00bc01dc40700772b4c01dc08b007709d401dc15907ed00be56b802f86b200be03e802f874200be129802f959a00be1ce802f95ba00be009802f86c200be01d802f8b5200be01f802f828e00be001802f9b9600be56a802f957a00be573802f802200be7c0802f9f2200be15f802f907a00be1cc802f80b200be2aa802f9e2200be256802f964200be62f802f858a00be6c5802f9c0600be00b802f827e00be682802f87aa00be354802f803600be015802f805a00be690802f82fa05ca001c359000700fc001c14700070e84001c07d000700ec001c5a90007008c001cacd00070e74001cadd00070164001c01300070d84001cacb0007122c001c2c500071c4c001c003005f189c017c11100132b54004c16b0013091c004c1e50013075c004c009005f29c4017c7a5005f)) (q (ReplayFast.packedGroup 6 0x663f78019873a1aaa00ac165002b057400ac01500332b0c00ccad300331fe456a40158092005603d8015859e0056198801581ea005662f801595a2005625780158512005606a801582ca00567018015964200560b1801582ae00566c58015845600562d480159f02005611a80159a0e00567c8801580fa005655e8015958e0056788801595ce005608180158c22005615f801586020056622801595a600566d1801595ba005672d80158522005626c80158d36005603f80158b12005605f80159a72005639e80159b360056290801585520056294801595aa00566e58015890a005629780158056005629b8015845e005607d801580f200566978015849a00566cb801589e20056296801590ee00560148015802a00661ab801995be006674380198032020643880818a56020626f80819b26020641280819a52020627c80819a42020668f808187520ada00ac235002b184400acadd002b2b9c00acacb002b057400ac3e1002b16a400ac00d002b134400ac469002b106400ac2eb002b128400ac545002b0e2c00ac7eb002b15c400ac579002b115400ac08f002b005411b402995a200a611a80298c2200a656e80298b5200a61a88029859e00a6198802981ea00a614480299a0e00a61e18029881600a656f80299d0e00a6268802988d200a61758029894200a62a28029837a00a6147802986de00a6676802880ff203456a407d82ca01f60ae807d95a601f63fc8ad480f72b4c03dc05115a9005e34d80178e7a005e6cd80178a42005e29280179b4a005e6cb8017896a005e237801799ee005a03ac36300eb023405b4049809201d6568807584de2b32024c04900eb105c56b404980d201260e5804980b60126522804995aa0126569804980ea012602480b480eb2b4c03acad700eb02d403ac32b00eb203403ac7030c0d01c6701807180b63812011c2ed004500ce0078ad4803f0e0c569400f80e2003e570800f8066003e56b800f817e003e00f800f95a2003e343800f95ba003e0078075809601d63a8807595a601d640680758f3601d602880758c0e01d60f5860c80970cac569401f95c2007e038801f8d76007e025801f959a007e343801f95ba007e569801f803e0caa025c03300972b5c025c07500972b84025c0bf00971aec025c04b00f72b9c03dcacd00f7004403dcadf00f70f4c03dc58f00f701ec03ec07d00ff1efc1d7407d8f362b4a03dc03300f72b5c03dc80d15a501d6019807595ae01d605f80758b4e2b4a025c0330097123456b403395c200ce2da8033809600ce157803280e32b84038c5a900e301c403ac07500f702fc03dc05b00f7169c5694075809601d656b8075855e00ca038c04b00e316b4038cac700e32b5c038c2af0065012e0258071846a2b42025c2390097008c025c5ad00972b5c025c7130097204c025c04b15cd018e15b860c80bb0cec02ec01d0059015e1d484a680ab2b9c02ac59100ab0b2c02ac23700ab111c02ac3bf00ab0c2402ac4e106f9012e011804b8b262b8201fc33d007f0a24222403b95a200ee68282ac806f053401bc14b074500ce0198037959a00de01b803b84d600ee119803b95a600ee568803b8f3600ee12f803b869200ee50a803b865a00ee306803b84d600ee568803b95a600ee12f803b942a00ee509803b942e00ee50c803b848e00ee40f803b807600fe245873e807708cc1fa403795a600de56b8037817e00de0198037888200de3078037958600de24580378c0e00de3cd8037809600de50c803784ea00de18e803783d600de3a8860c806700cc01bc1ad159900ce05f8033806600de5618037957a00de563803795ce00de570803780b600de245803795a600de40680378f3600de5668037809600de3038037821600de50c80378a2e00de13a8037833200de0f5803785de00de18e803784be00de3a880378ec200de35b80378d9600de5688037901600de343803795ba00de259803782e200de0ea803783e600de33581ae806702fc019c05b00670bc45694031824600c6090803186de1ef200fc00f003f09ac56b400f9b16003e50c800f88fa003e05f800f80b6003e701800f9426003e50a800f942e003e570800f9e22003e7c8800f803e003e2d6800f812e003e563800f9472003e524800f957a003e565800f95ce003e15f800f95aa003e6e5800f8916003e1c4800f87f2003e053800f8062003e343800f959a003e569800f830e003e244800f82f6003e025800f901a003e3cd800f95be003e743800f9b46003e05a800f8426003e303800f806a003e022800f89da003e1e9800f85ca003e06e800f98be003e019800f8f6e003e35d800f8ea2003e3b0800f888a003e683800f82b2003e259800f848e003e1fb800f83ba003e0ff800f877e003e1a1800f801e077a019c2e500672b7c019c3d300672b54019c79b00672034019c28300671004019c1eb006700e4019c60d0067017c019c753006709dc3954031957a00c65738031817e00c656880318d7600c65668031802200c656f803187a600c617d8ad2803f02fc00fc3ab15a5005e6878d2e8007000c00bc013002f284c00bcad3002f08e400bc017003f0cac56a40178742005e03e80178006005e00980179426005e16b8017959a005e5698017873a005e56e8017879a005e56f8017855e005e02c8017802e2b52009c0030027) (ReplayFast.packedGroup 6 0x122c006cad1001b0f84006cd8b001b08ac006c5a9001b3e04006c235001b341c006c2cf001b0cc4006c4af001b317c006c0f5001b0064006cabd001b2b1c006cac3001b3c44006cae7001b1324006c611001b3e44006cad3001b368c006cadd001b396c006c523001b0afc006c073001b1364006c69b001b003400ac033002b0e6400ac54b002b34e400ac4ad002b0e0c00ac73d002b00ac00acd9b002b08bc00ac0fb002b148400acd2f002b0aa400ac46f002b14a400acd97002b13c400ac2a7002b14dc00ac079002b2b5400acdcb002b0054014c4c1005313e4014c0c900531eb4014c36f00530b64014c357005305b405540159e22005603880159b1600565688015846a00566838015800e005622a8015894e005623c83b6801b2b44006c019001b2b4c006cabd001b2b1c006cac3001b2b9c006c235001b16a4006c48b001b0c04006c289001b2b2c006c4af001b0cc4006c2cf001b0354006c015001b0f84006c10f001b0e9c006c00d005300a401cc0f7007300e401ec80d15a900e656a803980b600e63038039817e00e6569803995a200e61f080398f3600e643c8039857600e60478039848e00e6031821c80532b4c014cacb0053122c014c5a900530efc014cad500531e6c014c80d00530aec014c08f0053091c014c039005302142a3400d809200362d4800d80320036245800d802a00362cb800d9d0e003656f800d9a0e0036568800d95a60036039800d89b2003634d800d957a00367c0800d958e0036561800d9f22003615f800d9b46003611a800d95ce00361a8800d9e220036144800d9596003603a800d859e0036198800d81ea003662f800d895e003606a800d80b60036038800d87c200366c5800d801a00a641e8029906e00a6172802983d600a60d9802998de00a6014803d877e00f614e803d84c600f61fb803d95aa00f66e5803d89c200f6042803d801e00f6260803d807200f669c803d811200f60fd803d8e7a00f6574803d9a3e00f66cd803d83ea00f627e803d841600f6290803d854e14da014c029007b07ac01ecc6f007b012401ecad1007b006401ecad3007b2af401ecae7007b016c01ec83d007b06cc01ec837007b16a401ec48b007b005401ec597007b3a1c01ecadf007b0e9c01ec0d5007b12bc01ec10f007b341c01ec073007b136401ec69b007b3e0401ecac7007b2b0c01ecf91007b0afc01ec235007b184401ece5b007b2b7401ecda3007b0d4401ecf11007b0a2401ecacb007b01d401ec2cf007b0cc401ec0f5007b317c01ec071007b362c01ec383007b03dc01ec02b007b08bc01ec0fb007b34bc01ec28d007b366c01ec03d00870b7c021ca41008728b4021c45700870dbc021cd3900871874021c0a500871374021c241008733bc021cced00870674021c01b00870684021c0550087014c147403d95a600f6276803d8f362b52014c1eb00532b44014c01900532b4c014cabd00532b9c014c05b005320f4014c1b3005320dc014c5a90053122c014c01500530e9c014c0d5005312bc014c10f00532b1c014cac3005308d4014c28900532b2c014c07500530f84014ca43005300a401ec4d5007b11ec01ec21b007b073401ec4cd007b00f4021c10100870efc021c0f7008717dc021c0cd0ff900f6565803d801a00f63f5803d87f600f6044803d87ee00f6021803d81760182014c049005316a4014c0190053122c014c0150053165c014cadf00532b44014c23500532b1c014c61100532b74014c2cf00530c44014c61d005307ac014cc6f00532b4c014cabd00532b9c014c05b005320f4014c1b300530e9c014c0d5005312bc014c10f0053341c014c07300531364014c69b00533e04014cac300533e44014c2bf00530c04014c28900532b2c014c07500530cc4014c0f50053317c014c3e10053362c014c1bd00531154014cced005333dc014cd0f005334bc014c28d0053366c014c029007b00f4025c4d10097013c025c09d00971284025c50b00970134219403d95a200f6024803d803200f66d1803d9b1600f6683803d95a600f6039803d89b200f634d803d99ee00f6687803d9a5e00f6146803d9b3600f6290803d891600f611a803d958e00f6308803d95ba00f6167803d862200f6521803d83d600f6637803d862e00f6177803d85ca00f641b803d9d0e00f656f803d957a00f67c0803d958600f67c8803d857e00f6788803d866200f607a803d98be00f6038803d85c600f656a803d9b9600f6286803d801e00f63cd803d809600f605a803d8a5e00f60b8803d9a7200f6306803d8a6e00f6236803d823a00f6105803d83460fc2014c5a90053165c014ce8700532b9c014c3a70053396c014cda300532b4c014cf11005301c4014c101005308b4014c3bf005312c4014c3830053162c014c02b00530284014c4dd0053077c014c27d00530294014c04d0053140c014cd390053010c014c03d00530c3c014c0b904290066569801995a2006611a8019809200662458019802a0066257801980b600662d4801995aa00663fc80198f3600661788019901a0066025801985de00660f58019862e006628680198c1a00660eb8019820a006600c80298b2e00a6014805f8e42017e225805f945a017e0d1805f90de0dba014cadf00532b74014c61900530d74014c45f0053282c014ca0500530c94014c05f0b41))) (q (q (ReplayFast.packedGroup 6 0x284c00fcf91003f0afc00fcad5003f121400fcdcb003f000400fc361003f2b2c00fc48b003f008c00fc4f5003f34e400fcf11003f01c400fca17003f285400fcd8b003f286400fcc5f003f2b3400fc2d1003f03fc00fc3f7003f002c00fc3bf003f007c016c05d005b1d8c016cadd005b2b4c016c3e3005b091c00240098066002602480098042002601c8009807a002602d80098562002656a80098002002600c80098c1200261b0800995960026245800980460026570800989ea0026169800982ba00261de80098ef600260168009942e00265098009942a002656f80099432002602080098016002601f8009824e00260948009859e002607580098f4a00260da80098012010e16880438f82010e306804387ee010e381804386d6010e1bf8043812a010e22c8043843a010e166804389ca010e56e80438c4a010e101804393d6010e25e804395a6010e31d87e2807f2b5401fc48b007f2b8401fc4f5007f000c01fc03f00872b74021c4ef00870d74021c867008708b4021c24b008715f40f84041806601060008041803201061b0804195960106245804180460106570804189ea010650b8041942a010650c8041860a01064278041807e010656e804189de010643380418aea1d0201fcad5007f044401fc247000900f656a803d901a2b4a01cc5a915c1008601080398b522b82010c0210073003c56a402d85ca00b63c582c6804334e4010cad300430124010c07100430064010ca1300433e44010c0330043122c010ca1700432854010cf810043009c010cd0500430004010cd8b00432864010cc5f00432b34010c021005b2894016ca2b005b28b4016cae7005b0afc016c4eb005b2b54016cdcb005b2034016c79b005b129c016c247005b2b84016cf11005b14fc016c7fd005b1834016c389005b0114016c1e5005b00b401cc1150721009e013803995aa00e64068ad2804f0004013c019004f2864013cacd004f0ef4013c70f004f00e4013c05b004f122c013c609004f0d84013c15d004f285c013cacb004f2b84013c065004f000c013c5a9004f009c01ecae7007b0fe401ecad5007b2b4c01ec7ab007b11d401ec247007b00f401fc547007f010401fc3bf01ed009e0008027877a009e5698027944a009a01ec719007b0a0c569403994260062019cad50067016c019cad300672034019c1470019006600c803395aa00ce4068ad280330064019c02515a900663de80198f7e006600c8ad2804b1e6c569401980d2006602d80198c1200660f580198002006635680198da21ff2006cad1001b0004006cad7001b09ac56640018092000656a80018032000600680019b1600065688001846a00066838001890a000600780018a66000669c800189b2000634d80018e7a00066cd8001942a000650b800180e200060198001807200066e5800195a600063cd8001807a0006093800183fe00063238001945a000607a80019b46000623a80018576000627680018a420006566800198be000631f8001829a00060a780018c8600060a980018a5e000658380019c8a000629b80019ca6000601f800185ca00060128001877a00063ba8001823600062308001941200060e6800185d60006366800185c600063fe8001838a00060ee800180021042012c2e5004b01c4012cdcb004b362c012c00f004b34e4012cd07004b1214012c533004b1364012c69b004b1cf4012cd9b004b1484012c52f004b14dc012c02b004b08bc012c0fb004b34bc012c46f004b365c012c4f1004b14b4012c877004b109c012c22b004b14d4012c529004b01e4012cf11004b2b84012ca13004b3e44012cf81004b2864012c097004b2af4012cac7004b2b2c012cae7004b0094021c3f90087011c021c241008705a4021c01b07a900fe038803f9b1600fe115803f801e00fe69c803f9a0e00fe242803f8a6600fe26c803f8d3600fe39e803f9b3600fe29a803f8a5200fe290803f8a5e00fe29b803f80f200fe015803f95a200fe50c803f80b600fe569803f9e2200fe509803f9f2200fe50a803f9f0200fe08f803f8c1200fe0d5803f9cb600fe563803f95ce00fe264803f857e00fe244803f818200fe56f803f9d0e00fe064803f80ae086201ec00d007b285c01ec247007b2b4401ec235007b286401ec019007b003c01eca13007b122c01ec039007b372c01ec033007b3c4401ecae1007b01c401eca15007b362c01ecd39007b341c01ec485007b14cc01ec4d9007b1a6c01ec73d007b366c01ec79b007b132c01ec7fd007b151c01ec53f007b183401ec343007b0dac01ec3c3007b0efc01eccf7007b2b7c01ece87007b155401ecd0f007b00fc01ecd2f007b2b2c01ecacd007b317c01ec46f007b019401ec6a9007b13e401ecd97007b368c01ec02b007b209401ec525007b030c01ec4dd007b364c01ec52f007b21dc01ec4df007b14dc01ec427007b1e8401ec871007b394401ec397007b3a0401ec53d007b00f4021cd1f00870874021c219008712ec021c09500870a14021c37f0087130c021ca730087081c021cae700871324021c29b018100f6568803d846a00f6166803d8d1a00f622a803d945600f636681cc80732b4401cc06b15a500ce4068ad2805316a457040198b522b82006cae1001b2b34006c00d00332b5400cc05115a5005648d8058801b0124006c071001b) (ReplayFast.packedGroup 6 0x16005800587f200165668005808a00166e58005802600163cd8005806a00167c880058916001603880058002001625a80059b46001678880059b1600160118005951a001650a8005801e00162ec80059472001669c8005894e001607e8005800a005603b801583ba00560dc801584aa12ca008cad500232b4c008c00100232034008c0030023016c008c60700231e6c008c5d90485002e50c800b95aa002e569800b80a2002e406800b8006002e02d800b8c0e002e0f5800b8002002e195800b8d82002e3cd800b833e1ff2003cac70011000e5708003959a000e024800395aa000e00480039e22000e5ba8003800e000e01280039f22000e7c08003857e000e57380038712000e001800b8796002e26c800b8002002e245800b8032002e420800b9c06002e05f800b9a72002e6c5800b8456002e2d6800b8046002e242800b875a002e117800b8132002e39e800b9b36002e005801180ce00461ae80118e52004634380119a5a004600f80119a0a004601d801188de00460ce80119b96004600b80118a5600466cb801189ba004629a80118a5e0046438801182ea004625d80118a52004629b80118a5a0046142801180f2004643b8011884e004672880118402004610380118986368a005c00700172b9c005c00900170004005c01100172b7c005c48b001716b4005c023001713d4005c01900172b2c005c0bf00170054005c21f0017002c00dc21d0037025400d401580120056003801595ce00565ba801580020056008801595be005672d80159b16005605f80159a72005600180158796005626c8015890a00561d68015845e005604c80158e7a00566cd80159d0e00567888015804a00567c880159f02005615f8015871200562458015908200567018015906600562d680158046005600a801d8c3a00760f3801d95a600766d1801d896a00763cd801d81f6007626e801d8bb20076697801d814a0076682801d8602018a00ac009002b001c00acae7002b000400ac011002b2b7c00acadd002b005400ece87003b122c00ec5ad003b008c00ec4f5003b000c00ec021003b20f400ec40d003b01b400ec01d004f3414013cdcb004f2b74013c127004f0024013cb75004f0004013cc5f004f0054013c485004f3c44013c025004f3e44013cf81004f2b9c013c841004f380c013c0bf004f34e4013c833004f362c013cad3004f00bc013ca1502a90076000801d8e1e11d200dc0210037002400dc83d0037069c00dc00100371e2c00dcadd00371dec00dc1e70037127c00dc3310037103400dc43f00370e6c00dc029097d001e55e800880070024001c003000f2af457340038036000e00c80038722000e00480039066000e013800385a2000e076800395aa000e00e80038002000e00180078916001e01080079596001e05f80078b5a001e011800795a6001e3cd800782b2001e2ec8007822a001e01680078936001e273800786ee001e15b8007800e00ce10f80338fe600ce10e803383ca00ce2a48033812a00ce0ee8033838600ce20c803385c611b2016cad5005b0024016cad3005b11c4016c1e7005b2dd4016c001005b122c016c5ad005b008c016c4f5005b1dec016c78b005b20cc016c4ef005b1344016cadd005b0d5c016c311005b2b7c016c015005b132c016c475005b10fc014c70b0ba9006e00c801b8012006e419801b804e006e168801b8a3e006e56a801b96ea006e000801b8916006e2d6801b8046006e27a801b803600a60018029959600a63bd80298f1600a62b8802987be00a6223802989de00a6268802983fa00a61df802995ba00a62018029959a00a621b802995a600a63cd802988e200a62658029857600a621f802992321a12013c049004f0064013c01b004f2b54013c009004f0004013c48b004f16b4013c023004f13d4013c021004f20cc013c83d004f2b4c013c79b004f009c014c15500530cac014c03100531034014c4cb005329dc0c1402795aa009e0048027804a009e24580278002009e41980278b5a009e50c80279472009e50a80278442009e50b802787f2009e0028027877e009e0ef802783fe091a012cac3001100860048021804200960008025957a0096570802595ce00960088acc80430024010c83d00432b7c010c3ff00431144010c3a500430dac010c04900432b54010c38f00432b84010c0010043122c010c5ad0043008c010c4f5004320cc010c021004b08a4012cad3004b151c012ca1902a9008656980218012008656a8021957a0086573802196ea00860008021891600862d6802180460086570802189ea008641980218f360086516802180a2008656680218506008652580218442008638180218e2a00860bc802184e61f8a00cc0090033099c000400995aa00260048019803200861e18ae0803300cc00cc0210033016c00cc009003300a400cc013003310f400ccae70033008c00cc48f0033009400cc4d100330064013c1b115990096004802586ae2b82009c00100270574009c5970027004c57040219426006200fc453058100260248009804e0026682800980660026000800980320026245800980b600260108009807200260118009807a0026158800995c2002627a800994ae002656a80098012007e012801f803e00b61b8802d890e13b200fcae1003f2b9c00fc389003f3e0400fc019003f)) (q (ReplayFast.packedGroup 4 0xe3df80038f7a000e0c1800383ae000e0f38003848e000e1868003945a000e001801d8e0e002200bcae1002f2b3400bc017003b004400e400b80162b32002c00515a500864cc800c8027114c0094005932a001655d8004800700dc0014001800206b200fc06f00050076000859e80370fcc00140198472000a00bc165000500562d580028027096c0014011855e000a005c26b000500260248a58800f2b54003c003000f2b84003c2af000f001c004c48b01fd001e5698007800e0026001800995c200262d78009855e0026004800b801a002e251800b9596002e3cd800b942a002e245800b8472002e10f800b9096002e1f6800b8bb2002e2fa800b81520ada004c003001305945664007801e2b52002c0490d79000e56b800195c2000600480018002000e55e8ae68003002c000c00900030004001cad500071214001c003000b16b4002cad3000b2034002c79b000b016c002cac3000b181c002c3f9000b2b34002c013000b0114002cc5f000b00ac002c011000b11f4002c005000f11c4003c5f5000f07ac003c283000f3e44003cad3000f000c003c009000f362c003c2e9000f28e4003c17d000f1c2405a40058022001623e800595aa00165698005901a001600180058012001602d80058c0e001662f80058b5a001600380059586) (q (ReplayFast.packedGroup 3 0xc000cae700030004002cb79000b29c4002c00b000b2b44002c005000f1b04003c6d1000f28841f54005800e00163df80058f362b4a000c00300030014000c00900032b74000c00700030054000cacd0003002c000cad100032b84000c35d00030064000c47f0003003c000cacb00030044000c01f0003004c000c01b0003122c000c21f00030004006c0bd001b076c006c233001b2b4c006c79b0be90026001800995ce002600380098042002656980098f3600264118009944a0026004800d83e60aca002c00b000b2b44002cae7000b001c0024003800e000e0068003802e000e119800395a6000e3cd80038062) (ReplayFast.packedGroup 0 0xad50003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000112000000100000020020000000000000650200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000112000000100000020020000000000000650200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000112000000100000020020000000000000650200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 54, 57, 58, 113, 125, 152, 181, 184, 188, 224, 249] 0x200000100000000112000000100000020020000000000000650200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
