import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0xe619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de344678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdb5af24a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1288a0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x87)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe37a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b3364)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1941a825)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x104177) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12781e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10f195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe6dc6250)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xca58d240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd4da2246)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x110197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb035e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe65c5250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1d432863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1181f5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c31827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12689c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629c51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb155b2b4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x129822)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a869) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb2362)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xea1942a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe75c7250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346584d)) (.fork (leaf 0xe619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4688b1)) (.fork (leaf 0x16625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x143856))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12681c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac33863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720d419825) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12789e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c658c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb224a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x6604c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbbd702de)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba354668c5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd259d338)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b124a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a472869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5388)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5b036)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe3dc024e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3946686d)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1298a2)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124818)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x1c629451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6b056)) (.fork (leaf 0x13a2544681d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4778e9)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123816)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c50b44ff857612dc3e9883a810f021c2d28a1c81872884213842f0186115415c44d7916609cc45c44d382da1112266ca270de6132e4e089a884fb286414581f504f912ee041828b01c112de422883f057512d620284af89fa12fa255c501142d110e4618442895324244818a3289370d9c1b482a685070a0c4498443918e0aea220c11b023a0ae221fc9d113821312219c85b10be0aaa212ca17049229d4122441f8122285a141ca1d111e0a0c449441b862610661af835b054d105e1e7841580f203721b1c36506c60a9a1a0c33b06820ae2207cebb1d950c361868d10881b0c346874403861a3432200c30d1a150fe61868d088303060461543f3830230a21f8c181184d0fbe0c08c2487db060461142db85b630721f5c2db18350f8616d8c1887830b6c60b439785b63052182c30518010e4e1828bfe87230c145fe438f860a2fea1c0c30517f10dfe0058bf086f30c745cc4373863a2e5a1b8c31d17290d5e18e8b9286a705fc5bb4315862a2d9a19fc31516c90c5e18b8b5886430c5c5ab430b96920c841858b3a863f0c8459b4301941e0c0217aca0b05e9013e507804e85e30bc43e78a208637217450f431387760ea2188c65b0cba28ca186cd050002341a184ca15022200e408a40898b46022450e43078b7a287a182cbf5058e2fda16dcc11182605be50b816f1445060660f82cf184103f65f08bdf14d22ed2076cbc901da2f2a005c00b17b62f245e5818100160c3c18e8bdb01fa2e245cc8bab00160c740bf8bdb01fa2f745e08bc3176a2e9c5cb833f170d06065ce8a67173d03f65e58bc916fe29645c0400b86a603f418e8b9b061e2e3418d8b7d062a2db40c08305060e0c2418682db00163b247638afc8017002c58542db85b62c62186c31116450c261868b30860f0c245a04305860a2d420c0c31316bd03f618e830f02fe0c5418b8baf17622e745cf8b9917122e2c5bf8b8116f22d9c5ac80fd06160c1c59c8b3b166a2ca40c08b2681fb2d245a18b4501fa0c7a1a9c31d061e05fc5e28bc7176a0cbc5d58b9917160cfe5bb8b6f14a62dc2197cbb5173a29845cf432186422c9415e8b2686430c1c594431f8c72285218ecb8f059a2e42187c17f06362dea0bfc31d063e0c3c185830716962d345a28b3916762cd4594817f164d0c7e18b8b5a863b0c545b4431b86360c5c1898b5c86370c545b5431796a6000c5aa431596c20b145b14313860a0c3c5a7430586120c1459f4309861a0c24597430d86220c34590431186220c4c7638ec515f50c4e0058b0886230b6c58b430f860a0c2c59e430586120c145964309861a0c2458f430d861a0c3c7628ec315f10c3e0058b06861b0b6c58a430b860a0c1c595430586120c1458e430986120c2c7618ec115ed0c2e0058b0486130b6c5894307860a2c6c18383091d7e3af4579430980162c02183c2db161d0c1618283071d823afc57a430780162c0a182cb1105b7283c586400b94162bfa004c009155e002a16bc009155a002a16ac0091556002a169c0091552002a168c009153e002a003c009151e002a002c0051486001a167c0051482001a166c005147e001a001c005147a001a000c0011476000a163c0011472000a162c001146e000a15ec001146a000a15dca11141a28ba15cca0f141628b2155ca0d142228aa153ca0b141e28a2151c98100150a564bf800a85271fa400342918fce001a146c7e5000d0a0e3f0800684eb1f7c00342738fba001a138c7db000d09be3db800284d71a7400342678d36001a132c699000d098e34a800684c31a4c00342598d22001a120c68f000d08f63468006847719e400142398cea000a11ac673000508c63368002844319ac001421b8bae001a10cc5d3000d085e2e78006842b173400342138b92001a108c5c7000d083e2c48002841b161c001420b8b0a000a104c5830005081e2bf800283ef15ec00341df8af2001a0e6c577000d071e2ba8006838715cc00341a78ae2001a0d2c56d000d068e2b58006831715a400341818a7e000a0bfc53d000505f6003853b000905ee0038539000905e60038537000905de0038535000905d60038533000905ce0038531000905c6001852f000105a6001852d00010596001852b0001058e00185290001054e00185270001053600185250001052e00485210015051e004851f0015051628c800882671434004413189520022097c3ef001104b618b800482570c54002412986260012093c311000904261878004820f0c34002410586160012080c309000903fe183800481f30c1400240f185ae0002075c2d30001035e1688000819f0b3c00040cd859a0002064c17f0009030e0bd8004814f05e400240a582ee0012051c175000902860b88004813f0514000409d814e001204dc0a5000902660518004812f02840024095813e0012045c09d000901d604d800480e70264002406d812e0012035c095000901a6036800080cf01ac000406380d20002030c0630009017e030800480bb017c002405b80ba001202cc05b0009015e02c800480ab015c002405380aa001201cc0530009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1304513427f84fe2862321c64314291636162858c8c8f191c50a463d8c7a2852322c645142918fe31f8a148cef1dd450c46418c822852230c76f1431116e3b58a188723002428e431788b6118451840b3872202cc5f48beb17c22f7c07e812317922f3c5dc831706e32e7405f8b9e81670dc45e486930cee02cc18b8bbb17420d5c3178633067e0c8432d831f1666292459a469386e22f2433b8bb517720c5c059cb9d01662e7a348c1e70d1f0acc14045919b9216446e5468d94321db456787708d170f2448383aa8a13142451043ff87fe0a9a08ac1151429152e15e87f10ac6152a344c8db11c228ca343c05f05711a162398a248cb7196c5a3437186e22f4a295c52b1d1d19e62958e8c8cef0dc45ea46338c662dca317c62f1705173e50d803300c20c92174c251049e286c15c82e90b9e0caa33aca1d0f92247c44746739032286a065c0cb03e618b2338c22914e208b2337ca1d07860f2450d866d8f92225a1a1cd75068635da316c2c506be18b2335ca25090611ac1fa84728cd337244648dca8ccf286c19181070649199620c83bf075d198e36f81e30576001415c466199d60adc674465d997a328464c46359aea211c6bb4629874e297c1d84327864e286a29bc0dd14b6036a257c7970ed5128e2fd876a88d7128c511444994360cac5238326872b1284235437f896e18a415d4373918a2304519435390ba21841a4c4af144d0cbe0728a4701c10ade3cd8a19056e285a18eca19051e09e2187c537144d0c160c8827885b7057c14d81b883030e544648a1c82ff112451140ed857a152a074c86710c60aaa068cd75069235da005c65d0cc2060416d8315181e0c141b98353001605fc187831d17e22f7c5f98b9d065e03a45ce8bdf16de0342074cb77171603b45cf8b9d17c22f7c5bf8b8101d218d450a40ed97322e1c5cb8bad178203b45eb435386a62e9c1bf80fd17790dce1bf80fd06e62f045ec800b17e519860ca8c388cbb30ec6244393832a30da18ac3930cba0dc45ec831506e62f0a32ecbef06e22f4c5e48bcb17da2f845358bde86e30c545df8bbd065e0c5e1858ba2862b0c2c1a98ba886170dc432e8661062a0c5c32d830a8cc318cc5ba465d8c5e2e1232dcb430ace2d1231dccf7000e33e229ccd31000a34ca1f2c539142a37f41f28dfe8a7337f429c8dfe892b125431d8a211cc225dc72f44959436397c24a8e608c77397c2428e608a5714ac74584df1d1114ae510852b1d16136c744452b8a56289a31cceab05ae3ab21bcceb300123ad21b9c353175a0de4317830f17110d4e1b986390c660d4a31cc62f170d18ce5b7808516e106566168c2f032a2892318ca1f1a461f5c692423f847e285a061ca2107ea030a134ccad04d232ba317cb7f01262e02316c07b00dd18ae15d82cd057118a63e1881e8c4b246c48a8a328c2f21ac2cb858c852328843e3896104ea0a4441a445f9c86117c72246138d9209040fb82ba8c1728743038aeb1129086e50a8215043618fa303c88d1439090636282410d9118161ac834f057109261248a168bff289424f847489b7136c2fec4df1441130e2618a2684c71e5c31e423d847a098c36344df937e137c51345f1942a190410985ed8c9a0aea2e7ca1b049a093c12982b90696173c51845e983d207ac15345e5818e0eaa2efc77d0f0200d406f45dd944a122c0c6846c8bb7295411545d98312055c0e581be8baf093c0ab822c8bab00d407345d388820ae401880e68ba3139412982288b9f286c23d834d065517360f5806e8b9702c450a45c99442120c1fe84268b8f115422b82b88b8b02d405c82a68b87104c20882a68b8311f42448a308b7f215442b82ba8b7b28743e4890710ca16ee4dd85b88427285432082130c790d061a083248b73223c50e45b592b62882051c23f048a028c2d9c251057116be04180dc8b5b089c527822a890b1214512415982b214322d5ca2108ae056421545a988da28922d3ca2108ae056421645a5859e115c0ac81db0305141e43e85068b471fcc155452b9d123a2c29589c31439166e511849f08e1164646b88d10575163e27683868b1722dc50f458998c631e22c3ccad04aa32ba2c2c93b143d160e49b89008b032ad43234117822e28522bfca25080a15ee24f85708af3225c50e4577944a10142bac4a10ae109e613c8a188ae728942358aa308dd15c62358a248adf084410b86428adb39cc1698e748ad72a1c13c4119823228522b4c2bb0f86225a2a8c3f71441044e50a8a57022515264d58ad913610c1e1d58a9b074d024e04983071429151e6cc8dae8a8b38241688e0a8a773a5429d45438f9228822a0c93b143d14fe20284be8a7b2a7426242d585aa3a7a29dc2d51d3914e649f8a1e8a6f131c54284be8a6b190c559864485e70bcc3e68a208a6717742c645318fa622ea297c3fb144114b626e84c288f30b4c23c44599c861164722447988f2114424b84ac8a573a242778e8a8a5325f42354527907a2adc41d45259436205c57188148a47234c51942d59d320b5474d45198a322852290c7ff100e20da28fc7050e060aaa28dc76f15b21dd228cc63d158a18fa28bc841108628ca289c9d713b628ca287c7d5106514362158a950859142e41a8ae3106514263e489bb12b509ee13d8a1885070a0c50e427784ee2862283c87b0555140616a850e8127) (ReplayFast.packedGroup 6 0x72e0e581cf05711dde04183868eeb286c176849106451dce40788110b691dc6158828f030a0a02277c07709a5137e26f84ef14411dbe14d8151037100ae015819b00491db62f9858c87ab0f5448f8a1c8ed7020c50e476392862514155476192861d763ea86f887a31d7448683d114391d764898a1a8e5b24344838a1b091600d419242f185e21f2c50d4729943a241c2dc472594321a94301845a8e47039452880de8e4304e438fc07f01c11c767128e36880738646fa84028e37373c6f0435786ae36fa38ccda31b7d1c5e6d18db88e2b35ec6c846f59aa2359231dcd511ad518c631d86308cc732cc66446619966333a1f6c3ed1939196e6438c9c8c73321c65143e787ce31e20cac19518a914e661f8c5487f3065462743e1987e313a1abc3570e4a36921abc3570e46364a1abc3570e4235f21abc3570cc2359a1abc53906ae0f841fc8d1a8a7314e46a943578c560d5c38f8ce08c57165438e8cca8b2b15b438d8cb48adb0fb438c8c9e87db0fb438b8c8887db0f9c38a8c7a87cf0e5c1f68c64872f06541cb8c50832b0e040ca8c4086b31c2c1f3406f858a02d403c81ff00dd0d3e1ac884910a20d3c31545338dae076c331451194321a943cb85f70ed50b2643b8595058a1bd42db853280a30b2402842f98a220be2185c30b0e590c861858bcf064218e45f3438186160e042b68bd08a57196c2954495892a1ca23adc65b0e511d6671f8e508eab390472747539c7e393a3a8ce1f1c611d3e70f8e2e8e9337b42a247479b8a37723a2cdc71bb51d0e6e28dda8e8336646d8473f9ae2361a39ecd731b0d1cee6b98d888e7310046ae430d99aa0c3239bccd706191cd66548cbe8e6732ac66047319902324a005c00b18e11cbe0058c6e8e5b2f3c1c0430b8e5a0c2c5d2472d97422eea1bccea306f10fce750837887d73a8c75343939d423a9a059c0b318b10cfe0598c56801702cc0058c5a862b0cfc62140b38e5a0e4c1f983eb01660c54606472d867e311a395c33f18890de6752837885ab3a5c16a452b9d0e14aa394ce850a5519e674186788e4f3a0433c44959cba125232dce5b092918ce72b865a8c5f395431945459bf618ba206cdf908190f966fb854507ca380a2a2c5451c1d1c966c787239af21c866b186618a72353a200cd2108010fc668f83f087df34741f746319a320f8229cc3f90cc214e468b86311a4d14e629c8d348cc334fc6a0430d99ce0c321e0cce507810e3e671838e8c77337c1ab43f98e3e0fe431d8cdd0cc233b231dc63b19f51c7e663871d99621c6e64d8719990a1c5e63b871598c20fb66268397832a30f21c0cbe50641065631c819507da0e5c6038be3070106560ca8c308c732f342b6cba1176d0c7e59a831e881f2ccc18f4379881e0de431c8eb086f30de475c440f881e15b431c8eae8adb0de475b44958ada39c424a8e668adb15b473d465b8cb639bc24a8e648cb715b473c46338c6639b424a8e628c6715b473b462f8c5e0f94703462f8a8a384a206c40d07ca3812206c5451c21100e20183e51c01100e2a28e0c8803100420186311a5d100e29c8d3c880334fc6a443f187e210043188d2c880314e469d43f19a7e351a1f7c3ef07e218c469543f18a7234e21f7cd3f1a890f861f083ef0c6234a21f7c5391a6d0f8669f8d42861b0c341f0866119e90f8631d8d02878310341e0866119e50f0631d8d00871f100c1c7866119e10e3e31d8cfe86af10041ab866119dd0d5e31d8cfc867f0cfc1f880b318160f8219fc19518690c8619083ef07820e3c6044321832a30ca18fc3570c5e18cc19f8321063e196a205c40b14451c4e734846b1cd51bce4a2867f0de619ea386cdf3078a37c2385c93d143d1c2627e8a228147028c50b45cd858a02442e647019432064418e466f877e19ba37fc3bf143a26ec3374617858a01dc03744a394321e5c25140ab858a02ac048806e8bb70b1430b451d849e055c2ed85d689a70b142e641599442115c0ac44b5925e24f449d85cb075d129651189e109a6285a215ca27137a250c4d4412b896a289a004c4a500120f7428e41079442041c095842a8dfb06ec53681bc898b131451341138226045a2b7c56f1429135e26b8a1e8a1b1434510451b8a362862054c2cd01511bee2628a26897f12fc51344c7898e289a222c4451445001e00387ae870f0e1c50e46f980021ee2169c2d313091bde4ae8a208a2b0b5c28a46e98ee22862373c76d14311b9644a8a1c8dc722f450f46d19122287216cc00105b11b3e4498a1c8afb000c2be46cd85a22502365c81f14351b0e40e8a1a884f109c5104149858e05221c4c38914390e361c68a1c87170e2c50e46c1858a01ba191c3231435009615e80248633001418c442f885e288235bc42b144110a62148a20885b10b45104447888e288a227c44f144511362268a228897112c5114183859e060a256c2d309590196001806488e711cc512446d88da2892238c471144911be2378a248cf70b1c33d42438486285a122c245142d0b2e00382ca848f091c50b432b8656286a194c32914350c961928a1a8d6b11d451246b392be2882358c96114411abe40b8a1a8d5b0b5c4ff46ab9036286a354c8b9143d1a864d58a268d3f26bc513469d934e289a34dc77314311a664ac8a208d2f26c45134695935a289a349c9a9144d04460888a148983))) (q (ReplayFast.packedGroup 6 0xd0450d49778062239a4b8ca17048e295c121496982a2258614d822492bf286c1e787b892bb00c415c495b9446250450b49599ac235fc6c086351a9a1bd24abc3bf06c20ea24aac6cb038e0a3415d45f58bea17f24a9ca271052287c437869492a3037404580de83c7286405e888c83b7317462f81db03c60ae22f6c64b0bd9253e50d82ed09020c8a052c1b9014a06ea053c225014e08a24a6c5650c811e0608f812114610d8e513836308261e042e14363944e137437d84c703f20d8a3c0c3630f01252e07e838111562f224a4c4d909cd224e20c8806912313741c34827859e0aea3cac7630f29205e50e89c111251fce50e88910da11d2650c85ef13f21a32395c5e10ced1c4e38987f28a571c4c295470d8e1a1d22201c8270e1a100a317c7130c5d0f9638683e48c63205c395459588a618c21f7c45307dd0c7e40b831f0b2a333a1f8c45307e11ce62298738862b205c18a4195863e205c0ca40b3902e02ca1f6c817063e0fb22b6c817063e15b21fcc31f102e0fe2315c817063e18aa1f3c817063e0f9a1cbc817063e0e5a1c0c817063e0e0207ec817063e03f2398c00b0e610d5e40b8453063e0d5a3adc7130eb5125638984948c671c4c3194751904e1d423a7c8270e9d1036386840c8a8b1c346f785448723209c70d42f3904e3872178c2f105e62872161c503093a0f8c1618390928f047401780e4928305ac0a4493f94420ae42e382eb085101660dc8059037d12be2578a18927b288c0b6824692730fd45114935832228920cfc19d033e0a9a498c587197524b61478191037124ae0718a4501c1249e3688adb0d9d2496434886b0555248e50a80b10229248608482b8869f35d41a78d7692332f843298bde922f390c4568e449227122c0c8890d88da2a9423749098536037247fc7f911fb24bc480408985e20e1404485b891e3020c04285b891cf037c52780e290af215c50f48e3944a122c0c4847091bf01f4128822c91ab00d41e785ae881f13b420748d39432118434d85f70a3d0d0e1a18d691a963552467c70b076120ae3f687f105551cbe2348a22867f28844dd87c10b69002e40b872f0016074c625400b867e002a413ca251c2a102c70b48179806057c60247138e262892229c453143a205c4158a1a8e1b1c344138a1a8fb71f6c50e48cb815e063c44d48bf832222f624f8476817302e414788bb8052037245cc49f088922de0148483116b05740dc48b3817a201a01fc03f004e0092456c97112de0aea2fcc5f90abe03b2455cbe102462f7a454c3bf0765229e2fa85f90555226e0248897805200920d2c1a5039a18fa0a1c3cb0286038244ac643034618f2328c64f0ca228ca449ca1d05e216842dc4891957615e22f8ca150576156c2f8403d804e00f4012488f894211da242c977090a288232bc02d0049096612c86c68cab195c32a8a3290470c84411488d94320a3c0c8827a911728940c88889890611b2443c0c9057122062358836868b0d1415c44e789fa1322038c08d00e1103e041884c8643085c108863e8617139c28a40fd861603f4190431f881e00dc18f487f9aaa35a243ece4312e2391202bc0e100ae03720e9cc5d03a6317a3d9c2b9039600bc3d94863944605fc54b844c90af231c2d886a890ab389c71c485380fa171a17bca1d05e2282c17b484f98ba1b7c62f484d82ba0892425c4d90991210e0ae842c843315e410c85b883ff1ef437c41fd83fa07fc153484183e207cc153483d811e02a241cc83715c220e2417c55b106d20b662e86d718bd20ae68982f31a2920a62828a22904f37c41ea8df288a7344c1788d1488a3114c22848258aca2852411c21b0d9d021e04385a101b920865f08bdf103f04e409f82b8903b19ec155481b9b82375a038c0710d8120666eb8de8902f344c1778d14902b024c31f4811893e1ad2025c04b0f0d04c60988a30901f12dc15d87d31079201e1df83a8900b0f7c314418183020ae23f9c75b0c660b5439383930a760fca228c45114611fae6458ca08f1f1e3c51246738ce62b6c35547e98b3216323f3c709142d1f962cf88988fc71f4c15d46e3943e110c15d87d30dc51f8605e83bf07591f7e2da82650d611f762a680ec8c8f191c5608640838f1abc0e386ca8ad3287414184430b3e15a23edc44305761f0c37245a9944a064451284830b511f6650a864b0b62190a3e8c4dd09811f3e50e87c9139e16e22fec5b70b1913c627885fc8f9b213c4268a328f9728744e786748f7702dc05d82a685df0bc41778a1c8f73286c245803506451ede1218a7304891ed615587a901d91ece0dd8a6f03811ec60c485748f5f11ac24f88328283050c0a08a308f5b1a9c0c8845a89b726ec51384db03da130a3d5c48b02ba1eac0c981b88f57122c0ae82e30f4a06e22a7c54f01d91ea635286a305551e9e353846c8f4b063415347a385620a023d0c833106e09c4309479f805216ba3c1c0b70f050ca61928a9306511e7650e8599139e1e6e50e87c90e511e563df86f886ff0dfc50d4771817a1dc23c9c28b017a079c140479188160fd42028a21137a1a4a0e7c1cf00661bf226fc4dd09be1a4a3c7c46d14fa1ad21ffc3fd07fd16be14d85ae8f130b8416c4787805202ec0c380248f03289c26e81fb0985105e3c0877d016e105a3c2c20504060a9a3c1c29b00ee03723bdc2e505b1) (q (ReplayFast.packedGroup 6 0xaac43686f8849316cc124438186e20e044a54aa9991a328452c4aa390b2287a550c3e51ad92a7e50e891d0b42181a421ca210906210a48cc3bf01620eb21c0c38101fa24645e54a9d943a0eac1d3891f10f215e22d4ca2507f616a254dca1d120e15e254cc48b08dd2a5e3c081410c812a5604280830da12256221889d114a22520afc15f02ba16d21ecc3d907720eaa549c193031a126a548ca27080a267a182ca19051228640fa8304951f00bc02981b6951b047453d4a8b94321df43464a8794321bbc34646059aea18146bb4a85871e32dc6664a8391ce03941e888f084ff079c13f4a81943a1684363438f88a60e3a2cac4530b290f0622983c08e6f114c39b430d88a60c32363ca1d138216e2130c2610d8d178e2f189111201220624f888094ff0314023802494fb24dc3d04a7b805e1c8a53bca190d46128a539ca27138221743504573894e15ca265ca2710ca132a535c15d0512210403d822494d300d44964a678cd236d2531c4ed04492986233872f0571102e2058a2494bf2894245819108d927b63fc89ec94bb15943cb824094b735d44288d7694b3161c65b4a57944a122c3d342e98e5e0ba252ac4d50a2912363fc856310651216246848514350d1600b8011093503466ba8d7701a20d12408ca25102229e42bf47db82ee05ec3ed4a5390ae1b8a141c28314390ba623382e894a301f4073459d8b6e18f2141c59d0505274603e89d0945328744618a28917322e4511425384a609345184073811e01ca527ca17049e059c4b84a4d8ef21e2c34d45bf9aea16fc6bb445399b60a7c66c40b388a602cc2f58c52816702cc63545eb98ba317c53f8c4a8a9f17ac2a74a4b86ba201a524c9350f4e2862523c289018e06443484a4389e226ec1c44a418cb2197c15d4a3f817a0c1a4a0c1e90812250251ec0830536089451dca81044528e615b828103ce285a4c1c3b3078e0ee4518410181f204041c5412d825a049c1c546f1920e0f444c18109070d105615387bb08290bee17d82d88a7f1bbc3788a17144e13f41ae853e90231014408489b8326226a359c3cf006a14da054ca210dee2b7435940978be617dc155408b8e1624bc1d8406b8116025c03580a8946f370471d8dd713f6264251acc3b0a72319c63481d318960f822b5ca19017a0a3c13dca190ad609ea517c6cf124e0f161e28a1a8f47079c3d148cd9ba637543348db50e2d148e4668522945b24cc38583aa8faf1f5c50f4a2b8106089243cc879143d28a63e387f284f3286414580bd04f10e3650e838b14aa0e32509c4eb0a291cce3998ca51931284651089bd0b691d46483886512011d3e14581f505011c3627889bb133d0bce38682f28a8b151417943ef8a8a1d3a1c7c38f07dd114e0598c6c85e70bcc3a8440185e638b21c8c3911b9e379a1f8c3f108a610046af4a0f87e2356a1f2c3f11ab10e461f28390881b37ac20645058a0a285a3f4c1650fd120f6010883c8f2b05a43ca4a0d851602f40cc87a2940324745004777943a13b43bb495389fa254a4beca270dde10aa395ca190f2e1caa49eca17105224f244dc0ad113524e6512897d12721ad2489c9131449193e2f0878d0c9e19023d8c7b114491d8643a876093c31bb42cc876c88eb11ac23a44bb877e12ea438c04713c117d643885f4904f21243028851104d25fe7218e4508be25fa13bc2771431249e4938a1c8ce719cc50d43298652286a17ac2ef05e914e631885389417285404781149413270434a4a07880e10241534a058dde1a4a501ca270b861302500c5a114010fa64dd8a2680a301441f44a018f92273c44c49ff8f92286a4fec48108d927ee6f4840c93e715943624493892614524f6c5630f4127ae42e8a2693d302f407349e7817a0382024c049022d27961ef83b293c71c343a749e1815a061c44b49df805203924eec39707ce16240e98c4a87370e6c50f8669143901ce50a8115149a0462035c06b00e608a24ecc07d065d27566e989d3872237941f247b792ce391204ec7b7142d025e04b809d0451022e045809904512746010801f003216cc41e439b9b920e6c6e549cb8042007c41049c78bda192240cc8190819270e31a8a1a8e3735d454c8d7688071c6c20149bf90e6287a4dcca25091626e22d1c7f50b4526e63538470936f24dc4d8c565106d26be50a89370c791fa621987e8935b114409b813d0b8d04a609482b8812b089404a822a9357328465b49a989da020c117494b976a252a41ec441107916ce12785b2934f00d414d80da93470d7426e84c8888b1114082844c8f3f0efc05d879e933f289c27e81ed098921b643688710555267650c89f90556147c300845a8187288427682eb01850c5e08f8121062e110213bc27f14ba09da4cdc1e70ba114d629a8a1493330b84196497f88ca28c2280c28f03750c9e50d832715220c920f0c97f0a0100c601884811435016e02d805f01b507760ee81e11461173e33385cf0571264e6eb8e4b1bd238ec206899185e638aa4bac18d13011ab63bf89750d59263604185bc8b3b167415d498b94461284222498994461284226446788ce288a4c3c6030c020aaa4c2c083010a1ca24c1c3d1120e0e22178c08501c50bbe17782f1143500c60188a1a8087010c089498189162602174c8ad00060ae2018c32900620ba24c0c035037125fe4648a1e8683) (ReplayFast.packedGroup 6 0x317c41681db179614cc0028565127616c42f08797138d14b61ae852c967b2cf46d34b67806a0f0c06e4b6589ba020c1144b63899e1e023e5c70d0b711c8e07280df0e4602143e54b61879624aa598cc83191618e45984b5f9b86375a5aec98716a1267e1fb84d9133d2d6e3008b5096b30efc33a4abd824a1142372c90715362af43724351853211421a5c25306a20d2a134c17902e60a0a12fccad195e09a412f4b27964e3172174ce4305d23912535cc5d0dae317a532c015001a29aa39bca1903ea09e21f8c73707e10c3618683f08e731cdc39c43eb861a1ce216ac2d507d50e4e16a83928e6329943984b5794ca36b2544ca651b5502ce0598a888783334c1e04a7f98d229fa54ec3071539229e3f788a68bab0a7c2ea4b17962e2872569cad314312c365868a1c8ebb216c3ae4b019602289a55ac20115692ac6017813f01c91f6e0be87da8a87122c50d84850906150c29247e9829a1fa241ec01f1079030e010801d01851e560b18794911f0fd40c48483111d28360f38a0c8c87190c50e4aa995622882327c64f1429013e2b3804e86031f5c18046639552285a2cac6630b292d563bc851696a7084c25b4b51920e23f2491ca150f02248a021ca15023a010a5a7c5570fb92d3603b80aa96732f845ef8b39104117c66eb8db31b81173603d85cc830f061c2f84b4b84a6089a5a4ccb70cc120666e18818824b049450a4aa999322aa21a5c34b0b652d1e6d98dbc871f0d74189431f863e0e3a13fca19051209fa5a2c3bf08320ea2583cb070fb5213626c884c9687162431c4b41925e1232331c3ed0b0e198a59fc55f0d89291652088e6837b06fc52281bc946b28d453f4af59b022bd22efc0350bbe037c147869a967b355459a4a6f87860cb2217c4b7136d10a6510842f14de10a2268c48f09a20f1c1528514967727045134a5b94b6165259cc0051481044615f811094b3296450b4b37880238ea142c2850501296e33c866293bb35d46bb8a5b13b9256657a871b12b10c7650c80bd06392cd66b48b24966702fc05e845a9663285c2c38cb6914f24dc4538750837300d40dc4b2f827626b2596c457062e214a595ccd107812ca67218a611c8908ae0ae822a887b319c53f4437887a10dc5384b278a66317a592cd7f15e9140601a850080b7016c15c434b8696094a591c31501662a24648893094db07e40fd82a6855b0ab416547139b061d0c53289e31b561d4c6e08712844f089c53682289643162464641c182a2070258fc79713e519e62c4865a8a7719e429d4b1d9aae35a258dcdbd163335fc57a8da6962f26ec56a499398ba317c0ed82cd0dad1c4e4c98712962b36f44ea4b13937626ca588cccd071d2c3e2c48c8d1941295614e8a548c5718ac2ca485391ce00bc429892a961b1f244dd82189617390c11d8e44808f0a4c2bc402b808e02b40154561812e0aac2b080ec8d230a841eb8a54815f02bc145869096130aac4f0c5b713c12b4e3cb84af15a611820b0c16114412c1e55e8568960b0f1c28a4b03878e28c2580c4f5099e1bea38ac6f50e292bfe463892695fb286c1e1832284cf099c5104a05944e2704502425d995a09746574afb90921f4c41a4af9811e0ae23e6cd750f9a35da538ca711441294e50f893b14a5181e3e48606876f0f6c1db83aa95ef0aa4140475d8f821d72321c5a10c85155632b80251436155448e87c90d5d1db62cb85b70ed92b5e61d837095ab1f242dc46d78dae1b7c15d494182a22502568c7c10ec120a641484fd0d2d1f4650a87970265068e0d181cd0d911d06513835d0fa1060e0b3818284cf05743a0425984ce096235bc85d143d009e01386b693bb212415d47278e4e14ea3a0c4f11376109a1b8cad106e22772389cad70e251c5656a8714863f0dc4568831e8e632b543a0454795aa151a0cac37103290fb61b88ad107d915b61b88ad10ad90fe61b883f88c570dc4568862a87cf0dc456883e6872f0dc41cb40fd86e203f22c4cad10b11114e568873080172b440058c8119290d5e56a8ad106e2114c1ab42d595ae0b5229dcad70a752bd656a8d9495132b4463f4a7f95a231f2532cad51b2d190e48e87ce8b03160432146b780760092263ca27098e2a2426043b1875229941d845f1805a29fa0b0c15d09b2109a092c2af024a282a0a4c161029104ce50a85e112761f642f841318d6e04c421381330d6d2bce50d83c30f711dc60fe8770915b161c64b423b94c20b344564231846208ec2da4aef9376020c50e4aeb94c2111a508c67f14212ba62b282130f41097e12f8a308cc319841c74a63944e26f450241b9892206e20aac15514c52b9650a8937129904a604d805f025129f61098a7c95c71f2454d4adf944e21945044add82ba298a56dc71b1ac12b5e5118e910a0a3a4a56acd8b15aa362c50f88611b192b5650e83611b191976653865c84bb097450b4ad198e607bc63a4931942e3264652893083df07bc50b4acf817a0f0c1d4403380660c92538c42f14e21ada566c5b30ce12b1e1ea8a1a958b1e5c4694ac380660d02560c9911c751fe63fb87f905552afe25485788f4b064c3d24ab98a3a2ae255dc6630b292ae62d982b9010208b2115c4d904552ad61598191051e02bc1404ab382ba2aba558c3fb09b2210a557c29b11bd2ab61ef80b107552aae1ef80b1075d252e242846e8df3)))) (q (q (ReplayFast.packedGroup 6 0xf842c48b31190615b418f88ad0cc12dd624588be96e3120c45f4b67944e26ec5b34b518fde2d425b5c5a30bc511fe537806a841311fc150820892c305744b04b678ec61a4a5a9c859143d24f60568024883f1a4c34b81ef127908fe20f823e9637147c3494b0985362d9a04ec5470e850236046809c960b06240e581c895cf226c1534ae18f760ea24e2c859138a23145714adf938215a2564c2fd05712a962f08bb48997289c37789f9099501ae2d9806b05712a7e3228ac90c7d2626511816d131128262fd89330a07168c3a843af944e1bbc504430393a62c6c6e942f786060bda160c7bb075d002628182c100111f9642c87e4886710cc5844a8183362a023dbc1d3087918ce72986328c2f1edc72141fb83f6185a54cc07d01c90c0e17c830287bb0f741d5406b80fa01aa09ec1090b65019609e8064952f062454c49ab82da08fa348cc8b13562c42243c4870d2101ce50a811b00e529be1278a6e9503065c1534a6f82b616b24ffc85d143d268e65b83c0925b08842da48bb87ca2dc245ac65301cd209601a83c301bd205651389f915bd11ae2358a248edb006c3b647b395ce2a7a3b6c019003a1eca36ecd830e611b0e31a8d4c8d5f1f240b0458b89060a242c5469993fe1aba33dc29b130116fe6b086350e29162e0ae81be8a430f0c1d844e987720f6c1d6427584ea1bda068c0d1059a16fa228c3b908a10de6241815d12590a0e1bc8282887710645b5443188861b741b943798f861fca133c9bb04cd0d6614d88b4860b0ff423642d5904a26ba135c48302ba13b42184259923a2a02125c9ef0efe1a6a104c4e91609078616a837883bb1aa4570858a831727e42c140f396ea2862077ca150f2e1fbc50a85fb126e26dc2b28b528157001c51083fb09060582003ca25000e1284511408b908a20e40c586c2800f28940038aa51445021e0f689a2800f001c5114051939e2bfa027c7810e4500e62458050800f289450b800716ba287c33d87c90e1a00e4463866f009e0d7452583b1011602fc50a87970409013e46389270fe6021410b821105362504027836709361eec45d404f87620ea404580bf0a6900e6512849f000e285c5ae8a1f0cf611ac01c83bf06ba292c1d8808b016e02fc50a87970aca142c31e87d50b6e075c5bf8b7d058e20aa01cca25093e001c50b870d093a125c5ae8a1f0cf61f2423580ab15260d9c01c8085053607b44a0849b0f7600a444b81dd112e00a40f6829b0e1a13f424e8497093e2d7423586430b32021c391804f07720f1c3378a1504a6155407980ef0f02092c21d81e083bb07742b380850f2e24ec2858209021a03dc34580e50af2185430488a30c91082649d850b0faa1f4c3cb81d714ba1b2415d813308da070c06e891f0a85077650a81dd01ea04842aa83ab044e0f1c12942058aca084a0eec08501ce039448f825883af1e5c35187a9012e1672028c03514dd013e3cb893b0aca07740eb850b0fda1f4c23687a90a86297434c86c880730d9c549870d0f9219d42dc891d0536250424d87bb0052225c1d580df01ea04bc01c804f00a20d620eec7c90f2e24ec2b289e103ae14843f6882b08da1ea433f848304d61b120ebc93b0aca2df44f083050a1502ae512849f000e285c38684fd093a125c5ae8a1f0cf611ac314829b03da0c3c4a084e709aa133c102808503ae0214314870b16ba1e5c2b280ab0a160b14104876d0be616dc3eb8a970c7a0b6405889df054d075e50a80b107622d342aa83db123e19bc1298a31119220f415782cb03ba075c15c82fb054e064c014846d01ca187c2a142058cea0ec41d48a15016e02fc5bf87050bf902ae314870b16ba1e5c2b2850b0fae1f4c3ea82d90f522df452e86c910560aec0e682c716fe1eec10280ab102a1b025bfc6290e161e5c2b2850b0fae1f4c3ea82d90f521eec1538a5d0d920ea40c982bb123e11b40e1854296fb1e5c49d85650f41153e2b1854e96c71e94236469983860aea135c2390b69098634c826b04c12bfe2cf8afe8437086c190892692ab08644aa85788b27231c2c989268b0717ec2c142b19ba61032003ca25000e1284511427f94320ac413f4a7d942a1e5c49b8a7c93cb02c44f24b3f8f2e2cfa5aeca19032215aa4fbca0f1ad9207601786fc800f001c511441383da104c2e1849b1699130610280aa860b1f543d440078cf6289450b8007143d096630f8304800f241c24f87ef04b225040f6829b09fa2a943e4846b125e1c344d18985000e086436984c1097e0e841d288bb093513063f787c913f21d845ad87a916ba1c0c4a28683098103ce014802501e61c8a3f2c8c70fc91b4e25b880f0aba20e230eca1903221cda308c7a91039155626a8b62860b150c2364259943202f4182400783da241c3e4846b154a13f44a0870d13462b8c3cd8219143e1fbc2f789070f922d4446289f913ee27c425f849b15260e9423684850916150c365855512aa184430e85170ace1b4c3c58259000d25060c689408cf728945794203840604aa260c67d0cf50fce27889bb09810e4e1c983f296f7159c44b474994321bbc3be874896f3165c2dc4b7783460aea553cbe114822f7a36ac6d30daa28ca296c741154e14b25bac0fd07022f2c5da872b8efa1caa5b9c0fd07c12dc66b68b6f9b062a225b6cdb30e2d2dae1dd83b096d3126c1a449c798ba) (q (ReplayFast.packedGroup 6 0x20ca5f0c46b13e5143e49d850f086525ae6528cba92cb25944b58a32966b358431a8b3497bf317462f86db0dc228ca1c5c3d1071518ae64185870c552f76488890b14361e2450e4bd997b228925edc4f115de0e1a5ecc4a7152d2e16049826296d3289424f8570827f04fc06d44bf944e13f425f4a7d96d2289a4feca2713f221bc5c246478c8e28520dcc15d03711dd62b28a7c8bfb21dc2fe4463827201fc06d445d94360f3c01a8774812b02540df414f93fa28920a4c14f02910c5e18b845d08c61e025bbca5d16ed2f5e50a87970bf60b525eac4f110852f4e155882b0a9d1d2e62f8c5d195a32bc12e874b0a65077e109864103be0aea5c2c7911445128e50c8a570945284e1fa86848b37102c2cd428d943628644fc81ef0bf61e5c1468a22805b286c0168b850b9e06ea1e9c3d31425195e0c9865697a328542fd8937042519ae51281910cd52f3e1778af2979b11ac3eb833492af21744ab8a1c8b5b07b42d64ba587c61e02194c9510d0e0ca237cc2ab0faa1be20eec1dd143d16462c8800303011ac635884851749178e49b87ef0bc511ce242846b08e52f1e50b8bc70bf6291c50a4bc7978e288c05f879f1282224a5e3c5e1148e28525cdc083173521a6513886916cd24b6513885d16cd0bae1df8b9482b30564175479d847224b2256c4830f3903fe07f84ac978b289c4328b66908b286c24580350ccd20be422882e9787286c4838698978324ec2934bbf8da21fcc04280dc897702f425d4bbd8126090a0ffc82b03fd2eee05888e696db2db46ea430183de1bbc20742f7819a0bdc18042eb94420ae42e382ea8d5f0bbc3574bb9944a10242b84bb786ba2dfa136c29f04da146a5d9c937123d2e9e510848302b12e562208b950571103e14d840e945f079c14588de8a0b14145114323945e0bbc1914b85805a02925adca1d02e605e4221885d0da12d460bd817911562a9c50a4b4d8b0e285a597c40514451ed6155855f0f690cd638583350a150db60598c3b06290d4650e8a1f10c20db2132c45706a1071e0e3826486e70dcc50e408d802a0232141ca1d123a0a0a4a4c85f16b521260f689488cc7101442443e787ce198a0ebc1d71429022e0458a1a885324bc2144b1b89062e12471c8e314492bfe42c8b508a9f1a942a7472b8e56286254bca97144914b62968a268407080c51345938b262872571caff1439092e1258a1884b3096450e405180a22872182c305144909a60bd82688a7b2b8c50e44bf944e14f425f469f944e1a7c57686928a931524513436586ca2e9a185c2a5061527164e28a1c953f2a7c50a4add83d62d324cfc99f144d278642f89e0830306046e44ac5803a00640ed4a758046007c0ed4887806a1dba372c03701b919ae3358a22885b1b9450e41bf885a221c0df45a7859e05642d382bb09e20862526ca4d1431265e512857114f21ad22ddc2ef05c216ec50e440d881a374c6ea86691b3e1c5a2bdca250d26288c205857a8aeb28943498a23081615d2255c1ef0956265c25f471f859e1642053c0a714391a0e58d8a26814f13740f68a1d01060e1c1c480a7021201aa33ecac514311846341867d0c21172651084ed14420b942e4444f9446113c53a844a86a31154220871f054a0d42509c489142515f6422857c88531c2c49d85cb07590bae175842894f705742768a3b15b909ae1fa82b90b8e0bac135484989fa021a0c0cdcb07360602195c7d30a1620d4424832a84c728542af85f704c5221e02c8886935b287417687768d1f03d407341fd83fa1a3a09ac9ad165e04d42e3471f94f61c7c2e341ab835a06ac06e4b7187ea2dc216ec2dd05f52ec651287a517412aae1df8aaa975f07bc37785d7142d2eb601a8a1a975718f409186488a03122c28042498492285a5d4c763144d1a8637789bd0d412e064dd8b80974f01e4260428d944a122c3d6890c84e709cc1468834810302041134ba5831211ba5d1c4f109ba1a7a5d0ca25090a11b2545ca190bc22a2a5cfc1910d4e2862524ca4908d910be3f7842e973b125c24e878094570a2c26e81f514552e6e0fa84dd014d198e3318b10973324bc50f4b97925e143a4c7c2e706590d564c784a2869b242c044434b849e09441a5834d06aa0ae2561ca1b0916006400d8ac2972728645c984a2903b207415c4b9580fe24aa5c9c6a708e12e464de8763136520f603c892a84b720f412b825b14612e3e37782ab0ec619fc3084b8d94321ea42514abf853600bc29b49098bde02fc484437386e62afa373c9870dcd2e2e0bf816f0c21238e25088e297130a6c2d9806b02ae16b22e4ca2102ba172248fc7ef0ea11ace14f877d0d650c2e1e9830a837b120c0ae81cb031206f21e2c91f0789060e2e382b90b66060a331c3810c62314c21e8662970f102420387ba970b122c242850914352e0e27188429703289c4fc88650d252dfe1df89e496fb1a9c2b8478d8f1a146a108c211042a249a3aec47d08dd0dfe415875c811b285c2f485b3011909962da86b104ca0dfa598c7b11445044650a80910221253e03b8960916f28545e588ab07f1219e51083f50b8e210a3ceca2507ea128423945bf9a9616fa123ca1d10ce1e720b5ca17054e17a40b58246915b286c1dd894e891f0a6c45b430b891e0c2a330c85d143d1626041829b0d6515b63fb8986863f0e043188c53087a) (ReplayFast.packedGroup 6 0xa6c5fa8a3501fa0e040798bcb17922ed45cf87491302087c5f94bf598760c540598bf719862cc41868b2b17e92fbe3998bee97f70c345fa8b2a97e30a3c5f84bf996560c325fbc91314452fbe5f7830c97eb32444984b6d98760c540598a1716da0fac39c89311986289461d83150166324451a80fd179206440574bf3878602c407380fb15952f9e50b8c990b0e1cd25f2c0fd0c612f3e6488c8d0cb92ece50b8c990b0e25aa03fc11b00fe039a5b6cc99142e002c2c387349663002c6488732832b28545e588ab03292b8651183f515c12bd642e8a1e95ab1a8c25745bf8b7e286a298c531143d17361af85cc958f0cbc56380e0822328541ef811088df122c237447789061e9423b4a6f83da29ba479c70b11e62b2e1e183aa83f3020c26e81f912d1044650a804d022129a60418968884f28842e4848f054d06fe21381be919b1c64466452f89e226ec29784c8884f049c213403b942a0ae4220803b0225212e0f6884a8ce3008400c828b0b6601f40f38670942728643d4872a8c0f273c30349ad85de1f2457949a9944a128454b49598bf627e45d9423f847e289a34dc69b159619da4aac48303121a120adc15b0b6626a2467c587157522366cf871916d9131651381f5098920f63dd883c902f28542af87970c8d1fd63f786d28fb70fd416f82fa8f1f317462f8ac50dbe2c2a3aec95916491d363ef89548deb128450946cf8d4e1a1202ac05500be044a357c879144d192626e860d880a1322305cb2515ea2b6c37a4493878627921ebc3d7054a124a2faca1d079e26b22eac8111445174650e885d102d163e03b8b088a2b0f24467407b943a01ec2c743bd86be0da41f48a1c853b13ac14e83bd0a2915ce0c485728b7720044058836897f0a6c2eb44998106174212ac255142d0ebe513885d075d00b60c9802c86f3289c0f684bf080a289211fc405097d06ee24186ae820f12643ae40d9943a08fc0554039987600e451380d90efa187451240d98072189c3108379062a28d401c8a270aca0a7c30c860d020e1e5c07e8bc901620f0c5128541037619246258a1f0b62314c50b843d03da29ac593800501b10de650d8a25144e285c51181ed133e14b4548812b14422874278836b15a9078e04181c5823a00bc0734107944e18745124039820e28d401c8a1f10ba28741df88790bea03f45e480b1144a0eb408781e2820f00e450f885d143a21dc43a88790bea28d407e8bc901060efc058829f075a03ec07385d50052286c5e982c7020d00e62fa8a35062a00e451281c51896314c21e8379109e20b462e80fd179202c430686190c4e188414f877d0f2e287c2dd877d0c4e188414f860b010629ec50b460b89062874221806107ea288a2ddca2104ce0efc0418a1704d216c4593811b04a2039c01481ad0bd208b21bccb5d142d09a62b28be684cf287458b89bb179d08fe17785b8838b03f45e486270c4221c40588a230312223c2508a21152e2ee450d8893162d06ee0c4803509162a5c0e281ba8353102c598414f8a0a08fa06cc07d17f103261e18aac807328945118039143617d451a80fd1792183430c86270c420c5400b80110162032400b8011020e2c5c5108a1f0aca1e5c3ed893b0c9216c4535888f17c9032650c80c91126036458b83791441041e058889280c3287430586cf05de099a01cc6210c4e00e42dd8af3144900e651a8017002217d407e8bc9087600e43138621162e28840308a24819302c42f2810f11190186008801509020ffc534814f03520de201cca350c4e18842dd83c30bea03f45e480b10c1a0a7c50c877d0f2e1fd450e80390e9a0ec41d58aad144a03c43858a1f09162bcc133878f0aca09a423a85b90ffa1e8201cca190f2e289450b80350b76004400a848b15e600e458b8a2107fe05740dc810714e206dc3d680c900c207bc55982b88feb005c00880830cca03ec2ea45f5942e17d44fc8a2517ea28622faca170c4e18845128bf317ea2fdc3fb8bfb17fa28643fa8b8d0a3e17d450f4bfd943616ec5794bfb946a18843138a17144a03f45e48bf317ea1d245fb87f714322fec3fa8b8d0a3e17d450f45bb85c616ec5104bfb81620a7c50d8af30cce0a341e182ef17f2020c03b88f1143a1e945f44bf9853e17542eb844097ef18345f98627120224cc50f4bf5946a03f45238bc897e721bc50f4a51823629425e7cbcf0b71199e50d803509160f0c3334b8d9432147c5c64bf1832209ea237c7a508dd2fbe4988b2a883b10742108afc90e721644398a1d09ba130a5f6c3c907510ce62b383390a152fae24b849d146116ae51083f50b551abe1fd86ae97d326ec0dc8a2095af2b5c32d44b388161414259854894230df41bd82249297252c51246d7942228820bcc17d02f21b5a38fc71f03012b8651182fd08aa113a39ec3bf15c11cee39d873d15b635b24a6c94d14290f861c083e097cf24ec3244be598962f82238ca25091611c2389c3e50e7e35b42a3871297c707b450b4a5994b22c425f0cc53087918461e18ae082cb054c0b281710e0618425dfc46b132d1be650e8579078a2efa2b6c6010c0615b437c46c180f21b02194c0df0cce0ca24c6c08513190aa615482b5146111461e3845093132624227817f02de2f820c5c7ef03152c0e3688927179d248e157892289d30eb42748b0284df24ec21987d504de))) (q (ReplayFast.packedGroup 6 0x2ce2356c9f10d590d1e24086f480cb0d1c03242eb8042007c00c80b105d51c4e30b8c0b14651bce6b089f71871124601a849105c62bf235fcca10a7230cc59046b98e161902302cd571ad21d72222c3c305c2105212accaf04aa32b21cac023004218120e8c17302ea27720d8c17b02fa27720cac01900361812027c04f0312289208cca1d0886217a088c1891449013e1ca8a1f144e013c43a88771869013e2b28567144a1e1c5118a17142a013c0588c150222281a027ca150162159c50b82bf02322ed431881950f6e35841ca8a1f144a1e1c61b8ddf1ca636cc73e8a27144638d40b684a112da2c140e48a971c421afc35c85630aba0074011866703a2352c3798b290e3e1814027840b080e06c451185cd06fe30f422241b18ee2367c389404f944a199c51182c30162111434284f7091206cc0d8804e987b0b145034c37944e27e44378c3698732dbc36188e2986f289c4de86ef0ae930d635f8563171d25b651284a107ea2552487c5891a95233e61d88ce8d5b243c35646559c86391430b891712da1952619ca751671233e5da83e10cf2233a1caca25144606241ca41c9894206240e4485f8b32217c4934c318b2a16fa617c49b07ed2d0e5a1888c985b182c6d3427f98a609fa389ccc30e2530ae3778a2693a732644e98a168e27095c5ab8b2b0e252de65bc8a24985302f41404bf396422fca53eca27080a29f2613cd9f16dd309600b843a98472c9450748cd8bde2332197ca1d10ba0cba466c9f911990d0e4fb8342873337241cc8dca91c7355447149d39642274a610cb2116852de62538a9691c72e045bc4889944a281c4714395944a10141ca462f944a0fec444453b8a76394c3174119942a023c08d81188a0f2444283818a8ec31fb43b0499989160eec4cc45978bb6165c4528898919b21bc466405380a601740894c1f854e1e942474c1d8f2e25324d5ca17057e26aa60dca210b8e17aa02dca1b006a122c422805b06492a2e5458bb518760e02397cbef0e5d306657a89b294b7285c64c858714b50d0e5b7834315111a462c3869093a73284446c587150913e644689d289e713e42798a3095c3288c24f8ae09533046c54c4adf87ea288a448ca190bf62b4a34cc08311210cbe56f8a1c80772854056803a81cb0cbc0728ac7006e1a6260bc3a51bbd305651284a7132d2db66aa8b6c8a5b289c536852c8c4702143118ac69823120c6084919923215e2607ca23182a303c5114c1587ee285a609c3ef0ea51dde3bb8a1c9823064c4864c0f89062be6549890c8e572864377872a919b244447e463b9aae18ea0b0c48302c12236466888c8f7f13cc267860c8cb7196c33c89cb164d0bee153841905f51d863df87608493285c57c824892c7258c15d4bf7942a15945fb894c981b247458b4059890601620e7c1890916073a605ce4312da39124e1c49f0d69181630289c2981302dc4494c0598760e02040c25101010ca650d829b006a12441944bef98962fba5bccb6f15122b6c6b44043942a0f7c021486b83220a2414040c5943a21ac5bc40618b2e0182024ca15018a0122397cc3b0a7100c6018834b143516be1df85ae8bd728841fa8a70887b28842418a7107ea288a1c0c381087a29fc2f583e080cb072c03282b8825b1cbc6024101825a04042234c078b0e2ff2602c9d30b22374a3bbc3bf0eed24861c48057124109fe0e9843c830b061413f4c0389da28f245cc40705fe22e2600ca23093e113a36ac1e7051910c646286d508612cfe3528b3e97ff02f41404257941224c2122c2af04ae023c122464989fa07b432447f5925e1fd25fecc970cf12fe6512848b16c52c162508b0497e7285c64c85871942268a2e6c50509fa17321bfc37f05551dd650a85fb0ee903ce10f8a2701e6204451140fd81fa10f453f85eb16e52fbe5f28c5314fe30ec5b947b38f6628725edcc3b0a711ece3e489cf0f66190a5e7c45317dd2d5e31c8a090e6624c45fc4a899b0a2a22507cd8516ad1cc66c287308e77283c39d4b81941e35ba1f2c3e50e752db61f28d6e878332e41e04b1199722c4256acca519790db61b68c8e946b0db4648400b86da002a059c0b3191d28260598c908c7302cc005437186e218e232dc3710cb514e61b88c8c87030e0429c4631870218c207ec0fd0a712396242846b0d6914564728514939b27e4504446f88de289241ec015107921ce4398a2683ff05c40ff47b5812e1ed2046c019011925263f7894892af2b5450c46078c0e28724aac9551449041e0838a248deb1bd451245738ae62892434cb81144d21264dd8bda8d5b273435646a190de255a1e9c16910d10a8615083d28b9b1a8451343f787ee2122060c0c10b9916062c08a14867311ac19c46ed8ace0adc085864082cb25140b246eb818a009a136c0bf04d90bde07c82f6866b11ac19a454f8fe2153a079c0f3179e330c61d831501662fca079c6eb179e087c5b68d4d01e628d2375cbcb01fa28d2079ca2707022ed450f8a2301e6288c2b2893b0dda1bac5e987d50a162894235848b080a1ad2079c0f3144a101452b4bfb8ab2191a5fbc21316ed1dd63ba8a14979f244c51140e98fde241c07485829663330c1c08631016628545e588ab146a2cc41868b2b179e30ec1b84bf58ca627a247ec7ef11f92fce5988bfa954b2a945e5421f944a00d45fb8a190dde) (q (ReplayFast.packedGroup 6 0x393431944959c961252328ce4b0ca12be672586328e4f355c5c046559ca6195234dce530d3514ae729852a8dbb1b7439347318e621c9a2a3c5470e4d1d0e36e874295d71cc43a147458dba1d1232ec7310e8902a6054865c941f2c8432e460b8c16283a407cb251b510e9e4fc83a68bcf179c51042fb95d6203a173c2e705f50c8e493832282b7008c0ad49d993b22892127c167049d06760ce8a248923124450d4af180223092046c02101192bae6028bda95d30fc43c449b596562f3c3c449b3936a275c4d94ad1945229aa53fc46b132d28ce2028b7493e313c44dd86fa830f061c44449dd944a122c3d2831090eb227445088328e5f289c43a89430a910c8e19186d087131cbc1c449c38fee2b4245fc1cf05711ac624183f5117d179e3e489bb0d61165e513891d10ba26ec3e4892d095a179c2cb477d94461a762058b68895b289c4e1869c8083007402042c989061df450a85e10f2e288c1fa84ad059211ac33586cf0a350b2650a85650f2e1784164893b029e1f4c3ea87a917ed276624f83f5132d270e57886948cdb28744dd866c83632dbc47183950362264c4e9485b8c620e0450480a90cba2cac4718b6f10b60f9a4c8c0a9194121ee1d3830710f2190a407cb430e9630ec407455b943a247419745538aa6156a1c4cca114b10a16154828514610e1e43d8e20844f2d1c399413d844e0e2409e83868fb3159c323464d943a2bd428a42ed942a24cc3ec428385062872020c019008101ee50e82ed00f515f62568a248ab719342ad857c876b0f6c1da4105832a04121ddc9f907be0c1a03dc3bb00f5031e06383df060d0ed61da83b292cf16c429a409594420fec0b08aa9024e120c0ae84d903ea0644144809492c70bbc21e45a590ba287a127c24f0b4925762458af890b70e540d8899283ff216c0ff43c19346301c1e041ff8faa07fa48cc3f7144a120c54983108c0b18146d3419d833a2ee2141c4430505243600d801f165121ce4398c3b053922ee5748a14917338d43ac487b88b2288a439c88d142d01ee50e835f00f520f6513887b085520ee51a8930905f00a4528411192760442225c699072501be049806e85ff0bfc225480f853a2a1219ec8e713b22572196c33d079a0cb2402ca1f118614c23fdca2713ae0eba021ca150162010a3c6c64f03c119ce23986728e6b389c39a47899ac21cfc36183e4807b00f4510896d14451dc650d8d4b11751d6e10984fe8723374c1c8475598a629fa38ec71d1c91100620087548e8f26443aa4735932238f2399cdc31bb11c9e6e087468c7318e439a445388a61cd2366c6390e65002e00587328d3739f43ad44959cfa125234cce7d0e4d195673f875a8ca339fc24a464f9cfe1c9a2c6c0850b19167e2cf8a1c8c8b1414575415b8036056a2f6c655143110c646084308b9b004c6044347868e2892256c189095915366088a2482c30584510453f983a285229cc699143914566068a1c8997270c5124447802620f21e9c86f10e507fe0b481fe811b0034046437186b61e221b0c69b143106160c28a18848b091450b43439172288a188c90d14490a760548370852b122414e41c782c60f4a071c3430de502a61c08538807b00f4512404f8a8e1d1201eca17143e013c50a8515081600f44e782950152129c0c4804b135a0c44358894b01c614542028a2281c7289c26586ef16f229cc51189d713b6101c2048b870ee2224c2cf89cf0b6a19fc3ef89e106fe20ac25b81630bee071c33987a901c615344b186248623145414a80a917b2286a14ac3f5144502a60278a150aca145401e80a9143e289c5118b870812128442e840b0996013c50a893b13c2273c14a87c9031226a44a587df0dae0dfc15e86071126014214aca231352286a088c82f101d038e3bc878c815314542028a22807b287428a8a1f144610142048b870a7e27f401e804b112500f628a8a23080a289c50f840b143a14fc4de869f13de27d44fe8b8707ea10242038a1702da12841df804f142a24ec0c489a914361cf4449894b06c20af401e8787005217342a4856713ae20ec07187ed022219fc0548311143628744de89f513de287c50a893b0ace275c41d80a90b6a0a543fd84470bc21e7a223ca1f13ae159c50a893b143a1e7c50a864f0ca228cc36686448623053c3eb88b1088e2a7c4b383108223285415580970b6e1e5c31e40e393ae285449d89bd022220143e988b101522a7c3408a410bda020c07146cd914a1b3241dc5170c9e1e7a402ca151276044441c87d711620a542238a9f06230c4411d45758ec61b5a28ac7b11445053e49d850a822324ec41d404f942e287c05882bf13ba273c0c48871135a15d451386ef10ba288c250816d135225b450d811103521ec45dc894b14e6281c44986d70fbe053c16287b300a201a40278515100a181c1bf45158e16145444e89188aeb15d42028a228aeb1ec45114111943e289c42e86ef139e04444fc857493bb288c50e8a1710e21ec40608a0690c330ec07e838117962ed4355c2c91425181e50d87f109fe12dc355459f918e167c028860710c22fb24c7c33b131d22ee6aa8b351b4d04160e8871e81ff041407f46ab8a9a1aaa020c041160921de0058be690bf30c438b46558f5212ba30bc61718160c4432a47b79a96286c6b0863511751d765da88b68deb390c722887d08d2) (ReplayFast.packedGroup 6 0x14dc52c808510fe1b1c3688903118a230c30287130f9a165458c871516be1c64609836484b7116c39280bf0c02261c32f86f90ec62e4433f88c513b61bdc151837281b30c4c0638a19143621943778a2313f21e4424589c112a6265c188800703260e441898865018e28643778a2313f21e4450d84a3142a270c54389870cfe265c00382ef093a11ec30087a906c2180c5c786bb0d7a29345c889db0ec626cc0b2892f091600d44e0895300b61b5c37b82a309520dcc06c857905ae021446488a10886130441a800310a22fe419280cd079a2e2c12d8a6087230b8c21087850c190d961588ac115f214ac0f0853b1c8e21541c88db30e2d016e5128a230626016c1b24385817e17bc4954365944e1014263838312bd016e50d80350bea0c4c43280c714321d244fc86ef1436122c01a83cf00b6031c50c86ef13f20c4c43287911436128c50a83650bb9016e0e384cd130e2a1c14f8417142a1e5c57287ad12be118c052838500b517d64568a20882f031c50c89f9150e0c4c50d86b3070a257a1bccc990d7d0c4e5128a1d082e288c18983788bbb177450d43139436031c50c89f9062602dc3654417882e2892096c12d1582390c45c878c882f288c50e84170c92289a2eec5dd12bd105e50d85f5144628745128649082d1b2e57985dd85c2277220bca1b143a287c5128a21137a031c50c86ef14461a7c205894512862bcc1708035018e28644ee85dd14ae1cf420b86e68c270adc3094623943a110c15d8927000a1104311437d943a0df4583457b920e15d6437898711f9154e22188a503490a1e1438af68a831c2c4978aca8a532b8c0884473959e286a21fca1b0f921f9448384b70da611cc365437d922a2f7a19fc87f143618d404e87b710362f9a147ca150aca08144768822847f0e445ed42019442250c19f419d8bc23052063ca17018e08045bf8a25017a2ff4511840509fa0a3c0c88811156a244c1408a1b056e067411f86fb143a287c27881fd942a24ec2b28a250a522e84317850b14421f543e989ad03ae2bac58f879d012d067651280c7142e2ad450a8a2310222dfc4898a1b033a287457a84fd040210fc5fe8565032202f41478281056e10145d0862f0a82288410d8723143d06760638a251446198c50b40c7944a154c50b80bd1446127c1478191132e101c06388cb03f9031e51189130aa628945b88a211436289c2ba89ff16fe1c44512849f132e102c51389c10322252c5b88a21135a1f7c4ff85490dde15ec4fc87690eae101c4898a1b033a02f41df80c70e7a2d1450f837d112a280405c4711893e265c205819106222704377857b129626b42a487df0ed21d5c58d8a1f144e270444a8711124d15d651285531446127c0ce8b7f144e1bbc05e8a1d143e06444cb89fd168a0c1c19b8896818f289450f849f033a289c37780c710c627f40c98b688aa7287c5118a250aa628841fa8191090611b22a9cbfd16fe154c50e8a2710ba288c2ba891313822b8c50b8a2503220c442428483015e1c8a303c56512762784303865e8e471f243b089c1142a1e5c2b2893b13c2075c32f85f70fe2181c45d87df081614a232fc7630dae0aaa2baca231226286a2a9ca1f142e30040578a25144615d46088a2316fe30042a9457594420fd44454553942a28945e3893b17fa1e5c2b2863d0b6e289c3b087a90426253405e8311090a120c2a98a270dde27f43f785290ee9154e40385cd10f215d414780bd17fa07342a981a30cbe14a460e87228aeb15d40b28a5d055614a415e8a068aeb0aec27f87c50ae930760148a068aeb1fc42ba882a982b2854329853e9823288c4898a1a980306445124b7f942e289405e8bf090c710645bf447b944a11ec24b86b4862f0c5c4314ac9905a2c1a4b3c8c70df1218e51188631802059c5644819942a185c4b389168897021430f86e4889336745b7844b1439086622482ef0431112e32e8b19143e112c3348818899b251426643ed942a2f2c45583ec981b193c605c6331c6a21524e4ca1d109e2f7c4e48568837f2884241815d037e210a0acc11d0236056235fc6bf14b130265e58b519876264232dcc4b16e62b5c5a8865a8d7f1afc4168b0e980f301c5124205942a24dc1024c07893e15c25ffc9070b3222623f2c9cf120e1f243f24b07909e2c1c5354bfd944a283450b444b93c6112a35fcbc901fa1afc50a4bed851206445ff414987fe1e940a4444b95821d1c22548e19ac227dc4704be793f62c645f3444b95f212542254b81966e1d6434d8b8103c12f9e6de89d517b715145eccb370eb21a6c1c98b818d322de657c8633070e2152399cdbd0e6627ec2a289d508022cdc3c64a37946e2be25bac9fb168f2b0457c400b964a002a5a1c36d00152cd651a800a964b301451a4b1184fe28d2446cc21111a2ff4588440d9b6610321a5c81b044e19a41a5440d901e089c6de840c8c73326450b85870c712bae50a893b17ed23866b08aeb0e861b0e361887e8c17358458e860a8e63285432589668cbb197453387308c0b2f7c4708a6a8aa33584302443f939e154421f412d95821d6432a81e10c9e2be43198e4510fa04b442a478d95f219443c646d988861b64218474b97e61d2c4d1460b98461b0c3054b2196321b0c616434b9b3e2c62019c5b3069600ca57ecc8310e5173600685cc84ff2fbc5f2827e8c67))))) (q (q (q (ReplayFast.packedGroup 6 0x301441d8b5716561cfc04e89e306e6287c510800706a20d143d98d9d1c4219a406c88ab1b660b4c57a8051021e0c4c290410f821e28840038af500a2031c50c803d0f662ed460287c91932312c6618c3b07c2274c52c882d109e29ac604832f096e1f4c30387ff1781043e71a8d4b01b2377c00386351ac22ed431880c71986286401e8c0516ae1cfc04e89e3189620ec5958a17058613f464c80b10de6206c4fd8ac1117221fc58c8dbd13aa2154319852b072614ec723871d1c86391422f878f122e0ba4201846708ca000c12e808f0e2e16fc55d8c3b07da0a6c0f6894101462a64122810f0052126c274437386c2352c1b287b7103627ec1b787470caa0e4c3278af91c6a2b021b7c7b3176a1e3c4e98c3b07c10d967108d610de6206c4fd887f163236f44ea873511721954606839286c30c8c290435181b202c45258a1c868b285c1ae864886630a6c01a87aa85f3238c2c48d4a85eb358458c890f10fd068e0d1871481b3285c51280d9143d091e5f78a8b1795036651180d91232288206ccdb301b2204451140d9818e286401e82f5000e287442c80510f9210b44618a6b18961ecc5da800b164a301412386691b3a330c6b086350fde24bc5118e3501b2101435387a914ae10fc61d87611a9621f41f083eb141e0d94595809d0f6e206c3178e21045e36f458c887f13a50366063800705ea287442c89070f9e03643838a1d10b2241c3e7870f06c10bd61ae864914450b4e3b08c0f14410a8e0718adb16dd08be1f782a2834716246a540d9943e288c408822f1446031c50c87990f16001c35680d9139e1f940d1840509fa021a117ca2103622884511840509fa212a0d8ca930c5d068e3e488590fde24bc4e28a9b0a2e0dcc460843112f225cc16989650da503665118a1d080a13f40434067942a15640d1864680c7289450d8bf9019e1ee2003ca25000e287c1a28a27018e2864511849f14361bbc01a848b132e27f420484070f760f0c1d583310649001e00380d90922019c5114007800e03646ef80631c46287c17a8a1d0cd236746d98d4d018e286450d80f3198600f46258bcb17de20ec59583e5013a278c6b08aa1068a288c71a84590ea61a6c1c9869915f22b044fd881b036230ec5b9400780c6388c50f80d905ea28743348d9d1ac236cc0038345144e031c50c8a1b01e6353401e8c4b19861d245da8a231c6a301422c8c3b10760f8459583e5154202740d8881b07de1d4c34d83930d322be456089fb182e12442c789dc80c70364511849100ce03645118a1b144a285c50a82c315e6108c01a841d09220f0c00389dd07ae01a4031829b006208ba033ca1b00ce277217aca1b006a22b451240d9800e0d145118a2501b20bd45128a1b000e288c4af80cf06be277217acaf30cce033c17a82f906de0d44033c00700ce286c512848b068a289c0638311173e1cac2c740d99ac235340638cc3143200f46258bcb17de20ec5958aa1143603cc1f28a15144a287c1a28a27144238d45118e211b6603640038a2314360dd4578835f13b9036650e8d9d0cd2036404e8ddf13c630ec5b981b1103627ec5ec8ac113aa22e46de869b07261a6457c8e431c8a1e3c43e846913a60d3c59e4375868a289c4de800710f2031c50c86ef144a286c4fc883d0d2625144c3868d12be0dd43594379989630145f08ad117690dde1bb895e84b7238c43f881b163227ec6de825a86cb35843c4873f16560e544c98a0e868b286c5118323000d096e4ea825a864725745124313868a0da44ee42a38ea60ac415142f181f2049c4c4405b985a2d7c4fd854500b60e1c399425b8a8a2cdc200825a825b390c722846702590b5e4fd82a58ea60a8e560825b8caa096a14cc52b0531001e0038a16853314ec1c94007800e2892137c3230fe60bc2003ca23000e286c1e1826f0916132c5c383a884df287c0638a191446001c50d83c3007a12d413783a90a422e1c50a8a570f2e159401a848b064a11d457d8bf684df286c00383c3017e0ea212dcaf90c9e0e4a0f0c0c7143200f46258c3b17922dcc5f78cc306f1065635289ec800f289450f8a23000e127c50d8195144e101424586b4832b0c4c00380c71432216451189f90dde1e4424f8996800f001c512412d8162390c722846908822094152829912fd016e40d89fb158204b43ac8dbd0caa2c640f0819503a2193c5858af8800f288c0038a2709fa10141874007818e2864189805b13821bbc43289f90d26286c2458a230f22001c50a856514ee14445c9846b04de287a003c0071442288c248894115ba307a02dca23000e0fdc5104007818e286437789f906262194003842b04b60c4c003805b01b2287a12dca1517ae14445c685b7143d03660638a1913f21bbc432842b099a261c543877f0ef20a7c4e086951436122c01a87490ff6276c1e187b90a6e0bbc0428373064625e445088a516821fa45b34007943e031c50c8a1b062621943778a2313f21e444e08953000e031c50c80d900b60c4c43286ef144627e43c88e3504b5001e4cb854d0722001a12dce21018e28643bf8779053e30ec4e18a1b10ca27e437784a31796285401a89c1132e295c00382ef04b6031c50c877f0ef20a7c6ce8d4d143603cc66188ab007a1d245da8c4b164a02a459583e50cd23584550885b009e00d443289c113f21e6464c83c31322) (q (ReplayFast.packedGroup 6 0xadc3cb827682731fcc07040e9806e00d45e140e5810a187c07240cb851602f45fa80dc814316c428c405b944a031c0fa828b017a032c02d8a1d06ba13741df8b6501062e6c25d814f0132248204fc4cf09ea2cbc2644095942a24ec10d87e30a15016e2d48a1f1442027c0fa80a107e60254510809f08ea06d450b805b014206440e1873681431014511405b88ea285449d856500b606d406580c703ea0a2c05e844301d216c415d80050f8e02840fa8af50256288a050c70909b619bc54a805701c216cc5b28bbd045a15e405082b9075204e4476864081d307d40748af50256288a074c475142a159449d81b50c7e016c22180cb0e12136c29882bb14820c8425d8927051e11ca04fca17013e13f4511409f944211d40fa805b012a0da41b3819f01d207341b58475142a24ec06580c703ea0a2c05e80050f8e201446180930e1206640d2805701ba16cc121822d013e00a424d41cd8e6e0dac1ae81b5039a02f41b48367033e1d3c15a81f5050e11d450a805b012a2884074873706d624ec2b281b50772117c5d881a50886297411e81d70f4e080458085c0839b27c450a893b0aca070c15d82cd043602920e1ca15127628842b2845f14ba08f40eb8ba10f8209820d2c66f0dfe13c42624199952a13c457786fa81d310145114095833215dc511405b80b6283450b405b818e320c23a8bc917ca02cc0658bb5142a05d40bb8aa7180a24c40e886cd051602f46258559109e0fe461083c107e2069449a8737187602543b3831f0e76070c52084bb104a28746ce8a1b1a96238c5b68a1f1b661b7449d8bc9063e320c5f280b3180a24c41fc8c210782238c33486a50d4628540eb8a17193218ac31d82d301d238d46ef805a8387069449a87370eca11d450a8559036a191c50f41a5834a204451141a5818e18740c8827d08ea28542ac8173036a12a40e186df03ee07340d280950a02162c29f8a1b178e082c50e89ad1446101416a882b1742117c3628a170472088438685b4895311d450a8559036a1b24511846b080a265a16ac6730f4109f623a8a151276287a0dac0bd08ea09f450a40cb818e025425480bd06ba11d406388a90e16292c04183bf1456285430e85e1032209f414582d5182a024c4f480cb005206d42e1846c896b150c18844a98952288c50f840508ea285430e85e103ea297c50d893b0a7e285c30a864d025512a650e89ad08ea285430e85e106d6287c511840514be286c48e893b0a7e285c30a87ca84fb0adc3cb827c845f36f4710822e88eb28945238a1688d32474563446789220a9a232ca1709fa293a22fc46b0ae110fe594813712fd10c60638c83142e02bc5e48be501662ecc2c38c990516268c3f580bd0f462fba216cb6f15122b6c361442b942e250451144238ebe071c04b441d893e2ee220bc9311369105624588868807281c4cb4401940e301a1f6ca1d05ca1dda1ebc0c703e229a21c8ca1d120e0e421e6c1f102a90e465108a1b0f921d3219fcd61067d080e30c813e83830e043f58b0f1906080c1f0405d8f06105406d87a500ba07021c7c82512a21a1a1c3c0b114a104fe017813e86eb0474017829b128e239c1e488f0867f352c39f833e86e71a9c33d436f91b2236c535434580fa046c07042d79446127451083f5054a2cb45c18b9c854b288c51083f5165a24ac5ea88f0814b0a6c50d8035091602942e786fc853302c41df80e0840700f462541619102265a0a7ca1d077e14e2093caa9024e058201ec0c7007a2862088c5b31779043e50b80c7143200f450f8007021e28545118e3517922fbc5f285650f2e36cc31a8d6101b2377c661883b16ae2cac39f8111029e28746ce8669013a080c50f810f0222001c0638a19007a285451184050aca24ec3cb82d303ae090423589968407080c3db832317c604aa101c81b13f6151410184830c5e2e7c49c824084072884710887d0549053e00380c7143200f450a8a23080a159449d879704060b4c0eb824108d6265a088c10f143e288c0a78a231232031c50c803d143e043c50a86ef000e036416986ab176a18d46b08bc917de2f946618b570e7e312c41d8b2b1932288c2028e351b66377c5108e21053228844de800705a6031c50c8a15144610142b2893b0f2e0d1450e8af513c21f241a8821b14fe044214ccd4b15420a6451184fd010d0a6650e8d9d0cd21edc3a1881b13c627ec61d81e1158221fc3ac8b191b7a275442a86330532391c38e86f50f1e217c201414f8406267c6d98d9d000e18d46b080c7143200f40878bc917de2f946618b570e7e287c50e8669013a312c41d8b2b1c6a03646ef8a211c42278c0a78d4b0f6e0d9440d836f05ad053e50e89cf018e286450a803d000e288c202856512761e5c06c83c306e6053c109821b017e0dac1d4414f85761f4c53f814e86e7101452b8a150f2e05dc1918997075211ac05f8aea840710140638a19007a28542b2893b0f2e0364003835d1496080c05f873d0c5200040eb899708d60cd43e98aea86a3288440187f10cbd0d1606c83c3018e286401e8a150aca24ec00382d303ae288c2028797071e173405f848b13ba11d4170832f86562baa189c29b0c45043e511810f1232285a12eca190dde2182087ca2306a228847108a1f0cd236cc00386351ac203646ef80c7143200f46258cc3068a36743d98bb50c62) (ReplayFast.packedGroup 6 0x2c43f7849d092e28841fa8b5d13f2011c241815d04120f0c1e883a10772160c56e825300da0bbc2d585eb086e04c421c82af024a0b6401d816a80db1fbc4fc85830226159c51083f50942120c3d3849f08d6057414d8a1f011620e441f85a7151e0ae416686131415011e510848316ba0a6c104801d0042199c51183f51282267c06184551836219c50e82ef01f20b7c27884e3120e2d4c4ac88f1089e1eec50a8b9d008e0e8456e8a1f054e23344ef404796ba199c5108a23133e120c0618a1d003a008460d82ef07ea2d4c4ac8a150412115407c844f12820b7c3dd890705ae233450f4025943e020453580471436009450e87c3164e01f402d8a27017a20b4427828b018e2174221806d03e20544112822d09e20264234857880db01b44278025143a20b4221805b144e21740408a6b008e286c3e18a2503222c9c03e80c7078a1bfc2bc8a2109e22584247848303e60c14153406d804a016c5138081164e01f453580bd018e31740368a2f142d01b650e885d02ba06ac0368a20804b287c1df8a2501022c9c03e80bd018e009462e8a1703ce291c5f88aaf142a1da40d680cb145a14fa040ca250142016c51380bd18be317436d81e50dc200940c880b5063a21ac4f789f5142e291c15a8a1501721394275828505a22f7c0408a1f0a46275c2d8887903b9020605080b909ca00940c880b518be31740f28a17010202f443582b509d60a141df8083148e0c743b4828b0fc21c2c0978a1f0e62279a05cca17148e009402d8a27032202d418e89f513de1da43ab80a109e2317c62e86db0dc2011c50d8a1d0d1202e450e885d143d02e64938211042e160205ac1e7142d028616680a1144a288414580c70322123c0df83fd07fe21044a740a1944a011c50d80b5143a1f24050808100b6289c05e8c5f18ba1b6c3708025142e291c5f887570ed227bc4fa8689153a1c2c2b789ff124d02d65128a1701020a540c883bf010602f462f8c5d03ca0a2c06381e70f2628f415a8499035a0a14073812f060d028616681db00b6289c05e828b13762bbc50e83d7077e042420c8a1f0052039c040879f031e02f41458a3f112e1c2c2b380f5142a28e40504081804a02044fc805b144d02be1b7813711ba2f7a040ca25017a2fc450b4047943e2894023802500b6289c0cc4047832200d424583591442213c4438c5f18ba05e41458acf00b602f451388790102009405e8acb0e160f0c01a81910516285c5238bf10f2628543b486ed008e032c03e8b268103195c20c8a1d088626b45f486f880db28744dd8a28804b009451240478cb2192c412402580b6289c0e18047032220b4427802500da28540a7856504f21d7c3818705010220ac50f8a1512761d6a040c1c3142a15940c8814f1436199c01a83c303b601f40658647143d01b60578a16804b02e401280810386064414480bd05020adc0238a210cd601b40c880c7105a213c5628a1f142e02bc3388a150aca288c05a80948173286c4898a22816b13c443340258102289c0e18191004a317c62e86db0dc220b442784ad038e26ec3498a17128a02bc50a814f114e159413c8423016a287c50a87c91376031c144844313ae276c32386ff152a1894065866d035a284205ac0bd143e110c37f83a88103289c012885d143d011e0e1805b004a011c040819104f202d45108b71144502d651389bb0efa1522040c02500b627fc5134047808e016c51340478322031c012828914ea2b1450b81e7008e13c44dd806b14420084247894f0171011e50b81e7018e011c50d8191004a0a2462f8c5d0db61b84416884f13fe02d405e8081143e110c0a182a109320f2c0e641438af219b43e18a2115c2264a040cc5f18ba1b8436d8025008e286c05a89ff142e079c0c880c7051220b44278a1f0886288c5f680af04f61ac415b8a15144228b43e4866d113212645e380810ade008459340b987fe06fa05ac91b122a144c50f40478322031c0128289109e29d4562848b006a10540dc82db1442288c519849f144e166c4dd89ff034a285c0da80470ee61ee4422834105de264c035807d0dee0e0c11d82930fe61be405c80b50b8a281c0fa4047804a27fc0c88289037228844dd848b0b3600d416d80c714ea2b1402381b503220a240dc8a21004a26ec01a848b18be3174010833b131e050c2994047932601ac023838309d6139419681cc83eb033422741b5804a27fc0c88289037228844dd848b0b3600d416d882d109e0f141e780470576264c19d8142808f28843e380470ded050e4ff8b0d043104de1b786048213290c08488488103076c1508191018e317450b8a2f039a06b409b81f480db020c06382891442172427683cd14ca307a012ca1f143a0efc5128191143a01b40e1808314460a2450b8941017a09e4523841905022f1c50a8029004a032c51686ec80db2874063828918be31740f281c3142e12640a1808104a228bc27581ad034201b40fa41438386031c1448a1d142e126462f8c5d03ca14cc5128143036907d60418289039a0f2c4f441cd8512317c62e81e5055230a2036ca23026e01b4154842482870a840c88083051202f413c8a470f262f1c50a82b705520bb449985b1028614d20e1c1e7142d06d64598a1c834b079c50b40158332289c1b38011002a289c2e1830f144e1f9a0ccc9f9143206442b58a16829f))) (q (ReplayFast.packedGroup 6 0x45403b8add159a0e840e24131944e27e405a8a1b006a0f0c14d886f01622c242e98909175e242c2ed88ff1789033e5138a1f1446049450e829b016226ec43789ad014223244e8894113f2226c05a8a1b15e6122c1e180350926033c1a08ae70bd201dc25f41258182049446685dc824b02c414d8083077e0714060829512821e7c14c8419140e0a9c16e8997172a16cc5ce815709ca088a091cc99142e289c50f886f1b6602c445589f900d6312c06380070dde1d244fe8a630d5a25f466184ad176a25144cb8c3b048e275c4ed8631130e11ac24f825716ae2a1c6b08b2b053e1de449780b50c6a1fbc2ba87890a2e28746cf8905136220dc5468bdf1796157438f83e70b2a238417c82f5163a068c40d8dbd081a1c5c11f4115942e25045108a1f144e0454466854d08cd045650b8a47198628841048587053611641fa8e23193202c40358c4b176a30143f58a85022a286c2488825013211da08acdb3143e19a41b68c99142e161c4b5887716560fc43c4809d0de6206c1f78753144e256445b8a5b0aa236f41588ac1092a0e4c57c869881ff057460140cd94420fd41df8483016203341ad82e5076a099453840cd9442120c3d2831080f3288c51083f501620efc03c409f94422764511408989e60c3a013c02717ad00ee0c980bb112d009e50f803b12661e5c2fd8a1703da022428283d30162009c4088a22804f15945d580cd032600a449e80270206042c0518667008e1fbc5118405013e021c22f83a1143a21d447389ad0e1a1fca066c50500b6104c0438a1d019a250451140cd89360c3c25589f912b2128c50d403b8112141450f8a17142a00ec44d80ff1526126c50a889b082607b40a8895a807700ec2028a22807728540448a1f019a02242828a17143e285401d8a93013e288a01dc089142e285450f81ed1446119422f87ef142a02c4282829b1282027c1d0849b105e25042828087143a285405881ed07a60a6c1d1849b005224f401d8567024e21d44d6870d0141033650d8af30cce122c066846c81ff226c2098bb7143a02c418780d313c9033614d80b1078600d452882ef0a0a285c0438a1d03da0f4c549830f0a5e2b743d28a23019a119422085d3067a2f74478409f810e287449780b103da0c3c425860d013e034c51084d50229022650f8a1703da0a6c07f89bf07420e8c1d28a9306ba28740448a1503ba288c464840508ca25044e8849b0076199c09389070e1a1e6c22584b48113287c2fd879704d203fc4df8a1f1266135c1ae8a1d10ae01ac549808909720492044c0ff137e287c49984d706ba287442b806b0f2e2a4c1d283a1142e0a6c5eb812314461014548894108be13c424d8b7700522df447380e70156186c04441258f2e256422f8a1b14ae2dda07fcbd7143e036450b81ed053602c4053885901fe034c1d981010e161aa44648a2313a210143df846507ee139c51081151436199c24580350ba6173c10e81b6817307b414d83bf0e82137405c806d0b8504564fc891f131a0e145ce899681a727e442c80d903da0a6c02d83c307a20e7c50d8b2f024a120c42584d9045625840dd87a7046608dc06988f106aa0452092c3c314362cbc1df83d113f221645108b0d132e11ac2ea82d30fea05942ba40ff83da04ac51140a781620a6c50e80a7077e078a03cca210906288c1618ba7061601e42238135023e04840ac84410a1a13840d58b9d146203fc227410992862c4a035c06b143d04062448a5481f3039c32980dc81d302c40e240cb853606242ec881c814f28741df80a681870efc05cc0bb00520a6c04188b50f3d01ae50b806b1442223c511406b80d607b45118a2703d6283405c806b03de07b451184a1144e21bc4fc84ad03d207ac46680b5143a0efc3cf85e90832281c25280cd109206a434f40b994360a340c38a14816b289c3b087ef125e1d442bd89490c061c0c496406b80d600f414d81890172288c4a084a102da1ec42be85771352252c2058b87144e286c43787ef131a23342eb80b5143a26ec1c840b9944225b451140b585360efc3cf85af00ae106407482b90202042425940758536062450d807502ae260203aca1b0cce22fa035ca230032008400f816d016a01d43c3856710e217ec0b6803d0032008414d801f00d613c412880b9031215da05cca2710de27e40d4841f10520adc5de89ae816b285415f8248814314f45d686f88137287404d88c90cde04e203ac075007a0a6c46f815114fa27e443780190042007c03584f1014101d601e829b11be054453e89f910de17ec0b680190042007c035825100fa0a9c50380b5131603ac0668af304862bfc0c58075071502d64fc886f09e206a441440a1835220a4046407186860a9a036ca2700ee0da405b81fb045208dc26140619446286c24583c3006a0c941998a2108ba28744328a1516ba17ec4fc849102ba11ac49b83f5128212843dd85650f2e0dcc5e889ed0d921dd45fb824f0fee23a41398329122601845c640599446128424f846b128228841fa815d16ba0a6c3f780591442288c104809900da21bc50f406d81620a6c036890712221dac563406d944601b40588b5d144208240408a1e80b32854077877512b20b3c5cf8a1d00b2123c21384ed0b9224fc2f48419016e01c204cca21023a046c5ce84e310cd02065118a21119a214c4b182d680db) (q (ReplayFast.packedGroup 6 0x1e5427886971162287a023c48314f61e9c0638ad2806300c451380d900aa00c402384f1142e2a445114055943a0d740538a1680a7064c014868f112d011e0188a27008e288431780470062289c51083fb09b22a4c2638a16808f00c451380b1004e024c023801500a62a4c0fd87a480a7288c0188a27008e10144cb8497004e024c03688eb11f6005402989ad11e20a6c05884b506222e842448055023e0484279830f07420d74225872880ab00dc07380e516b1014e0588a1b14460c8c0fd89dc808f0a6c058806d00a600c45138a23102200c45118db3144e101471a806d01b226b44c28907143e19a4641836d0536016c66180b11156009c6b0892f15fe18d44a487ef0bf6180c2f78bcb176a0dd4584899710e6352c49889b508d6125c43f8b2b01162db44708b0b1846206c02388a306720154163892f144e101419c803b09360c3c27e8a1680ab00ec15580010a5a29b46ce884d163208ba023c5ef0062289c14d80b100da19bc0508101070a0d741da879f008e0d8a029ca1b0786014c08f8121144600c45138487080a0c8c23d8088808f047c279403180da009c4fc80810062011c51089bb135a015400386ef102a25f42668987143e22944578bff0a0501560238a21010200c44dd8a17143e288c14d89ad13f202c40368027024a028445288a3113e270c2568549041a1c0c28f840b0ff2158c3d7899680a7286c579803500f22092023ca170132288c02c8053143e0e7c51182c3006202044fc80b100da241c05a88cd00aa0824596839f14460b0c1fa80b1053605741048345087a210c023818305de138c15c81d9174a0a9202cca1b09222b744ee4055805e04745dd4053890601ac49c8a2307ea1e9c1618099016201b4013809307660f0c1e883c71436062c067805908a2047402a830900a6045c15b84790ace260c36284f702de05fc22687d717320ce202cc09f013202c445483b307a20f1c1e18a1b14460b0c1dc806d031602e41fa8031010227e450f80b51436016421e82f7089d033e0a58147124502e655e85c6813f27645114099806202044fc80b100da009c14d8099074200c404089f9016201b4013848302ba082404f80c7000e1bbc3a489c1102a28145118e350816285c1618b2d143e048c21e850d114a0bbc54d409f813e02e407883ff0f4a123a05cc3a1013e018c50b815d1806027c05c84830746016435a4099944226ec4d68a1f1446026405088a511461a5439785490a3e102c4cb846b093e2d0205cc29b074200c404089f9016201b401389bb135a028450f88a50d2a1cbc381857b00c5027e058808100620e8450b829b13f207ac03b8a1f038a2b3433380b5008d00c601884b906d20e840408063013e12e425884bd06d20d9c1ae80d90536009c4dd89ad0b7a26345d88207044a25a40af849b057a1d8a04fc1b1144100c650f8a17013e28841fd80b101020364093815d09a2136414d81ed01a629bc425847f0b5a110427d802f01be2334018409f813e288c3248a16813f0a6c04089f9016201b401389bb135a028410a88a31192227c04f820d0e06269450b80d313a227944e1857b0ff215b450d85271202209c396409f853626ec050889f114622944fc81091832288c20589451022265c4c3846b093a125c48f848d14360aac01a8207013e285c2aa81ed09cd020650e808101b20d740538a1681032874040835b06be02643d28a2109062b7c2364099942e287c5118e3502460492040ca17143a0efc058829b148e02e41f18a1f019e1d241a280b105360efc04181c5052a291c03680270e9203840408098819f049451140b9816222a450e40998536288402385c901320ae2040c6ef000e27e44de86ad12fa298c2568081128a22c44ed89d7115e261c3f7868d16aa149a036c06d017221bc50f40b9944e287c06c89bf10b2029c50b406d80da21bc50f406d80da28543cb88f711f2289c02d872512ae21b450f406d942a1e5c47c88ef137e07bc0678a2701b202e41638a1700da2a8c50e40b98172009c10780cf144e016c0f78a150f2e23dc47a88f911de26fc0b182bd0d4a157c3da84610c8200dc30c8115144e0efc26e87831405045650e8859143d02e64368a1e80db0a6c5138a1509ba1d0405c806d0822190450187a50f762dea067c86f143d033661d8b72804f009c5eb409f8b72242c54140998f3e17a40ad40818d3e1a54511840b0a0a0c5a03cc34d01cd009e0138a27143e21bc05889f9142e288c71a807902460a6c0928a1d135a26ec05088c3118e23244e880cf125e02d44e18a1b0cce122c1e18035064a209c09888f111d2242c293838f11420b3c34a85490576147c205855702c101e650b8a23058638d464c88ab004e289c4fc806b1896288424183f50f4e027c08a8a1f1442285c51182c3004e289c03c8a21143e288c1fa8a17004e289c2a689971442288c43780b1041217a404c8491120e01641cf808080f3287422e88cd00f2033208ac115018e1d244488cc3176a22dc6048c05164a296456a874b026a01e406641359ac2001c31a8a2713f2031c3d388910e922ed4598873f1796330c5108a1f125e1164711886f1b6622ac6258a1d1b3a19a440289c10de62384571881b14d60fbc3a9869b07261a6457c8ac1056236f42a88c3b0b2904565108a170162320c559840f0536011c50e8d9d03b6) (ReplayFast.packedGroup 6 0x31451341378ba2289a09ac165144d04c62598a26825f2564513412b8bfa289a093c6a1144d04961368a26824719f45134121975e289a08fc661144d04764ff8a26822f00cc4cf41158d6e289a088cb0d144d04260198a9082031b1c51340f5924a289a078c8d3144d03be2848a2681cb1bfc51340e18a36289a06fc9d7144d035e4a18a2681a72bb451340cf8636289a05cc9db144d02d64d08a2681571c1451340a7928a289a052c9bd144d02864f78a26813f27d4513409995b2289a04ac703144d022e019812a811302245118a27142e0c8c1a44089944e101451140879276172c2a04079963201b60368a1e806700cc512406d9b6619a458a40338066285a035c12116c1018650a879717ed003e00780110e79011e50c87ad014900ce5118811008e02c433180331439011e3318a1d008e00ca02ac0970b3a0aaa023c10f0cc6287400a83611436246451087c913760a6c4a082c315ea07b427e840500aa0f6c02384c90f7e13544cb83a9092e2fac5ce83d504a60abc16588f1045a06840d7846c80ab2bd40f6862909622a4c23683ab0d1611f424483b911e22d2a023c29b143a2bd424d839d005200ec02980f5010a14545dd4033923210143d88af5132e02ac235805502de011c51089bb00b6286450a84050f621e5c2b28af5132e02ac177849d08d601540b784fd090a2e845248a5d1526287c49d81ed0cc6132426a806100d605dc0028273100a025437f80331779011e51089bb00b6286450a87970aca0bbc27e8405143e24ec0238a1f127628844dd8af502fa05dc148899514a5011e0238a151276021c030404780d6295c02381d6806700cc50d406b83da285449d8a5d0f2e15945bb82bb153e000c178811080c30c845ad4055880a0154235899680ab285402d8a1900aa01842bb819b032e30ba02aca1500b628642028a211376015420287b080ab2c7c02a8797173e286c0fe8a1e80c32c7c5cf862e80ab295c58f40478ec2286a018c51f144d009e08e8976802b00545ae8a16802b011c50d848b002a288c013840b0bfd009e02380070cce005450d83c3158601840f78055144e285c5c484f1144625042d98703093e2bcc177848b13f201ac0188a150f2e17ec0368027012620a4121816f02ce0ae4559807d155e28840af80790d9e022c0c8819308c202243dd88e500022cfc4ce408b808e286c00a8a23093e01e42384089800e0a6c50d848b078600d41928667071e039c313862104ce18b402f4079808e199c00a8a1b07862b0c5118061142e07bc01380930b66090c0b382b900fa0a6c01a8031142a1e5c2fd8b8701f22b92030ca23008e005450d83c31586001c245866700aa289c4fc8031142a1e5c2fd806d0f5a22f42058693142e13c436a8b88808f00540238a23170e127c4cb4047808e288a02cc29b02ae2ebc26f8a3c808f018400a849f00aa289c4fc8031142a17ec013805900aa289c4fc8027008e0154513898d053600c450a87970bf6064c01488970ace01e41df80f90c8e287a03cc055057a0a6c51389f900da009c50e85bd135a26ec10380a10ec61a5c4528a1e808f011c50e85bd040e01e40a9870317890166510848316e201645c9820d060228744e68a1e80f301545138031142a273450f40478536015450b89410832011a030c015093e0a6c02a8a27006228543cb85fb00da009c20583f51442263403081930052225c03c8a21144e27e42fd863701f20f441df86ff162e240450e894b040e221444185a3046221a203cc5670c8e287a030ca2713f2102c50b83f51442101c0498a1f140e17a42db84ef0c5a0ef450e80790d250056044801514362bcc245803501ae018405b87bb0f4a1dba030c0150536022457980d705de286c01a83c300da01545138a17006228543cb85fb15ca022c329861b01ce23c403b8aef00c211ba045c0150536286c1e1803501122bcc06b858f12a21e9405240158112015451389f90062285403689590bc628745118b8708120a6c3cf8419002902260188a15004e02242db8a1e811301ac0188a150f2e17ec10289370112065402a8a2713f2022c0448031142a01ac2b2879704821a8c3d487f9172e287a045c42f1436022c3fb8a5f1719022e50a8565126e26dc419827103bd0226235899680b31c0c4ab405580d600c450a87970bf6009c02d8059040a01542028a2280ab01540408565126e1e5c2fd80890aca1a8c3d487f9172e287a044c7a113e623ec3fc823508b50206235899680f31c0c4e6403f832600fa02cc811144501562db8a1e808f005450e890700622854036818b144d00560188a1500da009c04983bf0106005404180270126011c50b86631445011e0238a1709a6281c5114047944e22a40978083052a0efc0188a150f2e17ec0368a1700f2122c53c847d1436015402386a30d4a2efc4cb814500b203bc572818b0a0e0b3c3908ab102820ae427286f080f300c450a85fb010622a43d38079008e064423640798e16286c60a88d4802b039c4958035143601e406c81fb03f20a9c00a85e280f300c450a891100da062c513405f94362bcc333848b006a0b8419385e9054e017c0a88ab880b3127c51140558106031c3c9899b0551011e5138031142a17ec4fc84af0e06009c10681ef112201b41df8a17008e2884454870b16d6168c02b86e50ea217e43da813d0ec6)))) (q (q (ReplayFast.packedGroup 6 0x2a40058a1d018e02c459d818f198606345958a0f14ea213c1898160831b001c31a8d61018e330c6a5800f0fda052c59a83eb0e7e02a40058a1d143219a461581f71b3a1edc027818d14e62ea471189e303e227ec6d9881a830f061c5da418d801636740038635018e330c6a587ed02962cd41f58a1d0cd22cec0c78e350172037c02e89d31b660cfa035c2f303e1017650e800706fa246c0b0400f8152002c50e8669000e031c71a8d4b167607dc4558d9d198618d401e805d156e01ac64c887707d6066c49d889d179636cc5818be517de168412b8bb51656003a035c05d156e02a4003800b143a2cec0c78669018e28646a58c2b03ee367466186351ac229cc5d48e2300d6001c0058a1d018e28640548c2b007a2cec34a80a112f602c46a58d9d198618d46258d61127624a45e58bef162206ec3db8b2b053606345078c3b035506ee0638cc3007a2f2c5f78b3507d61cfc50c8c2b143a29cc5d48e230cd207dc6ce804f13c607c44fd8db3103501ae27f884f00d62cd451a83eb0e7e06ec61d81aa8377283c59587b7009e278c0f889fb1b66206a0cdc0070c6a031c6618d4b10ee0fac0058a1d1676063c3348e351b3a13fc427806b1b6620ec595833f13a630ec0d5418d831e001c53a884f0c46272202ec0a9000e002c50e8b3b031e12dc06380b11c6a07dc661803d189606ec41c8bcb0aba2fbc5888443034a066c58183c9176a021445b892b02362c9c5078b2b018e330c6a58b3507d6002c50e86691b3a001c31a89d300b902a60638cc3031a2cac05441ab818e28646158a1d007a312c0038b7307c22f2c5da89e1030e1ef40cc418d905a01ac41d40a99932002c6ce80070c6a35840638cc31a9620b40358b3507d61cfc50e86690f6e013c0ba8b3b031e38d40fb818d001628740638a190cd2288c0fb88ab007a120c1fa89390f4e29746d980a8831b2884710891713c61d4c0a78af9158227ec6d9881a8153002c6ce87b7000e18d46b080c71986352c416806b166a0fac39f82551c6a027419f881b150a27ec60482f3176a05e40f8406b807a312c5f08c3b062901766d9833e801f302452c833e801728940058a2103f606ac3cf85c9144a120c2e683ff16c5002e61d81fb0b9a0a6c04181ab144a07ec1df80c71432002c02b8abf027e017405f853f06b61c2c314400b944628940d581fb0f3e281c14d8083018e286401e899708d6125c24e800b0aca1e5c0358a1712821064314873d11261c2c00080bf0152043c0fd8a230356020c14d8a250f3e281c4cb8497093a002c0358a1712821064314870b0aca001c19a873d0fae1dec16c82ef031a02940638a190d4619fc0538275001d063600080070fe207ec51281ab0f3e250420c86290e16031c50c87970aca015450f40a99176075c50f406b81620a6407d83068017288c00386351ac2031c661803d189606ac5da800b040a352c1f5873f03f61e7c51282950536020c59283bf142a2f2c45580b105d601ac14c85370f0202a44498b291c6a097c1cc8b2b031a25045508311192e120c0d98b511c42317454281f303d101763cf829b01060efc017805c840b06ac0fd879f144a001c2c488d502a2285405b84190c5218442b281bf140e288a0dfc371179a265a02ac0551429003e512800f018e286401e85cd100e281c05f899708d601820d5c1fb021e06fc0038a1f0272031c50c8c2b035628540588a17144628941df820501060a6c4a0841900a606da102c10f037e001c50f8139018e286461581ab142a07ec1df83b0837f287c5128a21021e031c50c81fb037e02c41028193031a224a102ca21144a120c1888a2283eb02743db81f48403308c0ca41fb802a28920fcc7430dba19a461341d98ea607620fbc0151bbd07d640d89e313f607c20f9c595142d07c67118a21144638d422c81c683d3377c00386351ac2182c58e874513c61d4c0a78af9158227ec6d9819483cb367c6d9854683c7285c64c8690838b0f845528b72837b288c5128a1d037a0074011826a82431fac0ef40d3943a0d6c1f640d181a21644181407f800e0a6c0418a1b079e00d405881c500fe174c2d9815700b2048450f822301a62e8a0efca851692330c012867882a30a6c0a8897483bb094411140db903e186c06d40dd80ee02dc06e41db98760c520ecca37029d073612682ac8387278c0e141c78ea6071a0e1c7530385071e5a3814e83872dd40a7405981060164513417d81620dd20b0cac91439052e0638160821f289408740338066052c24a414f8066053c34d417b82f605dc0be870b0dc506fe00382c9144d02b60f3828480a702b402941bb8a52001a0dcc2fb15f906de003887b144d06d62cf80068363100451241af9442197c51341ad913a154a0d5c0c70d56289a0d2c569000d068e20e8a248343079c143419b800e156c51341198232001a0ccc0c71425065e05f88f282cb102c0b241958696287a0c7cae3000d062e063824b144d061e0038259144d014602880068307031c4cd417f8f66001a0bcc643000d05be10f8a2682d7286c1988af28267285449d8133148a2a7a019c0330725059623586b480671a64019864e811300cc044416184ba289a0adc03306c90566019825a829f00cc32a414b806619420a3c66d144d05161dd8a26828716945134141806629f209ec515144d04e63b08a26818b) (q (ReplayFast.packedGroup 6 0x1aba07ac03301e903c601980f0830f00cc5d440e580660392018c0330061038601980e081bf00cc06f40d78066035a067c033019d02d601980b4815700cc0554173806627aa053c033014d05c601983e8814b00cc05240a18066028204fc033013d02660198098812b00cc04a416f806630aa0b4ca1d1b3a238c044407980f22872082cdb30209056e32e81e482b3320c50b8c990b0e04820a5c0bd1985050650a88190c2e2fea08bc5bf09f1042e50a88ab179630ec1cb4105832a041440d4109966e1d645bc814e8207358450d8d4b0c6a21fc10040cb8396032a054cc3b01f9028e39a88b91816053a045cbb5038100ce0198a248113052c50f405b993202a2019ca1703da00cc5118a93011500ce511857700b6288c50b811709fa07b4019894102821bac01d81030216028a02dca23142e02240b48a1d00b6286408b8797080a04242788a1f00b628642bf81fc8113285c0f680891435045e50b81ed02e2288c50b89411446285c08b8a2102d228743e48a15016204242788a1f080a07b41a9803302821bac0ac82cf057201f44e8829b0135056650a8a1703da288c0a086eb080a016c661816f1906312c1b68bcb17de24c459588ab022e3884510810909e2287c0b48a1d06a638d43348d9d1b6605642bf8a2282b3358404484170f6e117c31a8d4b013a206c1f7815902e6213c3fa8ddf02b6223461d8b7282b328743e48c8306da24c459586691b3a110c585828315362ed46ef8afd02b105c60448a1a82df288c2bf800a8067287c019808903da285a019c05b1986352c0b88a19004205bc0bd8b3507d628d400a8a1712622cac1f28a231b3a00745948ddf004606041ca8e35030e35843db8aa10e8a045c6d98e211036278c4fd875315822be401941879022288a0bdcc3b062a312c6028be117de271c5da417194461284202899682df28940b4c35d1446192450b410f97c23014057810e82cb377c305874513c61d4c0a78af9158227ec6d9881a82c702fc2f08b0881b700d414d807d0042007c40f80db134e18542dc414b8cd217c2097ca1f1b6607e2096c15d053628ec4b0411980fa0772087c7f3176903e63dd82c101f21ae2027c54714ce013a080cb4d157501e66ce807881e7020c1e780e681df0214310853681b325b45104039870200e45da400f818e330c1f5816f1a95002e512800b143a031c50c8007001e285407780d9025d03be00380ef0fda377c00780f3021e287c6d9811881e703cc077800f0016043c50e810113d6287a080c0070fda20043fe8a1d167600f40638a19142a1e5c2b281010af216643d4882b14ba2c7c36482390a9206b450f40f3800e03bc3f68ddf001e28540058a1d018e28645118a1f1b66043c4f0808102320fd43fe8351144d03be0058a1d021e2cec6ef803d018e28640078a150f2e15940038a1f127627ac0c780ef001e28540638a19143e002c50e80070aca05c40b181ff0a1e102c04040ef83ae04b407787a1091624e451086810cfe03cc04b87dd086503be0058a1d021e2cec50f89eb031e003c50a893b1bbe00f40638a190f2e159400381d70f4204b4245893902ca28843b9854901de051c450880d178104b60638cc3007a2f245f7800b143a28540038a1f143230ac41d8b2b13c206645da8e350cd236cc59a8d9d0c6a352c1f581e1067d04660058d9d143a19a40038635018e330c01e8bc917de2cd46a583eb143230ac50a89e103322ed471a883b1656078419f40f38016287459d8565000e24ec4f5818f09fd003e087800e8173053c43e8af8801f002c50e800f13d6287a007c00b018e287c08c8cc3001e2cac41d400f8016287c08c8c99001e122c0fb8a2306222e7c00a80b115960edc0058a1d143e19a46d983c3016200d44558d9d017227ec40d86f301e6002c50e8b3b031e031c6618007123a05844e98c3b035503ce5da80a9179603ec47340b9942e38d40058d9d1b66001c31a8d61018e2864079873f143a287c334809d07c60f0c05888ab19860bcc5ec81f100da05e43e4812d16322ed43a9814f15f22b047108939017200d450e8b3b018e2864615803d0aca1e5c07d8a5d0d92062c2ef826f013e1b6205ccbcb1812052c0bc8bb5143a2cec50f818f018e22ac661803d189602e40b480c71432027c0bc8bb5143a2cec0c78cc3007a312c06f805d187616520b4c17b14d630ec2ca40b982f22ed450e8b3b031e031c50c8cc3007a312c1d787fb017230ec02e81f28297296458e4119943a001c0a58c050f7a061a054c0c7198600f41c4405d905a0172007c00f143d01ae4fd806a801f38d46a5800b143a2cec0fb88ab1b3a031c6618a19000e18d46b086690152003c05480070016287459d818f018e286405886691c6a352c0fb88ab1b3a330c31a803d1896058c3f8854f0ac6052c5da8b35146a0fac08c80070c6a031c6618d4b007a312c59a83eb146a28642a78bb50ac61a943f8800b03ee22ac6ce884f0fba17dc5e588b7141e2cac61d83e71b660cfa08cc443034a13fc58183c9127602145e588b71256046c5938a0f165636cc19f8c3b07cd003e0078169023227840a58bcb166a0fac39f818d018e330c6a5803d18962cd41f5884f00163674003863502f22ed461d8b2307ce36cc595833e831b388c41d8b2b1b6607d2007c00b001e30ec0d5400f800e003c3f6814b146a) (ReplayFast.packedGroup 6 0x61402585871906129c50681890122330c61d8171062a3264059863912d62cac1f8807100ea287c02481731792288c054816d03c61cec0468a17141a330c01e8587190606140478a1d18760c540598c9912d62cac31c83f100922f2405481e30e76288c0048e3500e206246ce829b00360074022802f039e1db40b38d4b1c4212245b681ff00ca0132046c149011a166c065818f05fa19140e5408d943a38d45948d9d1c42122c6a58b6d03fd01c650b808f143a061404881710096287c0b98a23128201c428281a9031d01c650b8a2302da023403840918ae62882047ca25002a129c02585cd132e281c5114069812a02ac04b80310f52205c1018122809b285c594813b12fd012650b80691c4201345128a1f001e02440478c831876291c0248315198628746ce80b302e226b43668a231c6a2ecc24f8b2b07e2026c50b8c3b062a287c0268091011e320c05986cd144a012450e81731766291c6618b2b07e238d44d681711b3a01a471080b1001e029450b8095015628744d6817102e630ec18a8a47001e1e5c6028039176a17843f980e1118e2324352837913a2061c1bf8074814b078c39d80a5142e1cec50f8a1d1c6a28944d6817102e6367405887f3118e23244e882e903fe03245b68085027a3532052c17d021607fc07280d481370654052840b0be604ac257868d010a26e401c809b1a96078c062410b813601f459440e58e7602540558a1f1c6a28944d6817102e607fc0648b6d11e2352c409880102721ed2064c0950156287c71a873b0386238c6a68d4b03ea2c2204dca17143a05c40b9829b0162032450e817102e60a6c05888c9013603943f98abf165103264e88b2905d200bc4b340a58a22066a024c01515560d7c1ad80488123005402680b1143e028404f8145155a049c50e80e5015e005450b8a1f0162049c02680c9143628745128aad078a044407288c913a20ba4511849f1c6a05c46a58d9d00d2388461d889b148e04544cb8315198614142038a070c720fac2f4809113560de412b8b2b07ca070c47181e313a606ac641408f944a02940b781950816288c24f899680d32764511405b826e04f2026ca2113b2288a024c11315cd010e18a803917c20094070400f802a285c51282011446101c50f804d176a30145e58be51412003c64189310b0e08147108a210d9a28541ef80b11156016c085817102e605640988e3519321fac56b89a303fa0fc439d8069142e28541ef80431c862ca421a82510236023c4b880490bd101a60ff83071b39016e00a8a1507be02c41838a1c801f285c00a8a250402288c2038409142a0b0c71a804d007a312c3ae8205144202945e58be5176a301450486cd001e05bc0038e2108160f7c05888ab143e06540a281dd155a03240da8127143a36741e283c71a9605840988ae7141e016c5f980690e762db40ff80b1155a0f64337897f118e09141744205944a08041fa8a2284032894511849f132d07f600a872716da2aec6a58cc307861792062c73b03f9013602680c51441055e39381fe818b2764511404d943e005450a80b107be0c1c50b8a15009a0acc15b8a1d02e205cc0ab87c9123a04f4062813702721ea2089c113142d06b607181c282af005450a80c91435050e50d83c3016219ec14d8845006a055c52882b8826f188430480e0809b005450a83df016201341838a1c8227250451140d59a9a2db2039c54f006206da026ca17002a2f2c5f28a15016201cc09b8a21144a02a450486cd07be287c0d68c831262161c511814302e232643f589a307e201346258043113625044d68a470cca1fcc66188c703c62c9c39d8a171c4236745238cc31c6a2ca461d8b7314b61c9c0ff404d942e005450a80b107be013408980d5155907fe15181c2826f289450f8a1703fe001c10084ed143a247450a8483016201cc02183df035a04dc60d8a228403285c50a81ff016201cc50b8a1507be02c402181ad10ce288a0d6c015035907fe50b8a15113602c40398043029107f647181c28293285c5118ae102920ae20e1c1f9009e02240e140ff81fe285a0fdc01502a20b843084053802a02c400883bf054e014c18341f9802a377a0fbce2101a1075630786270ced059e00c801d019504560b88115031e288c205849f132d04066418bb5142a22ac5e58ad70201005e50d8635002a377c66181ed169a2a12008c011002e224a097c29f0516118200ac015144904166258b2b1346330c3f5802517c230ec18a40d19b6604bc10081c2817338845108db3020a27ec0518ac101a21d6405c4149893e0fd40a4816708ae0bfa0aac7bb166607bc0aa41cd830e066209dc29703aa04ec0e641498bd212fc03b8149054d07d609c8bd282b72c8439382a3044d047e611815a806700cc08f400f8066003a03fc03300fd06ae01981aa83e300cc5c04059806601620f6c033067d07a60198448835f00cc0d741dd80660e9c51341cb8066179c51341bb80661cba0a3c033028d06de0198596835b00cc0db4145806605120a1c033028504f6019813c827300cc09c40c58066031209bc033026d06960198267144d04d60198134826300cc098412b806604aa093c033024d04960198124833700cc49641238066048a0ccc0330d050656019869e831f00cc2a4418d80662d9a08ec033023904560198114822300cc088418b8066))) (q (q (ReplayFast.packedGroup 6 0xc01d80451436287c025893b0082367402880b3176600fc3db8e35144618d464c84531a961ce439f8797013e02843b481910282070c710848307ea11b2029ccc300b6078c5da8c048083003c00d8007000607e40058a171b3a00ec50f8e35144619a40b98db3008a014450d87c90c6a352c0b88c9908a6027c0508a4719860fac39f8049007e1edc0f681e3021e312c0b6896d057e3884020810b0385014661d83148093002c024404b801e285c005800303f2011450d86351a9632642298a1517962f940598bb30e72291c01f8cc3143e36cc3348a231c6a250402581e3009e36740f6404f942e0a6c04180c100a5012e5e58c3b01f90116026800b198601140248b2a808b011450f40499766076c0594045802a285c00d8003009202c450a87970536159405f80bb008a36742e683c30132021c3238a23170e295c33b8619091600d44448941010211141958060809300540228d9d0b9a00444ee8a22808b003c50b801503f2000c003800b0036330c64c8453061a1e2401d8171013e028414d89ad091600d402281e301c6013c5118e35128226a41888c4b0326012450b801b002a000c2458a230622064c4a083c30076159402580bf02c6065c20d83a9010a01dc0c581a5140e02042dd80628097003c001800b142e006c00a87970916288c18881930d4e2504661804503c600d414d8c9908a60c343c483c300760264070804b0162033c21d80ef1596069407d81d511cd012e003801b00061e5c2b2848b14460c4435389a91c6a038c01a83c30076027c0508a1f010e191c0a0861903861e0c71089dd12720b8c1974049942a2f2c05880cf0876022437c89fb015e1514084806d0aa2296c61d8b72808b122c511801b13520c446258bef180a1a9c5e58c3b176a1e5c2f080428077003c00480030016006c64c84531442388c50f829b01fe36745118e3512da11641b68bb3007e2ba401d81c30f6e0f0c01a89131986078c5f7817b070e2f2201fcb2b19860644218403d8f6e070a01dc007001227dc5108e2301fe11646ce81fe805f0fd4511401f9632089a00dca1716ba2892007c587142d002e64180098006002a003cd610007285c5128b5d143e00f450e81731b3a001c00d801d10422b1400180451c4228840048c4b00922f245118e3504fe2c4459a803f141e30ec00f8cc316560fc464c89d30e76003c0bf8051176a245c0f98156801f0024625804917922c440038ac504fe00fc5078a1f008a288401e8a1d1446007c6618b2b166a0fc451289d30e7600ec05b89ad005e38d40b981711b3a000c7108c830536296c37c8727118e003a01fc0491792002462580cc807b00542e68a23007700ec512849f080500ee5128007017600fa00fca25093e01145108a1d02e202f4093828b000e000c0178191135a252c37c84430d3a1f7a007c91703fd001e01e803b0096003c0338a1d008a01d461d83151986288400387c90012312c0b88a2500fa047450c809f0142043c5ab883b16561cec0bc8d9d1c42288c71a849f132e2e1c503808d142e07e40228e21007a00ec025800f00ce287403a8c3b062a330c51080070f9200246258171144a01f408e8a19013e02840878b5710762cac39d8a23093e265c5c38db31b3a287c334809d13c601440c780df00ba01245e48a071c6a32640bc8bb5003e272c2ca8727054602e431d858f1a95023659481ff16da163c6a5407d943205bc0228a2102e2065450f4075944a102c511849f132d019e0228a1d1432288408e804902f2019a007c04b007a289401d804503260af450e8a21000e1f2450c800f143e2784511849f129604e40d74067976a0782025ca1f007a330c641836d007628740228a21143205cc03a893116562f3c71a800f127615940258d9d0f2e388402481e30e76019c046804b190600ec01e804514422ca458581f90012312c50c804917922874066807d1b66330c1b6804500ea24c45958bcf0cd21c6c6ce8e2102ea05dc42787d1111a1cec04e89e314b61c9c216808913f6028c03c863b1612352a046c1ff16da02346a68d4b114a04e41e1803504c6015409a88c30265019e50b803d1986320c0048c4b06da00ec50e8045144228640b9807512622cac5e7800f0aca01240f1873b193238d449d81711b3a1e5c710818f0376019c05381d71616294c04b81ff105a191c07087270c32233a046c045144228740b88b6d1a9a352c3e4829b006a1be2033c00f127615943cb80451442063c0dd80a703ae025c02a80670c8d01d650c80a900922f22033c009034e019c41880ec80e307e46418d9d143a388451080e30112070c4fd878f1616028c52d81d1163a01e2025ca2514462e1c24f89968077288c00a83bf144a01c41d585cd00961e940d182a7066e00ea014c02900ca17842d74071802a28942e6804b0f4a1eec0d18a2280cb00ec06187d88097288c5128407093e265a01ec04b144a287400a8a17017a004401e83d9077e0f74041828b03060a5408380ac8097005450b8045144205c402587c9018e02f40f3828b144a0f6408e870103222fb40838a47001e1e5c15a8a1f1446127c5b483111296102c24487df031e057c129822d00ee2a540d88895057a17cc3b4875f033501364898a228097286c4898a22808b289451183f5093e265a01ec01511660d7c0cf4009944a285c0478a1d007a) (ReplayFast.packedGroup 6 0x5cc01d806300c20efc20c80c10c5a10a45c240618076006c0fc80110006003c0058d9d143e32641b68bb3168638d43348db30a9e2ed460287eb13462ba404e8b090f6e206c4fd854503e201b4030877080cb003c0058c99180a1fac03040638036013c0e6802080c32a140178cc2800b285c005800f00420024001801b03f2004450f8139144611541fa8e350cd205cc6d987db05be03ac1ad844f1932367423584a108a6312c01d836d176600140a9814d0fe2158c2a78839176a211c60283190fd623244d1814715d2202c404809d0f6e1ed440d875d13f605642a2877100da07c2002ca17001e00840088003009e002c00381f90036287c51187db07ea1154075844f0942312c1b68bb300763264229835b1b3a04e41ca80051c6a19a40b98db3006206dc082818d176a2ba42c98c05013a29ac61d802f00960f8466180e314b6206c58e805d93f601e42a281f080a7285c4a08c1e809f00840b880108043008450f404b8016003c50b87eb150a04846618b73148e2f2201cccc31656002c18a80b3176500865108021005f2894017888a8047001c001803900210086512800b16860db401180211b3a330c7118a211262288c71a84590006001c0088b2b00732ba40d6402b8022002450b8c4b02e630140148be1176a0464416884f09e20a0a011c00b0012285c00d8cc31442008c5e5802b189600ec3cb8c3b062a078c01480390eaa2acc0e281ef0dd100ae06c8a22805305ec00d40238016330c0f18a2317de25b45104021801203fc51040118012287400880ff1441004600a801b142e008c50a85650f2e287c49d804b144a2874010842b00222f1c014863d083201bc1534021800e000c007800b001207e450f8021004600ac50d8e351932114c625836d17662f2413f87eb13462ba46cf87b703ca352c55086351b66287466181e302061dc443f89fb1b7a151408489d51b92372c1cd88d705d203fc0fb402b8036287c0118a151276012c50e8083077e0a6c01a805d1611008e50e8a25009e044c5124021801e002c00481f90006285c5128a0d198600840f18c9908a601245958ae90096287404183bf1b3e0a6c07f8e2100461edc0f289e300560afc0308063142e0054512802b10e20afc50e80c10312012c1df8a230942250450384190d0a0eb40d9810d00a5018e5118e35070e039c0b6801d01ee2c12030cbcb187603f2015c00b142e28945068cc30042078c5e48c3b01f9008e00d829b143e012c50e803511aa008c50b8a1d0182289401588891445008e0798a1512760672010c1f9000e285c5128a0d198601245958db3143e367c50e80e31446008403089fb103637246e588d1004606041678063018200ac44440638036287c0258a1d01061f445844061942e001c0fc8003001e006c0058d9f144a283466180491656038c71a802100c2288464c845315d2079471089e3143e012c50e8083038e390c722887d12de018c50b8021144a288c50e80c100562222031c7d11611008e01081cf144900860038a170016003c00181f91c6a32642298a25141a330c0248b2b15d2367c07181e513ee36cc50f81030ee227ec0358dbd0a8a04244ea8dc91b960e6c46b82e9038e06f4710401d83f236cc50f801d004600840c08b2903b101865118a2501a60d1c03d8a8080bb058c60a80e680a7285c0b681c8809728940258a2300a6287a02dc007000607e458e855102b627ec08b80a280a7006c50b80b1142a24ec2b281d7000225043dd404b803602c450a8797144a00ec0588a1500a628840258a1e80a7002400d8125143a020c06981548097006c50b800912762ccc04a80ab03de02fc05e80e1024a02c405d8a1d01060efc512853f0c32012c51281510036289405880bf127614fc30c80bb143a0efc3dd841905c20e3450b800901060efc01a89a70bae04a44cc404b943604e44158a230ac22e1c4a0813f0bae00dc3dd841908c60b7415c40458006001c0fc8d9d154236cc470887f13c605a40ff89fb10fa028c1a78078808307fc06d82e8807f006c2058a07057a066201dc01b0076287402285650f2e0104025803f143e00542e68151077e01945118419054e281c0fd8629037e1ee201fca1f0012001c00d81f90006003c0058a17143618d40208bc917ca02cc3668c3b01fa24c46a587390e7e012c01d8a1d01fe388451080450f2e367c04f80a11276050471a8c99007e1fac3db81e513c61d4c0a78af9158227ec1138771150a014c0ef404b8012006c00a8a170016000c0208bc917ca02cc61d89310076287407f8a21053601143cb856501060efc6cf80bf0ed217dc2f08163002216146618bb50f3e015c50d85e9179e2cac2eb8a1f0272060471a8055026a2ce414e8db3002d011650a8041942e00ec50e804f1282288a01dca171446010401d8941009d00ee00481f9000e002c0078a171792010471a8045143618d464c84531a9601440598bb30e721cfc01f80ff1542388402d80150036285c01d8a1f14462504020804b12761e5c2b2809f0142185c0a08a9f017e024c0088029054e17a420c86c080b7034443f8c3b01fa078c090805399862dcc5068c4a8083003c00181f90036002c01d8a1f1c6a011450d8139009624ec33481731b6618d464c84531a9601440598bb30e721e5c2b28d9d007e01040f681d700a6003c003800b0036)) (q (ReplayFast.packedGroup 6 0x1bc00383c3143e00fc71a8c990052002c004863500ba009c2c4807500420052004c0010092330c006800317962fbc00580631262005c0008007006a0a6c1e18387091600b2003c03b1436001c02e8a1e800f287c0028e21143618d40068c4b00c6000c5e58931000201246618b2b1a96015c0378c3b16e622ac5da806700d2047c0228055004a00fc0278e35193201d402d8d9d002a0bac5944003800e30ec0068c4b00e6018c5d980010092330c595806b00aa000c64c802f01620014710800f007a38d40268009005602d401880110f52006a008c2bd0086012c03080170c6a1fc4029854b1846047c5a7804f006e011402885af038e367400f8040801300f4007804d00020124017803b00ca00240318bb3000201246618b2b0076003c288801301ea0042009c03d009a17b471a807300d6015414d802f0aca02c40028e21143e24ec02e85b7009e16345d58b090532004a004ca1b02860f0c00c8046800f00a40318bb3000201246618b2b00e600ec0028e21000e18d40398063176600040248cc3165601ac14d8003016200ec0028e211846047c0228023163236741df8083001200cc008400981d2287c00e801b142e002402c401d80ba2e5471a801c8047001471080030c6a01cc0318bb3000201246618b2b00d6047c0228c23044e010403680a2800f286c6a68667000e008c00d8a1700fd00a60318bb3000201246618b2b00ae01840038d4a802f00040248cc316560a6c0588073000a388450d8d4d006a008c00b80c1142d005e079800900be285a001c0171876000a00bca1b1a9a01a4003c00d143e0f0c00080b10536012401a8cc314a200a40054003801a312c039806317660004024803b007201ac6618017193200147108a1f1b66009401f805d009e38d45da8c0507c2012c034800700062382003cd4b008a1624003800900e100060008a1e8043042c01040758012040200ac01500060592005c00b03c501b600881f900d9013e027817c80e7002c5a1406f8006002c20b406b80062ba2034c00710fd019e00581b9142d01963d6801a80c7002c1b64061800e27da02bc0071541015600880211359014e2a7801a80a32c2c010404d812e006a024ca47142d01160fc89e2808307e44fd403f8cd20042018c031003500f606b8020805f1e5c00d402b8156006a012c1730021005e00887c90041003e05380208003004400181f90042003c0058007001a312c5a1836d17922fbc49880011a961ce450d86350e7e285401d80051c4219a402e8a231c6a32645da87eb1876268c32d804b154221fc611811f13c6005c007800b000e07e40108a170012001471080011a960034625836d17922fbc4988a1519321fac4d18aa1143618d45a187390e7e30ec025887f023e278c01d805d176a38d45118cc3004a00ac007800b000e285c0fc8cc30296079c0008a1b000a003443582b5032206846a58bc917de312c64c8c3b009621fc1b689310fd6268c550829b1c6a288c01d805d16861ce431a873f1c420efc04184bb01a20a5402b843e805736740f4805b0dea18aa00bcabb0b7e203c11389fb0146071c4ea878f0dea0d5a000c00b001e00345e48bef19321fac0008a85009a330a000c00f00160084008801b002a00341b68bc917de24c450a8565143e32643f589a3002e04e46a6800116860f0c3cb80051c42008c041829b006a044c1bb816301f1005e00780030036002c003804f002200840068a1f16860db45e48bef126228542b28c990fd6268c5748e35127605cc1e18797000a388400b8095012e191c109802b1986078c4fb89ad005e013c0088009142e006c50f8173144600ec50a87970aca005c04a80970c8e24ec0eb802b01e218641e1812f006a037401f81ef022600c415e80830a3a0b9c2318069057100be6ce80408057244c5114017809e006c0108a1f1446285449d85650f2e00ec0ca80a700aa244c288400d944612840068a9714350036005800f0042013c00a8a17001200440c481d318761f2450f866902e636cc0068a23170e128471a8c9908a62834661804916560fc4205894b02be19ec01583a9002e0dec51e4017801e285c00580030022013c0108a0d001a102c64c8cc300922cac22983f11c6a36cc50f81730cd230ec0e981890f92057c33d802b14462e1c6ce802f123a2ed40e08016805f008414d852508960692015c011009e000c01087c9078a0efc33a85251b3a187c04580168047000c0088021143e38d43348ae91b3a01144868022802700840018011143e3674085803c801b1ec4511400594460fd400284a112a90016009800f0016001c0fc801100062d0c1b68a1f00762ecc64c800d00ba2ed460287eb13462ba40328e350cd236cc6ce80e3013a206c4fd805100da154400780090016000c50f8005007600340158053189600bc0438c3b19862aec01a846b09020f0c64c8bb50f0604041f083310aca19e4195899280bb0044010801b027201ca028c1f905e607c2015c0110016001c0fc863506da287c5d98b431c6a19a46d98d4b00a21ce439f802b001203fa015cd9d013a0a6c0ae802f0056330c59581e310fe05a402e405394460fd424086b48027002407f400d82d6285c004802100ee04b42108af2800b199c5118005001a004c029400d800a1eec60f80110042285c00d81eb00ee0b140068a1f0272) (ReplayFast.packedGroup 0 0xa25000a3884006803b00c60004058800317962fbc02a80491986))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000008000004090000000000004000000084004000020200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000008000004090000000000004000000084004000020200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000004090000000000004000000084004000020200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 74, 86, 91, 122, 172, 175, 182, 207, 230, 234] 0x44000008000004090000000000004000000084004000020200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
