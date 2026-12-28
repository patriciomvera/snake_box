import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xea1b432863) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfadee3da)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1f21e434859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1d22a4538a5) (leaf 0x128e4a492))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32462845)) (.fork (leaf 0x1da1f43682d) (leaf 0xb7567236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d45a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1c23746d89d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x54028)) (.fork (leaf 0x1822c456891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a424829) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1b627c4e89b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ae34c63897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1da2c4568ab) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1e43a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23a46c879)) (.fork (leaf 0x15229451885) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c71863)) (.fork (leaf 0x19a27446885) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x2b5)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1b235469895)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ae32463847)) (.fork (leaf 0x10c16f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10d1f7)) (.fork (leaf 0x1c22844e821) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a44c889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2cc51893) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822f458841)) (.fork (leaf 0xe21b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b458871)) (.fork (leaf 0x17a2744d895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23644c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1da2b45282d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a625c49883) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(start h 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x15687c)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c31847) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16e27c4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1f43d85b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1622a452889) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a31442845)) (.fork (leaf 0xfe1c43784f) (leaf 0x11c808))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x15226444887) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x73)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1822fc5e8b1)) (.fork (leaf 0xda1ac3182b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12681c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622b45288d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1131cb)) (.fork (leaf 0xea1942a835) (leaf 0xc6585308))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x16a2a452885) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da394718a5)) (.fork (leaf 0x12223c46889) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xc21741081d)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a432849) (leaf 0x1822f4588ad))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1c62ac538a3) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x13a23445885) (leaf 0x12b826))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x9a11406805)) (.fork (leaf 0x1ea2d459835) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfa1c43684d) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1be36c698cb)) (.fork (leaf 0x3043085109211421841802) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023f4788e1)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a25449885) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc216428849)) (.fork (leaf 0x1f62ec5989b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x181efc2a8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xea19431825) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1aa2d44a885) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd259d244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1622a453829) (leaf 0x129e4c496))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x19231442845)) (.fork (leaf 0xfe1c437867) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e23c43883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x43)) (.fork (leaf 0x1e22c454891) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1d21a424829) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1b62744d88b) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3785f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1d432855) (leaf 0xc458123c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21a433849) (leaf 0x1822f45089d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1b22844c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ea354698c5)) (.fork (leaf 0x10317b) (leaf 0x124818))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0x1e21c437851) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1c629c528a3) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x5209404805)) (.fork (leaf 0x1161b3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x20230458841)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c458871)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12781e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x2023fc708c1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1dc33837) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x107145) (leaf 0x10f1fb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1a62cc49883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x820fc1e83b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x18c7112ae)) (leaf 0x1fa2f45d83d)) (.fork (leaf 0xde19c31827) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b817) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1b634c49853)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f46e87d)) (.fork (leaf 0x1d22c454889) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1fa3746689d)) (.fork (leaf 0x13222442809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762d459833) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1822fc58841)) (.fork (leaf 0xf61ac3184b) (leaf 0x119882))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e23bc58871)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1da2c45682d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xc216428821) (leaf 0x15229c14827)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219424829) (leaf 0x1822fc5e8bb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b46686d)) (.fork (leaf 0x3605009912c25044018) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1be35c698c7)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1f23d46c879)) (.fork (leaf 0x1c62ac51883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a24446885) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ea2d452835) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1da1c43682d) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105209411822042804) (leaf 0x128820))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023e4708c1)) (.fork (leaf 0x1e2304588af) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e2344668c9)) (.fork (leaf 0x1f21e43b859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x2023f47d87d)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc21742884d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda19431825) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1aa2744a885) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e2384688c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1622a453889) (leaf 0x12964b494))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa32462885)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1161f5)) (.fork (leaf 0x14227c4d88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e23c44887) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x5d03a)) (.fork (leaf 0x1822c454891) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a424829) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13a26c4981b) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23846c8d7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21d42a835) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a29451885) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b446885) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2cc53837) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b9)) (leaf 0x1fa3045e89d)) (.fork (leaf 0xe21a433849) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc36851) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1161f7)) (.fork (leaf 0x1c230450899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1201c02803)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4688b1)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1b23244c859)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21dc2b837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x10e1a5) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a626c49883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfa1d41e835)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x15787e)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x15229444885))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622a452829) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1151c5)) (.fork (leaf 0x1de1fc3886f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744c891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15226444885) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x7c078)) (.fork (leaf 0x1762d4598a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1ac3184b) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x11419b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea15429845) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1da2c45688d) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1da3446688d)) (.fork (leaf 0x108175) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1ca2a452885) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a22444788d) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x1c628c31823)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1762b45582b) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c629c51883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c50861)) (.fork (leaf 0x15a2744688b) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11e21c07807)) (.fork (leaf 0x1ea2f45a835) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21b42682d) (leaf 0xb55632c4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1be36c6989b)) (.fork (leaf 0x14a23444885) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f4708c1)) (.fork (leaf 0x1822c4578a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f21e43b875) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423807) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2a453827) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2644a885) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf21a42c849)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1558fa)) (leaf 0x1fa3045e8bb)) (.fork (leaf 0xde1a433863) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23a454869)) (.fork (leaf 0x16e2644b893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15229c44829) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa33462885)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c23746a89d)) (.fork (leaf 0x14e25c47887) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x64048)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xf61b435863) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1762744d81b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1f23646b899)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x12223c4380f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x63e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c24829) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1151c7)) (.fork (leaf 0x1e21c436869) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1151df)) (.fork (leaf 0x15626c4788b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10815d) (leaf 0x11221404805)) (.fork (leaf 0x1ea2d459895) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21b43284d) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f47c8e1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1141fb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a2644a893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xa213424845)) (.fork (leaf 0x1762cc5589b) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(finish h)⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x18ff182b0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee19c31827) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e27c4b817) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b2354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1d22c454829) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10416f) (leaf 0xbc571238))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1c23045089d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15222442809) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762dc59893) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x2023045f841)) (.fork (leaf 0xd618c2582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b474871)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23846c899)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1da2b45288d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1e43b837) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15a29442825) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a62cc4a893) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(inc h 63 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1822fc5b83f)) (.fork (leaf 0xf21c434829) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1be35c69897)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1131ab) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x360680c918c31044048)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x2023e474879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d639471863)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12223c0880f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3105209411021441004) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x42004)) (.fork (leaf 0x1622b454891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1f21e43a869) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1622a4538a5) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d2394648a9)) (.fork (leaf 0x16a2644a885) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23c474869)) (.fork (leaf 0x16a2744a885) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234466891)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x15229c52829) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1c43786b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1e2304588ad) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21c434849) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1762744d893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x19e3346584b)) (.fork (leaf 0xf21d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c51863)) (.fork (leaf 0x13a2344280d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x2b7)) (leaf 0x1fa3045e8ad)) (.fork (leaf 0xf21c434867) (leaf 0x1422744c895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1422644b895) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc36869) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1141f7)) (.fork (leaf 0x1822844c891) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x15226444809) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16e2cc51833) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023045e841)) (.fork (leaf 0xe21b43582d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c474871)) (.fork (leaf 0x1ba2744d895) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f236464899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1da2b44682d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x16a2cc1a833)) (.fork (leaf 0x17e2ec598ab) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(start h 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x188f0a2ac)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c31827) (leaf 0x13225444885))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b887) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1f43d83b) (leaf 0x123896))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023f4768dd)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfe1c43782f) (leaf 0x11c888))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf3)) (.fork (leaf 0x16e2d459833) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1822fc5e8a1)) (.fork (leaf 0xf61bc35863) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e23bc76871)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x17a2c45682d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da344668c5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1622444788d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1422741081d)) (.fork (leaf 0x16e29c4b837) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a432829) (leaf 0x1fa3b45e8ad))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1d2364688c9)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xc057923a))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c62cc538a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a23445885) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x6a0940a805)) (.fork (leaf 0x17a2d452835) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfa1c43682d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x113183) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023f4788c1)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc3a859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e2a453827) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16a2744a893) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe21a428849)) (.fork (leaf 0x1762cc4d83b) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf21d434865))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23a464869)) (.fork (leaf 0x13225c49887) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d22a453889) (leaf 0x12a64d498))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x14e23c43883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xc3)) (.fork (leaf 0x1e230458891) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde1b435863) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1ec3783f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1d432835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x15a2a452885) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x11518d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x2bf)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433829) (leaf 0x1fa3745e89d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x104a07) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1131c7)) (.fork (leaf 0xe21b434851) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1c62ac528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x9211404805)) (.fork (leaf 0x16a2cc52835) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x20230450841)) (.fork (leaf 0xfa1c436865) (leaf 0x11a884))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e234458871)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12789e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x121812))) (.fork (.fork (leaf 0x10c145) (leaf 0x110a1f)) (.fork (leaf 0x15229c51827) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x158880)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee19c31847) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e25c49817) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f45e87d)) (.fork (leaf 0x1622a444829) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32463847)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744c821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1922a444885) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762dc598a3) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x2023045f8a1)) (.fork (leaf 0xf61ac3182b) (leaf 0xb0559232))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1422744d88d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c236464899)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x120810))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ca2b452885) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c718c7)) (.fork (leaf 0x1a625449883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [128, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xf21c434849) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b45686d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc778df)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744888d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43282d) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6989b)) (.fork (leaf 0x3105209411821441004) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233464891)) (.fork (leaf 0xf21d434859) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ce2dc53827) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23a472869)) (.fork (leaf 0x13a2644a815) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xe21b42884d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea19431845) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23a454869)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1e234464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1d22c4548a7) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ca32462885)) (.fork (leaf 0x1de1c43786b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14e23c44887) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x60040)) (.fork (leaf 0x1e2304588a9) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21e434829) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1e43a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a29451885) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x2bb)) (leaf 0x1fa3045e83d)) (.fork (leaf 0xe21a433829) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469895)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x19231c43847)) (.fork (leaf 0xe21bc34851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe37c6785f)) (.fork (leaf 0x15623c4688b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10a20c02803)) (.fork (leaf 0x1141b3) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822c450841)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a458871)) (.fork (leaf 0x1ba2744d88d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23644c859)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023fc788c1)) (.fork (leaf 0x17e2c45788f) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1161a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a62cc4d893) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xfe1dc1f837)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1578fe)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde19c31847) (leaf 0x19231444885))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2644b817) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae34c49853)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f47687d)) (.fork (leaf 0x1d22a452829) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1c43784f) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444885) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x7f07e)) (.fork (leaf 0x1762d459893) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xde1ac3182b) (leaf 0x119802))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc688b1)) (.fork (leaf 0x11519b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622b44682d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3346288d)) (.fork (leaf 0x10c175) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x16a2b452885) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a625c4a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x7a0d416825)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1822fc5d83f)) (.fork (leaf 0xf21a432829) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d43685d) (leaf 0x12581a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762ac5182b) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1f23d474879)) (.fork (leaf 0x1c62cc558a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xd212414809)) (.fork (leaf 0x16a2944a835) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1da1c43684d) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f636c698cb)) (.fork (leaf 0x18a23444885) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x2023e4788c1)) (.fork (leaf 0x1e22c4578a9) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc34859) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e29c51827) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x19a32c2684b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1857032aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433863) (leaf 0x1e23bc3886f))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49817) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d22a453829) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca33462885)) (.fork (leaf 0x1de1c437867) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x18e25c47887) (leaf 0x129822))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1101bf)) (.fork (leaf 0xda1ac3184b) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x1b62744d81b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x1ea1f43a835) (leaf 0xc5d84306))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2a452825) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394718c5)) (.fork (leaf 0x15e27c4780f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x820f41081d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [55, 56, 119, 120] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21c434865) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b22844c889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a232462889)) (.fork (leaf 0x1e21c434851) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c629451883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x116a2b)) (.fork (leaf 0x19626c4788b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x5a09406805)) (.fork (leaf 0x16a2cc4a835) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x400608be1702c050040)) (.fork (leaf 0xe21b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14624c42883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f47c8c1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0xccd92242))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1161fb)) (.fork (leaf 0x16e2a453887) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225449885) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x19231c24847)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x1fa3045e8b5)) (.fork (leaf 0xce18c23827) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e25c43817) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x1d22a444829) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae32463887)) (.fork (leaf 0x108a0f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1822844e821) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x15226448889) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1762dc59833) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1822f4588a1)) (.fork (leaf 0xfa1c43686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b468871)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23846c859)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x15a2944682d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xc958b240))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ca2d452885) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4b893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x1da2b43682d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 96 [94, 88, 80] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1d21e438869) (leaf 0x2023f4608bd))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4e89b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fa1f43685d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622b45588d) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1e43a865) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023e46c879)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ca38c51863)) (.fork (leaf 0x15a27446885) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32462885)) (.fork (leaf 0xfa1b42682d) (leaf 0x11b886))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3105208c11021441004) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x4c018)) (.fork (leaf 0x1e22c4568a9) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43a859) (leaf 0xd0599244))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x15229c52889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1aa2644a885) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c1adc321195d0c4e189835b822a0d6e1a8835b99320d6e64d835b99220d6e649835b99060d6e637835b98d20d6e5d68c6a802b00541adc35306b70d541adc01706b70d5c1adc32306b7353c1adcd2906b734cc1adcd4d06b734e41adccc306b733541adcce506b733d41adcd0b06b7348c1adcd0506b7341c1adccfd06b733cc1adcce306b7334c1adccc106b7197c65d4017802e0d6e1ab8cf6802f005c1adc32319cd005e1aa8017802e335a1aac35306ab0d74663435386a60d561908cb086a70c4c1a9c35b193d0c4e08a831386aa321208acc7d022b0c4c63f4015802a04566948d34802b0d4c00ac35d002b005c00ac357002b0c8c00ac321002b0d5400acd25002b349c00acd11002b344c00ac115002b32c400accc7002b335c00acce7002b33dc00acd09002b342c00accfd002b33d400acce5002b335400accc3002b32bc00ac01506bf32141afcc9906bf324c1afc62516fd005663e8015802a31fa08ac35b022b0d5408acc9d022b327c08acc93022b321408ac11518fd0d4e1a9835f86ae0d7e191835f802e0d7e1ae835f86420d7e1ad835f86aa0d7e1a8835f9a1a0d7e687835f99f60d7e67b835f99ce0d7e66b835f998a0d7e663835f99720d7e658835f993a0d7e64f835f99220d7e643835f804a0d7e6348c6e86bb0c841aec35f19650c866538321864232a21a9c35706a70d4c67c435799d60d5e0018cec86a70c8c1a9c35319d10c8e66d8323864633721a9c01706a70d4c66c401786c6005e1af80179992005e66580179972005e6598017994e005e00b8ca886a70d4c1abc36319990d4e1ab835386a632da1abc35d06af0d5c652435d86c20d761ae8c8e86c30d941b0c36118f50d968158365a052319a1b1c35306c70d7c65a435386ae0d4e1a98ca286af0d741abc35719190d761b0835d86ba31e21b0d02906c3409c632435f86a60d7e1ad8ca086a70d5c1a9c35319150d5e1ae835786ae31da1aed02706bb4094631435b86a60d6e1aa8c8886a70d5c1a9c35318e90d5e8128357a04631821aac35306ab0d446394353a0460d4e8108c5e86a340841a8d01f18b90d3e7fb834f97223fd2005c00b1dc50d360058ee08697002c76f434980163b721a1cedb00172e2476b40098012002e604800a867b002419ecc070015001e0048007980a002a002c005000f3004003432d800a0cb65ff800686570014195cbfd000d0ca6004832997aa002a001c00500072f1400340018002000e5e18002864f0004193cbc100050c960008325977e000a191c00106472ef4001432180020c865dc800286270004189cbb500050c465c9831197162e8a187cb91061f2e245d0430d97160c365c98b9e86172e24185cb9117390c2650e800a85f7286c00542f39432002a175ca1700150b9e50a800a85c7284c00542d59422002a158ca0f00150abe4f2800a855b278c00542a793c2002a150c9df00150a6e4ee800a85332764005429393a2002a136c9cf0015099e4e6800a84af27140054255801609564e080088493002c124c9bd0011091e005824793760022122c97b000d09064ba8006846725cc003423192de001a117c969000d08ae4a18006845325040034227927e001a110c93d000d083649d800683fb24dc00341f1926a001a0f7c933000d075e498800683ab24b400341d3924e001a0e8c925000d073e4918006837b248400341b7923e001a0dac91b000d06ae00381ab923200120d4c0070353245c0024193800e064e48a8004831f001c0c7c9130009062e003818b922200120c4c0070313243c002418791ce000a0c2c76b0005060e3b4800283031d9c001417f8d72002a0bec6b7001505ee35a800a82f31acc00541778d62002a0bac6af001505ae356800a82cf1aac00541658d52002a0b1c689000505762f4800682b7179c00341598bca001a0abc5e3000d05562f0800682a3177c003413f8bba001a097c5d9000d04b62eb8006824f174c00141258ba2000a091c5ad000504862d58002823f169c001411d8b1e000a08dc58d000504662c58002822f162400141158b0a000a086c45d0011040e22d80088203115c00440ff88aa002207ec453001103ee228800881f3113c00440f7883e002207ac41d001103b620d800881d3106400440e1882e002206cc41500110356209800881a3104400440cb881e0022063c40d001102de2048008816b101c00440af880a0022053c40300110296200800881470ffc00440a187fa002204fc3fb001102761fc80088137002404dc3f700150266004809987ea002a04bc009012f0fcc0054095801202561f8800a81270024049c3ed001502461c68004811f0e2c002408d87120012045c387000902261c28004810f0e0c00240798702001203bc36b000901be1b3800480db0d94002406b86c60012034c35f0009019e1ae800480cb0d5c002406386aa0012030c3530009017e002805f869e001a02ec00500bb0d2c003405b8656000202cc1d3000101560e88000809b073c0004049824e0022023c1250011011609180088087047c0044041823a002201fc11b001100f608c800880770404000403981fe000201bc0fd000100ae07b8000804f0284002402381360012010c0990009007e04b8004803b0254002401b80d6000200cc0690001005e0338000802b0114000401180820002007c0390001) (ReplayFast.packedGroup 6 0x107e20f849982161266089849996fe12662fb849990561266250849995a612664c3849996a21266120867c883f2e5c20fcb83083f2a2c20fcb59083f29cc20fcacb083f2b3c20fcc03083f0afc20fc81f083f107c24cc499095312a4270c4a116fd13462e088d889532e5c254cad3095312a4268cb5109a3268c1f144ad92a612b64a4830c89532e5c254cad309532d44254c9a3095308bc254c3e709532cd4254cbf9095328cc5c74499928a1262253c3e3094f0f84253c06f094f01e4185441f9706107e3c8841f89a21f6a119c29704670a44119c29504672e5c119cb5904672e0c119ca8b046712a4119c233083f303420fca09083f129c20fcb8d083f2b4420fc4ad16a508ce5cb8233970608ce5458233883e08ce5ac823394e608ce56782338466138618884e1972e13865ac84e19706138654584e195a213865a984e1947a138652484e1895613865c684e192c62dfa119cb9704672d64119ca7304672e0c119ca8b04672b3c119c23309c328fc270ca4b09c312ac270cb8d09c3258c5bf44ab887612aa24ccb9709332d6424cc94f093108ce5c18233972e08ce545823396b208ce5398233959e08ce5a6823396a608ce11984e189422dfa26fc34109bf12c426fc3e109bf14fc26fcb2908ef28e423bc477171d136e07d84db820212e2269c4b909a72fec25944d18c1a2dfa264c221061912a65cb84a996b212a653984a9970612a654584a9959212a656584a9895213265cb84c996b213265c184c9951613265a984c9988e13265c684c9941a132625684a6897f267418644ad947a12b652484ab868212ca254cb8309532a2c254ca7309532d64254cac909532b4c254c4a116fd129e20f84a793de0c42250cb830943255c250c94d09430c34250c791094318343ed449d883e126e378831089330c3424cc99d09332b4c5a8449793de125e4fc8310891f0a44247c2ab0785123623984b0890f16045be4465952a11965468465970611962768b96887f10f421fc43f08cb1684390445f8736117e2e38b8e88bb29cc598445b8982116e2638b3088b31b3422cc6bd0621052e0a581c088af145422bcae3172d11560e48453832e11460cf830e889f02145c7444d8ad22e5a225c7390897066c225c31108970cf4187444986ee11261b8830a80af2dfc02bc04f00af015c224cb7d088f17f431844378ace2e5a20fcb83083f1ba420fc78f0fb90bc61788306883b2e1c20ec3c510d9043e085810f821e106e4368b8688332b2420ccc4b158d0c1e1838b8c882f4074816400180023d5a20ac0011ea9104e0008f52882300047a8435d86ba3882207c35d1c3d10361ae8e1c88130d7470d440786ba386200ac0151b5d0d6e1ad8d9a880b0d6c6cc440386b6365a200c35b1b290c961928d7487ff0c946b943fd864a35c21fdc3251add005e00b8d6287f3005c6b0435586aa351a1fbc3551a890d4e1a98d1c87eb0d4c68d436986d234021abc35719e10c8e1918ce086270c4c668436186c232fa190c3211959045608a8c8286a30d4463843f386a231ba1f8d01f18b50fbe5c98ae487db2e4c54f43dd971622a2172cb8905c90f6e5a483db89120f6e275856887b32df41ecc02d07b32e9401743c7894a0f1e2a883e8878b1a9c5bf43c390ea2e1a01ac03516f90f063c683c18f320eee11e8b82876310ec1d6c341075b11cc25843ab96fe0eae2d083ab8bee18c21d1ca7315950e7e5c8839f94ea134a1c8c367072302b41c8c6310723165c5be438d94e62b0a1c5ca8b15890e265c283898c960e2656e87fa870f1bac1c3c6f506210e165c6838585a20e1619a82fc870726441c1c82d16510e06539838194ea08621b9c81706e72b54596436d945e0db6518836d826e07021b5cb8306d72e341b5c0e106d703a41b5c48b06d712341b5c2ff06d708e41b5c00f17310d962438365891e0c3a000cf4d000300047a7435d9c260d761938e14802f0d5400bcd4b002f005c1ae435586a60d561aa8364802f0d5400bc0171a450d4e1b4835386a6340a1aac35306ab0d54683436999f60da667e83678bf62dfa1b2cd1f06cb34a4698435386a60d961ab8cf286a70d4c1b2c32319c50d4e189835386a6334a189c36106270c4c660436199720d8665d80838b86020e0418b7c802b0d6c00ac0151b390d6e6c7835b8652364200ac01506b7005c1adc35506b7362c1adcd7b06b734a41adc35b06c334cc1b0cd2106c3348c1b0cd1306c334141b0ccfd06c3188c5bf435b864a0d6e00a835b86260d6e1a9835b86460d6e1aa835b86ae0d6e6c5835b9a520d6e6c6835b9aea0d6e1b1835b9ac20d6e6a4835b86b60d86660836199a60d861b0836599c60d966798d0686c735ec1b1cd7906c72f4c6a8436186260d861a9836186460d861ab83619af60d866a483619a960d8669c83619a620d8668f836186b60d86660836199a60d86671836199e60d8668183618cb233f21adcd3906b735ec1adc65b197500561928015802a35da192cd69064b0c946b54015802a0d6e1aa835b802e0d6e6b2835b9ace0d6e6a8835b86b60d8668283619a460d861ae83619a920d7e69b835f979a34e21aecd291a650d6e6a8835b99f60d6e5e48cfc802f0d5400bc0171a150d561aa835b86ae33d21aac35506b70c8c672435586a60d561aa8cd4802b0c4c00a435386260d4e1a98cc28627)) (q (ReplayFast.packedGroup 6 0x2204773476d8286070a161cb870587044c161476b8d9210fa3b4c7db17051d9e3598b7e8e930b0c5c34747800a0c3239ec1330e7b05242a5473b9ffe1cee23290008e672e5c399c5f30e671b94399cb870e67212c161473193322cb2396ca810e5b14e4598426384c62e1231ac63516fd0bd617a8b988e2f11ec1874715826e0722384c47303911b963728b968e07050c381c07d0395185e68886178c2e344a37dc00306191be625a86f9818e12c237bc1cb0def2eec0e446f581660d62379cdb10de71bcc6d9468f8d1e0722221c4430deb282c5c646ef971e1bbe46e86ef9886236a1ccc39307330e6418546ed876e1ada2bcc57916f91bae14a86eb85221bae14b86eb972e1bae5c186e595161b3a370c4650d9d1b6e55486ce8db30bfc36ccbab060d1b5e19083608b3b167439046cf96a62e5a365c37b07c11b1644684f68d87076c24f46bb826e086a17ccee505f3224477342ef9dee0bbe77c82ef85de0be617c8b988d73076c10e46b786de0f8a357c3e50d5f0f84357c3750d091aae35786aa837706ec25a46b581521ad605886848d671834359c61506191ac623981c48d5f2e3c357cc1b11c51ab65cb86ad969e1ab661b8b548d5723745c746a9969e2e5a319c63316fd19ae43a866b985221ba2d2c5a50cd51a9e1b386a796fe1a9e34b864c8d4312d4350c4b10d4303f434fc0c7061d131e263869f89822cba18fcb8f063f0c6418fcbb1063d1a3e5d781c48d1b2834346ca0109711a2e41a868b90761a2e5c2868b83b62e0a344c0b30d1302ac34246878f060b1a342c3af0d0b0ed418546838fba2e0a33ac5a10ceb2824390443f887610fe21f8b8c819b0324066c0cd061519ce4ae867388ca2b22338cb850ce3097c338c02704c5054e0af815382a60c3a1e2cb87078b0f14439466d83b6086a2d2c2ab0b4b20dc5c240578c62015e02b85a58b4a2e32159cb8705672074159c69710e50a9615282b3856619b65c3866b907a2e0a334cb970cd31fbc334c7330cd31f8c334cb530cd32a1c188445d95aa11765ac845c8ccb2e1c332c29d0581173e44b85cf913e173a330c94b0cc32554186465b970e196e085865b85020afa26acb7309ab28bc59440d3871e034e1d783e8819f033c069c0d30615127e138849f826e0872174c2e9093f127c26a4659900e195e41a8872847b2e1411ec27704c107b65c181ed83da08f232ac315171d194e5be86538066194e1818653808a194e07b830e8ca305cc187464d96fe19362d0864d92c618c2291cad70a47148c5cb4649940219262328aca8c8f16843914317862e2e3a320cb970c8320d4320cae116a518fe232863f89ba2b2a31cc63b16fd188e122830c8c432e0c310c23b0c431e64310c1ed170908ee11d8b828c3f20ec30fc8350c3f2e0c30fcb850c3f07b411d461d9706187600f861d803a08ea30dc2611709182e09c81c08c1304e40e046078286181e0a3860796fa17ee2ca87208be72e5c2f9cb650be72a2c2f9c83b16a517a608985e98d2e0afa2f3cb8f0bcf0cd42f2c2d10629178e5cb85e3853a178e26e84368bc319f42f0cc190cf5177e4ff8ac28bbb11d40e045db853a176e14885db853e176e5cb85db970a176e56a8b5285fb0bf45c645d98cfa176661086808baf0a1c15f45d584d6175614a82ca8ba728fc2e9ca3d062108e611c8b828ba329242e8ca4b0621047e5c2811f8c8e047e33d811f823e1fea2e7c63f0b9f191c5cd45cd84d6171614a82c689371ba424d45bb8b6a16ee2dd8b9a8b872e1c2e1cb7b0b871e0c43645bd90fe15e22dcc295058916de19b84b08b5f2e0c2d7c2b3046d16b623984b08b57152c25c449d9706127624e87dc8b5329cc2d4cb6d1585169e14385a788e6070211bc2371705164e5b1838a80632df4018c00d00632df4018cbb1006300c45be458f971a163e43f858f8b36163e504858f91ee22d22c6c9990a0515fe2bf8f7a8af715ec7e4458b8afe3df22c4c57f1efd161e2bd8fca8b0b26042c0c64b0cf515fe7bb857f865a3de22bdcfc50af70cf47e344eb8e6613aa28ec51d1f1d15ce28e8f908ae314747c9456987a215a62ac84b48acf2dbc2b3c55d158515862588561896a158604f854a8abb29cc2aeca750425155e33b85578cf6155e0ea8557825e0c32205c007081515563278555930a19ea2a5c4890a97120c18745498ffe2e122a2c5f30a8b181c186423f847e2e0a2a1c4c1042514f61828b8c8a5b2e5c296c5630a5b1424296c489061d034e32680d381a62e12295cb870a571a5c4364529970e14a634e852996f221b2181c30317190c065c68301860214a65f983048a4f2dbc1c6416d8de605b60b68b828a4b1a5c292c82510d914860ed821c8a3b3e2c28ec0051f19145e2ca85178d821ca228ac6a510d9112e39b844a8a170a7416545098ac6142607e85668a0f209c283c81f0a0f2034283c2190a0f076c5c24505931e140e51b8b2889f3261427cc995061913de53884f7932624ba277c22b09df1854277c22109df2e0c277c29d09db2d445cb44eb8e5e0c42273c95d0941138603e8b7c89532b1c254cc53158512864b184a192ce12865c6841f86820f82030c01d00c3129c030c06107c108ce14a8233852208ce5f48233852e08ce119841f883e27e224cc0e9061d107e5cb841f96b2107e539841f9706107e545841f959e) (q (ReplayFast.packedGroup 6 0x1086520842194862e6a182c677060b1a04182c1b5060b08c41824327867a10820ecc32703b122ce1cd88af86720f8208ac115192d22a67118e26914f388c71448a59cea39e2451ce751cf51f163e28ea291431f1475247b58f6a3aca44fc7b51d691eb63d68f708f531ea47cc47a78f4e3f023d2c7a51fa11e8e3d18fd89137388c71548999c4638b244bce751cf9225673a8e7e912739d4740488d8f8a3a9a445c7c51d51221e3e28eaa91071ed475b487d8f6a3ae243ac7ad1ee521c63d68f7490db1ea47cd486b8f523e72432c7a71f85218e3d28fd290bf1e8c7ed485b9c4638ba42ac7b51d751e663cc900e802f005c6d647938f263ff239dc73b2005005600a8dc6877f1b3c1dfc3bf16ad214e519844e80e70674039c073039521464ae8ac8909328c4424ca2d1093113c0e04847810a211e23f81c084c30334130483f899e20fe2608ac282971b440a5c6c902972df40a5c07d029520f65cb883d83ae20f60f88b508d8f1b7c363c6c706210596391816582ca1c8241cc96516fd20de50088318f0e1c82413c13d16f91fb61b387ed8bea1fb63f482128f93020c3e4c41f0f931a043e4c98706090dfe1b3837e8c77261c359459f8b2a2df22c8c59f0b2316445cd459d96fe1676391859d8f9218ea2beca8b172d14d6041853580fa14d633d8535984619e2298c9990b39107e041841f810a19da1bfc7b706ff053c1094315854e0c42045c34101150c160ad830c811714c4045c52f01173044045c5350117022c182cb25060b2c6c182c825060b205c182cb85060b144c182cb97060b03f4182c24d060b2e0c182ca8b060b2b2c182c37f060b10ec182c5ad060b12f4182c50d060b0b1c182cc0f0a8d093614882c681fb280407eca0d0961022e298808b8a5e022e299808b8a6a022e5bf808b92ba022e4ab808b92ce022e4a6808b92c6022e20f808b87d2022e1f0808b8226022e04580fd81fa09363e9824d849a0c161b383058bee0c162fa830596fa0c160a18212849b19dc126c681049b2664126c987049b2e3c126c30d049b0d8c126c003049b1654126c5a3049b2df4126c2d1049b1bd4126c305049b01ac18540fd8a6203f629780fd8a6a03f618a80fd86ce03f607e824d96d6093218ac531062b14cc18ac535062b0c542bec6770afb19f42bec0830afb1fbc2bec5a70afb07142becb850afb04c42bec1450afb094c2bec6a10afb04dc2beca010afb1f9c303431593320c564c38315971e0c563f68315861a0c565be83158b2a0c5631d831586c60c560aa83158d020c5604183158b4e0c5618a857d828e15f6169857c849b14c4126c52f049b14cc126c535049b03f4126c827049b0934418c9991063261c418cb8f10631fb4418c30d10632df4418c5f110631654418c831106f18ec41bc363106f051c41bc155106f1a0441bc57d106f020c41bc2d306290936298824d98220936299824d8a6a0936126883796fa20de0a188378fda20de2ae859d945a2cd2126ca01049b14c4126c52f049b3044126c535049b20c4126c147049b04dc126c145049b1784126c7ef049b2e14126c513049b1464126cb97049b0c3c126c425049b09342cec4bd0b3b0e042cec0e10b3b2cd42cec2ff0b3b29842ce424d849a20de16388378fce20ce345887890631574418c2131063087c418c6d11063180c418cbe30f79209e0988827904e1c2207ec4b101fb12d407ec42501fb10c407ec0fd10630c3c418c69f106304c4413c047043d0a5e1488297852e209e5cb88279706209e5458b5090132ad43904807945a2e3a20fc10b083d1ffe325854885e70bcc18847f9972e1fe62898b848a8f151c3fccb970ff30fcc370413f827e15223fbc1510fef055c2a447f5808e086a3f9c5430fe7010410c47ef8c861fbe325830c8fdb2e3c3f6c0810bcd1f8e0f187e28fd3050c5be47e78f0e0b1a3f1c13104351f6e2be8b7c8fa7020c3e9c5bf0fa7171c1fcc5e716f90fce14f83f390962e0a1f8c5f90d650d8e5bf83638c620d8e31d8363929a0d8e4ab836382a20c321b0c59516fd0d6e0ed835b83ce0d6e5c1835b95160d4624d87dc864b1a145cb43219a5234ba00ac015002f0d6c00bc01706430d4c190c36906430d5c190c32306430c4c190c36106430c84192c115064b325c192cc93064b3244192c5a316fd005e00b832586aa0c966948d2e802f005c192cd89064b0ffc192cd87064b0d8c6ae4115822a0c961a8832587e20c9662c832598ae0c961f9832598d20c965d38c6a802f0c9400bc01707f30fdc1fccd3907f334dc1fcc3f90fa72f346a847c58f8a1f4e5c287d39d3a1f4e40c8e9e8f8b3a743e2c27b1d3d1ed63da87c5970a1f163e287d3970e1f4e75787d3852e3ab23dac7b50fa72e5c3e9ceaf0fa7212475647c59d5e1f162d28eac8f6b3abc3dac2a51d591eb67b687ad86563dba3d4cf970f53266c7ca47a79f7a1e9e0038fbe8f4b3f3c3d2c4431f991e8e7ea87a380123f5a3ccd00b0f3340343ccc7990f432b7c5c24799a01a1e66291900a8f273fe43c9ca751ff51e3e0ed82188f170e843c5c3a516591e0e18787838a961e0e21384b28f03078c10a477d958a1df611388b88ef317bc18641218a96113208cc121023304645cd469f89621a7e0e4869f896a1a7e051869f82621a7a3b9c08d06151dc62328771951610da3b7cee50edf) (ReplayFast.packedGroup 6 0x16c00745d186521742007c19d001f065c007cb99001f0c3c007c0e9001f0384007c235001f003c17f48ef826223be47788fb81b20c3a47ac14311eb04c447ac14511eb2df447ac6a111c70d0447148f3941223ce44d80fc91df04c4477c499077523b65c788ed8102121a2f2c3670bcb02b42f2c59f0c610bde77c82f785ee3bda243c5e5171d05ae0b5848782ce20020bac175090d13260a884c891d727fc5c648e982a608da2c1cb7d0b071f6c2c1cc1b0b05239e545876891cb126c39148e3868e238e19c88e391be2e3a470c6b311c32a4c3b448658106219246fcb8d11bf165c46fc87f1169237656188dd958a237653888dd95260c32461c9ed118523260ee821c918727dc18848ad86ce22b605685789157077410d48a995162e0a3bcc5ff0ef1229e5c688a793da229e56288a7855a22da452c8f11735228e21188a3885e0c3a450cf9f1143221c7d0489981062266042889980fa22622dec5bd16f90a66561829985322b2244cc579113321fc5c745d38622174e2e98898913f258c2ef489b86822e3244cca870d9d16f62cb85bc910f2694443407780ee08fa21cc595106d10b621c842d885a0c3a44bc2df081522561f3889597e20f92449c9570619223616c840a90b72e3442dc96310b72e3442dc87f10b727fc42dc59710b5222e543888b93da2b12443c9a30619220e5c288838896200243ec34110fb1104258487583a20c323fcc82f0ff320ec3fc4871810621c63af81c290db143c436c51910d72e5c435c835170921963af81c08d970d04365486386ce18d242fc04f16f9216e47c88b480a3014442dc8c316f92156342885588920f9a26dc4db10ab118c0e4484996fe21262d0863290733c4479548199e223c9a3e4ceeb1df510267758f00868710241a145899c8e1622191c3231c6d12866e78de8880336946db435386a610021b5c0c706d50c4e4ae84a0849b09345c34115822a0c4a1fac11507e90c8608a83208f6b04543da47c5935e22b22e5c9af0b95135e52788aa86ab2bac57442b5856a135a190c32106a91ed61908d4087eb0fd43da4313862634f23dac3131a851e663cc9012869f3fac1a7457f8afe3f8a2b8c5710f69000679b80008f473c2c790400b80163bd23c9c7930f45161e7208e5886bb37e41ae43ff9bf2161a00ac0151bc10ff600a8dde87ef0fdc1ff435586aa0ff2189c3131a591ea680a90188af715ec7f045738ae61ea23dac5731f551eb62b98fa48a3b14747d147a98a3a3e9a189c3131a2d0c8618983208f3340243cc434f9fe60d3a2bfcfb50afd15c67b2857080033d2c00044159e8e1052209cf4308251e9e7a0841288233cfc20847a59e7a1042005ced300150d36767834c86973b2c1a543499d8e0d221a1cec306851e8e74c87b48f433a543d0440f9d22103a206ce8d0819102674484088f2739cc449473b9cda225236bce69112d162e73288a28b133984452435d9c1e0d722c3ce1106b9101e705840686d3381c1b443579c060d5a191cdff064510166c284048807360c20144019afe10021ffcd5f07fd0ff66ae83fe87f735641fe43539aaa0fea190c35306410fd61fa8320822b045436b4417a036105a1a7c73b069f0d3c3c9457f8afe217a2bdc57b0f4515fe2bf88628af715ec3d2457f8b12161a2bdc57f0af516267dd88648aff3ee43d345718ae221aa2b9c57310d9147628e87a88ae316242b845738b1615ca28ec57f0a3916262c48f888b17162c7c3457f8afe3e122c4c7c90b11162e3e2858a8aff1eb42bf47c99ed621c23e2cf6910e91eb67b387ac8f6b221c42a47a1911621f2207c88d11051036450889e88131f143da435d86ba216a203c40f11310da6206889a86af10244534323880e22a2189c36906270d5c189c3130645148e29187a086fb0df43e4c839171909ee13d87c990322e121b5c0d906d51cbe04287c88cd31cbc334405780ae2dfa1d5c11307551bd623888c886570cac37a424d84d209323f6c5f70fd90a5e14a82968d8b28bc4244607826e181a32cc659170d187e19586c4878b042c1e244d5904613522ebc5a50c3d17362eb8b868b9317345c345158a2a2e1a1edc2a507b513de04185c883070cac27b411983060462335c66b170d14262848b9684cb09945c2425f84be2e12094c329025108d611a8b828ac7158c5cb480390062e12439c873170d21de43b8b8690df21bc5c347fb8ff62e123fec7fd17090c6e18d8b8e85ff0bfc5c648db969a2e5a46ccb4b172d00ce0198b7c805f00bc5be47d78fae2e0a400c80117091f7e3ef8b828fbb1f745c147d98fb22e0a2f5c0030bd522e645c8b8c8acb15945cb425d84ba2e122b5c56b172d22fe45f8b8c91ab001c4ea43ed88ca0fb2160c2c1170d0b261648b8691a30b1c5c342bf857e2e1a162c2c5170d160e2c18b7c8c6318c45bf431986322e3a1acc32b06b10c7618e8b8e8c6f18dc5bf402d805a2df245bc8b7171922ee45d8b8c916b22d45c6444b834e112a467c46f03811e7e0f0879f8f3e2e0a0bbcb8502ef05dc467c1791001233613f88cd82860702465c1c511970704465c19f1197065c465c0a3061d23261cd8540918b0ce425848c38b322dfa22bc52308af115c5c248c1865624ba18fc291063f0a7418fcb85063f2b545cb407980f20c7e044831e917b0a4445ec29d117b2e1445ec373172d)))) (q (q (ReplayFast.packedGroup 6 0x4dc3624a639596298e6238ac893bf03641dd4481946a120651384818902277a2a3c4570a8d297e0a38a5f8296084a1d4ca2307531b141d4c1470753274c1d4c72907530ea45c149d583c227563d8821889032624240ca2706290ea64c483a994460c52128c28104a30b2c128c48104a3214c128ca3304a32754128c1c504a32e3c128c25107530ea407949d5800e275614089d5859627564c489d58902275658389d590a6275651989d58b4e27560e289d5971e275609889d5875227564ea8a5f8ffa297e0d38a5f861e297e19c86f894b704c410e4a4f8562293e16a873294272c1c509c2e314272894509c7fd14272e3c509c3a9149d26261528988938b2e0c4e2cb85138b2714509cafb14270e04509c79f14272004509ca57142527165c189c5965e271616a89c58936271648f89c59562271652d8496923f126c48fcacf123f1c9448fca911389095e12b891e94b71e6c3ee4a5785c6126a52ac59b1169293e04289d4949b04d4525c1dd042d19a65cb8669970a19a63fe86698a9219a62758669949619a2524c4691493067c0e24a4784960872521c145147b04c42a549f796fa27de1b389f69473118c1874a2b832e28ae09881ca9443078c510c1350439287e5cb8a1f89ba287e0ee812092a7254c5c14a1d8cee2876097867a94371be450dc4b5143710bc4eb4a198262275a50bc081119924de0db893783fa1fba47dc4b111f712cc47dc46f11f7118c47d488f8daa223e44788d4915704c445542c7858e2e1a0f5cb8503d707ac49b4a1585da0c1a509caad0fb928464fc8a06941f0cdc507c475096116de21d85b6941b11545c24a0b9fce282e2e88fe4862b0c7c18ac291062917462e8836493830e5c4e049f1933227c64f88b8e940f2a2c503ca6f159d280e0cf8262924311f449049fd9df227f65f78ef693f73b944fdc2e11dcd27de0a1821293e70a4416243eb93820faa4f8c33513d50c5618a89f182ee27c62ed89ed855e0c424f5c99b13d726441f04921886a24862618921828a24824f4c8cb13d311a44f4c30f13d3065c4f4c1330395279e79289e797ee3c8a4f2c13d04251b8651e86e093c73b944f1c8891dcd0b965c782e596fa0b9644882e493c304dc10942a18d520a8615084ec8f7327ac3dcc9f506211ece3d987b98f722ca24efc49b17052776262891a93b7078440049d9818e275e080830e93ab2f3407949d38e52274e39089d393ea126a4e8c72913a330bc39249cf83ca08624e6cadb139b2b444b2429f863e0a7e14f8972862b05dc18a49cb8da6272e35f83109393020c33b49c7884a12da4e2c6c10621193e5cb864f927e0d6a067c64f019d270e59489c398762cca4e0c38f061524fe5cb893f95a224fa4dfcad5137f2b444dfc35b170926f65458aca937701f446649b7870e26de004816c819f033c4dbc645136f0cb41864885888216da03dc885118101d603a807b80f62e6207cc0f9063926d618f89b5852226d659889b5902a2e124d9c67b13671d2c3fd49b193de2b124d7c4eb135b1e6c40049ab8fde1ff24d1c9871651267e0ed899f819e186a4cec339171d262e513898b946a0c424c4c3f3172d18165008605926a24f22f8c5f10c0b1814186498180da08ea2e9cb970ba715242e9c7fd0ba705f42e9497d95a625f6568897d893625f63ee897d8fae25ee0ab897983fa0c32264c241099125de4cc8b8e92eb205c4bacad5165d25ce0f0897383b615224b8c98712e3265c4b6496f8c062df24b6c30d12db1fbc4b6c5f10d0125ae4c78b8e92d30c7c4b4c29112d32cbc4b4c817170925965cb8965852a2e124b0c08312c317044b0c5dd171d257e12581ca8917122c4afc485061d254e1488b8492871fbc4a1cb8512870c344a1c1db1287191430d49418c9e2506322830c927f0ac4372493d8e4e24f660a87229277020c33f4939970a24e60f18937832e098a49aca23126b28a424d493388ea2e3a498c7d71263055c3ee45b18b6219fa228cb8508a3086c228c26308a304c4228c14508a10b4e77282d385a63b9a0d0cde5034306846f1492f85a224b6040802c92572b6c495ca25166124a6504889a914f090418643c1958a0f0615683c1971a0f0645383c1988622e20f6c3c103db07b45c249279706249e3598927861a249e3ce87de924b20d4492c68b124b2e14492c2ab077517ce2a585f386ca17ca491c3670c612486167840a8e731ce4490c7370621247e1338ac2923b165448ec5a1123b2df448ec9191719246e16683588db31b645c64919971e246619b88ec922f109448bc337096d24562df89138bea19da075c08301d703ac489c5f71227266c33b49118b4618c2181c3031223019c17e490f971a243e2df890f8b8e243e5be890f971e243602783848c432e5c310c2a50ac5175e31085d78bae242e1528b96818700ac061c0c3173124265c68909866e0bf2483c80b120f1fbc3404905901624163f785d892071104481c34109191946239865186821be22fecdb30bfb05846d8433187720cc619883e885eb2e1417ac19705eb07ac13241d985da076607081d885db0bb417a44bf8bfa12fe2cb8630818b267c25f40bd818a02f605e830a82db05b432840298da210e2012c025005300a417e417382e6240e06a890381ee240e39189038b460bfa480cb8d1203065c480c30f12031094480c4bb1203) (q (ReplayFast.packedGroup 6 0x1e1c1d4c3a90c8f274c323c80d12a5190619a8641873a0f8219fc5a1171907860f0833f96fe0cfe140833f94760cfe51b833f971e0cfe19f8641857e190616586418bb6190621e8641867212c22edca370bb72e3c2edca3b0bb730cc2edc77b0bb712042edc3390bb727142edc4b10bb72e342edc4430c8d0cfe5bf833f83c20cfe51d833f946e0cfe5c7833f867e176e51a85db9866176e14085db873a176e19c85db8962176e25a85db8886176e56285db9586176e57d85db94e2176e2ed8641910a19062198641857e19065c686418c82193e5c1864f9522193e2f9864f8652262a320c2cb0c832624320c50b0c830a44320cb970c832e14320c6690c83222c320ca890c831744320c4eb0c831aa4320c15d114d176e56285db8bb6190615f86418ef619061f286418596190651386419866190624086418ab219063938641972e190654384588bb730cc2edc2bf0bb71a942edc77b0bb721e42edc9890595113e1be8a7c867f257419fc96714f9078614081e183c20b2a158c3a10625099e023821484af04c4128c6f904a3275c25a41e196fe078623c81e1937607865be81e184ae07864e281e1850207862ed81e183c2094609b8251887a09460e08251896209460428251868e09465c7825191be23ca0f0c1e104a32e0c128cb7f04a311e4128c9bb04a32df4128c25704a32714128cb8d04a3165c128c5db04a30a04128c8f304a30944133c26d04cf281c133c8b504cf0cfc5cb425188f20946479825183c209465c1825196fe09464dd825196fa094612b8251938a09465c682518b2e09461408251857e09462ed825193120946227825190ce094612882678bca099e14a82678c9e099e52782678702247a0f0c47903c3095c0f0c9c503c3176c0f0c9bb03c32df40f0cb7f03c30a040f0c1e104cf04dc133c43d04cf0704133c4b104cf0214133c34704cf2e3c133c8df11e5078612b81e188f2078618f81e18502078615f81e1852207865c281e1901a078626381e196fe07864dd81e196fa07864e281e1971a07862cb81e18bb6078647981e183c2099e13382b190a60ac651982b1965e0ac60e082b1971e0ac647a86f483c30c7c0f0c29103c32e140f0c80d03c3131c0f0c28103c3142c0f0c98903c32dfc0f0c2b103c317940f0c86703c319d40f0c72303c329e40f0c31503c3078452b42b185220ac65c282b1901a0ac618f82b193120ac652f82b18e4a0ac618a82b18562190650986418c8226b65568b2e859312d4164c4830d3d095e16482579706095e5bf82578bb6095e4c4825788f2095e1408257857e095e4ea8257852a095e5c28257901a095e4ed82578e2a095e09b82578382095e0428257971e095e512825791e6095e5c2825784ae26b656289ad958626b654889ad95f626b639c89ad935a0c424edc25713b711e44edc9bb13b72df44edc28113b728fc4edc8f313b7219c22749d59706275623c89d5972e27561c588f28593176c164cb7f0593095c164c989059311e4164c9bb05932df4164c2810593142c164c29105930c7c164c2bf05932e5c164cb8505932034164c2c913ab219c4eac9db13ab1c544eac8f313ab2e144eacac513ab2b0c4eac38d13ab2a1c4eaca7513ab275435d49db970a276e2ca89db91e6276e56289db9586276e30389db8e42276e54389db94ea276e0e489db94f2275639c89da85930a04164c2bf05930a44164cb8505932034164c31f0593142c164c5db05932dfc164c257059311e4164c9bb05932df4164c9d505931c54164c8f3059304dc164c28105932b0c164c38d0593159c164ca75059329c416449d5852227565c289d5901a275618f89d584ae27564c489d588f227564dd89d596fa275614089d58b2a275647989d58bca275656189d58ace275653a89d5828e27564ea8a818e4a2a064008a8185c60c522edc4790bb72dfc2edc5db15032714540cb8d12c529f61ce88ae889f24f4227c607089f126c227c1c1089f28942274a79828e29e60a5821a938b10ec399c3410961176e1be85db96fe176e14085db89ce176e4ae85db92c6176e1d085db873a176e5c685db971e176e1a085db94ee176e51985db8962176e1f185db8886176e21885db8ab2176e5cb85db8ba2176e39985db9706176e2ed82be8e672e5c399ca8b0e671ccc4e2cafb1595176e14885db863e176e2ed89c5970a271655589c5901a2cba19fc479067f001c19fc853067f28cc19fc1c1067f2e3c19fc131067f0cfc4e2c54b096909465bf82518bca094623c825191e609464dd825196fa09462ca82518502094615f8251970a09465c18251901a09464e2825196420946509825184a2247a4e2c595138b2e144e2cb83138b271453cc26714f30a4c53ccacf14f32cbc53cc72514f32a4c53ccadd14f31f4453cc7790c7929de25a8a7797e612e252bc2e3100128fe5c28a3f901a28fe12b8a3f8b2a28fe4798a3f8bca28fe5618a3f870228fe2b38a3f95f628fe3cf8a3f828e28fe4008a3f94ae1c920bfc17f0b05218e21d8b8c87e728fc367415d8ffa05760ad880082b305640aec15d0a910b2609b82c984360b265cb82c98cda0b265c282c990c60b261f982c9906a0b22431cb8510c70784431c97310c72004431c73910c71654431c86314ef13241504a6b8652152a534c79f14d31e3410e4a67970a299e275880094cb) (ReplayFast.packedGroup 6 0x4b6318812d825a18ca5b1c29d11a128665c28a19952628665488a198fde28662758a1885e72e0c179c7df05e730dc3ec42a185420bce17986a896bb2dfc5aec63316bb308c31a4b5791a22d5e5e782c090c32dfc430c69710c11d1e307874696ab0a44165489980fa22665be88998da22262430c86116dd0dc61b88b55876a0f8a5a9c7c10f792d460ef8b4f8d0a14b25a6c643169b192c3304b4b8baa2e5a5a4ca73166d2d1653a8b4589822ca259fc269167f1eec5c24b3b86ce2cee0a38b3b8f6e084a3a3c6190e8f1d1c05e48df91be2e0a59cc38f07c92cde5048b3792c62b0a58fc3a507c12c6e4f28b7c962b20bc58ac835162b2e0c58ac4dd172d1c5e2338716961f150c587c213161f29d4586c99916512c1e1b38b07828e2bde3db821c95e32e0c578c1dd15e30874578c03d07752bbe2598aef89622bbe236854a95db19dc576cad70d012bae2ee8aeb838a2bae01f8a1a84af070412bc1c504af051412b486190c22bae5758aed96fe2bb63268aed8b422bb64b18aed8c662bb60968aed86ce2bb65048aed95da2bbe1d58aef857a2bbe2fc8aef904a2bbe3f68aef8c0e2bbe43c8aef94ea2bbe10e8aef959e2bbe1158aef8f9e2bbe1868aef97062bbe4c38aef83b62bbe5978aef95ba2e12576c86115db2094576c87915db09fc576c9890595268e4c482ca90c32bac43048c788ee12c2377cb8f0ddf184c377c6110ddf1acc377cb9b0ddf260c377c5b30ddf231c37748618f0e21861a3886190c2268e5bf89a38c9a268e2d089a392c6268e31989a3825a268e50489a38bf2268e57689a394ea268e56789a3934a268e11589a38962268e18689a388ee268a576c27f0fd92bae5bf8aeb8c9a2bae4b18aeb86ce2bae5048aeb85062bae5098aeb8bee2bae5be8aeb82862bae41f821295d313e433d4ae78fa22b12541ca1316f926360218a828b0b16144c6c5f1131b25b44c6c98d149d2b8623888c4934b110c4d2c4fd1585232615288c9853a21ca456cb87115b202c43947b5972e1ed654487b5934a176e56a84ec8ae7072c2b9cae1038112fe1d783e6880b12fc5bf43ff828623221aec8ad0ae5005600a835c87ef00541ff411587ee04521fac3f707e90b4e16984048ae322b42b844018bb610022bfc7b50afd15ee3da857a8f5b22b43d6451d915a1472572c5db1b512b8e2ed8daa802f005c6e2481190222b8e40f8ae3970a2b8e11982c4900f0e74403c80707492b8607d8ae1808e0c3a56fc98915bf126c56fc31517050e961d28adf87422ca256bc15115af08c41864a1b943612c2566c1e7159b076c566c68b159b2e0c550ca8b15431acc3b44a31945e28c651881c094ab2e3452ac87f14a92a7e26e8a9f8c3208ea47ec7ef0cf923e647c88fd91fa12c2305c0810c152a764c48a9d853a2a7618f8a9d89de2a665ad8b9692330ce448c4971902e25c254ac1e70a912a363c3887891b72e5c46dca8b11b52a160748a8581aa12f2541c10109312a062128b8c94f3130410d47578eae29e632f8a798ebe29e63938a798fa218da52fc54b14ed295e3018a578da21ef2527c67f149f309c33b4a3f94ee28fe223854a94272dfc509c5f51425287e024803294332e1450cc7fd143330d43fd4a138b2a18c2503c083140f171c0e044278912109e21384b893db0b6c4f6c8811719279e39289e78fa22b1a446c4cb088d0066017801987b2006600c8b98888f10c4446413b96fe04ee2ca8446825704ac09dc13b061d278e43d88c09033276c40c4933807e0c3a48cc43d09611eee4c3879f95ba2cb21fec2690cd90d7e499891886430d9c190c7bb13c1079e0f383218f3e2e1200ac017002b0ff400acdc9002b0054190cdb106432f646d942d387ee0b4e19082d39aa20b4e1af82d293b73ce44edc9e71e7522b67c088ad86fa3e0a3dacfdf0f6b11dc7ee4017802e176e6cf85db828e36821fbcb7f07ef324c1fbcc910b4500566e1801485a71ed41fb41d385a6074e4f18b8c839f074c0e7c1cf0af1078605081e1946e07865c781e183c2176e22185db88ee176e19c84b08753168431841e18142078651b81e1971e07860f083a985020ea65bf83a98752176e23b85db857e176e16585db8bb622b621e88ad867212c21d4c99b07532c741d4c313158502865bf80a1875202820bac36702eb05d445649d782ca275e39189d793da2b2a428c83510f111e6545885081430784050c281014311e4050c99b01433124050cb8f01430ce4050c085014312c4050c6f9014312d4050c65501430704050c1c50143028450c496783ba0c3a320c95d0c83259c32049d58936145a4ddcee513770b6c77349ad85b2254e0a6840a81ff03fc187491f8936237a47acb8d11eb168c47ac59511eb242447ac2d116f909861308b848fab1f5446fc9b7077503060fd88de817702ec060c0c10615237e26188df83fe237e0fc88df8a46237e29088df843a237e5c288df95aa287a090c121172d2326056821291170214445c59511171fa4445c5a111172e34445c5951115229e010823a91172df4445c0ad10a7168c429c5950cd32df4334c2d10059193e09888c88c8f0e1c3934317862e191e5f6831883c32dfc0f0c1e1075328c41d4c28107530afc1d4c2cb07530a041d4ca2f07531b141d4ca290753288c1d4ca65075326ec1d4c14707532df41d4c5950753))) (q (ReplayFast.packedGroup 6 0x23f2571cb7f15c72534571c6150c6d28e62a58a39896628e653b8a39884a28e2480c19f1201003e02c800e802f005c6ee49e9802e376a169c2d315c51b7634d8b7e829f1b740a7c14f16f9252604089e882e7057c0b9477d92921df23eac4650fa90c564c4831483b303dc0ec48ef816e23ba59fc59516fd204613d8810924b20ec492404b80962e1a4a9c283167d23d64a98b7e82eb02b40ba488d8b4223d2235c46b111927762d08b7e86f30de44ee49618b7e2582277c98909dd15fe236857e934b29d44d24b6396c62e1a5abcb57170d21c60a3887090cb051c4324bcf958a2f3e3e887248af32df42bcc5f50af1297e2398a5e979b2a2c56745798b2a15e65be85798b8215e25e5cb6d15852f262218bc994020eb25c9ca2d165122ee78988bb9e2a22ee5c98f0e83e307c456541ef917607be0f788b4978f2dfc5e3c5f7178f19841d44bc58aca2f165f3856a97872e1c5e1c78708352f063018bbf8b8219da5dec13916f91dbe0e9876f8ede2e3a5ddc697177717dc33b4bb98fde2ee64828bb98cf62ee64c2854492d7231c4b5407580ea071a5dbca75176f14bc5dbc523166125ae258896b94ea25ae29c896b88ea25ae4b58b28976b2e1c5dac6a517632e1c5d8c82f10e52ebe5048ac2975b148c5974a3b94762eb651784b097572e1c5d5c6a508352ea6352863083c307840504ba7972e2e9e1528436974b2e1c5d2c83b10e52e8e1bd8b8c974302040e34b9f9c622e7e0f38e3291d323a45c14b9d91862b3a577c09515df10cc5774b9589062e5623084b497273c345c9c9fd0f910dc61b88b9387322e4e1f08b9387ca2e4e1d7844893b72e0c4edc6b30fb1229e45c88a7988622da013c027114d04fe4c18b2c825f04bc09f47a782a60632018c415006300c43d3cf5f0f4f1e9c4edc41313b7276c7944b9193de11625c4c1df042d2e0609e8b81829e1c9a3efcb830fbf20bc3efc6b30fbd2c2e5448b0b929a2b22579cbdd0ec92b9635987d687670edc1d948e791ce2e0a1d9c3b315cb221c572c00306152aee5c28abb95aa20024c0c06f1301254e34b89538bea18c2486c90d17191eb623a84b08e831a5c48a44d1971e134643f84d0864329d4190473580420c2a2f4c59116b9174e2e985e996c22e5a2dcc009061d078651781e08b470cdc2d1c43b09750b7626282dd86ee0b761cb82dd85ba0caa2bdc57b1fd1100e2018ae48aff10bc2bfc4c30ae10036006857f888615fe517857f946e15fe51d857f971e15fe19c84b08ae30b7c4a94113810e0c6a006c00d16fd01c66f280718e6a378a025c2690b7100c67b080318ae200c63d6857e801b1d84006402f8b4200be5c6802f887600be1bd88f4801b28dc006c00d005f2e3c017c02f006300c4025c70500971684025c43f00972e34025c37b11e900c6018804b8eb21c82018ca2f006328dc018ca3b00630034018c919171d00be517802f946e00be51d802f801a00be5c7802f923200be392802f8b4200be2db8b8c802717e4186400d961600365b6800d96de00365ac800d972e00365c0800d945e003651b800d971e003619c800d9626003651d800d986600363a0800d9576003625a800d801a004e5be801396fe004e4a6801392ae004e32d85e8801b1244006c493001b0df4006cb8f001b0ce4006c4b1001b2dec006cb8d001b10c4006c2d1001b152c006cb89001b042c006c111001b041c006c113001b2dfc006c915001b04d4006c031001b0034009cb990027004c017c033005f00bc025c5a300970d9c025c67700971d74025c7550e410036025800d801a00ca018c083006301c4018c67700632e64018c3670063012c01845598ab20f8a3a0ca2f0e8328dc3a0cb8f0e830ce43a0ca3b0e831d0425849af855e11623a0c4430e832c2c3a0cb6f0e832d643a0cb970e832e043a0ca2f0e8328dc3a0cb8f0e830ce43a0caf30e8328ec3a0cc330e8328d43a0ca270e831be43a0c4b50e83120c3a0c4930e8312443a0c9af0e8304443a0c1070e83044c3a0cb7f0e83284c3a0cb7d0e832b1c3a0c4650e831d045c8cb8d172310c45c8c2d117230c3c5c8c329172304d45c8c98b17232a445c8cb8317230a745c8c1dd172308ec5c8c3bb172300445c8c04517232e645c8c071172300cc5c8c02f1723168c491474188861d065bf8741958e1d060898741946e1d065c7874186721d062d0874187561d063268741825a1d065ae87418bf21d061158741861a1d063a08b91855e2e2e3918b8b985a1c923a0ca3b0e8328bc3a0c4b50e83110c3a0cc330e8328d43a0ca270e830c443a0c4590e830ca43a0c1650e831c943a0c9e70e83152c3a0c5610e831d045c5c17917172e0c5c5c0a317170ff41c449af858226be33289af931226be14a89af970626be5c289af958e26be54889af935e0c425c0ca2f170328dc5c0cb8f17030ce45c0ca3b170322145c0c4b5170323cc5c0c4b117032e345c0c483170310cc5c0c78317030ca45c0c98b17032e045c5cb7b158d2e261f18b898ab20b025c0c46517032a445c0cb8317030a745bc4b7b92c62dfa5bccb8316f3120c5bc4b5584d22d5259cc38f16730ebc1f245e98b7e17a648a85e98bea17a62f48b398cf22ce61348b398fde2e1203ccb8f00f301e459c4b798a962de60a989fb83ba0eea0e9c9fb03a7074c5be4b7181560c2a2bfcfb10afd) (q (ReplayFast.packedGroup 6 0x8644f8021929a00861be802192ae00864ae8021971a008629b80218e8e00861fc8021804215b634d856d8f0e15b6087856d8ada214e2fb8853971e214e31c8853866a214e1cd885390a631be1f48c6f810631be39a8c6f920e186a32cc907170900860108b7e8adb1a5c2b6c5f70adb24142b6c5d90adb2e142b6c0cf0c3514de2608537845a14de267853798ca14de0ff853787f214de11d864887f313041fcc22d07f3133c1fcc89f07f32e341fcc95d07f30d041fcc37d07f320741fccbe507f3083c29b422d903a08b65f2822d841e08b611683f996fe0fe64b183f986fa0fe64ae83f9971a0fe61a083f987f214de485853787c214de45985378a6e15b6636856d940e2e3a1fccc6507f313041fcc1ff07f3133c1fcc23b07f311941fccacb07f311cc479422d903a08b611683f992160fe65bf83f997ca0fe610783f986fa0fe64ae83f989ce0fe645983f98a6e0fe663683f9940e2e3a116c4c1045b133c116c22d07f311941fccacb07f311cc47943c781061a02116c1ff045b3194116c3bb045b08b41e3cb97078f14bc1e3c81d078f2f941e3c20f078f13341e3c4cb078f0f1c1fcc26307f3186c1fcc98d07f31cd41fccb7f07f3258c1fcc37d07f325741fccb8d07f30d041fcca7707f314dc1f443c7906a0f1e5bf83c792c60f1e4a683c792ae0f1e01083c7971a0f1e34d83c7878a0fe2116cc65045b2e0c116c52f045b2074116cbe5045b07fc116c20f045b1334116c4cb045b31bc116c3c7045b31cc116cb7f045b08b42b6c4a70adb258c2b6c94d0adb255c2b6cb8d0adb00842b6c69b0adb0fe42b6c10f0adb042c2b6c6590adb11342b6c98d18e10fe62fb83f997a60fe648283f9920e0fe65c783f981060fe64b083f988e20fe2253c263094f186c253c98d094f1cd42b6402192c600865c6802192ba00861a0802192ae00861be8021929a008615880218626008625380219336008634b80218bee00860108c7591fa186a639cb8318e708ec639c8c918e71a5c5bf43c798ca0f1e5c183c789820f1e26783c788ca0f1e31f83c794c60f1e22183c7971a0f1e1e38b7e98df3194637cb8318df2074637c1ff18df133c637cc6f18e72e34639cc7318eb18fc63ac44318eb2dfc1e3c37d078f25741e3c341078f1ccc1e3c4b3078f14dc1e34c73970631ce1dd8c73919231ce34b8b7e98df258c5bf4c65898231962678c6598ca31be5c68c6f975e31be4b18b7e98cb31bc6324c718ef61c22637c69716fd319e5008aca98cb319c632cc6518df2074637c4c118df083c637c4cf18df31bc638c77b18e3169c638c08318e32dfc638c5f718e331c4639c2b118e70c4c639c99b177531c65618c71959231c638c8c718e2631c631e8c718f8e1ef2637cc6718df3194637c81d18df2f94637c87918df26241654c6d933631b61d08bba98d311cc53b4c678a5e319e40e8c6797ca319e0ff8c678996319e4398c679762319e5c28c678556319a632cc6518d32e34634c4c118d32074634c52f18d32f94634c1ff18d3083c634c4cb18d3133c634c69b18d3242c634cc6718d331a4636c78d18db20bc636c87918db1dec636c5a718db11cc636cc6d18df052c637c7bd18df17dc5bf4c6d810631b652b8c6d96fa31b60408c6d971e31b64cc8c6d97762dfa634cc6918db2a2c636cacb18db110c636ca0118db24a42d64c69921631a66348c6d8c92317a635ca17171d1cd6046873580de1cd2634cb9718d3098c634cb8518d3065c52f4c679786319e4398c679762319e41d8c67970a319e1318c6788a6319e62f8c6788e6319e06c8a7698cb1304632c4cf18cb2dec5d74c598106241a485cc57121731644854c63859621ca630c0df04b9212e545884b96ca2b22155c2ab10970a94425cb831097212c5cb4c5f970a317e5cb8c5f8a26317649c81208a07266c281c39d0a070e84281c503171d316e2218c5b892e316e53584ba829f053c62dc6c90439316615d8c598d3631665b28c598cb2316662b8c59970a31664258c5985562e0a62bc69b18af0aec43949df931a277a5d4cb7f175325745d44c4f8f0e313e41b8c4f9402313e36a8c4d936e24f2625c08318970214625c5f50ced31164b18b7e98872dd4621c98f165930fe4538b8c8c0318044f14c3b8fd62e1261bc1df0d0930c65f08216985f171c33b4c29810a1772613c825184f1a5c43c4c1f8a96307e0908c1f80da159218bcb8f062f03ec18bc10d062d306e1bd8c1b971a306e2d08b7e98332e5c60cc4ed1833313c46c4c138fee0c32608c98711f9303e5bf8c0f8d6618da2ddc6130b7718442dd4449800a1122078c08301e130365ba841a98171d1c11d40f1933603c607886769813114c0e54c079336301622f8c05874219da601c2651807040c30d409184c60246048826498033c3c600c9fd1e192ffe12d81c297eb2fd45c24bfd8d662ff65c18bfd8e8e2ff60a9823e97f726dc4e84bf9970a2fe612a8bf995b6299a5fbc1370bb91ffe5c287ff95ba1ffa5facad517eb20d42a4421f843e2dc60598b7097df1c845f7c787057d1a6e34d8b7e8dbb1b7415f449d952212725f6c3b30d512fa65cb8be997062fa64738be995162fa626484ec90d7281c435c5c110d7050c5be45118a2221ae28d886a97c70b9c2764bdf85060afa5eec85317192f665e48b8c97ab11fc5c74bd39336) (ReplayFast.packedGroup 6 0x72a63ac45318eb0c3c63ac46303892e7e2318b9f88de0c3a54dc4a106451cf623b873d946e1cf625c873d8e7a2a5e03e81c094cf2b74533c98316550fce5cb83f394ce0fce54b83f2914f2e34453c633114f08a445349bb89361caa45dc30d11771acc45dca9b0ed11f265008c7483a7074c45d44039376100a1a9c9bb06a5161e0e987c88813074c204400b83a6002a191cb9f064500565cf8015802a161a663cb9f1c7533160e98eee9907320c7ae4017802e37d2169c2d31b81330e5cf8e3c99832e7c71f4cbf83a63bc265ec1d31de532ee6418f5e9973320c7b04837906e32e65008cb98c5a2b0a65bcb15196f114c5c24041807e010602082628b1b20b42c64cb589ba0eea659cbaf12b127a62d2886e80ef01dc1dd47bb92ae1aca018cc8300611dbe04281c48d6f0a2435bc137185117f65bc844c87ef0dec1fbc37d116d00c6797803081932e14064c1e501932e14064c0c90c350ed641683b58b8e19e21a8c8170f750be617c835187321aba17cc3b50d6d01c61a88b82802b005c00ac3f7002b0be400acb85002b0054038c0711bf50be600b82f983420fda00bc2d3002f005c17ccdbf05f30be42fecb830bfb27a42fec5fd1b910be616982f9802e0be66df86f283a71dbc0e9cb8d03a7074c17cc2f9171d0fde6fa83f699631d1c11b4657970e195e4068656995f2dcc657c787021d32b60858cad970e32b64118cad8ef6043a19dcb7f0677258c19dcac506771f3c424432f865e0cee19d8b9899570704655c1c5195700fc1284b9d92c62e72169c2d3137735ec4ddc69b1af1251e5bf8947861a251e3598947928e18ca17cc2f9137726ec5be492f925e2df2654c0530065329e0ce8ca78322329e1768452994b110c652ca01141d328e4cd8ca3931e0d7a650c0810bb9327e2678c9f965e327e4cd835e979725645e54c9d86ce085264dc989193720bc3a442fb95b62cb2175c2fb05d70bac3674c998d3618e264bc08115d711d4575c33915d532565c28c958f1a32563f78c95901e15224fecf0913fb3c6c4fecf1d13fb3c344fec9fd1e05324e3308c9397ce0c32648c6b316b9323e56e8c8f95a62592646c131191b0514646c30f191b152c646c423097131b60e28c6d820604aa40dc81b18db117c6364c8b8206071a644c60d0cc131261b38c48990f165c47a4c858632321608681c68d77076c35d4c2f933230ba641cf5b19070d1c7ac46bb84e21aea640c98919030c7c2764c7f857e31fe1658c7f8ef631fe4c4887898fb0b4418e4c7b88ca2b1263cc9a5118d2e465138b91946a2e4624d8b9197162e465c88728935f1c844d7c9af171531de53a8c778982270a632c6850ac931262fb821295cb04d41874a5b828e296e3d9821293e7078c52d499598522e3a2edcb970bb721142ed498594e223f23d7c78710f115b65c1856d952615b60c9856d83122b9207cc0f90ca908b633b822d845a176216acb2905ab0b5459744cf965e133e6248b3083a319dc0e8c1d115d9127613f82be890f120c25c42f393e62e1a12acb75165108465c1821184aa12720ffc337090d00860ff8021804208465ef8b8683ff0bcc0ffcb8f03ff083c0ffc21103ff1a6c0ffc1ff099f2dfc267ca13099f17dc267c911099f2df4267c64d099f2e34267c0810cd107fe17981ff804207fe5f281ff83fe133e10784cf8422133e267856d970e15b6415856d90be15b64c2856d821615b634d856d971e15b62b687af8f5e26563de899594ae2656364899596fa265604089948adb042c2b6c69b0adb2e3c2b6c0830adb31942b6c14f0adb2dfc2b6c4710ad931965c78c6588fe0702610c7470c7126565c7899588fe07024c2c5f716fd217e4a68b7e8f5f1ebc182476781061d9e2df876790be19a2179c02105e72f94179c2bf05e70084179cb8705e7042c179c82b05e519165c386458b9219164688645849a19165cb8645931219165c186458ece239a179c02105e72e1c179c4c105e72f94179c1ff05e7083c179c4cf05e73194179cb7f05e717dc179c5d905e70bcc322cb970c8b19144c2cc6f0ced10665bf8419929a106631b841984561062322c64d0c8b2e34322cb7f0c8b2654322cbc90c8b31dc322c94d0c8b13e4322c7ef0c8b19144c2cb85130b0a544c2c5130c350bce26082f398ca0bce5bf82f38bee0bce32682f3971a0bce2ec82f380420bce26782f398f20bce4c282f386c60bce5e482f3932a0bce61082f38bee0bce2ec82f389520bce4a682f38c560bce18282f38fde0bce3de82f3970a0bce37f82f3849a0bca63ccc6518f32dfc63cc5f718f3008463ccb8718f3083c63ccc6f0ced31de31b8c77958e31de1158ad68afb0a442bec2950afb15f45c14c7596da31ce4ae8ac298df020c637c5c70b4d31960108c6597ca319634d82be819f2e14067c0cf04b900865b7802097cf13e44f1423f970608fe11f8be797ce08e2429c37d10a70fa4429c34110a72e34429c96316fd15b64b1856d929a15b62fb856d971a15b63de856d980e15b63e983048a6f241429bcbd306bd0fe64828b84845b26543f741539706054e1dd815382a608b60b6872680431304010c4cf00430084116cac3045b2694116c929045b28042d64021845a00866328021970600862978021903a0086260802197ca00860ff8021841e0086266802184220086267802196fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2be20d80af821e1752020c041015f02bc65242678962099e16482678862099e12882678262099a677c77b19df0a24677c77d19df2df4677c58f19df2e3c677cc2919df1dbc677c14519df0ce41284cc39652330e5618cc388ee23ca621c477188711d4621cc43171d32f665e8cc388c6330e2378cc386823292660c5e516fd32f61448cbd94ee32f651e8cbd886232f61a084b0947b122451eca3d08a932e62318ca48f0304c43c04ca58a96329665c830e99032824640cca5171924065bf8cbc8933240424cccc1093312645bf48f791ee295224cc6a509331264640c5e512b912663bd84999706126614484998c9e126664084998d4a12664ae84998932330e4068cc399de330e5be8cc39a0a330e6618d079a0e2e3a661c83519872b54661c80d19873334661ccc31a132ab4684c54b1a130d943674d05851234163278d05990234165cb8d059a0a342626e8d09919234265c78d098242342623a8d09985234263b78d098206323224cc95d09332e0c24cc2890933193c24ccc8109331a9424ccb850933076c24cc5210933086424cc1430933131424cc4fd093313d424ccb7d0933165424ccd0909332e3c24cc61f093312642c74d098512341a24ccb83093318cc24cc747093312ac24cc733093308e424cc463093134165cb8d0591923412683c339197533065bf8cbd8d4a32f64ae8cbd998232f665e8d0794262df2660c825198134165cb8d058a9634162c78d059986341653b8d058a4634162318d05889a3416274830e9987163c661cc43198711dc53b4cc192ba330653a8cc1934a33066598cc192d633061a08b8c9977021465dc475195506ee25981bb837632ee2128c74997310942594c8388a6072a62fcbb704c524065bf890197062406144890198be240640689019202320e0858c0c98bf2e0c62fcb8518bf317c641c10b16a932060a28c818986084a62fc82518192406406890190a2240628a89018a162e5a208c1911201101e2088c82802f005c20342d385a6376220ac4151971104e2098cba880f101c660436986d2330a007c101001d19161388644977320745dc4c338516317a060c1f301812f9e0c48be6983f307c5cb48ef83f223ba1e1c3c3170d30966128b868a5314a45c34bf9945a231a4efc29d190118064aa8600848f024c4ef4211848e0842124c24917f11206619848094232d6450849118d362442075c69b01d51cb623b872c8dc7051c371461f8bfe187a61cc46f18712f165e28b9698af169462b4bdf97be2e1a4a9c27b12a511ae0a6846a9a0720945c9c999172533fe23b877c878720bc1e1c80d078527d65698cfe8dab27d436ac6d50e412fee0a38bfb82862fee3038bfb96fa2fee4fa8bfb8b2a2fea680c6c11a0315bc2c145178dd2145a67fc983166533f64cd8b328c3f255c30f4c258d2e22b24a8cb7f12a330944a8c63112a325443594cfb851233ee5328cfb8d8a33ee5168cfb926a33ee0a38cfb971e33ee44589d093fb3c6c4fec9fd1e1d2146406885085f7203417d4529904a14a25f1cb9717c72a2c5f1cbe311b533e60f38cf98d16239a67bc14719ef04dc3924cbd851232f60a18cbd815a084a09fcad3027d08960f38225844a01c2493cb83124f051c493c145124f249c65ec9b70e4926c654389b0924f2e0c493c0b1124f07dc493c74704710d362b6892682ff0d3465e416b82d605fa000cf130001309631a8c25984a18e267ac83b10f133ce38d863084fb02b413ec13d04f90e464b183908d73020c32a427d84e61ae2130cb8504c309f4130c5a504c30c2c130c51104c132c63598cb099e32b0c678c6070ab933be1448cef80fa33be3be8cef828633be2ee8cef88ee33be1098cef971e33be53a8cc6911f29bc4474cd1970e33464118cd099db050c2cf4ceb95a233ae5118b3299d32894674ca330621339e4068ccc99cb0514672c4cb0425338e36a8b7c98730524223488f93f2223e519888e952f050c54b4c17826231d23cdc79b092d30261af8b7c8efb0a243bec143152d0ab656282ad971a0ab645c82ad8efa0ab615683ec95370a24109441d970e107634d841d883a2a6e61c886e94070a244f0451b902a146e56a8b348807146c18543fb87f6100a45fc8bf1407305c45b425983ce09663458aba81e7072c079c25901e525fe11388be909f1464501484d851229923cfc12b18110fbe4bf879e86ab21341aac3ef06ab0d5442744bf89a612fe25c84bf971e12fe23b8cc687270e4c25f44018686100654d858886a70d4c200407f971e01fe03f8ce3873a179a670c69b19c31a9415f4cd199a22e1a66fc443060d32165698b2e8b87170c5c348518d4a21422e1c6a50b8530366068b8685bf2e3c16fc47d05bf0b7c32a4b69971e2da62348c8490a32da44284cdd84be3376023861a99b72cdc5c64cd984560c3266bc30b19af1a1466bc36f07d1182603e860899ab13a409048e18812238678c88e183a60006799800080632e0c018c8e10619000600080309883310443b48bb91762e0a669c007061d1e963d28c82997f11d4462434b869632fa3d6c3390f5930363528c0c99a31dec667cb87199f2dbc667c6970835331e4c7825486af0d5c6634ccd96be333656a84ce998b0484662c4d9061d0d261a48cc499970c34665c661114d2fae5f5856a8ed71dec3b54cc988a6332663a8cc98266) (ReplayFast.packedGroup 6 0xf4e40683d389320f4e4b583d38d6e0f4e5c783d3999a0f4e26783d38a460f4e5bf83d38ce60f4e23483d387a62e9a24cca750933203424cc84d0933264412a44698d4a21ca1c1c0af07070bac1c1c80d070729d41c1c50507072e3c1c1c38308d328bc234c339118d0e0e53a838287df29d41f7c0af07df0bac1f7c80d07df03341f7c3ef08d311a424cc289093304dc24cc499097f11dc25fc84d097f070425fc1c9097f021425fcb8f097f1c6c25fcccd097f2e5c25fc4bf0a2b011c28ac21d0a2b0d9c5d44499819a1266234849994ea1266057849985d612664068499998e126635b8b8e88d30fbc234c2eb0ef50fbe05783ef85d60fbe40683ef87de11a65d58b7e87df0a241f7c0af07df0bac1f7c80d07df042c1f7c2cb07df16941f7cb7f07df1a9443c42eb970e0bae08582eb970e0bae14082be819b0334175c2eb07df0fbc234c90108d31e1c29443ef96fe0fbe14083ef819a0fbe17583ef8d4a0fbe4ae83ef99820fbe48083ef8f920fbe3c383ef94020fbe53a83ef8c0e084a18bcb87062f0a745ab42fb825a3362175cb8705d7042c175cb8705d70a0415f40cd815e033606682eb8cb60bae40682eb89320bae3c382eb85d60bee28a8b7e85d702bc175c0cd05d72e0c175c65b05d71264175c28105d71e1c175cb7f05d72144175cb9705d7042c2854273971e09ce18b827388d20712112c22b0ef1033605780cd8cb6033640680cd819a08965bf8225815e08965da822582160782066cb7f019b0bac066c65b019b1dec066c0af019b2034066c6a5019b0894066c143019b03345be4225851208966148225971e08964c78225968a0896109822592ba3302066c65b019b0a24066c0af019b20bc066c80d019b1a94066c3ef019b0334112cc63044b1654112c147044b09cc112c95d044b3304112c991044b0864112c9c3044b0bec112c2250b7329ec2dcc6b30c65089624d8225844a16e6558872485d702bc175c65b05d72034175c82f05d721e4175c6a516fd09f62dc849a819b2dfc066c595019b1a6c066c0cd04fb17fc4a840cd96fe03362ca80cc84e7264463b40cd8d3603361758946815f2dfc057c273015f0334057c0af04fb170c13ec36704fb2e1413ecb8304fb09f4361cb7d0d8716545d445c39706170e3618b8484e702bc139cb8304e709345c240af96fe02be4ae80af815e09ce53a827391ca09ce0668273970a09ce13985c393c23302057c0af0b8723dc2e1c7870b8723dc2e1c5c30edf1dbc40cc82518191dbe066876f826e1dbe3b7881991ca20660578819970a2066139881994ca206640c88ff971e23fe04285dc903323fc40cc98f103329b440cc9b910332ccc40cc10b10332d045a545c391ee170e05785c39046170e40c85c291ef2e1447bc27311ef2e1c47bc10b057d23965c288e584e6239634d88e58d4a0afa3b7c0cd0edf1c743b7cb7f0edf1dbc472c6a511cb239447bc825083523963b78819970a206640c88e58216175240ccb97103320ec613476f970a1dbe5c3876f84e61dbe08582be8d3b11d434ec2cf0d3b051434ec431081503365c280cd84e60336066869d815e1a76500869d8d3a1dbe3c3876f96fe1dbe670876f92ba1dbe6608cf08d3b09cc34ecb870d3b042c15f40cd96fe03365c280cd84e6033667080cd819a1a762f2895c819b2e14066c0af019b1a74066cb83019b0934066c787019b09cc066c1db019b1484066c219019b02dc066c4c501991a765c2869d84e61a76670869d8d3a1dbe2f2895c8d3b02bc34ec65b0d3b1e1c34ec69d0edf2094606469d8d3a1dbe5c2876f84e61dbe08582ca8d3b02bc34ec65b0d3b1e1c34eccfb0d3b2e1434ec2730d3b338434ec5a50d3b21bc34ec7af0d3b0a5434ec2bb0d3b208c34ecb970d3b1a743b7c9910edf2df43b7c5950edf145c3b7c6d50edf1dbc40cca5b103329d440ccceb0f4b1ee447240cd970a03365c180cd83b6033613980cd8d4a03365fd80cd819a1b8614889e885570a54155c2ab0dc32734370c6e1172d1dbe5cb876f93a61dbe5f7876f99d62ada066cb83019b03341dd4703972e1c0e2a5870397d614b225fca75097f130c25fc54b097d134e2698b868d571f445c544078f4a101e40c84068d3b09cc34ec7030d3b050c52340cd970a033627280cd89c60336066869d98061a764998264815f196c05744d39046134e3bd8514870310bc1c0c43b07032e341c0c2730703110c1c0c4230703228c1c0c4530703118c1c0c76f07031c0c1c0cb8f070323dc5be42eb8bde2542057c0af05d725745bf40af893202be05782eb92020bae34e82eb997a0bae5c282eb99820bae52482eb95360bae13982eb93e60bae41d82eb94220bae54582eb93220bae67782eb959e0bae53a82eb87020bae1ff82eb86b60bae4df82eb96fa0bae00482eb927e0bae17584d38be6134e45184d38966134e26986ab868e1aaa677c99119df2adc677c8f319df11dc677c825165132f634e8cbd815e32f624c8cbd907632f64128878815f2404057cb85015f2e5c057c0af197b1a7465eccc114932094524c77b1493292465ecb8f197b09cc65ec9f3197b32f4677ccef1a0b163c682c4771a0b2df4682c143161d29261398a49810a292623a8a49949234166468c28815f20940574a9b828a2a6e2618a9a815f2e5c057cb85015f02bc682c6a516fd)) (q (ReplayFast.packedGroup 6 0x11a424cc06b19bd0ba607e8ac285cb02d4172c2e505d30ba41cf4469959611a60b2846993ae11a65438468891b29d4246cb7f091b2cdc246cb8d091b0d04246c48d093303f4303448d88f2123610e848d891a126654b8b7c891b01fc246cb37091b2e34246c341091b1654246c61f091b223c246c499091b0c4c246c99b091b123425fcb85097f0fbc25fc1db097f289425fcb83097f275c25fc517092d123624684bf83c2270a24ccb3709332e3424cc341093303f4561448d81421236673848d878612365cb848d970612360ef82f8810b02142ee43ef81420fba03fcb3700ff2e3403fcb8f00ff01fc246c641091b222c246c8f516f911e60508479966e11e65c68479868211e622084798c1211e609b8479896211e65be84798d6e11e64798479838211e65328479971e11e656184798c3e11e61898479933611e60778479938611e610e8479970a0fbe0f283ef87060fba234cce908d32b4459943ef85f22e5a1c1cce7070727d41c0cacd17090c5e5c383179046333a169cdbb05a5095656d8b2a842b205410acadd1655075628981d583c607560f283ee814302840eacb750cb5033666e8120818b119c062c5190a81028605080c5851a031623480c5818a03363bd80cd970e033608582be818b0284062c28d018b0314066cb87019b042c15f40c58142031614680c588d2031623980c5952e03165be80c5818a03365bf80cd92ba03363c380cd819a07565c781d5938a163a066c0a1019b11cc066c0c5019b03340eac46903ab2dfc0eac95d03ab0a340eac31703ab17940eac38303ab1e040eac38103ab1e1c46240c5842a031612a80c5819a031623480c596fe03164ae80c58142031614680c58ef603165c380c5849a03165c180c5891a031623c80c58b26031638c80c58c62031609680c583aa03160628499821612665808499852e1d22246c469091b0334246c77b091b0284246cb87091b0a34246cb97091b0a54246c10b0e9108565bf821592ba085612a82158bca0856066821588d208561c1821581420856146821588e608563c08215952e08565be8215893208565cb8215842a12365c7848d8b1e1236479848d868212361c5848d97061236109848d849a12360a2848d8f0e123224cc0a109330a3424cc4730933033424cc3830933144c24cc3a10a81095634c8b7e819b0284066c28d019b033412ac14704ab2dfc12ac95d04ab0e0c12ac25509331794109425581420956146825599c22dfa066c469019b0284066c28d019b033412ac25509331dec24ccb870933042c15f425596fe09564ae825581420956146825588d2095618b82558bca09561c1825588e6095654b825596fa095612a84998fe6126654d8499893212fe5c784bf8b1e12fe1a0848c8933028424cc46909330a3424cc2550933021457543178d360c5e35282be819b033418bc317093311a424cc77b0cb50c5e0508317851a0c5e5bf831787060c5e4ae831788e60c5e54b831796fa0c5e10a8317971e0c5e2c78317862e12664798499868212662c984998b5a12665c1849988621266455848d8d4212361d08540862f11a412a421581420856146821588d208562398215810a08564238215828a085619c821584aa32aa066cb97019b0854066c383019b0284066c28d019b2dfc066c95d019b11a4066cce1019b1794066c213019b11cc066c255019b3234066c50f019909563c3865a842b028410ac473042b2e5c10ac48d042b11a410ac383042b095410acb7f042b257410ac0a1042b126410ac4bf042b1dec10ac317042b2e0c10ac8f3042b1d4c10ac743042b179410acb85042b0a3410ac2150a0b042c64d44bf851a12fe54b84bf96fa12fe2ca84bf897e14165c185058c6614165e78505941214165e48b8c897f042c2854215958a0856561821596020856400821583ce08563e18215842a12fe6768b8a8933028424cc28d093333845bf448d88d212365bf848d92ba1236050848d970e12363bd848d8f0e1236239848d8efa12365be848d89321236521848c89332e1c24cc0a109332dfc24cc95d09331a9424cc5e509330e0c24cc28d04251236346848d91c612d2234c0a108d311cc234cb7f08d32574234c48d08d31794234c38308d30284234c28d08d323cc234448d8d322dfa245c46b16f911a63038212801f122c0074409931a070a1c1cb7f070702841c1c4c1070729d41c1c38308132e34204c95d08132f2441f43ef983e0c2a1efc4650a190f4e06c856487072824639425584aa0e0e5c3838381420e0e0858bde85d713bc6094255826e09565bf82558d4a09564ae825581420956146825584aa0bae1098cc084ab0954175cb7f05d72574175c0a105d72694175c83f05d712344944255826e09565bf82558d4a09564ae825581420956146825584aa0bae1098cc084ab2dfc12ac0a104ab257412ac83f140103361d0854081430284066c2eb019b033412acb7f04ab1a9412ac95d04ab280c66041d382aa1f6a057c40903a5028606680a1814202be22080af971a02be4ac89a4814302bc050c2eb01432034050c0a104ab09541c1c3df12d5095605082558d360956057825585d609564068255821609563c3841a81430e0c050ca75014302bc050c2eb01432034050c3d30143028412ac99104a90f4e06683d387060f4e1f783d394ea0f4e05783d385d6) (q (ReplayFast.packedGroup 6 0xc961cc8325972e0c96599832599060c96196832593ea0c965688325867a0c9618683259a020c42174c34705d30d04174c92905d3295411cc96317190186050806194fa01865c78061815a01865be8061911e0186054806196de018623b8061945a0186174806187c201861f1806180c208e61b88239897608e60778239873208e65cb82398ba208e60e58239876e08e64c6823984720c9641d88da82ab02840aac06302ab13fc0aaca7502ab0c940aac155072712fc1f04155843a0556192815581420556031815589fe055653e8155971e05565bf815596de055626281558986055627a815594ea05561a38155868205564948155971a05564b181558b4205564718155916a05565be815590f6055603e8155870605560e58155972e05560aa8393808e152a192c0a1064b018c192c4ff064b29f4192cb8f064b2dfc192c4fd064b28b4192c2e9118d0bc6345835a85d311dc174c34705d30d04174c92905d32e34174c96305d32954174c77d16f9055610e815582aa0ba60f282e9970a0ba64068b0e85cb042c172c69b05cb1074172c86f05cb2e14172c68b05cb0794192420b828e082e09b820b8286082e21c8b7c83b32f345cb4155814205565cb8155891a05561c9885481cb1314072ca7501cb0284072c80d01cb0e94072c45b01cb0f9c03fcad50649018e32d806380fe018e05280638142018e5b7806396fe018e07280638d36018e085806397a2018e08280638212018e0aa806380c6076605881d9815a076607381d9872207665c681d98682076665681d9998207660e581d986fa076642981d988ea076635a81d985ca07665cb81d98cae07665c281d980e6076664181d9832207662128a1482ab1a6c0aacb6f02ab02940aac47702ab29d40aac14702ab04dc0aacb3702ab2e340aac34102ab118c0aac47502ab04c40aac14302ab2e3c0aacb7d02ab187c0aac59502ab10e40aacca502ab2e5c0aacb0b02ab27d40aac30d02ab1de40aac58302ab055431c40f388ca03ce59e812080c70284031c0e500c70424031c10500c72f44031c10b00c71a6c031cb7f00c72dbc031c07f00c70294031c47700c729d4031c21d00c72cdc031ccad00c72e34031c34100c7118c031c47500c72e3c031c0f300c7255c031c37d00c7214c031c38300c72e5c031c20b00c72e14031c07300c727cc031c1e500c70c3c031cca500c71a14031c42500c71e1c031ca0100c7018c0ecc86f03b32b2c0ecc30703b316940ecc3db03b3096c0ec420b96de082e59b820b971a082e34d820b901a082e23c820b9762082e324820b9706082e3278ca481e72dbc079cb3701e72e34079cac301e72b24079ca0101e71194079c47901e72e14079c9f301e7076c079cca501e72e0c079c84b172d03965bf80e596de039603f80e588ee039653a80e581e60396072820b9046082e34b820b874a082e18985e481cb03cc072c0ad01cb2df4072c20b01cb02a4072c0b101cb2dfc072cb6f01cb01fc072c0a501cb11dc072ca7501cb11d4072cb8f01cb0b94072cb3701cb1654072cb8d01cb0394174cb8505d30ba4178c31311e90ba65c682e981de0ba617482f1884a320a174cb8d05d30d04174c0ef05d30e64174cc8305d30dbc17840f396de03ce03f80f388ee03ce53a80f381e60ba641182e989322ca2079cb7f01e72dbc079c07f01e70294079c47701e729d4079c46301e711d4079cb8f01e703cc174c14705d304dc174c13105d3050c174c30f05d32df4174cb3705d30cf4174c59505d3187c174c88f05d310e4174cb8d05d30d04174cca505d32e5c174cb0b05d327d4174c30d05d31de4174c58305d30554174c56f05d318d4174c31105d30c4c174cad119f903ce03f80f388ea03ce5c780f396fe03ce5b780f3814a03ce23b80f394ea03ce10e80f3966e03ce5c680f3868203ce17480f3958603ce4d280f3940203ce25980f3897e03ce28280f3970a03ce1f780f381e6138630f84e08a0b2dbc282c80d0a0b339c282c92b0a0b2e5c282ca6b092d12fe5b784bf904a0e9224cc47512ed0ba64ab82e9929a0ba6174849987de2e12246c99b091b0f24246cb33091b148c2b54469984e11a64d1852481cb0284072c80d01cb339c072c3a501cb2e5c072c6b5112901fe53a807f80fe039632d80e596de03965bf80e5966e03963c380e591e603963bd80e5971a039656180e5959603961a080e58e66039623280e58df2039604f80e59976039665580e5971e03960728469821611a606f846981ce11a623484798d3611e6406847999ce11e6267847998ae11e65d884798a4611e6578812081cb0d04072c73301cb027c072ccbb01cb2e3c072ccab01cb1be4072c94d01cb255c072c65b01cb2dbc072ca7501cb0c4c072c0ef01cb039423cc2e908d32e14234c9f308d31154234c45308d31a84234c1f904b90ba605082e9901a0ba667382e9899e0ba65cb82e995ba0ba637d82f8810b334c39c407f80fe02165b7865a80ff196c03fcb7f00ff01fc042c10b0a4901fe5bf807f80fe021666880859046021634b8c7e80ff028403fcb7f00ff29d403fcb3700ff2e3403fc34100ff11e403fc07f010b1234042c0b1010b02a4042c0ad010b082c042c2f9010b2df4042c08505d32e5c174c59505d3223c174c2e505d30ba4234c31308d30df4234c99b08d30e64234c3e308d3) (ReplayFast.packedGroup 6 0x216c091c16b02472e14091c80d0247048c12cc78b04b3296412ccbed1129089605482258142089635a822585f208961f2822590b608960778225839608960e08225808e089607d822588de1e0a0bbcb8f02ef0ffc0bbcb7d05d1018e072806396fe018e5b7806380c2018e1ff806396fa018e10980638432018e0a280638262018e105806380c605de5c781778c3e05de174817782ee08960c28225972e08960ba82258e62089640682258a0e08965c28225970608962f981ba830b32e4133417b841605ee098817b828a05ee5b7817b888605ee259817b948605ee1b2817b972e05ee1c1817b8d1605ee0ba86da82ef2dfc0bbc06102ef0ffc0bbcb7d02ef2e3c0bbc21302ef051c0bbcb8d02ef21fc2bc40638416018e0a2806282d7086c0b5cb9702d71a2c0b5c66d02d72b340b5cb8302d700140b5ca8b02d70c2c0b5c6ed1831048e5bf812380c2048e10581238436048e1ff812396fa048e30f8123972e048e0ba812396de048e1c1812394de048e345812390b6048e0f381238426048e058812386ce048e050812390f2048e59681238f16048e34981239306048e44a8123959a048e1d9812384b2048e5fa81238d52048e0c281238542048e091816b948205ae2c8816a82eb2b4c0bacad5070103965bf80e596de039603080e58142039623b80e582ea039634d80e5821603965e880e582ee0396072817b81ce05ee1c8817b971a05ee1a0817b82f608965c78225944a089651982258bca089642982258d6a08965cb82258cae08965c2822585e2089610d8225828a32aa0bdc69b02f70e440bdcb8d02f70d040bdc0e702f71a7465540e582ee039608580e58d36039623b80e596de03961ff80e596fa039610980e5843203962ca80e5815a03965c780e5944a039651980e585d20396072817b90e605ee25a817b8d1605ee5218b96815b084c056c145015905de10586c482eb11dc0bacb7f02eb2dbc0bac06102eb0ffc0bacb7d02eb02840bac17702eb0d9c0bac1fb02eb2e3c0baca2d02eb16540bac2e902eb05d40bdc14702f705140bdc58302f703f40bdc4b102f712d40bdccab02f733dc0bdca4302f703bc0bdc17b044b2e5c112c313044b0f84112cce9044b14044d8417596fe05d6030817587fe05d65be817582ee05d610d817583f605d65c7817585d205d62ca8175945a05d623b817596de05d60e4817581fa05d62588175838205d60238175943605d6041817581de05d61288175862605d6218817594aa05d61e0817591a605d60ba8ce883f702840fdc44f03f71a5c509417796de05de23b817787fe05de5be8177842605de10c8177828a05de0988177841605de2ca817780c605de5c7817785d205de5128177946605de072817781fa05de25a817799ee05de521817786ca05de24d8177972e05de5c181778d1605de4df817783b605de0bb81fb8d9e057e1578ce881cb04c4072c14501cb141c072cb0501cb2e0c072c5f301cb126c072c4b301cb110c67b407396de0afa031c3391975018632d806196de01860308063995a018e03080638d36018e5bf806396de018e031807389fa01ce27f8073898601ce53a807380e603960a380e58416039609880e5828603965be80e5815a03965c780e585d2039625980e5948603965cb80e5918e039625880e593ea039623180e5861e039607080e581ca057e183815f912215e2072c59501cb258c072ca0901cb1934072c63301cb089456740ad867232ea039c0a100e70184039c10900e70414039cbd100e7042c039c69b00e72dfc039cb6f00e7018c039c4fd00e713fc039c4c500e7130c039c4f500e729d4039c0e500e70c94039c36700e702a4039c0ad00e707ec039c0e700e70e44039cb7d00e7072c039cb8d00e70d04039c3e900e71a14039cb9700e7195c039cb8500e701cc0afcc8302bf06440afc2ed02bf0bfc0afc59902bf18c40afc63902bf255c0afc33d02bf27d40afc6b302bf2e0c0afc36b02bf0c9c0afc15f06b7313c255433d98522e3a192c0e5064b0284192c061064b2f44192c10b064b2dfc192cb6f064b018c192c4ff064b1314192c4c3064b13d4192ca75064b0874192c1e7064b30a4192cb8f064b11e4192cb85064b27cc192c521064b0794192cb83064b0c9419ec3e9067b0b9419ec685067b2e5c19ec68b067b0e0c19eca8b067b1f7419ec957067b2b3c383432597060c96050832597a20c965b7832587a20c96381832590a60c965458325959e24a2072c06101cb11dc072c0e5064b039c0e040e580c2039608580e596de039603180e5898a039626180e589ea039653a80e5843a039661480e5971e039623c80e5970a03964f980e583ca03960728325972e0556342870281cb28cc072ca2501cb1a2c1ad406196de0186031806189fe018653a80618142018653e8061971e01862c6806181420186031806189fe018653e8061971e01865bf806196de018627e806194ea018603080e5828603965be80e585d203961f080e581ca055641283a481cb082c072c14301cb2df4072c2e9118d0186050806180c6018627f806194fa01865c7806196fe01865b7806189fa0186261806189ea018653a806182aa01861b3806181520186056806183f601865be80618c3e01862ca8061911e018603080e581ca0c965c2832585d20c961f0832586e20c964cd832581de)))) (q (q (ReplayFast.packedGroup 6 0x2ee03080bb8a5e0892011cb83004708d4011c0bb0047008c094cb9902530664094422580c208961d08225851a0896112823d88e61502112c061044b1304112c4cd044b132c112ca75044b05dc112c0a1044b07ec112cb7f044b258c112cb8d044b0d04112c3a1044b214c112c10b044b2e1c112c69b044b0df4112c28d044b2dbc112c86f044b1074112cacb044b0b94112c5a5044b2e14112c23d044b1194112c263044b3174112c735044b114c112c83b044b08d4112c173170507ee0bb81fb80c207ee1588b7e83ef2d641c54155970a05560f2815583c605520ddc30d037717e46494185904214aa0bbc177030b01840c2c28d030b2e1c0c2c10b057d05ee2a0817b842605ee105817b828a05ee09886a082ef01840bbc28d02ef05dc0bdc3ff02f72df40bdcb3f11e905de030817796de05de29c817791e620fa071c34101c724a4071c34701c729540714061851201820bac5230241048e2328123962a2b1208ec7a9082d046e5e7811b98a2279a034c4b300d301a4258411792c6045e504838a814f0704053c1cb014f029c65340ef901a2ec2072c45304b9038e19c8b8e81bb2b5406ec83509d9019e41280679332019a068c47701a333a4068c8c701a30724068c32901a310c412840ad905e3092034c46f0a95019e67f8b2880c72e3c031c99909a1018632d806180c2018e5b78063995a018e5bf806380c2018e34b80639046018e5b7806398fe3342030c65b00c32dfc030c0a100c32dbc030c06300c31a6c030c10b00c32f44030c06700c302c4030c0dd00c30e44030cb8d00c30d04030c06100d307dc034c14500d304c4034c20b00d305ac034c5e500d3255c034c85300d31ad4034cb9700d3195c034c3b300d32e14034c26500d30974034c5a500d3148c034c6a900d30d940dd406180ce0186058806181420186031806197a2018634d806181ca01865bf806196de01860308069843601a62f2806992ae01a642980698d6a01a65cb80698d1601a60ba8069876601a6614806989da01a65c7806995560e0a033c06300cf042c033c69b00cf0394033cb7f00cf2dbc033c06100cf0ffc033cb7d00cf084c033c21900cf0514033c13100cf082c033c0ad00cf2e3c033c61f00cf223c033c2e900cf05ec033c06700d31a2c034c17500d3195c034c87300d32e14034c50700d30bc4034cb8300d30024034c5f300d30c3c034c4b300d306ec034c42300d32e34034c9630715019e2ca806799ee019e0a280678262019e0b58067972e019e5218067830a019e16480678966019e5c6806788c6019e451806792c6019e43f8067861e019e1e08067958a019e3198067914e019e52a8067987e019e06880678fa2019e08d806791e2019e156806787ba019e26b8aa280c70394031cb7f00c72dbc031c06100c70ffc031cb7d00c70284031c06300cf0d9c033c0a900cf07ec033cb8f00cf187c033c11d00cf051c033c1f700cf04dc033c14500cf04c4033c20b00cf1654033c88f00cf0ba4033c06700d301a4071c11701c7048c071c99b01c7038c077c39901df03bc0bbc36f02ef1bb40bbc80d02ef0f8c0bbc06d02ef05ac0bbc25d02ef09940bbc52302ef16940bbcb3302ef13b40bbcaab02ef2aa40bbca8b02ef249c31a416b835e0942091c59502470c4c47a40ef828a03be0fb80ef81de048e07181238f16048e291812395aa048e12e8123835e32aa08bc367022f2df408bc595022f160c08bcb8d022f258c08bc391022f282408bc675022f16f408bc635022f1a4c08bc6a3022f295408bc775022f16cc08bc117114901a609b8069828e01a6054806986ce01a60508069948601a635a806986e201a6259806987ca01a61f18069888601a61cc806986fa01a603481238c6a048e5e78926823b018408ec3ff023b2df408ecb7f023b018c08ec1fb023b2e3c08ec61f023b02a408ec0b1023b0d9c08ec0e5023b2dbc08ec0a1023b086c08ec177023b048c08ec595023b223c08ec067023b1a2c08ec175023b04740b5c16b044b2e34112c22504b3203412ccb8504b319b412ccacd04b30bc412ccb8304b3001412ccbe304b31bb4185422582ea0896345822596de08960508225965a08963c582259306089644a82258626089656682258c6a08965c282258fee08963da830c823b02a408ecb6f023b028408ec6b5023b0be408ec371023b0f9408ec3e3023b2e3408ec78b023b0df408eca09023b203408ec38b023b2e1408ec66d1705019e2ca8067971e019e30f80678152019e1b3806796de019e0508067972e019e35a806785f2019e1b8806787ca019e1f18067971a019e1cc806786fa019e033811d87220476504811d865a047631a811d8d46047652a811d958a047661f811d87820476478811d823a08961ee82258f8a0896552822587da08963e882258dde08963ba893c82470184091cb7f0247018c091c0b1024702a4091c3ff02472df4091c1fb024705dc091c21b02472e3c091c61f02470394091cb6f02470284091c22502472e5c091c38302471a2c091c175024729bc091c12304b305ac12ccb8d04b3110412cc4b304b312c412cc46f04b3174412cc6a904b30ecc12cc6ed04b30e6444a416b96fe05ae4b1816b8b2e23d2091cb7f02470184091c21b02470ffc091cb7d0247187c091cb97024705d4091c68b02472dbc091c0a10247) (q (ReplayFast.packedGroup 6 0xd04172c28905cb0b94176c0b100d10b9611f82e580460b9640f82e58d960b964cd84de855b008c156cb7f055b17dc156c69704b90a860118a7285332dfc14cc0570533013c11c414182820a36236889684ef09dc146c73d1619099e11f8cbe84c3008c130c79704c329cc130c23f04c3207c130c4cf04c324ac130cadd04c31f94130c31104c30f14130c26104cf2e34133c96304cf30fc133c89d04cf0344186426186f6098636582619336137a12ec37d04bb306c3184259838209662378c8284af112c3fd423f804608fe11f8257903e32ba11fc787047f0a2411fcb7f047f2dcc23441e983d22dfa11ec5130a8108962918730841f148c107c513166107a631b81e9983a18e20f0c8bf171905e611f8b9681a3264c300407380e603465c380d1850a0afa039c07301a3008c068ca7301a32dbc068cb7f01a303440bcc1e902f32d240bccb8d02f305e40f0c31303c3149c0f0c44303c3008c0f0cb6f03c3207c0f0ca7303c30a240f0c1e1041f1ccc107c475041f26645c7417996de05e61a0817883f71f3c31b41e981a207a601181e996fe07a623b81e9862607a6479852681a32dbc068c02301a3207c068ca7301a30e94068cb7f01a32dbc068c02301a307a4068cb4901a32e34068ca7301a3207c068c47701a317dc068c28901a307ec068c64101a32e3c068c77d01a3052c068c8f301a32df4068c7bd01a32b2c068c59501a107ee01181fb91e6149a0f4c47703d307a40fdcb8d03f721f40fdcb6f03f7008c0fdc81f03f729cc40341e9826e07a65b781e9851207a6112899483c32ca40f0cb3503c311cc0f0c4570a8105e63e48179940205e61f0817986fa2b0a0afc99b02bf14ec59440d18e4a03460bc815e80e70a24039c02300e70084039ca7300e707a4039c07301a303440f0c1e103f72ca40fdc20f03f730a40fdc999171d034606881fb851207ee01181fb80e607ee0fd823d83d208f6010823d94e608f65c3823d847a095e5c6825784ae096612c825d86fa09765f8825d934a09763c3825d918e0976507825d965209764cc8b8e84b30d041f04257970e095e144825780e6095e2928b7e847b008c11ec289047b01cc11eca73047b08f412bc37d175d08f6011823d851208f6039823d83f608f60f4823d804208f6107823d94e608f653e823d971e08f65bf823d844a08f64cc8b28844b0a24112c023044b29cc112c477044b2894112ca97044b0704112c0830449034614480d18046034603980d183d2034653980d181a208f60f083a481a30e74068cb8f01a3266c068c1fb01a3008c068c1e901a3083c068c28901a329cc068cb8701a32dbc068c80701a30e94068c47701a31df4068cb7d01a308f4068c25701a32e34068c34101a321f4068c4df01a3034412cc44304b3052c12ccb3f04b32b2c12cc2af0e49095e0118257970e095e5b7825794e6095e0f48257874a095e10782579336095e010825785aa095e144825788ee095e0e082578106095e3be8257873a095e5c78257844a2dfa11ec37d047b0f5463c422596fa089601182258bee08964b182258b7a089614c86c683f7008c0fdc1e903f700840fdc20f03f70a240fdca7303f72db40fdc99103f72ca40fdc47703f71b140fdccb303f72e340fdc73303f72dfc0fdc95d134907a640f81e990222e1a0bdc9d50f4905de56a8177902e116a094c82f10ed039e39180e78e42039e36689b681cb29d4072c52301cb133c072cbb701cb2e3c06fc339118d037654587d68193281441840bb972e02ee2a580bb861e02ee09080bb8ad602ee231856881532dfc054c60d015317bc31c40619a062e3a011c061004705dc011c0230153311c054cb8d01530d04054c443015311cc054c4b10153008c50040a181ba2e5a011c0a9004702ec011c77b0047008c050c0bb014305dc050c0a101930184064c3a10193214c064c0a901930a34064c4730193032406fc3d101bf2dfc06fc17b01bf039c06fc78704ad032603080c982ee03261588b7e80470184011c52f004702ec011c06100470e84011c28d0047008c064c4730a8102ee0bb80bb80c202ee1d080bb970e02ee08580bb86262dfa011c06100471304011c4cb004729d4011c17700470284011c3a10047214c011c0a900470a34011c02301772e5c05dcb65017702ec064c69b0193042c064c3d101933114064cb8d01932b2c064ca8b01932e0c064c77b01931e1c064c47301931944064ccab0193195c064c0df01932e14064c1db01c902ee03080bb82ee02ee1588b7e80470184011c4cd0047132c011c17700470284011c3a10047214c011c0a900470a34011c3bd00470ebc011c68500470ee4011c0bb00471a6c011c10b00470424011c3d100473114011cb8d00471dec011c787004711cc011cc69004715a4011c56100470b24011c4930047290c011c55100472dbc011c0c9004707a4011c98d004703bc01140bb82ee02ee03080bb85622dfa058cb850163078c058c1970163318451540a982ee02a605080a980c202a61d080a983f602a634d80a9821602a65c380a9817602a605880a9815204a642981298d6a04a65cb812996ca04a64378129883a04a617281298b4a04a641d81299302098205dc177017707ec05dcb7f0177258c05dcb8d0177042c05dc06101770e8405dc28d01770d0405dc0bb02532e1c094c47302f5) (ReplayFast.packedGroup 6 0xa4e3dc829385260ba63c382e996fe0ba634b82e9828e0ba65b982e9904a0ba661382e985420ba62ce82e986ce0ba658782e999422e3a172c6d505cb1b043d242b18d7e0ac636987a4855b1af4156c6cd0f490a8613f82a184e20a861e18b84851f1e1c4e9428981020a265be82898d2e312a140ca7502bd088634b8221989219f207fc6f901ff03fc25a41d783ae0886110863684ef1fbc13bc4c904ef075c31b41eb8b4a07ae41d81eb906a07ae0f58b8284c31e5c2f5416d82da07b211fc595047f014c5be41d9971a07661ba81d9866a076616682fc8333310420d414b8b2a052e2d0814b96fa052e5c6814b80a60e1209dc4e3196d04265c181098dc2054a068cb6719e9019e29180678ff22cb202dc473188501660a48cc8801f008c007cb7f001f003c02cc05900b7257402dcb7500b716a402dc81f00b707640334059801e01665bf805992ba016611f8059801e0166011805996fe01662fb80598d4a016602d8059971a016602c80d188e6271202cc00f00b32dfc02cc6a500b3008c02cc13b00b32df402cc5f700b308fc02cc05b00b32e3402cc05901a32dd4068c81f01a3328c068cb2901a311dc4e240c3971a030e02780c385a22422033cb7f00cf003c033cb7500cf019c061c4d301871a94061c0230187207c061c28118fd01ce61c8cc480cf019c039c00f00e72dfc039c6a500e7008c039c5f700e7016c039cb8d00e708fc039c47300e72714039406780b2019e007806796fe019e35280678046019e2fb806780b6019e5c68067801e019e0118067847e019e40f806780e6019e21d8067941e019e5c78067998e019e23b89c480b72dfc02dc95b075101660118a72801f2dbc007c059001f32b4007c023001f003c02dc0d100b72dfc02dc2b100b7149c02dc47311e501660118059801e01661d08059851e0166239805980b2016e010854080b3008c02cc81f00b3034402ccb6f00b308fc02cc00f00b301cc02cc3c500b31fe402ccb8300b321b402ccc5700b3042402cc69b00b311cc02cc28f00b32dfc02cc5f700b329cc02cc3a100b32d2402cc06700b323cc02ccb8d00b31ef402cc3a300b32b0c02cc34100b31ccc02ccc6900b310c402cca9700b31a7c02cc1e700b3119402cc85300b31a8402cc05b00b3263402ccb7d00b30164061c199018708d4061c3610187030c31c410f962a1132068c23f01a3003c068cb7f01a311cc068c69701a32714068cb8d01a3008c068cb7f01a317dc326406788e6019e14780678296008a007c00f00cf110c033c02300cf207c033c06701a31dec068c0d1021f149c087ca73021f2dbc087c503021f043c130c31316fd034603380d18046034600780d18ed62dfa033c02300cf003c033c44300cf08fc033c81f00cf019c068c07301a3149c068ca7301a32dbc068c90b01a32f44068c3c501a32b2c068cb7f01a3214c068c46501a317dc068cb4901a30f44068cb8d01a30a24068c43101a332ec068cb8f01a3133c068c52301a32cf4068cc5d01a31134068c7e501a3128c068c14b0f79019e11f8067801e019e21d8067971a019e011806796fe019e2fb80678b42019e44c80678512019e03380d195d62e3a033cb6f00cf003c033cb7f00cf0344033cb8500cf10ec033c44300cd034614480d1887603465c680d1804603462d080d18bee034644c80d1885e034621180d1982e320a033c02300cf2e34033cb7f00cf1684033c5f700cf207c033c27700cf0344033c4cf00cf0984033c7bd00cf1b44033c06716f909de0118a7284cf10bc133c8a304cf0484133c463191509865bf8261971a09863cb826195ba09863308261861a098631a8261845230fa007c00f04c32dbc130cb7f04c3008c130cb4904c308fc130cb8d04c30d04130cb6f04c3008c130c81f04c329cc130c8c704c3283c130cb8f04c3266459441d9804607665bf81d98bee076634d81d9821e076638c8630820b2e5c082cb83020b1374082c8c9020b1434082c4c3020b03942fe40b185ae0caa007c00f016302c4082cb6f020b099c082c58d171d02c60118a72801f2dbc007c2a1001f008c007cb7f001f08fc007c81f001f003c058c0b1020b2e14082c2ad020b099c082cb8f020b133c082c523020b04140ecc2ad03b30a840ecc02303b32dfc0ecc5f703b3207c0ecc69b03b3042c0eccba503b319340eccb9703b30b945c6410585da04161a08105925204161748105971a04165be810592c6041613b81d88163003c058c2a10163008c058cb7f016317dc058c81f01631e34058c82f01631ef4058c26701631afc058c6d301632e3c058c4cf016324ac058cadd0163125c058c3110163126c058ca9101631f84058c7bb159d003e011800f903e003e150800f96fe003e130800f970a003e156800f84ce003e5c7800f899e003e291800f9706003e0ed800f8512003e2fb800f847e003e178800f8d36003e62b800f820a003e084800f8162003e326800f84c6003e5c6800f8682003e4e2800f8956003e47d800f88de003a178c23f05e3008c178c81f05e30bb4178c2e905e3019c5be42ed918e2c7a130c2a104c3008c130cb7f04c317dc130c81f04c3099c130cb8f04c30bb4130c7bd04c3008c130c81f04c324ac130c79504c3125c130c06704c32df4130c36104c3223c13042ed80460bb636882ed80ce2df2172c23f05cb))) (q (ReplayFast.packedGroup 6 0x16ac0d8c47703632d145b7402b898200ae007802b904a00ae05d802b971e00ae4cc802b96fe00ae34b802b834600ae53a802b864e00ae255802b8b4200ae01581b1840206c622181b18ef606c60d881e18cc2078645381ba836709fc0d940fb96fe03ee07d81e184fe06ce5b7852481f729d407dc4c101f7003c07dc82501f702ec07dc0fb03672dfc0d9c69703672e3c0d9c999036700ac0d9c20103671dec0d9c27103672e140d9c1a3036706c40d9c1bb03672dbc0d9cb9d03672ca40d9ca8f19d106c64cc81b081f72e3c07dc99901f703ec0d9c271170906c653381b18c9606c623b81b18cf606c604181c68347063c0d1c1a9034717b447e41778c1a05de30a81ba82d3118c24340fb944a095205fc9970c7502ee05d80bf84e202fe13f80bf970a02fe05f80fb85d22dfa05fc787017f32fc27e40bb809a02ee5cb80bb970602ee05f80bb8b4a02ee15c80bb855202ee5c280bb81f602ee5ba80ba81f72dfc07dc04d01f72e5c07dc0bf01f70ae407dc5a501f700ac07dc20101f703ec0b4c77b02d320940b4c47502d3071c0b4c28902d31e1c0b4ccbf02d313ec19940fb8d2e03ee4128876817f013405fcb97017f2e0c05fc4dd017f00ac05fc1f3017f080405fc4c5017f08ec05fc3bb017f03ec05fc77b017f1e1c05fc011017f32fc05fc339017f11d405fc4fb017f158405fc2f9017f05a405fc075017302fc05c40fb84fe03ee5b780fa821f2dfc087c697021f0df4087cc1b021f0974087cb5d021f17e43a341018b7e04062fa8680809b0134080c271170901365af804d84fe013641a80ba80772e3401dc5cf03c100ae260802b904a00ae261802b94ea00ae015803b84e200ee13f803b970a00ee01d804d809a04065af810199ce040641a810195aa04064ba8101971e040665f81019452040622581018ffa040632e8656809b130c026c2ed009b00ac026c1b3009b2e5c026c5ab009b2dcc026c27f009b07cc026c04d02030404087c30f021f1e1c087c2a1021f091c087c5a50cd50136261804d89820136176804d805601360d9804d972e01362d5804d94ea0136193804d809a2e3a07dc52516fd02ee6128b7e80ab1694087404d867212f201dc27100772e1401dc1b3007700ac01dc2ed0077130c01dc03b009b013402ac5ab172d01365af817680771e1c01dcb73007709fc01dc52516fd00e60808039848e0c3a015c2ed00570804015c20500572094015c4c50057130c015c443005713ec015c4f100572764015c02b0073169401cc03900772e5c01dc04d00772dd401dcb73007710ec01dc8a30077108c01dc103007715ac01dc6850077000c01dc103007715ac01dc03b00ab03ec02acb8d00ab2e5c02ac24300ab015405dc1b10177069c05dc1a3017702ec0f7c4b503df27740f7c33d03df0d1c0f7c33903df2e3c0f7c31903df07bc192c10d064b2dfc192c95511690c6643f831991020f62086cb85021b1fbc086c30d021b2b743fe404d80560136121804d970a013615c804d8b4a013619288ac807300ac01cc2b90073169401cc3250073209401ccb5f10e500ae261802b85da00ae4ec802b89e200ae27d802b83e600ae260802b94ea00ae1a2802b889a00ae451802b86c200ae026802b86b600ae11d802b802200ae086802b81f600ae5af802b84e200ae0d8802b834600ae5c2802b99ce00ae4ba802b971e00ae4cd802b932200ae18c802b865e00ae01c802b80560f9a1adc4c306b720941adc2ed06b713c41adc32506b727641adc34506b711341adcb5f06b720ec1ad436189860d86176836193b20d86278836183e60d861928361868a0d86226836196be0d86412836187760d8641d835b84fe21ca1a2c10311450c9634b8b7e85db0bb4192433d85f20cf65cc833d868a0cf62ac84b48667266c199c99906672e3c199c339066727ac199c56907d10c962d2832584fe0c964128325864a0cce4398b6e864b1a5c5bf42ed89820bb604c82ed89860bb622982ed83360bb613f82ed80860bb60f982ed864a0bb65c282ed904a0bb653a82ed97060bb61dd82ed85260bb609d82ed972e0bb65af82ed95aa0bb64ba82ed85da195a193c825064f2dcc5c94325970a0c96417832584fe0c964128325864a0c9e4398b6e864b1a5c5bf42f986660be624884b4817300ac05cc039017302e41f542f19e1227f2176c65d0ff90ba641282e98d2e04a2158cb7308350a4e65a8b8283872e140e1cb970387114c0e1c939038719c40e1c54b18c901ce5be807386ce01ce0a1892e80cf11dc033ca2f00cf28b4033cb8f00cf09ac033c45300cf02040e14061851e018660d806196fe018603380618886018655b806182960182033c29300cf0ac4033c2bd00cf2dfc033c28f00cf1654033cb7d00cf1684033cb8d00cf306c033c2e500cf019c039cb8f00e710ec0a540678f0e019e0078067984e019e41780678b4a019e34b8067904a019e4cc8067968a019e033807380e60ba63f68c2e80e72d14039cb9700e7181c039c7ed00e724e4039c67700e7020c039ca0700e7072c039c0fb00e50b9623b82e5945e0b965168c6a85631e1c158cb7f0563309c158c82f05632e14158c5a505630a4c158c26905950a4e41282938f0e0a4e2958b7e851f1e1c147c28f05270594500428f8f0e0a3e147829385620a4e172829396fa0a4e15682938f4a) (q (ReplayFast.packedGroup 6 0xde187803794422df2013cb7f004f2814013c861004f1684013c0c9004f1c8c013c165004f29b4013c147004f0a9c013c2e7004f1164013c311004f3284671401b803a006e412801b804e006e030801b803600de2918037898e00de4cb8037930e00de41d8037970600de41a80378d1600de2608037945e00de23b80378b4a00de53a8037864e00de5c78037805600de2628037898600de5bf8037806e019e279806789e2019e27280678276019e0a580678176019e048806796fa019e18580679426019e2fa80678006019e4bc8638806f2dfc01bc835006f2e1401bc83b006f2e0c01bc68b006f130401bca29006f288c01bc5a5006f216401bca75006f0c9c01bcb8f006f131401bc4c3006f249401bc23b006f247c01bc0df006f2fec01bc10f006f2df401bc067006f280401bc0d5006f052c391401b80c2006e41a801b970a006e41d801b9706006e345801b804e006e00e801b8982006e514801b9446006e2d2801b90b2006e53a801b864e006e5c7801b8056006e262801b8986006e0f5801b8c36006e131801b803600de09d803788a600de0cf8037832200de4928037847600de48f803782e200de07b8037914600de0878037806e039650080e5865e039632380e5927a039658380e596fa039632686d880c3009c030c01d00c31304030ca2f00c3288c030c47700c31694030c85900c329d4030c32700c32e3c030c02b00c32094030c4c500c3130c030cb9700c30184072cb8301cb1374072c0e501f7131c07dc52301f7178c07dc44d01f71a1407dc1df01f72dfc07dc29301f70a2407dcbfb081103965cb80e58982039651180e5804e039603080e59706039626e80e5803a039651780e5945203962d280e590b2039653a80e5864e03965c780e58056039626280e5898603964cb80e5930e039606f80e596fa039604080e58286177206fcb7f01bf17d406fc59501bf18e406fca0101bf313465840278982009e517802788ee009e53a8027864e009e5c780278056009e0078027904a009e305802786da009e5be80278106009e5bf80278512009e2fa80278b2a009e4cb80278c72009e318802783fa2bb200ec01d004f1dec013c52516fd0076260801d803a009e5cb80278362009e412802790e6009e41d80278b4a009e345802781be009e1dd8027906a009e5c280278056009e261802794ea009e01380e5971e03964cc80e5864e039626780e59652039629180e588ee039613180e588a603964c680e581aa12e2013c01d004f2e5c013c1b1004f1304013c825004f21cc013c68b004f1694013c83b004f037c013c3bb004f08ec013c835004f2e14013c02b004f1314013c4c3004f29d4013c339004f009c072c0e501f7264407dcb2901f7131c07dc47701f7148c07dc26301f7114c07dc98d01f7035407dc4bb01f71e1c07dc52516fd03965cb80e5904a039643980e5907603965c180e5821e039607d80e4804f037c013c825004f06c4013c01d004f2e5c013c873004f20ec013cb83004f20d4013c68b004f1694013c02b004f009c0e1cb7f03870bd40e1cc03038714940e1c8a303871e1c65f40fb904a03ee03780fb96fe03ee29280fb8f0e03ee57580fb851203ee4cd83e881cb2e5c072c87301cb20d4072cb8501cb1694072c30b01cb0244072c0fb08a5037e26080df904a037e0d880df803a037e5cb80df90e6037e41a80df9076037e5c180df8d16037e2d280df8056037e26180df94ea037e27880df8276037e13180df8a46037e5db80df899e037e5c780df8672037e06f80e58f0e231a06fc52516fd00f619c84bc803b209400ec1b1003b007401ec41b007b00ac01ec4c5007b130c01ec873007b1dec01ec787007b169401ec83b007b20bc01ecb85007b00f406fc1c301bf136462e403d898200f6261803d976e00f628f803d81ca00f623b803d991a00f62118454803b130c00ec4c5003b130400ec02b003b06c400ecb83003b137400ec01d007b209401eca75007b21cc01ec657007b169401ec68b007b2d1c01ec925007b08ec01ec4c7007b133c01ec4a7007b043c01ec99b007b264401ecb8f007b153c01e401d83620076412801d803a037e2d28872817b133c05ecb31017b2e3c05eca6101bd00765c1801d89ba0076260801d904a0076262801d8986007653a801d8366007611d801d803a02f621b80bd8a4602f626380bd899e02f608780bd933602f64c880bd971e00f619c83e8803b130c00ec4c5003b2e0c00ec4dd003b06cc00ec293003b08ec00ec1b1003b00ac00ec825003b29d400ec3af003b1a1400ec735003b02f400ec01d007b2dfc01ec1e1007b00f40f7c04303df2bc40f7c26503df17dc0f7c2b303df14940f7c63903df1dec0f7c71103df07240f7c7bd03df1f9439641e18986078626e81e18362078626081e1904a078653a81e18242078629181e1976e078626781e1971e078619c81e18836078623b81e194c215820d9c1dd16a106c634b8b7e81f711d454240bb81021db2015ca7500571304015c0bb00572e3c015c327005700ac07dcb8d01f70d0407dc43b01f7209407dc99901f7231c07dcb4516dd01362e0891280571304015c04d00572e5c015c0bb00572e3c015ca7500570c9c015cb7f005703ec015c1b30057130c015c3290057152c015c99900572094015c27100572e14015c02b0363) (ReplayFast.packedGroup 6 0xc320afc47502bf05540afcb7f02bf003c0afc69702bf07040afcc9702bf020c07d415596fe055600781558d2e05560a38155826e05560aa815f97ae057e0a1815f96fa057e2ca815f82ca057e5c7815f81f6057e041815e82e31e1c158415f82be2baa07dcb7f01f72df407dc5f501f719dc07dc0fb0d0105965bf816596fa05962fa81658b820596026816581f617620afca0110610556096815582862df209dc631158103de33180f78c7203de07b8630825b2dfc096c00f025b1a5c096c741025b16fc096c5f5025b1654096ca13025b1a04096c63901ef06d407b40fb8c7203ee31880fb839e03de0fe8ad681cb2ecc10c407b80f61fba06fc27101bf114c37b40d593322efa064c2710cd9030621e87ac817709d43364091810602462e38c8280c3051c030c36715ed01565c78055933219da01bcb83006f2e5c01bc1b3047500ae4cb802b8bf219da00ec9870b01006e5b7801b806e006e00d801d80560076007801d904a0076261801d96fe0076030801d88760076211801d971a00762d0801d812200760f4801d8c6200764a5801d92aa0076576801d8106007600e805595d6015605d8055971e01565be80559332013200ec091003b007402ac05501832dfc060c061018310ec060cb8d01831684060c43d018313c4060c44301830aec060c03701832094060c4c50183130c060c77b01832e2c060c879018310fc060c59d0183019c060c6cd11bd02ee64b80bb999202ee1fc8b8e81230074048c0550123006c048cb7f01230184048c43b01232e34048c5a10123108c048c4f10123110c048c2bb012300dc048c02b01231304048c00f01232094048c4c50123130c048ca7501230d9c048c5f5012317dc048c5ed012317e4048cb7d0123050c048c21d0123019c048c87901231dec048cc97012315cc048cb8f0123020c048c9990123133c048cccb0123091433d40678d16019e5cb80678366019e5c18067905e0552030c01b00c30184033ccbf171d018600e8061803601865bf8061806e01860158061898201860078061904a018653a8061933201862c68061899e01860268061965201865be806188ee01860a18061919a01864e2806191e6018650380618a6a01865c680618cee018650e8061848a01862d080618bf2332a02ac01d00ab006c02ac02b00ab209402ac05500c313ec030c06100cf266c033c99700cf2644033c99900cf261c033c6cb00cf2e3c033cb8d00cf0df4033c33900cf2dfc033c2cb00cf231c033c5a100cf116c033c31f00cf32445c1406180aa018627d8061803601862608061904a018653a8061965201860308067971e019e23b88c480c31304030c82500c3131c030ca7500c30154030c03700c30074030c02b00c30b2c030c96900c3323c030cb8300c30df4030c37b00c3306c030cb7f00c318cc030c1771719015600e8055904a015601e805580aa01865c78061806e0186015806198fe018202acb7f00ab29d402ac4c100ab003c02ac82500ab006c02ac03d00ab2ca402ac47700ab131c02ac03700ab007402ac02b00ab0b2c02ac9c500ab0154033cc8f00cf2e34033cb8300cf05dc033c86b00cf2124033ca1d0cc100f64cd803d932200f64cc803c80c32094030c01b00c300ac030caeb00c30a245bf4055863e01564b48055899e01564cd8055932200f64578b8e806f1a5c5bf401b803600de34b8b7e8037209400dc01b006f1e1c43c40278b4a009e3428027972e009e41d80278d16009e41a80279302009e3b9861a8037009c00dc01d0037130400dc00f0037209400dc01b006f2d1401bc991006f261c01bc997006f29d401bc15f006f116c01bc5a5006f0c9c01bcb8f006f00ac01bc4c5006f130c01bcb7f006f00dc01ec061007b0cd401ec445007b0fa401ec14b007b00f402ac90d00ab2df402aca1300ab17d402ac13700ab18e402ac6b300ab07f402acb8300ab2bb402ac74700ab020c02ac5bf00ab2da402ac1cb00ab04ec474403d898200f600e803d94ea00f6193803d971e00f642c803d904a00f65a2803d96fe00f64c3803d932e00f622d803d976e00f62d2803d898a00f6261803d940a00f6430803d94da00f65a1803d972e00f6342803d892a00f6001803d80aa00f601e80678cc2019e5c2806788c2019e5ae806783ca2ff2030cb7f00c32164030cb8d00c32814030c86100c31684030ca6d00c30ce4030cb4300c30fa4030cb9700c31a14030c00300c31984030c30d00c32d74030c229116d00de1be803786f600de60d803796ba00de0968037971a00de1868037940a00de430803784520fda013c4c1004f2094013c01b004f29d4013c45b004f0074013c859004f0c9c013cb8f004f00ac013c027006f2e3401bc37b006f29d401bc4c1006f0c9c01bcb8f006f209401bc01b006f2d1401bc02b006f007401bc859006f116c01bc027006f2e3401bcb7f006f261c01bc997006f2edc01bc5a5006f130c01bca01006f10ec01bc14b006f018401bcb15006f00dc033cb8300cf0304033c13b04c5018639080618e4601864cb80618b4a018601580618986018603080679706019e41d8067905e3172030cb7f00c31314030c7cd00c30304030cb0700c3308411d4037962a00de5c2803796fe00de41d8037851e00de3598037972e00de00480378c7200de26c803786ce00de2fa80378bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e618681798d6605e60e381798c1e05e60ab8179808605e65fa817882ef05940bbc27102ef09fc0bbc16102ef001c0bbc15502ef2dfc0bbc01b02ef0d9c0bbc7b702ef17e40bbc21702532dfc094c6970253079c094c1dd02532e0c094c82f025304a40bbc7ff02ef1bf43ef4165800e059600d8165967605960b08165800e05960aa816596fe059600781658d2e05960b28177833205de5c7817788ea05de438817782ee293a0cccc2f033326640ccc9c903950596003816582aa05965bf816580360596023816582ca06665c7819988ea066619c81998436066625881998ed60666368819999422df20b2c04702cb2dfc0b2c00f02cb1a5c0b2c15502cb001c0b2c99902cb19dc0b2c86502cb11dc0b2c47302cb006c0b2c21b02cb1ecc5b74161800e05860aa8161803605865c2816184e205860b0816583c605960cb816582ca0666087819996fe066600781998d2e06665c7819988ea06664388199836605de4cd8177923a05de07b868082cb09c40b2c36702cb1edc3c0410f8132043e04a810f9332043a0b0cb8502c305540b0cb7f02c31a5c0b0c01b02c309c40b0cb7f02c331240b0c25d02c3057c0b0cb8d0c99057e21d815f8682057e47d850c820b30e4082c46f020b102c082cb8d020b23e4082c881020b258c45a4007800e041660d810596fe04162d08105971a041634b8105820a057e0b8815f8876057e0a5815f971e057e4cc815f8b2a057e5be815f847e057e1a0815f85fa057e16c815f85fe057e0aa815f8036057e255815f938a057e070815f88c6057e187815f821e057e5c2815f8a1a057e5b7815f962a21ca087c271021f0244087c1e3036504165bf810582aa041600d8105801e041613f81059892041600381058b4204165c681059836041634b8105820a043e087815f9332057e33b815f8106057e09d815f8f0e057e434815f90d6057e0e5815f8762057e23b815f8876057e1a0815f9652057e286815f94e6057e3fa88fa82772dfc09dc1550277006c09dc00f0277312409dc6970277266409dc6770277020c09dc5d90277168409dcb8d027708fc09dcc1b0277169c09dc8cf027710ec09dc3410277143409dc2ff02772fe409dcb6f027703b409dcb2d027721e409dc0911875043e082810f96fe043e0aa810f84fe043e003810f8b2a043e5be810f99422e3a01bc99b006f264401bc3e9006f0c7401bc06b006d04165bf810582aa041600d8105801e041613f81059892041600381059836041634b81058ef604166178105971e041621f814a806f02245b84007800e00de13f8037800e00de007803796fe00de34b803782be00de5c7803782aa00de00d8037989200de31880378bb200de07b80378cee00de04180378b8e00de2d38037940e00de23b803796de00de55c8b28806b012401a400782be001e5c78007801e001e4cc8007806e001e003810582aa04165bf81058d2e041600d81059892041631881058cee0416082810f88362dba082c857020b21ac082c477020b11cc082cb29157100de5bf80378d2e00de4398b6e800f2dfc003c697000f001c01bc87316dd001e007800796fe001e0af8007971e001e1388007970a001e34b800782c2001e3bd80078516001e4cc80078346001e09d800782ee001e0b2800782aa001e00d80078b4a001e58a8007905e001e41a800790ae001e5c18007820a001e3928007800e00de2868037887600de5c680378c9a00de4b180378d4e00de2fb80378bf200de4538037949a00de3f780378a6a099a003cb83000f2dfc003c697000f0ddc003c37d000f0dec003c25d000f043c003c037000f229c003c5f9000f08dc003c00703330c340ccc387033328941a84105970604165bf8105887a0416082819986fa06661bd819984ba0666453819986ce06662fb81998bf206661868199971211220b0c13b02c32dfc0b0c69702c3006c0b0c19902c321dc0b0c43f02c31c840b0c72b02c304a40b0cb9702c32c540b0cb8302c314340b0c161039f0ddc0e7c10f0b5d04ee09d81cf839e074e0e981e184e22e120e9c44303a7006c0e9cb1503a714340e9ca091745073e5bf81cf8d2e073e4398abc83872dfc0e1c6970387006c0e1cb15038731240e1c25d0a1906ce5bf81b3801e06ce34b81b38cee06ce5dd8c9c832311dc0c8c4730e6104ee5bf813b8d2e04ee0aa813b803604ee09d819186ce06462fb821282ef2dfc0bbc69702e1057e0af81778f0e05de5bf8177801e05de34b8177940205de21f81778e4205de0bb819196fa064607d8191825a0646041819197ee06465bb819184fe14aa0bbc78702ef05540bbcb7f02ef1a5c0bbc01b02ef05040bbc2dd02ef06440bbc36702ef17dc0bbcc4902ef085c0bbcbe102ef2e140bbc17703672dcc43c4191887a06465bf819184ba064631881918186258a0afcb7f02bf057c0c8c77b032310fc65f4177803605de2d28177962a05de033821682bf057c0bbc27102ef2e140bbc47502ef0ce40bbc15502ef2dfc0bbc00f02ef1a5c0bbc01b02ef27140bbcb8d02ef05dc0c8cba10323286c0c8c047032306440d9c367036717dc10b41b1929606c630a8b5c83232dfc0c8c6970c9905de5bf817796fa05de0b2817781f605de2fa8177942605de04181778c7205de4a5817792aa05de5e9817791fa05de32a8177930e05de444817783a6) (ReplayFast.packedGroup 6 0x266c022c045051b09fc62440458c9a01161af8b8c80672df4019c13d00672dfc019cb2d0067148c019c39100671934019c677006719f4019cb8d0067020c019c36300671104019c04f00670b44019c033008b1c7c022c14b008b0a34022c18d008b01141c9c37d072703cc562439184fe31221c0c98707030e045964387985e0e1e13f8c48870705dc1c1c82107072dbc1c1cb7f070716341c1c383070f266c1c3c12d070f2cdc1c3cb7d070f0d7c5c643858106194a1c1c58d07072e3c1c1cb7f070720841c1cb29070713541c1c477070724641c1c88519b50e0653a8381801e0e065bf838195f60e06122838192a608821bbcac50e3d07fe0ff8b8e86e3239c5cb436b92c6226a1b0cb9506c32bbc3c1435b8d2e2dfa1aac24106ab0914276434f8ef60d3e545834f97060d3e539834f94de0d3e538834f95120d3e543834f86aa0d3e53a834f8d760d3e5c1834f94e60d3e5b7834f90420d3e554834f94de0d3e53a834f869e03221aac82106ab2e141aac83506ab13ac1aacad513550d3e0a3834f8e4e0d3e5c1834f83b60d3e247834f828a1f521a2cb31068b30ac599433d9a720cf64a08d36866729c4199c997165101ee538807b932e2cba01dcb8d0077190c01dc64b007712b401dc03b00f717c403d432f842e0cbe5f2821c864f261c64242df81020b7a000cf0700033bfc000cf1b00010c965c78325872e0c9619a8325859a195218ccbdb038d0c1e78c83079e2e0c1e6008efe838709e40e1411d972e047608e830794160c1e3cc83078af60d3a17dc2791709058e0b182fb848a0bee3f5835485f304c452542f5872a1502130cb8504c30564130c8fd04c3261c1864159970a05660ac82618fee09863f7826085db281c174c5c117790b9e5c382e784fe234210fc3a7061501de5c1807783ba01de03b821e8567079c10d42b186ce0ac641082b1980e0ac634b8b7e83c7202c0f1412f970a04be0d4812f825e08b2154c43108a50a9e25882a788620a9e2128454854309042ab429392fa2e0a147c341051f29dc147c263173d06be0d7828f82d60a3e53b828f868e0a3e19c828f89a22e3213acb8504eb3a1413ac1a10801099e53a82678a5e2eb20f2c73303cb231c0f2c4731651078e0f281e39016078e0f1822c84c71224131c42509650956244825592c609565c68255884a09561a084b2846b050c11ac0810bb903be13880ef970a03be5b780ee82f32e3c0bcc33502f103a641a8c2481b32e0c06ccb8d01b32dfc06cc42501b312dc06cc0e901b3038406cc0d9046b08d412ac2ff04ab0c1c12ac6d904ab08fc12acb7d04ab17d412ac0d504ab18e412acb8f04ab0b343a3424796fe091e22a824788a6091e0a382478286091e0e2824796fa091e04182478b2a03ea121c3d3174d07ee0fd8ac4802717b400942298b422f72102cac5040b0bec5ae420196fe08064cd8201930e08064cc820187d208061868201971e080600182018bda080623a82018d0a080648e8201859a080607b8201878e19520f9c963190d07be5bf81ef8b6a07be2dd85e883d72b0c0f5ccc303d732044bb41e58bf208b20f1c5ed0275078656181d3925203f20e7cb85039f11540e7c453039f11dc62f41c3909e2e120d9cb7f03671dec0c24179971e05e61cd88ec82ef20940034165831630420afc35102bf2cc40afc875165905560158aec82771fbc57441299862084a003c129000f001c09dc15502772dfc09dc00f02771a5c09dc01b027705c409dcb73027705dc09dc15f027704ec0b2c63902cb18c40b2c1fd02cb2bb40b2c08302cb1d7c0b2c17902cb2e3c0b2c165157105e613f85dc82cb17640b2c53102cb09141b1413b96fe04ee007813b8d2e04ee00d813b82aa04ee094813b82e204ee0bb813b84ba04ee3c3813b84fe04ee0b2813b829604ee5c7813b985e04ea0b2cb7f02cb16840b2c43b1719058601b853c82bf057c0b0cb8502c32dfc0b0c00f02c31a5c0b0c01b02c305540b0c12902c305c40b0c17702c309740b0c78702c309fc0b0c00702c3062c0b0c99702c300ac0b0c67d02c31d7c0b0c36302c316840b0cc1502c304ec0b0cb8d02c32df40b0cb8f02c324840b0c14b02c310a44a4415f96fe057e34b815f8252057e0b8815f8036057e0aa815f82ee057e3c3815f96e6057e43c815f8c9a057e5c6815f84fe057e21d81c28253001c094c15502532dfc094c00f02531a5c094c01b02530584094c12902bf057c0b2c5ed02cb17d40b2c5f902cb2df40b2c17702cb05940bcc77b02f31c4c0bcc71102f32dbc0bcc87302f3195c0bcc5a502f32c540bccb9702f305e40d9ccbf036701a40d9c50d03672e3c0d9c3cd03670414296417996fe05e621d817984ce05e65c68179810605e60408179803a05e66658b8e82ef09fc624416596fe059634b816588362dba0afc12902bf2dfc0afc69702bf09740afc01b02bf057c0b2cb8d0c9904a60b08129800e04a65bf81298d2e04a60b2812984fe04a6138812982ee04a60d981298e2204a60bc81298c6204a6094895683672dfc0d9c6970367106c5b7417996fe05e634b817982ee05e60b2817984e205e60b08179800e05e60aa81798ef605e638881798c7205e6318817983fa05e64ab817996fe05e600781798d2e05e648381798fde05e6482817991fa05e60418179971e05e64c3817988ea)) (q (ReplayFast.packedGroup 6 0xe462a5828e86c32dfc1b0c36706c316541b0c63906c3284c1b0c94d06c305541b0c08306c309fc1b0c0d506c317745c742ef84560742154c36705532b8c154cb7f0553060c154c0d505532e3c154ca1305531654154c957055318e4154c0bf055323f4154c41f05532e14154c29505530aa4177c47507050aa613f82a994020aa63f382a98c0e17720d7ca75035f319c0d7c4c11665060e4128183902e060e2e48b8480932dbc024cb5900932e5c024c0490307205c0c1c5c9170902ae5bf80ab8b7e02ae50980ab922a02ae42f897080a3258c028cb8d00a3255c028cb8700a30d9c028c0b300a302ac028ccd700a32f4c028cb8500a30a54028c26911a101260d7804985de01260c1804996b201265cb804996de01265c3804996d601265b6804998a201261b3804996fe012613f8049870e01265c1804995c6012606580498cfa012633b80498092014604180518ec601466178051922a01465958051971e01465be8051848a014619c805188ea01465d9805186c6014637c8051896201460e68051888601460dd8051981e01465638051918201463ab805185c201461b0805180a2287a0ddc9570377258c0ddc8fd03772e340ddc2a91709032e57180cb96fe032e4c380cb932e032e05f80cb981e032e0f480cb86fa032e1b580cb971a0802024cb7f00932dbc024cb5900932e5c024cb87009309fc024c38700932e0c024c1af00930bbc024cb6b00933144024c367009319f4024c6770093020c024c383009311dc024c463009311bc024c47500932cac024cb8f0093148c024c24500930354024cb7d00932ecc024c6890093072c024c0cb009301240ddca2b03772e140ddc7f10377068c0ddc7eb037706ec1c8c95700610e1e5c38387853a23420ddcb7d03772dfc0ddcae3037718c40ddcc0f037706ec1c3c8c1070f2e341c3c2db1951032e5cb80cb96fe032e2a580cb861e032e2b280cb978a032e2b580cb81960e1e14a838797060e1e2598387970a0e1e571838786d60e1e19188fc870709fc1c1cb7f070707041c1c1c5070723341c1c03f070705141c1cb7d070705ac1c1c36b142506be17781af96b206be5cb81af96de06be5c381af96d606be1b381af850606be58b81af963206be33b81af810606be23981af870606be2d381af838a06be46681af807e06be0a281af948606be0d78b7c87070d9c1c1c2ef07072c641c1c677070711cc1c1cc0707071f4c1c1cb8d0c990d0e5bf834392c60d0e50483438b420d0e56383438d562d72177c69b05df2dbc177c2ef057d0c8e1a0832386720c8e5c6832393c62e3a177cb6f05df09fc5c3418396de060e5c3818383060bbe34d82ef84fe0afa0c1cabf03072dbc0c1cb8703072d640c1cb9703072dac0c1cb6d030731440c1c36703072dfc0c1c63103070c8c0c1c27f03070bbc0c1cb8f030724440c1c33b030719340c1c25d03072df40c1cb8d03071a240c1c341030710ec0c1c3e903070bf40c1c9ed0307060c1a1cb87068710ec1a1c34106872fe41a1c8d1068727141a1c29506870a741a1c53f06872e141a1cb830687205c1a1ca67181d0bbe5bf82ef8c9a0bbe12e82ee86472dbc191cb87064709fc15f42ef90c6052a0d2c28314f102160cd808480030c1c000c8e1000300040d2c343034b16240d2c323034b12840d2cde5034b378c0d2c1a505df0654177433b8d36284a146c083051b0204146c13b171d084610889ca8187110c09140678c6e019e0f4806786fa030a019c137006501164a6804592c601161828045971a011623987d280672084019c77b00672dfc019c69700672dbc019c87900671694019c52b00670114019c03300cf0a34033c36700cf17dc033c28300cf0874033c21300cf150c033c4cb00cf1334033c0670677119419dcacb067711cc479428d96fe0a3634b828d96de0a36022828d851a0cee318833b8e3e0cee0bb8ac2851b003c146c033051b2084146cb7f051b1a5c146cc07051b2dbc146c77b051b21e4146c52b051b0df4146c94d051b255c146c963051b0dac146c95d051b139c146c3e9051b2e34146c2bd051b1104146c90f051b19dc146c681051b08c4146c0f7051b0c34146c051051b000c146c12d051b0bf4146c2ff051b2df4146c2d7051b01ac146c027051b144418541d58d0207562ec86b881772e5c05dc29503a901160198045962201165398045904201163bd804596fe011600780458d2e0116295804594ea01160198045850601166248045808a02ee1be80bb92c602ee5c680bb888202ee48780bb964619da022ca75008b2dfc022c00f008b00cc022c77b008b2084022c52b008b0a0c022cc49008b1a5c022c879008b18dc022c631008b1c7c022c177008b2b14022c1fb008b08ac022cb83008b02ec022cb85008b2c8c4c2403396fe00ce00780338d2e00ce3bd8033904200ce18b803396de00ce61380338b4a00ce1c1803394ea00ce0bb8033825a00ce5be8033827a00ce1c38033971e00ce19c80338066011623b8045945e01164798045896a0116463804590fa01162198045971a01164b1804586760116562804588ca01161a7804596f22e5a019c82100671dec019cb7f0067003c019c69700670c5c019cb6f0067309c019c383006729d4019c12d00672df4019c13d00670e1c019cb8f006705dc019c5a500670e04019c033008b) (q (ReplayFast.packedGroup 6 0x27c40bfc0bf193105ee08e817b931205ee14a87fe82eb17b40bac01302eb253446e4149810205265c98b8e81a7266c069c98701a72664069c0bf01a70c34069cb8f01a718e4069c00301a70cd4069c0d3029308fc0a4c5950293335c0a4cb7d02930b5c0a4c0b30293050c496411d800204764158022822f052446741158b2a2742070c59501c31b540bd40af816602be0c18b7c812305d41a24001904a000640b8001970a00065c3800184f600060008091972e024614a88d0804b065c012c19f004b3294012c09d00d1005e1958684802b2dfc00ac5a1002b258c00ac723002b2b9c5ae400b85be2e3a000c82500030aa4000c8250003205c000cb8500030934000cb8300032a2c000c82500033afc000c81700033a14000c82d000337ec000cb8500030684000c017000320ac000ce430003394c000c27b00030934000ce5b00031cec000c7a1000305fc000cb8300030054000c7930003002c000cc2b00033544000cb8700032d64000c36100031bcc000cb7f0003185c000c39300030444000c107000334a4000c3f500030fec000c2d3000336ec000cdf100030da4000ce4f00031b5c000c40f00030d2c000c2f100033c24000c7a300030094000ca71000329bc000cb2500032bfc000d01100030244000d0050003045c000cb8d00033c3c000c1af00032574000c94d00032ad4000cfad00030cf4000c11500030d4c000cdd5000337b4000c3570003392c000c58b00031034000c34900033c14000c30700033ccc000c0e10003050c000c13100030514000c13700032df4000cdc900031654000c275000302a4000ccf7000302bc000c8a10003126c000cf2f0003000408ec009023b105408ec30f023b0bdc08ec587023b20e408ec407023b104c08ec51d023b0d7408ecfb3023b3ebc08ec5c90239038601280e195fe038653880e194ea038613d80e1904a038641680e1905603865ac80e1902e03865c280e1849a03865bf80e186c2038661580e1970e038612b80e1852a03863f680e084af09ec12bc82511a106be08b81af971a06be5c281af942606be1c581af96fa06be22181af940206be49481af828606be25981af896206be26d81af88de06be2e881af8dca06be37581af994a06be2a68938812329d4048cab901232344048c5c901231fb4048ca1301231fa40704025904a00965c3802584f60096416802596b2009640b8025970a00961268025970600965bf802586c20096615802591a200962e48025804a02465008091959e02464ab8091812206be37281af89da06be12b81af835e0a3e49a828f85ca0a3e528828f8fae0a3e5be828f8c0a0a3e303828f8c4e0a3e147839084af280412bc82b04af09ec12bc82504af205c12bcb8504af093412bcc2b04af20b412bc7ed04af038412bc14304af181c12bcb7d04af1e2412bc59504af18e412bc4c904af16c412b40e1843603860f380e1849603865f480e19276072a048cb59012320ac048c27b01232094048c81701232e14048c24d01232e0c048cacf0123258c048cb8d01232534048c95701230df4048cb8701230e54048c8d101230d84048cb050123323c048c29301231acc048c6450123004c048c63901231f5c048c1e701231654048c70501231bfc048c23f01232df4048c60701230d04048c8d50123086c048c2db012313f417e4025904a009613d8025970e00965ac8025902e00965c28025849a00965bf8025872a0096468802586c200966158025804a0246567809186fa02464ab809192c602464a6809186d602465c68091938a024625580918762024621d809188ee0246237809188ea02461a28091971e024664780918526024618680918c8a02460098091911e02460ad809196fa024633f80918286024636c809181c20242012c82b004b2d64012c817004b2e14012c82d004b09ec012c443004b2b04012c9f9004b2824012c929004b12cc012c5ad004b231c012ca13004b2e34012c345004b2df4012c37b004b26fc012c143004b1b64012c21d004b0384012c02504b10e564128395902e0e565c28395849a0e565c1839596b20e5608b839598ce0e56564839595960e565c6839592ae0e56221839593f20e56494839597920e56463839585260d121c9c825072709ec15f43918cfe0e461aa83918d660e461b1839192ae0e4653883918e3e2b3a1b0c27b06c3209436e42a9970e0aa613d82a993122342147c27b051f020c147c5c1051f17745c74257972e095e3bb8257849a095e5c182578d66095e30982578c22095e56982578842095e5cd825793421ab20f9c18303e72e5c0f9c04903e707cc12bc27f04af09c412bc657170907ce5bf81f386ce07ce2ca81f38c7207ce50981f3929a07ce4b0815482e305c45c341bb970a06ee3f781bb95aa06ee0af81bb868a06ee0ab81bb94de095a0c1c36703072dfc0c1c18303770aa40ddcb87037707cc0ddcb8d037706ec12ac20b04ab04c412ac14504ab152c14741f383e62dfa0ddcb7f03772e1c0ddc0d503772e3c0ddc64d0377284c0ddc595037705c40ddcb8d03770df40ddc957037725740ddc94d037718e40ddc255037705540ddc36b037711d40ddc2010377020c0ddca0f037706ec0e342a996fe0aa61b382a98c9a0aa65c682a985520d865c1836184fe0d860c18361870e0d861b0839184160e460988391828a) (ReplayFast.packedGroup 6 0x29634380a5849a02964c480a5852a0dc204ec999013b2e3c04ec335013b020c04ec5bf013b2df404ec2d1013b01fc04ec04f013b014c04eca01013b1dfc390407f80fe14f2028c99700a3261c028c37d00a327c4028c85f00a30c34028c00300a32664028cb8f00a32dfc028c01300a32644028c99b00a30cd4028c3e900a32dec028c69b00a30064028c16100a32dac028c11d00a3051c028c15900a30654028c0bf00a318ac028cad700a30554028c60f00a32e0c028c08300a306a4028cb7d00a30b44028c5e700a30c74028c0f900a30224028c1bb00a31d44028c74500a307d4028c09d00a30af4028c28300a309a4028cb3100a32e14028c80300a330f4028cb9700a30144052c685014b246c052c379014b0294073409d933602764cc809d971e027619a809d85a2027607c809d8bce02765b5809d813a081e468820782ee039a0fac98903eb123c401409d9332027604e81f5814a07d636c81f5806e084a073cb8301cf2804073c64901cf08dc073c8e901cd06ee4cc81bb971e06ee13f8234835304740d4c99903532e3c0d4cb7f0353261c0d4c013035305840d4c155035302fc0d4cb830353265c0d4cad70353051c0d4c01903532dac0d4c5bf035307cc0d4c27f035321940d4c47f0353193c0d4c21d03531bdc0d4c47d0353076c0d4c29f035306ec0d4c8d10353001c048c649012106564c3819596fe0656009819593e2065634d81958c7206562ca8195828e06564cc8195971e065619a819596fa0656168819580a6065629e8195810201fe5be807f933201fa0acc14702b3261c0accb7f02b3004c0acc99702b30c340acc37d02b327c40acc69b02b326640accb8f02b30cd40acc11d02b30c140acc15702b3020c0acc63902b315d40accb7d02b30b440acc05302b314f403fc03700590066108801982b200665bf80198bee006634d8019933200665c78019932e00664c3801982c200665b58019803201fe31b807f981e01fe5c1807f80fe06565c6819593fe06562ef8195880a0656567819582ee06565be819588ca06560ca81a985ba06a615b81a983ea302a03fc15900ff2dfc03fc5f700ff006403fc69b00ff18c403fc91100ff261c03fc99700ff303c03fcb8300ff18dc03fc21100ff266403fcb8f00ff058403fcb6b00ff047403fc07f035306540d4c24d03530adc0d4c283035307d40d4c1a9040f2e14103c45d040f0c34103cb97040f2a7c20c41958bee06564cb8195823a06564688195849a065618f819589de098203fc17700ff28045614019842200664c8801982b200665bf80198bee00660888019820e006634d8019933200665c78019932e00664c38019933600665b58019823a00661be801990be00665bd8019861a00665c680198006006619a801987d2006603f8019803206563de81958f2206563cb8195970606565c28195849a065643c878680332dfc00cc5f70033058400ccb6b0033047400cc019032b08cc0cac8d1032b21e43c340198f5600660a38019932200664cd8019933200665c78019866a00661f48019932e00664c38019861a00660018019823a00665c2801984c200663f7801995aa00663408019900600665cb8019810600663a280198662006634280198dee00660e08019859a00660578019832a006623e80198032081e36f844a80ff047403fc28300ff081c03fc20900ff09a403fcb3100ff246c03fc07f170908464c4821184220a4e13f88d0835317dc0d4c11d035306a4149c15705270554149c7bd0527020c149c5750527080c149c2070cd108465b5821182ee0846108829395862802108c9970423261c108c15904232dfc108c5f704231a6c108cb6b04232664108cb8f04232164108c17704231064108c30d04230af4108c99b04230584108c11d04230844149c7bd05271b24149ca57052708d45be421186fa08465bf82118bee084620c8211971e084619c82118f5608460f38211860a08460ab82118f2208463cb82118106084631c8211970a084644f8211971a08465c78211940208462ca821182960846324821196fa084616882118bce084607c8211813a04220acc15904232e14108c233042309ac165415982b2084613f82ca82b30a4c0acc99702b3261c0acc98902b30ae40acc15904232e0c108c78d04230844154c1a9055300c45bf42118526084615c821182b208465c182118f1a08461198211931208464cb8211930e084608e82118a8a084664a82118f7a084656d8210810b069c0424159846605664c48159932e05664c38159932205664cd8159823a056618f81598a16056615481598a8a05660ac830c85532e5c154cb6b055320f4154ca8905531ed4154cacf05532254475429384fe0afa0b0c00f02c3042c0b0c285057d05265b58149823a05265c98149971e052609b814984fe05265bf814984f6052605f8149866a05261448149852605265be814982920586027816185a20586334816180e605860f481618c6e05861be8160852709fc149cb7f05270a24149cb6b052709ec149c0bf052717d4149c6390b290a3e14a825e85131a5c36e427b823a09ee5c9827b971e09ee13f827b965209ee1b6827b85ca09ee5be827b851209ee36e8c4a84eb1fbc2e9425784fe1f9a0d7c47f035f0e6c0d0c08b0a81060e3598183965a060e0858183848a19f20bfcb7f02ff)))) (q (q (ReplayFast.packedGroup 6 0x20ec013c68b004f009c084c41104c90116096804596fa011600780458d3601163268045971a011623980459646011633b80458b8e05e2014c7ed16fd009e5bf80278d36009e3c380278836009e15e80278d16009e013802980c220da013c787004f20ec013cb83004f2dfc013ca01004f2b0c013c37d004f0dac013c89f004f1924013c69b004f106c013c2bd004f2494013c173004f2e34013cc73004f20d4013cb85004f00a4013c473004f20ec013cb83004f1a2c013c00f004f1a6c013c787004f106c013c2bd004f20d4013cb85004f1694013c045004f051c013c66d004f0cbc013c4cb004f1334013c61d004f091c013c2b1004f0fa4013c981004f100c0134045940201165bf80458d3601163c38045887201165be804588d60422014c00f00532dfc014c473005300a4022cb7d008b11ac022c247008b1b24022c81b008b01143de42bb845618da15cc69b0c61055e4cd8c0482132e14084cb830213076c084c15702110ade2188570856b144c066416d82da2e0a154ca75055329cc1fe429f929a0a7e4ab829f8d2e0a7e62488fc8527003c149cb7f05270d6c149c94d12090a365bf828180361fb2133c5f70f7905860b08267801e2e1a130c5f716fd073e08e81ce82e304740b840e981d22e1a056c0ad170d06163bd8184825b20840964249823a0a0211bc11d1655084608e8b30841f04745974209823a2ca2103c11d165907d608e8260838709c451e41bb823a1cba03ec07d0519066608e81988367280462d4155823a0552086c11d0219016602c82588353047456f419d823a0c52039c5f500e501ee08e807a832b0474193413f823a04fa062c279018905ae01f816a831f063c5f34159823a0a7a015c11d0055035608e80d482af070c5c2401d823a007207bc65d01ed05060d98b8681cf10cc0a040db823a30ba06bc11d0491034e08e87fe815f047455d40a9801a1202052c11d0711024608e8b34811f0474133408d8d36023634b866480cb2e5c032c29d00cb0144032ca7500cb2664032cb8f00cb2644032c99700cb261c032c99b00cb0584032cb6b00cb0474032ca0100cb0ce4032cb7f00cb0234032c94d00cb09fc032c7ed00c902365bf808d972e02365c7808d861a0236009808d8fde0236001808d8c9a0236340808d971a0236041808d85a20236357808d863a023600b808d86fa02361e7808d86ea023666b808d811e023621b808d86f631ea00bc01707d1019631b80658c3201961158065958a019616e806589ba019612e80658476019661b83e880a309fc028c09100a32dfc028c05100cb2dac032c08d00cb2e34032c89f00cb0194052c17711a10236048808d8d360236028808d96d60236052808d91a202360bb808c814b2dac052ca01014b2624052c999014b2e3c052c991014b0cd4052cb7f014b265c052c987014b266c052c11d014b2b0c052cacf014b0dec052c3e9014b0274052cb83014b0a44052c31f014b2324052cb85014b1ed4052c30d014b004c052c7f70c6d027604e8b7e80cb2dfc032c69b00cb265c032c98700cb2dac032c9ff00cb2b3c032c065014b2e5c052c29d014b2e0c04eca93013b004c6074065931201965bf80658d3601964cb8065930e019608e8065951201965458065861a01960098065970601960f4806585220192048c05101232dac048c27f01230afc048c177011b2b0c500405180a202365c6808d92c62dfa028c37d00a3265c028c98700a327c4028c69b00a3217c028cb7f00a30c34028c01300a30144046cb7f011b265c046c987011b09fc046c20b011b2344046c989011b2dfc046c11d011b050c046cb7d011b1654046c639011b02a4046c157011b2e0c046c64500cb0c7c3fb4051932e01464c3805186fa01464f8805190be01461868051800601464cc8051971e01465bf8051802601464c880519336014619a805187d201465bd8051820e014634d8051803201460b0805196d6014608e805180a2019613f8065813a019604180658cce01960e0806588fe0196598806580ca023618f808d9706023605f808d8c7202362ca808d847e02365be808d85a201fa032cb6b00cb0474032c99900cb2e3c032c1c100cb11fc032cb3100cb11f4032c6f700cb2dfc032c8d100cb05dc032c065011b2e14046cad5011b2dac046cb97011b1a14046c0af011b0874046c04701210196468806596d6019608e8065966201964cc8065971e019637b8065932e01964c38065832e01960ce806581220196291806595aa019656680658c36019610d8065843a0196046806581ae019603280a581b6029615a839e813b006404ec27f013b261c04ec37d013b27c404ec85f013b2dfc04ec013013b1a6c04ec997013b058404ecb6b013b047404ec305013b1a0404ec7ef013b250404ecb85013b191404ec2bb013b0274052cb97014b2b34052c61b014b2edc10d409d932202764cb809d8fde02765c2809d930e02765bf809d802602764f8809d8d36027608e809d841e02764a1809d9706034a028c051013b261c04ec37d013b27c404ec85f013b2dfc04ec013013b2dec04ec69b013b265c04ec161013b2dac04ec11d013b0274052c305014b0554052c681014b1fbc052c941014b2e14052c269014b0294073caf301cf1914073c2bb01cf0994073c25f01cf2b34073c20f172d029613480a58ef6) (q (ReplayFast.packedGroup 6 0x28fa03bc98700ef157403bc23500ef083c03bc20900ef2e3c03bc24500ef11dc03bca070cf501865bf806180c201de2fa807782862df2030c14700c300a4030cb7f00c3003c030c69b00c32f5c030c14500c3082c030c14300c32df4030ca1300c31654030c0d500c30dac030c0fb00c32e3c030c08300c311d465540298d3600a60038029805201864cc8061930e01864cb8061971e0186030807780ee023e640820480ef04b403bcb7d00ef266403bcb7f00ef266c03bc5a100ef0d7c5c64061805201864cd8061825a01865be8061933201865bf806192c601861af8b8c80531a6c014cb7f0053315c014c00f00530614014c2bd0053001c014c033005304b4014cb7d00531dec014c02900c311dc030ca2f00c328dc030ca2700c32e3c030c06100ef078403bc8f300ef29d403bca7100ef2b1403bc34f00ef26bc03bcb9700ef168403bcb8d00ef0d0403bca7700ef0adc03bc54b00ef0ca403bc13500ef262c03bcc4900ef2a3c03b4061944e01865178061946a018623b80618d3601864b1806190be01861b5806192ae01865c68061918e018607e80618862018603b80618c5a018603089d680ef28dc03bcb8f00ef0b4403bca2700ef28bc03bca3500ef11dc03bc67700ef19f403bc8fd00ef020c03bc75d00ef1f4c03bc94100ef0c6c03bc72700ef191c03bc38f00ef03fc03bc49b00ef04d403bccdd00ef023c03b40298d3600a65bf802998ae00a60138029801e00a60c28029857a00a60198029825a00a65be80298ef600a61038029841200a619980298a4600a653a802994de00a602280298b8e00a65c78029805204261be8109955604264b1810990be04265c6810980c2042633e810991fa04261228109928604264a08109861a04261b181099706042666e810982b60426446810993b604262188109884a09f2030ca7500c30dfc030c62d101100a634d802996fe00a600780298ef600a60c28029857a00a60198029825a00a65be8029804e00a6104802994ea00a60228029840e00a6291802998ae00a6003802990f200a6084802986fe00a662480298cea00a609a8029829a00a65c6802981e600a6030802882131a6c084cb7f0213003c084c18502130af4084c02702130824084ca7502130114084c00702130ccc084c207021318dc084c67d02131934084c15102130914084cb8d02130c34084c029021308ac030c443158901163f6867680531a6c014c34100532dfc014cc570053009c014c00f00530614014c2bd00530824014ca75005304b4014cb7d00531dec014c8790053171c014cb8f00530b44014c7ed0053081c014c52300530ccc014cb7f00531a6c014c911005318dc014c67d0053060c014c64d00530c0c014c1d900531fac014cb830053267c5c240278052009e0bb8026805311cc014c28b00532dfc014c00f00531a6c014c137005300cc014c1c10053020c014c0450053266c014c02900c31a04030c0f700c3266448e4029851600a60198029808a00a65918029800e00a65bf802986ce00a62fb80298bea00a2022c033008b001c022c473008b2dfc022c28b008b04dc022c1c1008b020c022c00f008b1a6c022c677008b2eec022c367008b17d4022c32100533394014cb7d0089009e5bf802798ae009e34d80278516009e013802986ce00a62fb80298bea00a6014806196fa018653a8061899601862668061808a01863bd806190f2018623980618ef601865bf80618bee01861b3806183c201861b580618c5a018607e80619716018656580618e4201863e5806188ca018603081099706042657881098d1604260ef8109969e2e5a022c28b008b003c022cb7f008b315c022c69b008b08d4022c473008b050c022cb8f008b1a3c022c21d008b281c022c047008b0784022c36b008b2534022c251008b078c022c787008b1924022c8331865009e022802788e6009e34d80278c9a009e5c680278516009e007802796fe009e01381099646042633b8109810604260e08109838a04260a28109841604261a0816a804f0114013c473004f1a6c013c64d004f2e34013c28b004f003c013cb7f004f0784013c36b004f2534013c957004f009c084c41b02131e1c084c651021312c4084c4310213091c084ccab021331645c2402796fe009e0078027808a009e239802783c2009e4ab8027929a009e34d80278c9a009e5c680278516009e62b8027804e042612b8109875a04263288109870604262188109810604261238658804f2dfc013c00f004f0114013c473004f0784013c95d004f0444013c107004f0dac013c0fd004f255c013c94d004f0df4013c69b004f1934013cb8d004f21e4013c607004f169c013c083004f03c4013c681004f19dc013c907004f0fa4013c941004f03dc013c027021316542454045808a0426084814f88e60782084c69b02131934084cb8d021304b4084cb7d0213003c084cb7f02130a2c084c37d02132574084c36b0213217c084c9570213301c084c3e9021311cc084c69b0213301c084c46b02131dec084c8790213315c084c0fd02131f4c084cacb02131a04084c90702131194084c94102132e14084c109029f1a2c0a7c2b5172d04263bd81098c36042660181098ff20426288810982a604264c0810996e2053a013cb85004f03f4013cacb004f1194013c28b004f315c013cc33004f) (ReplayFast.packedGroup 6 0x23cc0b3c16702e729cc0b9c17303030e2c0c0c14f170505ce13881738fda05ce08e817386d605ce189817381e205ce0b58173838205ce10d81738ef605ce345887882d705140b5c60702d7082c0b5c77b1955059e1388167823a059e56581678952059e545816786d6059e18981679706059e078816796aa059e0c281678382059e0e28167828a059e105816a827f003c09fcb6f027f0d6c09fc11d027f09c409fc477027f11d409fc473027f0ccc09fcb8f027f018409fc13f02cf26640b3c04d02cf29cc0b3cacd02cf2df40b3c1430435058e13882be82a719b40a9c21b02a7079c3ee414f84e2053e0ed814f8cda053e10c814f97662a0a09ac5f7026b0d9c09ac5f5163504b6517812796d6049e0288208823f18c408fcc890c71041e1518107820e0b2a084c1b116fd03fe22180ff88762b0a073cb87019b0a1c46840c983e22b0a050cb7f01432b8c449407788ea01de5c78077933201de026807782862df2030c47700c311d4030c977041100a65bf802998ae00a600780298d3600a6014806180c201de03b80a1814203261be80c992ba03264b180c986d603264ab80c9929a03265c680c981ce032605e80c9857a032613880c9970a03ea05eca73017b29d405ecb7f017b258c05ecb8d017b253405ec957017b0dac05ec37d017b003c05ec55d017b086c05ec1f3017b2df405ec235017b30e405ecb8f017b0a4c05ec999017b176405ec199017b2e1405ec677017b250405ec453017b032405ec25b017b020c05ec425017b02f4066c6d9019b33e4066c0ed0199039e5bf80e780ee039e03080e78052039e01380e7801e039e34d80e781ce03fe15e80ff81fe0426041810981e2042633b81098d0204264cc810981ee04265c7810988ea247207fc5dd01ff070407fcb8f01ff11dc07fc9990411039e5bf80e78142039e4b180e7971a039e4a680e792ae039e1b580e792ba039e1be80e780ee039e03080e78052039e00780e78d36039e07380ff8c7203fe57680ff810603fe05e80ff81f603fe1388b8481f723f407dc65701f708045cb40e796fe039e00780e78a56039e34d80e790e6039e0c080e78142039e4b180e7971a039e4ae80e7929a039e4ab80e786d6039e1be80e780ee039e0bb80e7804e039e62b80e78b2a039e38c80e78f0e039e5be80e79596039e64f80e788ca039e29180e7967a039e5cb80e78402039e33e80e791fa039e16a80e783ca039e4a080e782c6039e21880e781de0332050c1770143009c050c1eb01432dfc050c07701431a6c050c631014318dc050c061014300a4050c00f014329c4050c0a101cf0744073c08301cf02f4073c27101cf2e14073cbd301cf2414073cb8f01cf11d448e40bd8bba02f60e080bd971e02f62ec80bd832202f60a8862281432dfc050c69b014301dc050ca73014329d4050c631014318dc050c061014305dc050c6150143075c050c22b01432e0c050cac501430324050c44301432e14050c0a1017b280405ec719017b24a405ec41b017b01a405ec2bd115501de030807782ee01de0148077804e01de5bf807798ae01de00780778d3601de1b380778bea01de2fb807796fa01de03b80bd81ce02f615e80bd81de02f613880bd817a03ee29580fb970603ee5c280fb8cae03ee5cb80fb81f603fe53a80ff94de03fe17c80ff81fe042623a810988de04262318109971e042618781098322042627481098a46048207fcb7f01ff17e407fc69b01ff029407fc19301ff1c4407fc713040902962fb80a586ce029610b80a583ce02965c280a58bea02965be80a58bf202962f680a58026029603e80a5930e029656e80a586a2029600e80a5814a03fe0e380ff823e03fe09380ff82ce03fe17180ff889603fe39c80ff8dc603fe22380ff8dce03fe5c680ff8b9603fe2d080ff918603fe1e084f681f72b0c38940e78aba039e11a80e78ace039e5c780e79332039e10480e788ee23ca05ecb7f017b17dc05ec367017b009c05ecc57017b1a6c05ec2bd017b03bc05ec271017b2e0c05ecb85017b195c05ecb97017b02f4073c47701cf11d4073c46f01cf118c073cb8f01cf2664073c19101cf0824073c52301cf29d4073c2f901cf0c3c073c4e9024102f601380bd96fe02f615e80bd84e202f65c280bd8a5602f603b80bd82ee02f607380bd958602f656480bd888602f638c80bd96ba02f611580bd802602f656e80bc81cf009c073c69b01cf2dfc073c2bd01cf00a4073c5f701cf09c4073cb8501cf195c073cb9701cf03bc073cb8301cf01dc073c5f501cf2df4073c5f901cf0d9c073c06101cf05dc073ca7501cf0be4073c08f01cf039c07dc171147d039e0c980e796fe039e5c680e78b42039e34d80e7840a2822047c5f7011f0d9c047ca75011f085c047c1e7011f29bc047cb85011f17d4047cb7d011f17e4047c5ed011f004c047c07d011f0d44047c0a5011f071c047c2e3011f1ce4047c737011f112c047c447011f2e34047c8c3011f2b14047c2af011f1684047c3c1011f1c94047c0e7171d01de5bf80778bee01de00780778bea01de5be807786ce01de0308077805201de01380778d3601de4b18077929a01de5c68077802601de4c3807780ee023e15e808f81de023e138808f82e2023e5c1808f970a023e32b808f95ba023e1a8808f972e023e107808f88ee023e53a808f85f2))) (q (ReplayFast.packedGroup 6 0x71643581c586722e3a0d3c5f716fd05ee0d3817b8336228a01ec00f007b077401ec787007b21a401ec867007b1dec01ec11d007b11cc01ec1db007b0a1c01ec03d02f70df40bdc17b038b2e340e2cbf3038b31a40e2c431038b10940e2ca5f038b32ac0e2c083038b0714100c99104032514100c94f0403082c100c677040308045c7420b801e082e098820b977228320e2c027038b1564165417b96f600f6007803d83ba00f60ed803d823a00f6143803d888600f6239803d90ce00f6434803d8a4e00f621d803d971a00f61d5803d838a00f6165803d8a1600f62ea803d94e600f601e817b970605ee5c2817b959e05ee3c6817b952605ee0bd820b8a8a082e3de820b90ca293a100c08112dd077608e81dd83e207761ad81dd96de21e2063c68b018f0774063c1df018f2e5c063c30f018f1a14063c0c70c4107c642e81f1931207c614381f1823a07c601382ca83cb15040f2c2f5043d078e0b98b7e83b72dbc0edc35b03b70a1c0edc11d03b72dfc0edc1db03c71ebc0f1c98903c700a416541db83ae076e14381db8b5a076e1d681db86d6076e5c681db907e076e3f6864c82730a6409cc1390f4d071614381c483af28040eb41d994c607665ec8aca83af24a42d6419f86ca067a0e8cb77151907161be81c5983607165bf81c586b607161408630833f11cc25c418584e2061600d87e282f32b0c0bcc96316fd05a60b981698b922a620b0cb7f12c5037631580dc8247013c0c6410b971e042e23f8178801f003c085cb8702170a14085c10b0247003c15f410793120baa082c269020b19b4082cbb30f1d030e23280c389ba2b12011cb850047008c061c11d01871fbc061c8fd0187004c061c36701873124061cadd0187085c061c9530187079c4d940a7830a2e1a052cb87014b0a54468407d94e601f6011807d933201f608e807d809a01f65be807d827a01f6628807d94ea01f6083807d970e01f6295807d830a01f6439807d8b4a01f603e80a5826a029605e8cf280fb29d403ecc5100fb29cc03ec10700fb2e1c03ec11d00fb21cc03ec5a500fb008c03ec27100fb03bc03ecb8500fb2e0c03ec83500fb2e5c03ec07d014b11bc052c191014b118c052c523014b1fac052c5d9014b0d9c052c2f9014b3354187407d820e01f6539807d84e201f65c3807d81de01f6011807d98a201f60c2807d970601f65c2807d814e01f653a807d94e201f608e807d90e601f641a807d972e01f64cc807d834601f62d2807d8a5601f6026807d96fa01f609e807d884e01f643e807d971a01f64b1807d814a01f6082807d82d201f6241807d818601f6221807d887a01f625a807d879a01f6344807d879201f6091807d958a01f61a3807d971201f6226807d8d0a01f6081807d86b201f60e3807d93da01f64bf807c820b16840b040a590fa02965c680a596fa029609e80a5886602962d080a5820a1c72047c0a5011d05864b18161861e05864918a4c818720d4061cb9701871694061c1690187030c284410794e6041e01181079332041e08e8107809a041e5be8107827a041e538810798a2041e53a810784fe041e10d8107826a041e33e81078cee041e0cc8107940e041e637810788ee041e083811184fe0446173811180520b2a083c24b020f22f4083cb85020f2e0c083cae30fdd029e53980a78046029e4cc80a7823a029e02680a796fa029e09e80a794de029e53880a798a2029e53a80a7945a029e0538107970e041e13f81078436041e09a810783ce041e06d81078cfa041e33b81078106041e50381078396041e06881079312041e1258107970a041e3f7810795c6041e5c18107917a041e18f810788f6220a068cb8701a309fc46840a782c2029e4cc80a794e6029e53880a798a2029e53a80a7823a029e5bf80a7809a029e41380a782c2029e05380d181a2041e5c28107820e044613f8170820f2664083c11d020f0884083c135020f001c083c7ef020f18dc083c631020f08ac1bb40d1823a034609480d18d7603461b380d19706034631880d182ee034638f80d183f61eba053c161014f2664053c11d014f0134053cb7d014f28b4053c37d014f258c053cb8d014f013c053c1b1014f2e14053c129014f1aec053c367014f2e0c053c0db014f19dc053c083014f09c4053ca2b014f1e1c053c1cb014f0d04053c171014f0344053c19f014f2e5c053c42d014f1b64053c2fd014f1754053c107014f044405341b1929a06c60d181b1853e06c618681b185160d420c1c0510a35060613a8b8482e72dcc0b9c11d02e71e1c0b9cc2702e714ac0b9c5a502e709fc0b9c0290595058e15c816392f618e209fc3190381043e08e810f84e2043e0b1810f86b6043e007810f96de043e09f810f972e043e0b9810f88ea043e237810f88e6043e231810f971e043e030810f9332043e0c8810f809a043e539810f8a46043e5be810f8286043e0878181861e06063f681818baa06060948181843606060cc818190e6060634481818496090a0b9c13f02e72e5c0b9c16302e72dbc0b9c35b02e709c40b9c11d02e705dc0b9c7ed02e717540b9c8f302e706140b9c87302e7059c0b9c96302e70c4c0b9cb8d02e703c40b9c2550381059e13881678fda059e1ad8167871a059e0a7816783f62e0a09fc163027f2dbc09fc35b027f09c409fc13f02cf05dc0b3c7ed02cf) (q (ReplayFast.packedGroup 6 0x3c051c0f101472f4c051c2fb1955026e042809b8bee026e40e809b8d2e026e603809b804e0c4a042c473010b29cc0f0403f92322e3a01ec00f007b266c01ec0f1007b19dc01ec763038100ee007803b8c7200ee0fe803b95da00ee0da8676803708ac5764009801e00261438009823a00260ed800988860026239800983e200260ee80098ef6002643380098f0e00264348009807a002601d8009807e002600d8009958600265628009934a0026580800980c60026051800982860026098800996fa00262f08009801202165f9808598d2021652f8085995602161b28085972e021604180858d52021654482a08013003c004c11d0013050c004cb7d00131784004c13100132e34004c59b001333dc004ca71001329bc004c0e3001312d4004c6f900131a84004c3650013152c004c5f300130c3c004c6a900132e0c004c009010b0834042c241010b06744a1401b801e006e01e801b8036021608e8085850e0216239808583b60216221808583ba021643380858f0e021601d808590d2021601f8085885e021621d80858ef602160318085826202160a1808596fa0216042809b8a82026e1cd809b971e026e14680d4810b1a84042c347010b2954042c339171d00fe591803f800e2b0a01dc1db007700ec01fc43b007f05845c6403b801e00ee239803b823a00ee0f8803b807a00ee01d803f961200fe042803f970a00fe0da803f807e026e1be809b83ba026e3c3809b90d2026e433809b8ef6026e0ed809b8886026e143809b8192026e3f7809b818a026e067809b971e026e50b809b96fa026e081809b9796026e04d85848207009c45940cf801e033e27c80cf90d604ba062c09f018b028c062cb09018b2a5410d4085807602164cd8085807e021601e808583ba0216434808583b602162218085810a03160bc80c5971a031621880c5801e03160ed80c583ba031601e80c590d2031601f80c58886031608e80c5807603164cd80c5810a03160bc80c5971a031621280c590ce03163bd80c588e603161438246810b006c042c185010b0314451403b801e00ee01f803b807a00ee0ee803b90d200ee433803b8ef600ee239803b83b600ee143803b823a00ee01d8085970a0216067808580c602160518085810a040e33b81038106040e35881039196040e211815c810b0214067c00f019f00ec067cb85019f00fc067c1dd019f1e1c067c869019f219c067c77b019f0474067c473019f076c067c443019f0a1c067c09f019f006c067c4cd019f0574067c179019f1ac4067cc71019f2e34067c083019f04c4067c1f9019f2fcc067c677019f19ec067c6a1019f06f4067403b801e00ee01f803b83ba00ee434803b8f0a00ee3ba803b8f0e00ee433803b8ef600ee08e803b88e600ee0ed803b888600ee143803b820600ee04f803b803600ee064803b807605ee041817b8cee05ee33d817b837a1fba01dc00f0077110c01dccab0077233401dc34700772fcc01dcb7d007700ec2f04103801e040e01e810383ba040e3c3810390ce040e3bd8103823a040e239810383b6040e143810380c6040e0518103810a040e33b81038106040e43581039956040e19c8b8e810b0a1c042c7ed16fd018e0078084807f003c01fc03d007f077401fc869007f1e1c01fc867007f1dec01fc11d007f07c401fc473007f076c01fc287007f29d401fcb23007f00fc031cb8500c7018c042c213010b0704042c3671391018e0078063850e018e53a80639646018e0db8063810a018e58080638146018e0a180638262018e187806396fa018e2f080638fde018e41e80639486018e52f80638a1e018e25a8063971a018e2a08063868e018e59080638736018a042c6f9010b0dac5bf403f823a00fe0f8803f807a00fe555803f88e600fe580803f964600fe0ee803f8f0e00fe434803f90ce00fe3bd803f83b600fe01f80858df202161b58b7e807f003c01fc287007f29d401fc7e3007f06dc01fc8cb007f020c01fc677007f19ec01fc367007f084c01fcce5007f086401fc78f007f06b401fc30f007f079c01fc519007f1da401fc937007f07f401fc4c9007f250401fc28f09d900f6539803d83ba00f6434803d83b600f6221803d807a00fe217803f886200fe0bc8b8c807b003c01ec1dd007b1e1c01ec867007b1dec01ec11d007b11cc01ec287007b00f401fc6b1007f31c401fc68f007f020c01fcb7d007f180c01fc021007f04c401fc0f1007f19dc01fc541007f266401fc99d0d4100f601e803f972e00fe0ee803f8f0e00fe434803f90ce00fe3bd803f823a00fe0f8803f88e600fe0ed803f888600fe143803f804200fe0d3803f807e02165618085819202165658085950e02160ae8085970a02160818085810a05ee212817b96f62e320aec44302bb05e40aeca8108a5040e5c2810395aa040e0ae8103801e040e5c281038ffa040e40081038c96040e1828103895a026e041809b971a026e5f98caa807f003c01fc03d007f2e5c01fc1dd007f219c01fc77b007f047401fc1f1007f11cc01fc1db007f0a1c01fc43b007f108c01fc17b007f2e3401fc453007f2e1401fc09b007f228c01fc03f02070704081c08302072b54081c01d020705745e3409b801e026e0ee809b8f0e026e433809b823a026e239809b850e026e04d81038206071612881c58a8207164cd81c58cee) (ReplayFast.packedGroup 6 0x2cc051c63701472e34051c747014708ec051cc39018d002e25a800b9426002e5be800b842e002e526800b83be002e51f800b8a96002e5c6800b8b42002e005864c811f1a5c047c01b011f0474047c011011f03a4047cba5011f2e14047cb83011f016c0a7407588ee01d623a807588de01d62398075971e01d6112812080172b14005cac3001717d4005cb7d00170194005c32d0017089c005cc3f00172e3c005c9c100150196007808e80b729d402dc11d00b7078402dc53903d5006e051801b823a006e003801b84fe006e007801b80b6006e08e801b8d2e006e062801b94e2006e0a1801b8fda006e5be801b81aa006e2ca801b971e006e31e801b9902006e23a801b8672006e0b5801b958a006e041801a80b7003c02dc11d00b7004402dc00700b7016c032ca0100cb2b0c032ca7100cb2b14032c69700cb0744032ca1300cb2df4032c2e500cb028c032c27f00cb1fb4032c16700cb086c032c63700cb07ec032cb8500cb1a2c032c22b00cb2e0c032c06511f9016e051805b823a016e008805b800e016e34b805b818a016e071805b88ee016e58e805b80b601d613f806280b7047402dc05b00eb004403ac00700eb00a403ac0c500eb038c03acb1d00eb2bec03ac47700eb033c03acac500eb29bc03aca7100eb028c03ac69700eb284c03acb7d00eb01d4079c77b01e731fc079c34f01e7289c079ca3701e709a4079cb9701e726bc079cb8f01e7008c079ca1901e71684079c33901e72ce4079c32d01e72e0c079cb8d01e72dc4079ca4d147d038e08e80e38022038e00380e3819e038e56280e3818a038e53880e38012038e05180e38d2e038e50980e396fa038e1c080e3840a038e04e80e38b42038e5c180e3971a038e1fe80e3970a038e34b80e3823a038e13f80e38fda038e15d809a819f0474067c029019f028c067c697019f033c071c71901c718c4071c27f0fd9033e08e80cf8d2e033e43c80cf8b4a033e13f82ca818b0024062c11d03d5028e08e80a3800e028e53a80a3801207aa02dc11d00b7264402dc0a300b7016c062ca75018b0024661405b84fe016a05cc443118d016e007805b8146016e08e805b9322016e34b805b8052016e004805b9986016e538805b8022016e624805b8436016e110805b98fe016e165805b8c6e016e0f3805b80c6016e2d2805b82a2016e087805b80b602e606980b9863e00c2051c11d000d01d603a80a3823a001a03ac07501471c74051c0a30173047405cc52b017300240f540a38d2e028e03e80a399022e3a03ac03300eb047403acac500eb119403acac300eb1a5c03ac07d00eb2e3c03ac47500eb01d4051c27f014709c4051c0ef014721cc051c17101472e14051c5a5014720d4051cb9701470ce4051c4b1014710cc051cb79096901d65c780758d2e01d611a807594262df2013c11d004f29d4013c28b004f11cc013cb2300c500465398011801e004603a80118022009e01380a3903a028e2fb80a38d2e028e03080a3814602e65dd80b98cfa02e610480b9841e02e604180b98ec602e63f580b9970a02e609f80b9828602e65098b7c8147009c051c99901472e3c051c17301470ce4051c06101470044051c5f701471a5c051c4b1014703fc051cb8d014716843184075804e01d6539807582e601d6030807580ea028e5c780a38672028e05184b080eb003c03ac02700eb207403aca7300eb018403ac99900eb2eec03ac07510d5028e34b80a394e6028e00880a38bee028e07f80a3971a028e2d0863080eb207403ac69700eb09fc439401194e6004603a8011804e004600880a38412028e1b580a386fa028e40e80a3805227aa03ac81d000d0046007801192c600465c68011804e00460678011814e00460b9801186d600464a6801192ae00460308011818a00462d280118bee004634b80118146004606a8011971e00461be8011903a00464638011896a004644280118886004621880118746004636880118b2a004652b801188ca00463df80118e4a00460dd80118bae00460f68011970600460b68011864a00466558011802201d605c807582de01d64c68075890a01d61018074819f05cc067c0c5019f2164067c0a3019f258c067cb8d019f003c067c5f7019f1a5c067c027019f0354067cb8f019f0184067ca0f019f2214067c443019f1b442fd40c5801e03162fb80c58d2e031601380c58146031606a80c5971e031640e80c590f2031643980c58ef603160b980c580c203164b180c592ae03164a680c586d603165c680c58962031621880c594ae031613f80c5837632aa051c81d01471a5c051cb7d0147028c062c879018b21cc062c77b018b29cc062c697018b2074062c5f7018b009c062c055018b018446640a396fa028a02ac00f00ab020c02ac08100a9028e2d280a3804e028e40e80a38bee028e34b80a382e6028e4b180a392ae028e4a680a394e6028e5c680a380c2028e64f80a3938a028e29180a394ee028e39980a391e6028e21880a38746028e07980a3967a028e5cb80a38136028e5c280a38386028e66880a384d624e204dc00f0a6d02161be80858a1a02162228238804f009c042c81d000d009e2398027903a009e2fb80278d2e009e042802792ae009e4b18027929a009e1b58027971a009e04d80278012009e5e180278962009e21880278146009e01383128147))))) (q (q (q (ReplayFast.packedGroup 6 0x8e5278023850e008e09b8023804601d66378b8e8047115c011c47f00470e6c2a0401f80ea007e22b801f8012007e2e6801f8d36007e073801f850e007e260801f826e007e584801f93c2007e10d801f803e008e04780238106008e03b80238b8e008e5c7802396fe008e23f8023839a008e0f2802395f2008e1258023865a008a047c00f011f047433b4077826e169a03ac00f00eb115c03ac00900eb173403ac69b00eb265c03ac4c100eb047403ac67700eb020c03ac13700eb169c03ac28700eb171c03acb8f00eb11fc03ac39b0a81015e02b818c80cb2364032cc19033d018600480cc80b728244dd403984fe0b1a00dc85d001500465bf801196060046277801185ca00465be80118b2a18e2005c00f00170474005c6970017002c008c0070023029c008c52b002321cc008c78700231694008c96300232534008c95700230dac008cb8d0023016c008c0610023004400dc271003703bc00dcbd700372e1400dcb83003703a400dc7ef00372e5c00dc4b1003723cc00dca77003710c400dc63f0037152c00dc01b0073071c01cc0830073007401cc0130d010046030801180b6004608e8011801600460038011814e004629580118f0e00461b580118d2e004643980118b4a00460328011802200e65d8803981d200e65c18039972e00e6164803991e600e62b080398c7e006a008c05b0023002c008c96300232e34008c11d0023001c008c52b00231e1c008c36b0023029c008cb850023004401ccb9700730954153401180ca004608e80118d2e00460058011970a00460038011814e004600880398a5600e63c3803980b600e64b18039971a00e61b5803992ae00e64a6803990e600e62d2803986fa00e65d280398d1600e601c8075812601d604f8075816e01d605a807584b201d610e807585fa01d6041807586ce01d611f803a807300e403ac09900eb04c40e74039970a00e603a8039839200e622a80398072271a03ac00f00eb2e1403ac14300eb2df403ac5f500eb035403acb8f00eb01d403bc45300ef31d403bc26500ef020c03bc9410d0101d604b807591de245a032c05b00cb0044032c11d00cb002c032c00700cb029c032c52b00cb1e1c032c96300cb2e34032c36b00cb1a5c032c87300cb1694032c06500eb2e1403ac2a700eb051403ac25500eb2e5c03ac68b00eb2e1403ac7e300eb1be403ac6a108a101960078065800e019605380658022019608e80658016019629580658f0e01964b18065971a01963f6806580b601961b5806592ae01964a680658d2e01965d8806581d201963f78065920a0196483806597a601965c18065972e01960ea8065971e0196041806584e601964558065859e3292030c00f00c329d4030c05b00c30044030c11d00c3002c030c00700c314ac030c78700c3258c030cb8d00c32574030c36b00c3255c030c94d00c30df4030c69700c30184032c27100cb03bc032cb8500cb2e0c032c0e900cb2e5c032c4b100cb29dc032c43100cb120c032cca500cb0be4032c36701f50186007806194ea018608e806180160186003806192c601865c6806192ae01864a680618d2e01863f6806180c201965c2806581d2019604d8065920e01965cb806596fa019612a896080c3003c030c00700c3029c030c11d00c3002c030c52b00c31e1c030c96300c32e34030c05b00c30dac030c95700c31a5c030c87300c31694030c37d00c30a9c030c14500c30954030cb9700c32e94030c68b00c30364123405b801e016e08e805b8016016e003805b814e016e4ab805b8d2e016e439805b8b4a016e23b805b8086016e23a805b94ea016e5c7805b80ee016e4cc805b8362016e5c2805b84e2016e3f680bc808711cc03040078012001e005800786fa001e003804386d6010e02d804393d6010e189804380860196124806594ea019623b806591e6019613f8065841e019608e80658d2e019663f8065859601964b48065991e01960b98065970601960ba806581e20e0a02dc11d0051010e00780438016010e1b5804392ae010e4a6804386fa010e08e80438d2e010e4f5804384fe010e3f6804391fa010e0878b84800f04740034027801e009e17786368017002c013c11d000d006e5c1801b808627ea005c6970017006c005c11d001721cc005c5a50017029c005c0110017284c005c02900172df4005c1430017023c005c05b0017043c005cb8500172ec4005cb8300170194005c1e10017009c0054065801e01965cb806588ea0196231806588de01965c78065832201963f580658bb201961b38065949a0196187806589d201d2005c11d00171a5c005c01b001705c4005c0a7001707ac005ca6f0017016c005c0290017043c005c52b0017284c005cb7d0017050c005c1d30017002c032c4b100cb1ccc032400b823a002e34b800b8036002e0e9800b814e002e0f5800b94de002e02d800b8052002e087800b8a56002e509800b96fa002e0a1800b8016028e5f98065867201965c68065971e01962d080658c9a019645380648017016c005c6970017006c005c11d001705c4005c0a700170044005c0290017043c005cb8500172ec4005cb83001714ac005ca1300172df4005c1430017074c005c08f00172e5c005c0c3001707ac005ca6f001729c4005c87300171694005c4b50017120c005c00b01470d9c051c6a70147) (q (ReplayFast.packedGroup 6 0x4003c8d1000f0a045bf4001801e000600c8001800e000600f8001800200465ad8011804600465c2801195aa0046108801192ea00465bf801182e6004613f80118dba0046068801186da00461728011810600465be8011802225c2000c0190003001c000c01f00032dfc000c17300032e5c000c27f00030e1c000cb8300030004032cb8d029100065bf8001803e00060b98001972e000613f8001870e000636e8001804600065c2800197060006000805796fe015e2d0811e8003003c000c00100af064c0b24023801e008e00c8023800e008e00f802396fe008e02b80239706008e0008023804601965c68065888a01961bd806582d201965c98065971e0196486806596fa01962ca806582fe09ea02bc26b00af0a4402bc1e311a1008e011805784d6015e5bf8057851201d2011cb7f0047001c011c019004709ac011c01f004705cc011c16900472554011c2bf00471724011c69b00472e5c011c19500471acc0f44007826e001e00f80078046001e135800796fe001e003805791a2015e14880579706015e2e48057972e015e5ad80579312015e15f805780ae01965c6806480eb2dfc03ac6310b41019600780658d3601965bf8065800201965bd8065955a0196538806583d201966078065817e01961aa867c80af007c02bc02300af29bc02bc26b00af2dfc02bc00700af234402bc29100af2e0c02bc5c900af2e5c02bcb5b00af262402bca7500af111402bc37b00af2a2c02bca7300af143402bc2ab00af054c24d402396fe008e5c2802394ea008e00f8023800e008e539802384fe008e09b80238dba008e17380238436008e4c480238046015e1c3805782b2015e18f8057955a015e538805784ee3062011cb83004729cc011c137004729d4011c27f0047086c011c1e70047007c011c00700470b9c011c9890047034c011c6dd0047008c02bc6b314e1008e31b802395561da2003cb73000d007e13f801f887a007e00f8023997e2e3a00fc137003f007c011c69b00470d6c15f401f96fe007e007801f8032007e4cc801f8002007e33b801f85da007e23b801f81b6007e041801f81aa007e5be801f822e007e0cc801f8bb2007e21e801f82ee007e468801f80ae007e259801f931a007e00f8023971a008e2d0802280af003c02bc01900af266402bc00100af19dc02bc2ed00af129402bc47700af176402bc4ab00af05dc02bcb8d00af234402bc5a1004707a4011c63100470544011cab900471984011cc8f046d0066143801996fe006601180198032015e21e80578012015e2e680578d36015e09b805780a2015e5708b8e80a331bc028c999011d008e26081348033130400c401f888a048a00cc00f0033002400cc5cd00331a6c00cc11d0033006400fc5d9003f2dfc00fc057003f039c00fc989003f0a1c00fc01f004719dc011c04d0047020c011c2e900470bb4011c5c70047025c011cb7d0047008c028c47b00a3119c028c71700a31e7c028c19b00a30194028cb8500a32004028c78d00a32e0c028c05100eb111409c4051971a01465bf8051969a0eaa00fc9990033047400cc0090033039c00cc9890033173400cc69b00330a1c00ccb8f003311fc00cc019003f007c028c13700a30694028c1e700a301d4028cb2300a32c9c0284075801e01d609b8075898201d633b807580ee01d603180758e9a200200ccb8f003311fc00cc11d0033015c00cc0090033173400cc69b0033039c00cc2870033130400cc01900eb107c03ac02300eb021403acb8300eb0a7403acb9700eb0e6c03acb5b00eb150403ac09300eb024403aca7f00e9024e517809398da28c2042c00f010b0a1c042c47f010b19dc042c865010b107c042cb7f010b0214049ca7f0127099c049c36d01271e34049c091012705a45c24085801202160738085931202161438085810a024e5c68093835e024e00780939312024e60780938326024e0fa8232810b003c042cb7f010b11fc042c1e9010b0e6c042c615010b1504042c1f5010b1464042c253010b04ac0e6401996460066593801880eb003c03acb7f00eb002403ac0e700eb262403ac5cd00eb1a6c03ac29d00eb0a4403ac1f500eb2a7403ac83d0c6d01961438065834a01960478065808e025a01ac083006b00d404b4057801e015e26080578856015e04c80578126015e004805781ce015e4c480578b9a015e34d8057850e015e5bf8057826a015e02b8065810a0196232806589b201962718065957e01964ab8065972e019603a806586aa0196032809b823a19f2032cb0900cb08bc03240578982015e143805796fe015e09a80578012015e2e680578d36015e04d8057826e015e2158057813e015e07a8056813f10ac04fc50d04b9026e260809b850e026e5bf809b826a026e215809b8012026e073809b9312026e2e6809b8d36026e09b809b834a026e0f3809b8136027e286809f86f6027e5c6864c8137119404dc22301371a0c04dc70d0c61025e04180978b8e072a03bc4c100ef04dc03bc9e100ef086c03bc36700ef092c03bc08f00ef020c03bc1cb00ef073403bc5c717a901d65c1807596fe01d63598075981e01d631c807581ba1c32011c4730047008c03ac13700eb002403ac28700eb007c03ac45700eb173403ac69b00eb04fc03ac54100eb20a40ab4023801e008e5c280238012008e2e680238d36) (ReplayFast.packedGroup 6 0x2df4074cb8f01d3118c074cb6b01d30124074c04f01d300d46524091930e085203ec5ed00fb17e4018407b8bba01ee0e0807b971e01ee03e804280b72dfc02dcb5900b7002c02dc0e900b7016c03dc69b00f709fc15f405b8232016e5bf805b96b2016e074805b95aa016e545805b908a016e02d807b95c601ee318807b8c6e01ee05f807b81a201ee051807b810601ee538807b918201ee03d809195920246048812f959e04be458812f8aee04be46b812f84da04be239812f898204be221812f94ba04be5c6812f96fa04be5c7812f919a04be4d6812f8b4604be1a0812f944e04be2e8812f83661b3a02dcb7f00b7046402dc05b025f0074097c3f1025f2d74097c5a1025f04bc09ccb8d027311dc09cc341027304e409dc43b027700bc09dcbf9171d04e647981f6825f17d4097cb7d025f2d64097cad5025f1684097cb8d025f014c097c12f02731cc409cc073171d04be2d0812f971a04be5ac812f81d204be545812f850604be097813997922b3a097ca75025f2c8c007405b96fe016e5ac805b8bea016e5be805b81d2016e041805b8cde016e02d812f825e04e61b9813988e604e6466813982060cfa097c65f025f020c097c5f5025f2df4097c367025f2d64097c0e9025f2b54097c845025f11dc097c8cd025f171c097ca27025f28d4097c755025f1d2c097cb8f025f126c097c229025f2014097c79b1701016e041805b8232016e5bf805b96b2016e2fa805b96fa016e074805b96ba016e30a805b8272016e5c6805b825e016e23b805b919a016e513805b946a016e3aa805b8eba016a097c615025f04e4097cb8d025f0fc4097c66f025f197c097c083025f17d4097cb7d025f17dc097c367025f2d64097c0e9025f2b54097c845025f254c097c12f0277024409dca750277233409dc9e5027704ec09fc8f3027f1cfc09fcb8b027f1f04402413b967619d209ccb59027303a409cc5f502732df409ccad5027304ec092c083024b11dc092c8cd024b11dc092c5c7024b28bc092c755024b2e3c092c885172104665bf811996b20466074811995aa04661be811992c604664ab8119929a04661b5811992ba04665c681198fde046609c8119823204961f481259336049605a81258126049600c81258c5a04965be81258106049609d812588ee0496172812590fa049646681258eaa2e4208ccb7f023304e408cc94d0233255c08cc7ef02332d6408ccad502332a2c08cc13f0233176c08cc887023326a408cc5ed0233183408cc01f023318e408cc125023104fe5ac813f96fe04fe4ae813f95aa04fe422813f951604fe1df813f827204fe4a6813f92ae04fe2ad813f827e052606580a2827f04e409fcb59027f03a409fc963027f2e3409fc36b027f253409fcad5027f04ec09fc477027f294c25a413b802604ee00e813b810604ee2fa813b96fa04ee2f6813b82be04ee097813b8206233209ccb590273257409cc94d0273255c09cc7ef02730dac09cc37d0273002c09ccad502732a2c09cc69b02731a4409cc6950273308c09cc62902730f8c09cc1190273176c09cc55f058104664228119910e04664d381198f3a04662f58119900a046608c87e0825f17b4097c47302bd01160228b868257025c095c0d90257265c3f740cf80ca033e4cd80ce8247020402c412196de04860058b7e823f047408fc35b10f1011e02389d88167266c059c39b016702cc5c741038b8e040e5c7810388be040e23887d2813316fc04cc813013103d64c380f48203098412e40fb84d6016207acadd041d03ce1c38b9681e3028c5c240ef810603be02a80ef802203be00f80ef96fa03be5bf80ef8b2a03da073c5c7171d0396386868281c716fc5be40dd94ea03763d880db8566036e0f380e4808b09a42e2400f801e011206cc00f02010126007804881ab003c0f940ab801e02aa068c00f02a9033e00781d48197003c06540cd801e0662063c00f034500ae007802a809b003c02640c5801e04ea00ec00f0039030e00780da8183003c1da40bd801e08b205ac00f17a502ce0078bc0815f003c57640a3801e23f204fc00f149d026e00789b28133003c4b64097801e2452049c00f0bc1021600785d880ef003c2ab4075801e1552032c00f0cf9008e0078678803f003c3404019801e19ea008c00f0ced001e5bf80078d6618e2000c01900030004003c367000f04dc003c011000f2e14003c01f000f09fc003c321000f001c011c9e100470874011c9890047130c011c1e70047008c032c0c100cb2e3c032c99900cb019403acb9700eb2b5403ac0af00eb08dc03ac74f00eb11dc03aca3300eb112c38a40658002019600f806584fe01965bf80658bda01962fc8065826e01961b38065843a01960f38065802201960038065931201960698065853a00c2011c001004709fc011c01900470c84011cb7f004717d4011cb7d00470b94093401f8002007e2fb8b7e802309ac008c00700230a54008cb9700230004008c13700230d9c008c01900232dfc008c135002317dc008ca750023127c008c24b0023004400fcb5b003f315400fc0c1003f2e3c00fc999003f08dc00fc477003f00340e4401184d600460038011800200461b3801196fe00462fb8011893e00460f38011826a004653a80118bda00462fc80118522004614a8011972e00464c48011803200460ca88ba800f))) (q (ReplayFast.packedGroup 6 0x21c01ac03500fb007403ec01900fb1acc03ec01300fb01cc03eca9300fb01f4050c0e901431c2c050cbc9014323cc050c4770143026c050c7f101431fac3f040918286024646680918b4e024623b809a806b2dfc01ac5f5006b2df401ac087006b02b401ac083006b00d4048c125012301cc048cadd0123026c048c47301230444466407396fe01ce2fc80738d6601ce05b8012806b020c01acb7f006b17d401acb7d006b021c01ac367006b016c01acb97006b02b401ac23f006b050c01ac27f006b01cc01ac02d006b2e3c01ac03501230b64048ca07012331bc048c54b012311dc048c4630123026c048c30f01232b74048c425012301f4048c0e901232804048c341096501f613f807d8bea01f65be807d828601f61b3807d82ee01f601c807d870e01f6534807d931201f2043c99b010f26641af406796fe019e0c480678316019e01580678bf2019e4cb806794e2019e4ab80679182019e09580678106019e063806796fa019e11f806785b6019e03380878092021e0a1802c80cf040c19940378c9600de321803796fe00de0568037806200de02d8037972e00de51b8037971e00de01b80678d66019e186806795c6019e4a68067821a2d7201bca37006f2e3c01bc2d1006f0cdc01bca27006f28d401bc49b006f003401bc477006f2dfc01bc02b006f17e401bca71006f255c01bc083006f1d5401bc125006f1d7401bc64d006f03fc01bc1ff006f0c6c01bc23f006f1c9c01bc303006f021c01bcb710121006e5bf801b815a006e033801b803600de055803796fa00de0688037818600de326803795c600de5c78037971a00de19b803785a200de01b80a181fa028606780a18c8602863f580a18fde02860508119805604664cb811994e2046631b81198f9e04660888119801a2b3a088c103013500de063803796fe00de3268037971a00de11f8037971e00de1688037866e00de571803788ee00de238803788c200de2368037822200de4cb8037981e00de3f7803786fa00de00f8037829600de1808037810600de2128037806e0466572822882230194088c7eb0135043611f807281d3004c074ca9301d32534074cac701d331440ba40d196fe034603380d187e2034600980d1929a034600d80d1909203465c680d1815a034602d80d1972e034615280d181a203a6074810d971e04364cc810d946e043600c810d8fd60436030809a81d32dfc074c01301d32534074cb5d01d308fc03940d196fe034603380d187e2034600980d1929a03465ae80d18036034642480d1971a034611f80d18b8e03460398b8e818f2dfc063c007018f255c31840b7929a2d7200dc05b00372e5c00dc2a500372dfc00dc0ad0037006c05bc69b0581026e11b809b98a2081a048ca0901232e34048c4770123289c048cb91012306cc048c229012302dc15b406780b6019e5cb8067854a019e5bf8067815a019e00d806780ce024634d82c0802b314400a40678326019e42080679086019e61a80678062019e5bf8067803a019e09580678106019e2e3806796fa019e5c780678066019e23980678672019e1cd80678206019e32a8067971a019e170806792c6019e2d080679412019e45c8067916a019e0c381ee8067064c019c9870067062c019c0a3006717dc019c12b00672df4019c01d0067192c019cadd006702b4019c07b00670034019c09b0067289c019ca3500671d54019c75d006703d4019c49b00672e44019ca7500671c9c019c62500672aa4019c1050fb100c602d8031972e00c601880338066019e0338091854a0b9a033c05b00cf2e5c033cb7f00cf02b4033c09100cf00c4033c03300cf0114033c0c700cf019c068c01301a30fc4068c94d01a32d74068c70d01a315b4068c27f16c5019e074806796fe019e01880678122019e02d8067972e019e0198067808a019e06380678186019e326806795c6019e5c78067971a019e0958067866e019e220806796fa019e51d806780ce034609e80d181a20436359810d8ece0436024833281d32dfc074c0ad01d300c4074c09101d3016c074cb9701d300cc074c04501d3031c074c28301d32d8c074c0ab01d32df4074c13d01d303a4086c0c3021b1934086cae3021b2e3c086cb8d021b0cdc086c471021b1104086c04f021b0b44086c46b021b12f4086c067021b0634086c483021b0e1406840e986ce03a6534807c818f06ac063c193018f062c063c01d018f1d34086409180620246019809196fe024605680918d36024613f82be80f7024403dcc5106a100c65bf8031815a00c6018807b84fe0a22018cb7f006302b4018c0010063016c018cb97006309fc018c03100f7007403dc02b00f71acc03dc07b018f002c063c111018f2d8c063c989018f0d34063c70d018f1c3c063c1750c7101ee5bf807b8d6601ee056807b84fe01ee09b807b96de01ee024807b85ce01ee5b1807b94d201ee4c4807b8ed201ee557809c80632dfc018c0ad006309fc018c1370063016c018cb970063020c018c5a700631774018c1c1006301ec018cb8f00632dbc018c47700633144018c04900632664018ca6700630b9c018cb63006329a4018c0c700632624018c03101d301f4074c95701d30c8c074c18f01d303a45c640ad970e02b65b780ac81d3020c074cb7f01d309fc074c96101d31774074c1c101d3233c074c07b01d3) (q (ReplayFast.packedGroup 6 0x2865c380a18202028634d807c810f1ba4043c6f1131502060248b7e80b301245bf40578bea015e3f48080809b09140324049805a012608e804980920136021804d805201365c2804d801601365c3804d84d601362e4804d857e0136468804d972e013634d804d852201360ca804d97060136005804d970e0136135804d810e01365c7804d93320136026805796fa015e02c80578682015e5c680578b42015a02cc00b00b32e1c02cc26b00b31a3c02cc19700b31be402cc4b100b3286c02cc0590143110c050c17500a9021e19c80878df2021e25880878246021e465808796fa021e04180878bea021e50980878b2a00ea024c00b00932e1c024c02900932e14024c26b00930124043c69b057d01260058049805201265c280498092021e1268b8281030d9c040c5f70439012608e8049972601265c78049801601260148049970a01260168049970e01261358049823a01264688049824e0126119804985ca01265be8049809202060a38081826e020649a811480931bdc024c0d5148d00a6014804984fe01265c3804980162dfa014c04900530474014c02901030474040c01b01032e0c040c8d101032e1c040c989010300b4040cb7f01030124040c69b0103010c040c0f501030474040c24d010325a4040c31f0103266c040c9990103265c040c91d01032e3c040c0f7010308d4040c54901032df4040c5f502c501d63f7801e80932dfc024c00b009301f45c3403d8b422e2a016cb7f005b01d4016c049005b010c016c0a1005b021c016c27f005b1634016c11d005b2cdc016cb8d005b0204016c759005b28d4016ca27005b1d84016c02d007b181c01ec9d7007b2b0c01ec91d007b18bc01ec62d0079020603a8081825a020602180818b1a020608e8081841202064cd80818962020648e808191da020607f808181ee02065be80818626020634d80d880930284024c087009301d4024c27f00931634024cb8f009305dc024cb7f00930124040c04301030b1c040c2bf010316dc040c4b101031a6c040cb8d0103110c040c081015b1d64056c761015b02a439340818b42020603a8081841202064da8081930e02065c1805780ae02060848012809301d4024c27f009305dc024cb7f0093021c024c58d00932e3c024ca2f00931dfc024c20900930844024c8d100932734024c31f00932e0c024c0e100932df4024c08100930124056c2ad13a502862c680a186722e3a043cb7f010f01d4043c001010f1634043cb8f010f04b4043c7ad010f110c043c441010f08e45614075814e2dfa039cb8700e709a41794049933601265c7804996fe012660d80498b2a01262d08049829601265be8049971a01262578049885201261688049847e012621a804981f20122038c47f142d016e5b7800a80a7204c029c5c70189013e5bf804f8c62013e319804f8456004a01bc35b020100b60a0802d803a00b64fc802d93de00b6016803784fe00de479803788ee00de23980378eca00de5798037866600de275803788ea00de0df8037808600de5c28037971e00de1548037955200de0c88037933200de2918037861200de5bf8037892e00de0be8037806e013e4ed804f84be013e122804f80ea013e61180c0806f262401bc57d006f0a44038402d803a00b62df802d8b8e00b6041802d941200b65c6802d96fa00b65c7802d85a200b619b802d888600b601b802d860600b6016804f96e2013e23a804f822607fa016ca09005b2e34016cb7d005b2e3c016c2d1005b00dc016c143005900de0298037809e1ca2018c30b00632dc44e7401d823a0076383801d96fe0076018801d80fe007618b801d9706007600e803796b200de5cb8037853a00ce13f88d0803b0074019c70700672dfc019c317006700c4019cb8300672824019cb8d00670d04019c07f00672804019c443006709fc019cc810067231c019c8d100672e3c019c999117900c64fc8031893600c6374803196fe00c614d80318e1600c600e8031806200ce4c58033861200ce04d8033933600ce4c38033932e00ce05f803380e600ce003803396ba00ce34d831280630a6c018c70700631c04018c98b00631d94018cc8101cd007623988f280372dfc00dc03700372e3400dc9630037168400dcb5d003702fc00dca09003700c400dc0ad0037016c00dc08700371a6c00dc2b900370cec00dc3ab00370d9c00dc07300372df400dc00500372b7400dc01d0037020c00dc0910037006c019cb8b00670054019c5c700671f04019cb8f0067034c019c033014315fc050c2dd014309a4050c0bb0143130410c408796fe021e04380ac802b2dfc00ac963002b168400acb5d002b282400ac11b002b0d0c00acc2d0029021e03e807f96de002a03ec27f057d019e3e380678f9e034a01bcb7f006f00d401bc35b006f1a6c01bc0ad006f09fc15f4035806a00de02d8037972e00de01b80679322032a024cae500fd00de01a803795c600de5bf8037815a00de0328037802200de05180378c9600de1b18037810600de538803792ae00de46080378b2a00de11f803796fa00de16d8037806e01264668049828601260248042806f2dfc01bc035006f019401bc64b006f0d8c01bc595006f2df401bcae3006f028c01bc03700cd0126024802c806b2dfc01ac5f5006b2df401acc23006b17e401ac05b006b2e5c01ac0ad006b) (ReplayFast.packedGroup 6 0x245c2403f88ee00fe517803f946e00fa00fc0d9003f021400fc01f00872df4021cb8f0087020c63e403d84de08f2004c009007b2e1c01ec77b007b0c5c5bf400984fe0026021800998a200260288009801200f605b803d972e00f614e803d807a2e0a004c8130013010c004c009006d010e409804384fe010e053804380a2010e15f80438d36010e5bf80438086026604c80bd810202f600d80bd94ea02f653880bd970602f63f680bd80b602f614880bd863e02f606180bd820e02f631b80bd8c7202f642f80bd816a247204cc27f0133029c04cc2bf01331a6c04cc04301332dfc04cc8f30133026405ec7ed017b20fc05ec27f017b029c05ecb7f017b026405ec5f5017b2df405ec2bf017b1a6c05ecb7b017b217c05ecb8d017b014c085409984fe026604c80bd814e02f65bf80bd857e02f634d80bd808602f647980bd902602f632680bd971a02f61d880bd820602f602080bd813e02f600f80bd964602f632180bd958602f60648892808706e4021c1bf008711d4021c043017b2e3c05ec55d017b0d9c066409996d6026604c80bd80162dfa053c77b014f09fc053c051014f169408f4099970e026613f809996fe02665c3809996d60266409809980a202664c4809980e2026605380999706026602d8099853a02661488099972e02660638099863e02665398099813202f60a180bd96fa02aa053c8130035014e02980a79026029e00980bc81332e5c04cc0a70133204c04cc0c70133031404cc071013329d404cca6f013329c404ccb7d01330264065c2b307e503165cb80c595aa031640980c580a203164c480c5818e031653a80c594de031653880c581ba0316062821a818f28bc0c140c5849e03161f980c581ae060202bc05716fd02f62e380bc80830104008402980520202039cb8700e70414039c0e300e72e1c039c26900e701cc062c78f018b1a6c062c367002102ee4c380bb96b202ee569820680b702ec02dcb8700b7016c5bf40bb8176031613f80c5818a031a049c18b0127064c049c64b0127028c049c09313ed031e13f80c78316031e0c980c7823a031e4c380c796fe031e02d80c78fda031e12680f0818b1a6c062c35b057d02ee53a80bb8176031614580c584fe031604080c596de2e1a05dc0bb018b2e5c062cb7f018b016c1c340c196d6020205dca750177261c05dcad3017702dc05dc11d0177048405dcb870177062c05dc19301770afc05dc24d0177018405dcb7f01771a6c05dcb850177262405dc0a30177192c05dc97300ad02de5ac808081670024059c291016709bc46840ad94e60202029c64b00a5022e041808b8b8202b2029c5c700a7064c029c1ab00a713e4029c18b00a7014c045c8130117308c01140718d3601c634b82be80b3110c0eb405191a201465b7805191a201460058b7e807b204c00d402d970e00b613780a48053003411b40259572009655f802c8043030c010c639004300bc5c7400194e60006000802180b200865b78021807200860128232800300a4000c0010043008401ec121007b09fc01eca73007b11cc01ec025007b093401ec541007b144c01ecb83007b2e5c01eca8b007b2d640ec403392ae1fba014c12100530474014c27f00532dfc014c0b3057d00060008029811600a60908029823a00a613f802994e600a615f802996fe00a634d80298bee00a6019802996fa00a6014803d80a200f65c7803d821600f6038803d971a00f6364803d807a02de5a981e880a300cc028cb7d00a3050c028c12100a32dfc028c5f700a309fc028c2bf00a31a6c028402980522e0a019c00100670484019cb7f006717dc019c27f00670afc019c69b0067022c019c11d006729cc019c6d100671654019c63900671c94019ca5700671f04019cb83005305dc014ca73005300e4014c291004b0094014cb85005300cc014c80f005309fc014c0290117110c0eb40418462007a012cb85004b00cc012cb7f004b17dc012c80f004b0094020c27f008300a4020c021008311cc020c041011702dc045c54101170afc045c69b01171934045cb8d0117022c05dc0ff01772b0c05dc3df159d02de40780b780fa02ce23980b38bee02ce34d80b381d602ce0ab80b3816602b64668b7c80832e14020c80f008300cc020c27f006d00a60148037803600de5ac803781e62e0a019c00900672dbc0144025806600965c28025806e00960208025846600961be8025804a02b653980ad958e02b623280ad895202b65cb80ad823a02b629380ad84d602b63a480ad858602b61e780ad87ae02b61d580ad867602b65bf80ad8ac602b65c680ad96fa02b62fb80ad891202b61af80ad80aa02b606180fa806700dc019c37d00670094019ca73006712a4019cb9700670104019c11d0067006c019cb8300670a74019c527006501060128041806e01061be80418a4e2e1a012cb7f004b0094020c05b170d00965048025971a00965bf80258bee0096500802593f20096494802593de0096221802583ae0096640802591e600964638025971e0096539802580fe0096021802588c600964cc802596b2009604d8025972e0096291802580d200961948025862200960568025939a00965c2802584d600960128041808202de16180cc815b2804056c929015b110c056c1d7015b3204056cb8f015b231c056cadb0143266404d4037806e)))) (q (q (ReplayFast.packedGroup 6 0x144023c341008f011c03acb7d00eb11cc03ac00900eb32ac03ac08300c31654030c5f500c30474030c0710075014603f8051823a01462398051805e0146023805196fa014602c805180a2018603080758d3603c2030c59500c317d4030c06500c3192c1b1405196d60182023c009008f0004023c051008f050c023c07f008f1c24023cc69008f00bc023c3ad008f011c10d405180fe014601780518fda0146500805188e601465b5805180c2014602880758d3603c2030c99b00c32c8c030c0ff015d014608e805180ca01460198051817a014605780518c6e01461158050805f00bc030c01b170500be004802f818e00be239802f80b600be07c802f821200be070802f80c200be5cb802f81d600be479802f805e01d64b18075929a01d64ab8075806601d6009807580ea022e5cb808b95aa022e08e854880eb2e3403ac0c700eb01c403ac47300eb058c03ac59500eb2df403ac0e300eb042c03ac08300eb266404f4033929a00ca02bc36700af17dc3c0401996fe006605280199706006602b801980b2006600c807580ea022e009808b98a200b203ac0bf0185015e08e8056802b00545c6405784f2015e2e38057817e015e02080578196015e5bf8057814a015e13c805781d6015e06b8057972e015e02c80578fda015e02b8075805e01d60f380758c4e239a005c00b00e901260458048806f002c01b410980160afa083c107009101ce0058072805300a4024403d807a0122000c001009104162be8048808b002c022410380160b02080c00b0b910246048804880c3018402440ff8342012207ec00b049903ee082804881f3002c1c340f785ca012207acc8f009103ce4ef804881e3002c15f40ef80161912006c00d0091012e005804a81db06a402440a981520122075c989009103a64e6804881cf002c15f40e5863e0122071c8cd00910386005824c81bb1f9c02440d98016172206bc29500910356134804881a709ac02440d184fe0122067c2910091033614e80488197002c46840c980160b12063c287009102fe00580bf84f202fe34d82be803309e400ccb7f003301c400cc0a500332e0c00cc05900332dfc00cc0b30033006406140b3929a02ce54980bc8033012400ccb7f0033047400cc5ed0033171c00cc013003313e400cc01901670904059c24501670a5c059c00b016709e446840a580160932017ca75005f029c017cc53107d00b64a6802d9526029a012c00b004b0124012c279004b02cc012c025005b00b4017ca75005f29cc017caa7005f2acc017c0bf005f0d9c017c137005f0b9c017c6dd005f18c4017c2b3005f2624072402d801600b6024802d84f200b65bf802d804a00b602c802d85ce00b6052802d8afa00b65cb802d814e00b65b0802d92c600ba012c00b004b0124012c059004b02cc012cb83004b0094016c07d005b00b45cb402580160096024802580b2009613c802594ea00965398025826e009608e802585ce009636e80258642009605280258c9a00964c480258afa00965c6802582a6009605e8025804a031e38680c786aa0d8a062ca8b017902fe02480bf84fe2782010c021159502f60108ac4815f008456140a780422b1a034c10f16fd010e0218068802b008400a403b807618c204cc46d056d006e08e801a80ab047402a407f8506012203ec0211379014608e805194e2028a024cb8700172dbc005c00b16fd010e2188a38807329c405b402f92062e32008c75d00231d6c008402580ca00960428025933600965c7802588fe0682010c021004b0094017c177005f2e1c017c11d005f010c017c69b005f2dfc017c051005f09fc017c039005f01d4017c049005f29d4017cab9005f1fb4017c33b005f0974017c64d005f18c4017c0ef005f2444017cb7d005f2e34017c02f00fb050c03ec11700fb0d0403ec43b00fb086c03ec2ff00fb03b42b94075970e01d65ac8075806e2592028c17700a300045c3404382ee010e24e8b86804b0084012c473004b0484012c4c1004b0a2c012cb87004b00e4012c989004b01f4012c69b004b2dfc012c7ed004b1934012c25d004b2e34012c9c5004b0d04012c43b004b12f4012c50d004b1194012c553004b2e5c012cb61004b2914012c6cf004b151c012cb09004b1bd4012c08f004b022c5c7402196fe00860128021824200865c38021850600860388021804a00860908021970e00861418021898200863f68020805f1684017cc1b005f2e34017c43b0a19008601280218086008601780218c9a008642f802192ae008608e8021971a00860818021815e0082026c81300e9010e090804380fa2e1a017c2b9005f00bc021c0c3171d00960bb8025801200965c28025804a010e05b80438b922e5a01fcb7f007f047401fc637007f303c01fc0bf007f013404d402582ee00965c38025804a00fe004803f970a00fe5bf803f84d200fe53a803f857e00fe017803f8d3600fe5c7803f8fda030a012c043004b009401fc05117090096012803f96ba00fe5bf803f82ee00fe01f807f816e01fe0228b96807f05dc01fcb87007f09a401fc043007f02fc01fc025007f29d401fca6f007f29c401fcab7007f1acc01fc07f007f00fc04cc135013302ec04cc2b90133012c5cb407f971601fe043807f893601fe56c809a80a3047400d4043808601465c1805196fe014603f824c8087) (q (ReplayFast.packedGroup 6 0xe001800781a2001e23b8007801e001e0058007823a001e040800794de001e55a8007963a001e00280079446001e07b80078196001e038800780c6001e076800796fa001e2ca8cf6800b000c002c0d1000b003c002c11d000b1ccc002c36b000b10c4002ccab000b020c002c08f000b008c002c69b000b00cc002c0691709000e007800392ae000e4a680038016000e001800588ee00165178005801a001643e80058e6600160568005888600160038005800a004634d80118c5e0046081801181522e2a002c013000b002c002c00d000b0204002cb1d000b0474002c097000b001403b40078016001e00680078102001e58e8007944e001e51a8007823a001e02d80079706001e24d80079716001e31680078b2a001e3178007808200165be80058eaa0042001c0050007003c001c01500071a6c001c95700072534001c96300072574001c00b00070474001c36b0007001c001c033000701ec001c01b0007014c001c0ab0007004c001c30d00072e0c001cb8f00072df4001c0b500070134001c003002f0b4400bc099002f02c400bc3e9002f1f4c00bc01f002f005c00cc4610033022400ccb9700330c2c00cc0b700332d6400cc3b3003301b400cc06b003301bc00ccaab003303cc00cc6d9003308ec00cc42512cd001e0058007970a001e0038019817600660228b96800f2e14003c0fd000f003c003c957000f2534003cb83000f0014003c015000f0354003c001000f1a6c003c013000f001c00cc6b30033165400ccb7d0033011400cc0db0033032c00ccb97003303ac473401592ae00564a68015801600564f8801581360056081801581d6005607a801581d200560728015861a00565c18015803600565c28015820a005606b8015926200565cb80158936005653780b680230474008c011002b028c00ac727002b2e1400ac087002b03ec5c1400f81a2003e00a800f8016003e08e800f8fda003e00c800f9706003e02d800f80e2003e065800f8c6e003e066800e8033005400cc01b170900560698015802a00665be80198676039a00ac00b002b008400acb83002b034c00ac7ed002b005400cc101003301c400ccb97003318dc00cc01d003300e435940158016005601080159706005606980158fda005608e8015818200565b580159402005600c801594e600565388015818a00560828015972e0056064801581ba00560a180158d36005600a80258252009602a8025804e009601f80258d1200963b1802588ee00965ff87708043034c010c0cf01950076005801d823a007601a801d970a00761a0801d8316007600e8021808600865cb802196b2008605d80218172031200ec0d3003b002c00ec057003b065c00ec133003b00fc00ec055003b11dc0e64019940202f2002c019000b2df4002c005003b2e1400ec0d1003b1fb400ec143003b002400ec0d1003b328400ec0cb003b01c400ecb8f003b015400ec999003b024400ec01b003b03945c1401986fa0066068801980e2284a007cb97001f0394007c039001f2d64083400581aa0016002800f86fa003e0388a12800b0004002cb7d000b0354002c005001f1fb4007c143001f086c007c069001f1a6c007c055001f257c065400581f6001606a800581b600161be800586de001600c8005800a003e007801d88ee0076010801d8d36007600e802596b200960228b96803b2e0c00ec00b003b047400ec333003b027400ec9db003b007405e400f86de003e007801981aa00661ba8030801f03ec007cb83001f0354007c0db001f0df4007c005001f0174007c05f001f003c00cc019004b0094015c6b30057303c015c09d00571f64015c01300570074015c0b3005731440164025971e00960158025810600964e081fe80432e0c010c0d50043002c010c04b00430324010cb97004303ac010c039154100665c780198d36006634c8019866a01e2007c0d5001f01c4007c999001f171c007c11d001d0056303821a801700bc005cb85001709e4005c4730017002c00acb23002b011c00aca75002b000400ac019002b2e3c00ac39b002b2c9400ac073002b2e0c00ac03d002b2e5c00aca8b002b009400ac059002b008400a40478016011e0178047970a011e239804780b2011e07080479706011e023804992c601260248051972e01465ac80c4809329d4024c0d70093144c024c03d00932c44024c0bd00931dc4024c3cb0205011e023804988e60126005804994ea01260178049970a012613c80498a8201261cd8049971e0126591804980d2012602480518d3601463f6808e808f2e34023c02f008f2e14023c00b008f0164023c0e1008f2e0c023c279008f11cc023c513008f2e5c023ca8b008f14cc010ca75004303fc010cb110179002e017800b970a002e0058021873600865c780218032008629d80219336008613c802188e60086024802180d2008634d80218fda023a005c11d001700bc005cb85001709e4005c47300170164005c0210017002c0654021970a0086070802197060086010804780fa011e0238051972e0146265803c808f2e14023c105008f1194023cc33008f0384454402f80fe00be023802f971a00be017805180e201463f6864c808f01fc023c04700a300bc028c47300a30144030cb7d00c305342234051808e01460048051828a0146467805181060182023c07f008f) (ReplayFast.packedGroup 4 0x314001cb830007016c001c071009d000600580018002000e53a80038182000e00580038002000e53a80038102000e08e8003816e000e5cb80038682000e002800384c6000e0218003812a000e06880038262000e01b8003970a000e001800781be001e15380078a46001e5c7800788ee0282002c00b000b0004002ca75000b02dc002cb97000b0014003c69b000f012c003c0091709001608e8005800a001e2fa80078b2a001e2df803a800b0014003c999000f2df4003c99b06bd0016004800580160016000800594ea001605b8005972e00161a08005805200162918003970a000e06b800381aa000e49c80428003002c000c0050003001c000c0010007034c001c7ed00070364001c003001b02ec5cb4007930e001e08e8007970a001e000800781a2001e0388092800b003c002c957000b2534002c00b000b0474002c013000b0c34002c005000f2e14003c033000f001c006c0d1001b032c006c071001b03ac006c065001b1524006caf5001b2bf404040078f2e001e06880078212001e038800781b6001e2cf8162800b003c002c94d000b255c002c30d000b0014003c15b000f004c003c11d000f01a4003c69b000f058c003c065000f0214003c595000f266c6044005801e00164ab80ee800711dc001c003000b2dac002cb130009))) (q (ReplayFast.packedGroup 2 0x36359800d809e00360468b82801702f4005cc51014d002600180098012002e5bf800b8036002e000800b8bf2002e5c1800b971a002e046864c80132e14003c04500050016000823880070344001cb9700072dfc001c00b000702dc001cc5100070004001cb8d00072824001c96300071684001c0bd0007) (q (ReplayFast.packedGroup 1 0x2dfc000c00100072e34001ca0900071684001cb5d0007002c001c003001b016c006c0671705000e5bf800380060036000800d971a00362d0800d96ba) (ReplayFast.packedGroup 0 0x2000e0028b7e8003001c000c0090003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000010002002000000100020002000000000121200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000010002002000000100020002000000000121200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000010002002000000100020002000000000121200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 48, 53, 56, 97, 113, 128, 157, 169, 184, 249, 253] 0x2200000000000000010002002000000100020002000000000121200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
