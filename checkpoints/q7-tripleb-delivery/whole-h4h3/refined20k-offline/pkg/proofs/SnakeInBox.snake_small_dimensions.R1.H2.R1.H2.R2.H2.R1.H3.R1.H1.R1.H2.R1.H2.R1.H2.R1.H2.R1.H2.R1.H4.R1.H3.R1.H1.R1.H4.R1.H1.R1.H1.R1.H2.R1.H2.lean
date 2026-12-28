import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1b434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc05792f0)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdcdb2362)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224446889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c63867)) (.fork (leaf 0xd219c32849) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcf597242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61dc39833) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x129822)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1378be)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc758730c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfe1ec3583b) (leaf 0x160eba572))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc2782f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd65a5348)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x11b806)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc3d802fe)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x72064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3345688d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11161b268)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21a432829) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x11e23445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x106605262)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11de34270)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcb58f240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19222424809)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x130830)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61ec3a873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1368bc)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10c611266)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf3de0258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x125643484)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1b432845) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12689c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f44087d)) (.fork (leaf 0x12e25449883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x110619268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1d21c434865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x19224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1e61ec39833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x120890)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xff5f73ec)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x114e22442)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xe21b435865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d418)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21d432855) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a844)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11f88e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xde19c2782f) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe0dba24c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13583a)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd4da2246)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x15623c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x132834)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1478de))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcd593242)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde13c1780f)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1025fd3f8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61dc39863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe6dc638a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x117e2826c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x20238440861)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5)) (.fork (leaf 0xfe1dc39837) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf5de4258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1a432825) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc157b2f4)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5602c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdd5b3364)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1a22c448889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1348b8)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d21a433865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x122894)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf616c1d81b)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec39863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738e3)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc8589310)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc3585b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c437831) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114621440)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x150870))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c416)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1d439855) (leaf 0x148860))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb8569236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc4d82302)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x79072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b924c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x111e1c268)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d61b435863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x107607262)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11762726c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xe21b43282d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10ce12422)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf4de2258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda19422825) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc357f23c)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x6604c)) (.fork (leaf 0x1021e43b839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xde1ac3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x110e1a268)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d21e434865) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c336)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19226444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04262)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xeb5cf252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ce19c23827) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xca58d240)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x1021f42e83d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xffdf83ee)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x115623444)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e41a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea1d432855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12c828)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba56d236)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124e42274)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc6d8623e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f82e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1de1bc3382f) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12781e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc35863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd5da4246)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21a433865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xce595242)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb215422815) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x118e2a26c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xda1ac32863)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1a432845) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc0d7a2f2)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4f01e)) (.fork (leaf 0xfe1dc33857) (leaf 0x14a864))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdd5b324a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x1a228448889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x134838)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xd219c32829) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122814)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18628c41803) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61cc31853) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac738e3)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc7d8830e)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb615429813) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021c43786d) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x141852))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1d439865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4581300)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x73066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdfdb836e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2644a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11161b434)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x123816)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13623445883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x106e06262)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc31833) (leaf 0x14585a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x116e2626c)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf21dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125e44274)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1b432825) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc2d7e23c)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5d03a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdedb624c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16625449883) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x110619430)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21a432849) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x15226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105603262)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeadce252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb1d5c2b6)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11c63126e)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xffdf825e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11562326a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b435865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10ae0e264)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1d432855) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13a8c4)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc658523e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfcdf23e2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe0dba372)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1328b4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x102dfe260)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe75c738c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722844c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11862926c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b124a)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11d88a)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xda19431845) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219422825) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5702e)) (.fork (leaf 0xee19c2b837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12681c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023e440879)) (.fork (leaf 0x340580a012223846010) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10fe18268)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21a432829) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0d9a244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1422741081d)) (.fork (leaf 0x15224444809) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x120810)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0xf61cc3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe3dc024e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e2226a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10a60d264)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xea1cc32855) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf15db256)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12363f272)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11f80e)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe05b9370)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2744a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x111e1c436)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61b43584b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13623c45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10760740c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f637270)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1025fd260)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61d439833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11762744c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf61cc2d853)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10d613266)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c460881)) (.fork (leaf 0xfe1dc39857) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbdd742e6)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea19422825) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x110e1a432)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1d21a432849) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d338)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xde19c17827)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x105e04406)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e61cc29833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb2d5e2ba)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1388c0)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c71863)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcad8e240)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c698b3)) (.fork (leaf 0xf61d439863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13683c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xa213c2684b)) (.fork (leaf 0x15a2744680d) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x133836)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c8a8)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643274)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758723e)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b826)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6d66234)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21a433865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xced96242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xee15c1b817)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1035ff260)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe7dc838e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13783e)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdcdb224a)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbfd782ee)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0428742338466242a2bdc901102217442f5457785460a7419c456f9222104c20d80d308820d4a2b3c8e10da915661b986af0c8a18fa2abc8c7116d15561b986450cda18fa2a9c23312ba08b22a8c36d06d20d4a2a7c36b09ea0d7a2a6c19d120d152e462889511e1152646188cf1179151e37686970e71151638b871f1241150e46388c9068515064188833069914fe1e884dc8a7b17bc480453b8be6240229cc33306620ce229bc323063e0ce229ac901076214c604080e8864f0c9c19283388a5b0be417f83528a4736b46de4425884a2f9a28cc42517c914362128be289ff10945f044fd884a2f7a1c7c38f15f113e61c78af689e30e3c57a44e1871e2bca26dc38f15e10f161e28aea89b30f1457444d7878a2b9a26ac3c515c9134e1e28ae287930f2456644d187922b2a265c3c9159113261e48ac689870f2456244bf80162af225ec3ed14d912e61f68a6a89570fb453444a787da299a252c20514950f8e1f18a3a89470f8c51c43e587ca28b21f9c3e514550ee650e83f30772283a249c3f3141511fe47d874a88f323fc2bb44738bba1c1a238c32d0671112e487848b088f0a1c17544298c4a189c490442797f22fec144c289121d10965ed800117b9108e567864915a1107e37186e50dce1ba41aa841d8f261e5c490440f8332241a1f7c835106e0d321f5ca43148a0f2e2d1890887932b041b98ac2878b2b7c5708139920e04e4329891287672b3c4a58ad0875b2bec57e839582d6241a1c7caed06ee2bba110caaf155a2a1c4a38a888017002c54e8aaa8017103c11083ed14de0f1c53083eb14a20f8c52083ad072a0ecc1e283c9071e002c6dd8db913a1002e00589de871f0e3c4f643c9879227da1e2c3c514090ece1d98a14872b0e5451243ad879628ca110c3ed078e08141f183e515062a145398a6d14ba297c52a8a4d147628b41f783b9075a28345078a0913fa08844fd43ef943a0fbc50c440f87da0f1c1028a9915362a1c54483f514fe29b452f8a4b148624f452243f595122a1c538894314e50fce1f989f906b227ea1f9c3ad13f90fbe301890287db298c1ba8a64878f08141f58a4e840b0fb41f783c707720eb450f8a21143228345078a0913fa08144fd43ef87ca28ba1f6c3e314790fae1f583e5079628c21f5c3e3147d0f96513800314510f8e51a8371146d0f2e1ca83c714450e561d9839514250ece1e283b314050f161e483c513e90f261e483cb1b7236dc4e743cb801627721e4c38f13d50f1e1ca83b914210e561d9839514010ece1e283b313e50f161e283c71b6e36d44e643c78016276a1e2c38f13d10ee61ca83ad13fd0e561d9839513e10ece1d983b91b6a36cc4e543b9801627621d9c38f13cd0eb61ca89ef075a0ecc6d88daf138d0ece00589d4875b0e3c4f14395872a0eb46d98db113910eb600589d6872b27941c7c8fd13c1002e47c89d2801300244c5800a870f00244c4800a870300244c3800a86fb00244c2800a86f700244bc800a800f00244b0800a800b0014498800686ef0014497800686eb0014496800680070014495800680030004494800286e70004493800286e30004492800286b30004491800286ab23fc47d891c86a723f447c891a869b23ec47f8918867323e447e8916866f002c47b8008866b23cc00542e7913a002a16fc82700150b663b1800685a71d8400342d18ebe001a167c75d000d0b363ad800685971d6400342c98eae001a163c755000d0b1639f8002857f1cf400142bd8e6e002a15dc667000d0ae63328006855b198c00342ab8cc2001a153c65f000d0a6632e8006852f196c00342958cb2001a149c657000d0a4632a8006851f18f4001428d8b76001a145c5b7000d09de2c6800284df161400342618b06001a12fc57f000d09762be800684b715ec00342598ab2000a12ac5570005094e2aa80028443154c00142058aa2000a101c0070a9e00120ffc0070a9a00120fcc0070a9600120fac0070a8e00120f6c0070a8a00120edc0030a8600020e1c0030a8200020e0c0030a7e00020dfc0030a7a00020c7c0030a7600020c3c0030a7200020bbc0090a6e002a0b6c0090a6a002a0a5c531001105262968008828f14340044145894e00220a1c4a5001105062518008827f0f2c004413d8792002209dc3c7001104ae1e2800882370a640024117852e001208ac2950009044e149800482230a44002410f85160012086c2610001042e12f800082130974000410784b20002082c2550011038e0a5800481ab051c00240d3828a0012065c143000902fe0a08004816f04fc00240a1827a001204fc13b0009027608b80008137044c0004099821e000204bc10b000102560848000812702840024091813e0012047c09b000901e604b800480ef0254002407581260012039c091000901c6047800480df01e4000406b80ee0002034c0750001019e039800080cb01bc000406380d60012030c0690009017e033800480bb0194002405b80c6001202cc0610009012e02f8004805f0174002402d80b60012015c059000900a60168000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x242a307c60f120516461b885908c27184c48146098c12240a308c61112051836382890a8b2b183448145738dfe242a299c6fb1215132e004853289571b942ca4049809215cc48243e5899612ac55b8ab90442240c54e8aa1151a0f943edca710bc229ca255ca9d095505ee0bd89048fb30ac415b83388faf244c2838913026e0fb23eac9010e1e168429e47cd920e0594098840e8f971fd44db87fa8f93241c09681a703451f161ee83388f8722044dc88788eb71d6c50d44ab89562a922fcc5f91b011f062fc8d7e87d70fac52346338c66295a24ac8971101121624a8485123d1efe6ad889b1ab90c066268301189d1eae5c186eb17091b4e48486e50c8e1b4a148c9090dca1b4c14886dc8f4b2424490875d0dd21b3a3cfc81f12051e6e3b982b30fed1e5e5e084bf177d1e4e5c88b8312be2e123b1c5dd0df51d8614384388ebf0c541ce834a83430684483475d918a230c49047358b6e248446188ba8acf16cc2b3468b8922055423345f78eda179e2b287828ab719b433a834c897f1cd448144b9921608ec334422b921608ec11584a583aa074c19c42f185e2243a219c6770cf20d321fac43312250fb624c868a87930d642ad410d813a043419c43c78c9e1b9436c43c58f521e941a643b386d60d9c48f438f989a0c4462742058ff226ec3fa400b87661d741c783c507c62b741e484b9094a002c10283c707da2af455f83f5097e29cc5388aaf155a290c52280b50bce240225fca4b14be12fc5398aaf14aa17dc48144bf94da296c5358a81152a2a7455344a5894a29ec25f8221152112e625f822109722a54554800b157d1d761d68b0687672c6c58c875d16120ecc585475d87c62b6426c84f909a30eb458243e389a21d742558aa907c612e454b475d957612ac54e8aa489570f8c5498a9107ea0f961dc8a7687c70ee42528a7c877312ac3ae875f07c60f943ad83b88ebf0fac524475d8c6629623adc90f120e286402b8a168eb32f340038bce8eaf301c0028c088eab30543b98c168e97335c3298cd88e8f35444488d528bf317e4488467b9b3a0e1c6cf44bd9b4a00246d344b9894a2a0425e8633078e2972252c4b90cf60fac252467b8c66296a1f5ca43148a0fac0428900875b2bec1d6890b0cf62bf23a0c12f034e068239fc5ab0c730bbc45a463394a616d452a419d955a2abc31c863306a9066648381990142067239ec37506a51cee408856d0eca1e0a39bc2810562098a379c0f506a50a9600082a504d2098a368c6d11211112669784491a6117062e085610ab51bb6484829505221b32364c08b06a51afe45a89bd117911c619484708d7b237441488b48d170a1c21746738d1624121cac3950ce6242a359c61706a917c62f889008d3b110422183528d33029405483388d2b243c32982f48d0b1e443cd83548d07139c1ec84dc87af244434183d710f11a0e43c882f12251a0609184188cff05442a9463b850e243a2f1c91304fe11042dfc439129e10ca2c9c7bd0bc61fd22c7c6990d2a24822c0c6970d3a24822bfc0a106a50bbe3de8580858f1d941a642c58f761d943fb42ad8b8a200213bc5cb0f7a1fda01cc90b0e5e1adc38040378ece20d443d4035929a067a019c025004609dc02e857f120e00940198039006e00d4482802304ee240c2df89010b1e223c02e800306b2244c48782f305de128414482c50c7a0ab4415834d0b2e2422162c9131202204416389a30ca2164c4808811122620ac42b863b058a0d522c9c34d0b260d543b48785059a1e0a163c901058e165c48442c79226240440882c506aa0b1c33ec82d10560d3232bc2ef121d0f0e59b8b4c858b163432b8900857f186430d864284ef00cc4808035120a163c01b8811111e00e40018359058a243c1e183bd120617142df82ad0ed21ff413b82bf06990b1648089050b1e204444789030b8a17b43b486150f0a1e0c4d98354857f0afc16287828b6f234c2db46698456242a333c44d123d199648381a3129e1532331c49905e10a9e4828293054e1b72330cd6506fa359a32fc95b0455168e485824b0b450dbe64e836f193d19766978d3110ca219c1aa45b58b6a240a32dcc7119091966672837b19cd19566c386548c7b0aac149863c8caf0a2c32642c7858e18ec31e45f38be6364232ac5f31b1d194e1e1890e8c9b17142f6464391ae233c490463d90a6244a31dc2d105b21e02163c2c705921e0213ac2751221189e46b873111e90a66482868b05321a22155c2ab12090ab6482866d0c821a22153c2ad054e1a1a149c293120916fe3138900857316fc2c842ab85720aac34346279022163c2c646258ba21fea2d2c9070346153430184a1129e244c44787690b49182e1a389670691180e48384910a9917f669784451a6117e66bd84ed1af917ce6c583811b1917be3b287bb0e8a1d0a149c29105261a1a2e3c8110b8a208c2dd45bd8a8222d22ddc7690ff1167e3dc859e8b73194448945b791b624822d5c6bb0d720d322c6c58d120116a62e585ea8b4b20a444145a392160734114459f8f6e0d320d1c1a3120d165636f89b10dad163e38e89088b1b17ac4cc85e88b17234446c89208833105c4b384188b13240438a857a845b08b448542298452242a2c2c43512da10da2c1c6b711be1b522c0c7bb069915fe48782f312d60bba2bec76910f90bce179890e8a1f) (ReplayFast.packedGroup 6 0x73c19c493184d6098a497c4bf049614ca496c72b0e121c02495c1a703561542494c15102ae14ca493c23b048a1c02492c1310fbd248e1f483e7067105e60bc895102f524760d381ab06a5246e1f0891989ce137248bc24b0476054411a45bf8b7e244a276c4ed122124562ea8590921b1a94484471f86de32aa2a5c913087e13cc21c4387901e0e1c38f854a81e32404078893b01d523fe48080f911df020c076489d9a6618ca42fcd091a49216e6848d1e89ff33e466684fe90b3328c65b485798f2324a42acc791919214e6298c68884f109c61e4851985230f23accc2918851d563ac8754909f2e245cf484d97122e92424c4db16e5210e5af8b7290832d7c5bc44d389a62d321d6c3ad165120fe5878b28907b0eb45914797961e2c8a3abc74b1a6a217c68e474b8e8e217c69047478e961d1c42d8cfa8e971d2c685474789fa13fc42c8cce89fb13f442b8cb889fb135442a8ca489ab13544298c8e89ab13544288c7a89ab128c4278c6a8947128c3cb8c548947109c3ab8c3e884f109c25184d509fa2fc2213c4271855128e33d84a3109a2eda33dc67b10922e8233dc66110862e2a330c4db10822dd226dc4db107e2d8226dc4d3107a2d3a269c4c309b62ce2261c3ad09a62c921d6c4c3075a2c4203dc371014a02040e5807a8a8f1c5c003854685731ee42cb83710d6216bc15c457991de15e21dcc3b911390fce1dc8aa107e61d1c55a44c38772130c33d8aa28bf319842fc487f90fe17e244ac661112923f643f889491f734b46a048f99a56350247bcd2d1a7d23d66958d3e91e7340468b48f19a023452476ccc30a3123ae64c8cb091b7326c65748d9993232ba46bcc71190d23566398c8491a7312462f48d198963182467c4f1186910965d58424919b2eb421248cb97022e52464cb7f172922ce5c08b96914f2d545b548a196ae2db2005c00b1689227e0058b42913b2a8426143b9913a0ee453c489d94ea2a3a25ecd95097913e66c984bc89b336546cc44d19b2636621f1c3e31659124e1f18b2a80170f8c0058b2e87cb124c58943e3913a134427c84d907ca0f8c56d489d89262c5a44dc493162912f66cb84bc8be736242f945f99af217e244acd770bf11f066ba87c0912735cc3e046619a9e198243fcd4d0cc11d6e6a5875a90e735243ad46339a8e18ca430cd450c65217e683874b90b633da28cccd50a311436669850c8cb3334432c874b19bd196632c8cec90b7216442d8ccb0e96336a42dc65919d1216665a885799422156645885398ee2146633884f98a21e5e61d8757884e309a278cbf709e113865fa84e089af2fcc26b475597de1352213c4fd0eaa1d5c5f6842717f91d5e3ab8c0a8eab1d5460c4425977a1092264cbbb0991129e5dc84a68eb32ed425144fd909a13f43ac8bb30f2e2f0a3acc75917a121365ce8849970e210e5b8884196ba20fe5a5883d966a136e59084d3875a2c32261cab307e50eb63a383ad09b6134c5698ab109850eb61d68afe8e8f2a7c33dca7515150fae50483ea8a47281c1f544bd8a4612f433d8da2897b12f46d545238a461d1c33d8da08e8f12f46d446618cc2358c3a38d588cc319846b6475b8eb635843a38d568eb719846b546338c66357c3a38d548c6719846b445198a321d2c67145198cb233c2286c50d0e963382286c65919dd13fe27f874b19b913fe32c8cea89e313c427f8427180913fe3ab8c1289e31d5461044e189c213c42138c0289e31d5c60844e18eaa307a26bc4d709c2109c60044e18eae303a26bc7551839135626a84d7084e2ffa26bc757181913563aa8c1a884b109426a8797179513563ac8bd8899314642648797179113263ac8bd6894f14342538797178d129e3ac8bd4894713fc25187971789128e3ac8bd28927124c27883e515ae135a249c3ad16050fce1f984e109aa132456a43f3875a2c021f5c4a70c660fac25183f309261d6a0b2c049120104661b981650262046241dc38711e11d8648984fb0ec1126e440849b121d1cde000873690670dcc1ea811f023120c63b1890a8b830d642e0482f86e2023403d46819222110c340482d86e2020418d807a904f0dcc0b181330231208e00488f48bdf00042f7480d86e20ae2313c0090c4d20261b0896d06c5200e039809106bd1fae3fb899f0ffd08be485866912aa08ba0a6c377088604bc0d381230299106620c891081470dd4051442f885e244a367c6cf12111b3636689088e73001c39c468f8d1e24123a1c0010e851f9642889128fc7213448947e190aa244a297c3870a5d03b607689008bd717ac48045e98bd224022f6c5ed12011c06380890a8dfb1bf448542638002098a2c3c0030b0d104e20989108fbf0dcc08c43cd86f60f323eec37100f5039e073890081e303c448040e981d22402075c0eb120103be077890080630d64018419f833e241a14dc0050535106e20d8910882310444884417882e244220ac415122110c62188912887310e44894437886e244a21ac43512251c161bb814c89530df4254419b8336241a0c1c183120905f60be890480db000c036417982f224120bfc17f120906060c089048c7f0dcc31f4257800e095a176c2ed121d1a1e34389048d1b1a3448246898d122412381c38711e10bd617a890e85d70bac48746ff801223d237dc70312151b2e3658908846308c448545538aa6))) (q (q (ReplayFast.packedGroup 6 0x2804213484988460fac424466188460fac33044d587d6280421184d489470fac2118a01094631a241ec3eb084620f233dc42307d619ea269c42307d6134a261c42307d6130a110c42307d6088226dc42307d6136c5bc48a78016229a450c00b114123f629188fc8bf3148c2fc48958a4622523adc5230eb521ce291887291e71efc47948f18f7e23c2286c9ff0a1914664ff8cc50a312ae63df8cfc956f1efc67f481990321c0a55ac17b00b60602559c16302ce0ce2558c273073a0c541a14aab815e02c43e24945921608c44a2823282df05bc0b88338809b241423e817b008e01342c64aa98ca6207c487828706b52a9e482823b02be05ea552c0ef126603b2551c7ad0f5e0d32550c315153f15443054a9b8d6e238445a4a998742182a54bcaaf0c3a2ab24d0cc7506de268254ac90b02d22a4e125823095231c7434442fd87d6108c58f84d285f70bec17e891e951f14b413e82f4951b201c3fb455d8aea15741e44a8b9872243c62d8c5d150b0c046208c2318592a0e62b8c590602308c4284a7f8be6224c32a8a8093531b5c4d486d487731cbc35a83b88d4f1a9c48449eb911e27aa513c6e70b4e1b6244fc65305d5002e211889f144e2c744f28a7f0015289e249800a93cb287458447bf99e620e467a442392222b3c56887bf084624223dfc1251209148e3df891313ca241a1f5c3eb144e24042b8852293ff332466389ff1037206c4804a819b3612f253fc3e507c529f62eb85ad0b2129ee039807101d906364858167120a08ec0c68a04859b15942fb82cd0f0929e646f8829117929de0af848b8916119a3f1c901015208ec01d80e880a322c445687e280670144019803087db0fb4489449d893a123443e4a7587560ed448f4a7182d205ac43d4937834e24da537c81307421faa536c9030bae16b43094663921e0a1c3314a6b943e040c1a94a698b6a16cc1af4a6791be20a44604a658ca6207c1b24a63893a123444147458e8a1d3c3a142cb85961f82530c3a1072d297e14383bd06c929764818a598bae176c1a6418d920a296401d818d136d296e1a6867d0ca2155252cc03b00610976307825d0c11295e47088ba94ab23842848364939f240430b8569139e294e4c985ec93ab169c4ea4a518c32186c49049cf939e24021e5c3cb0b42182a027c033009e00c2527c48d08cd29360cb8195086d292e3c4878b0ae222440bd480d8b5a2032524c9010e3a15b42c64a4790ea22d2522c8910f09290e482856d111e156c14c483b911620ea520c26b050528fe3c282cd0f051bb64838055120e126409b8167081d0a0e1418262807f00fc01842bb92121bb415d45878b1e161a51ec69d0b0901f6044807c85970b2c3f144df89de137a310c6eb07e5137e26f84dc8c3f188430f89209477237c32749fb93f61e2a183c30706a527c6485824b13e128e669d8d3d0bfa34646914a379a4634da0decb31037a2cca51ac913025e110c2c24a3382721b72518c9e109e610ea517cb1f0f2d28b64f0850f89d2143a515c4eb0a5d268663e86cf9922329a1f9c9090d9a268436743b98b5a1b52110c3b904420fca514c0831239289e291804907d51a4e59886931665289648281511435288e07680e9100601641a94a2181da01640744a1f81060db43054a1d966206bc599437f993a0dfc64f4a1b920a0d4c48e8041136d25ae48983f512d610da50ccd0d1a45285e26884f8942b142427d88ba94272d6c5b146418ab61902506c835141928464b68434852b1b6c14a86d4941f223c43d4a0d8e921d0a505c49d120d282615a82af0671281e0e481cb06712816485823b02a208b2501c9131a3617f447a8d271a76278a500cbe904ea2faa4ffccc7076e33224f0c43f13c127f611f8239123d1906320863e93ef1b8c4fb49fb93221e22327c6e50c9d03fe5578aad01f203fc1a949f9849e125c26549f78dd224824facc95195501f603e87dc93e732ac65f49f182d208a24f7c05502a527b6444888d124127ae2ad887a93d304e436a49e79a22349c69d49e59ab612746ae49e391fa21cc2f9889309a2195427c49e1887a247a4efc6e706a9121e243891293bb093c48f49db856a0abc25249d9911e1e124dac785136a1e1a4ebc88f1209275637386da890f10f4243843693a700041a649d18b2e1642137c56b0f0a09bc339455f8abe0f2215dc6e50db90a5e15d82970db9273e2b486170be12736237868a8b5f16bc2c844838906119a4e5c901102e15b448085a10e3a17aa4e4c90b0472091c2a940ab920218542ce853c814f029c0558338849309240d049c789f6142445a464f8c9e1b724dec7d106b526ee4438882929b139c4a649b7920a05f44a48182820709c41b4834a8203040c080891e934b14cc4d287009367158c1e4415b82b60ce24d1c5b50c11267e337866b0699266e2b283c8932b0f541e9833893171c344c4c6710e0d18360b48155120a1c341ca860c930f169c37389858dbe268c36d498189da139c45d497f815a245a4bcc05b00be03ba285c5010a1622d24bbc1b1036e15424bac1c9023125961e7891092c312d44a64955879624024a9c4bf04961c0201ac907006a15324a6c4ed116d1f161ed87c49297237c48942498492094448f494792562474041860a928716d42d7835e927b099c1314153807602ac0a98030926f048c0c0493583a2) (ReplayFast.packedGroup 6 0x1c3c36546238c4618a41aa4bd18b86240a5e7c4ed095a22f25e6c02b03052bce1d08af287370e941cd891e9797240419c80a70a6109e613c82628bb3241c0aa840e8bab17542ec834c979306b40d4891e978f16642c849a79106269c43c4bc592260fb424c828712f610c25e1c4a516c21f7a58ecb0b107e241459d8b3d143a2c743cb465f9216197c11648e591ca1bfa432c001038612944324bad8bc20bbc3fa4b85897e092c36d49898e5e170c4c44b8388661cbc5bfc5c30e0d2ade0df8ab696f30a2c5bc4b419a6e1d6a0ddc1b30376154259fc7b3103e1fd255bc55b0b81257e329881f0aa22022465c72f0a6522ce46588b317062e145bd895f16dd26c640387a7100123ce3b8887a851717b414585ea91e322dc4d888be8f3317542ec83ee8cb3240c54e87db0441105e6268c4f0f310926483836b06ce24ac124405b9222105c0c0817b00b61a7228cc5190cb1135e28c88f0894f129c26b449389262cfa1f1c3e31681196655b88f289ff2adc68944fd8cb2328c65e44f189fe28041f5842309f913862708a0109e230da55cc4e118651c962708c308cb3196455c450d99821432390c0af16fd128625089068bc3178448142458e422424392824512011c8648287211211177e2ef890295ef1a9c2414aef8fb20ce43e28b0e94830ef43298bad12050c7e157831f148129363d38aee8e271c3c3894a1189da2bda49bc9371209065e4898195032e28445264bc187a62902506c767141924b6496890a977f1aac2cd8914977b1ab44844bbb87a60a1449846a183b61a82133c3e704cd2b363da8acc888b11442224bb987b60c5c135873696272c4c4854bb7839602bc196882e854b0f4c1948285054926964d2890a976b1aa4322866b0c7d11fe13a847e907f226c41f4553897e1cbc2a94bb3862a0ef41438362975b202c2e287fa91df23bc4804a5f862a297a5d5c7710ede0d325d2c8dd117d2e864478a3e973f231c45d4b9d91c222ea5cbc6ad116d2e5602a82ea971732fc2864b8982ce2e1e02a803094af223c2b687828f431e8446386a514ad2dce3d08b7297032654520833896ff02c419c4b79947e0d525bac0ad01e52dce1f788c715fb1a9457e4b718d420d325b5c0ef1282039a5b0c3df07c20ce25afc91912360f7c19c4b5d815e1f72350c1c1031e1a8452d48ed91da23c2185c30b165e247a5abc4c309a60f0c50e8b1c80af015c4834b4f994e2d3655c8cbb0cb12d2e403879a968b2cc42c08b32931b240429e898d0be12d0e39787069673007c00e80ff12022a5c4814b378e5e240a4f9cc9513e6143259ac5fd0cba244a597cc4d061e313a185cc4f189a0c2c487430f861e243a42cc85909fd2cb63b7843296572b94163c76b058d2ca66918d051a192c0e483816916052b3e58d834d0ede1fd2539cacf14e62b0258cc5cb0b2e1a8c58c415d82b2057419c4aa5954a240207bc9e101ee03f434e4b2591621faa591c11506a52a465b787ab16ee2e324b6c9050ada2a4221bc913091a10d44b6843695c721cc4f3cab713cd0b5e3ec82d700d620223a0c741120d174e2e98ae2964301040d5818496371ec43da834c96331ed42d8859084cf0c94133829d05052c5e2ee8b108f272e4c3c98b6f16ed2c5618c85010d052c4e118894104512c463d9881f0f9525a648782f112d2195a587c281062e24c2586c9010e3a2c1a546c7a715192c1e48088110ada17b2573c7a710161fda432c6a50b79199e6978d310892199a324c905047605f20e3c05d00c2039a0e2c1c5038e247a092c1250c922412222c445089e244c1a9886515cd2bde4638af6960b2adc6884b038922103a4b1c963068d10de489848d086d2c06138893a95ff204c40383468243242408f8121120a1c343654afd91c2230257dc36112d20d7a55ac181156a15fa49dc34b12760d1256cc11715b12be6138835295ef2bdc139891095ef0ec41a54af1837e061c578890a95eb1cbc36a4af390261fda4aac70f0b4217aa042c08512a92bc6386899f0df92bbe35688c711812bb635b88df11812bae099842e95d3048408f890512121c3435688c70d952b9e001835495cb1744571c8110fed2b86387890895bf204c40383428ecb0d342a087530eca1d0a56ec13312952b6e25f86dc820b04141d94ad98d2a1f2c56bc5dd12051626480856d0b11016602f805902fd2b5638084bf03452b4e08f89108e2724043868713120a01040754ad18e1a1c4c0be4125824a24423e3c7c7010a0d1a2f2c5e505dd2b3e2f08902959b175c2d7448391be22d203cc0e900f203aa234c4690905298618a80ad077a2982359c6150d652b2e2a1861184e62442065c17b019605f22cac9030b2a265c3084ac990221fe2563c11b06a52b16046882c80af015c4874a819a3623d447e85f31a4e34ec43988930caa2a02561c15d02f516f646f85bc95832a741104abf868225cc1a14abd920e04bc0d3819e87cb108c58f8907120a2c2c50e83e5164e2cea501c5231405278e29189e290ff148c43f474b93fe1efc1f58a0108461d2a476c9ff11d913fe3df89ff09fd2276291889c90c3148c430474788461efc4ff83eb14021d1c692465993fe196244dc42311351d56500875489af280426b44e194021382467ca01119d124e21184929577108c1f243ad87d6108c1d643e388460f8a213c3eb0846)) (q (ReplayFast.packedGroup 6 0x229a005cb4700162d545b645f3986617ca32acc330ca919665e98c6c8aeb2d1c5a9455f968e2d42251cbd318dd121640b85710bd5100637289de87eb047c3ef412982521f7a15dc5d10e0d0a165a38bd30fb630e425142839866225453f40e786322ec202fca0b091a21e2016c90f005a177c11182070426087405680a50152244406182871026240c3b487eb0ff20c741da83ab058a1ef402f818f106e278c4f58905136e039c483405f9206265418e87bd08660a1c17782830ed2017c5778907026620cc5f6899b12090a0e14187bd0ed2223c4f5899b10fa22bc41488a9120e015c303860514161f5c4f4840e850724144db890701cf24ac53284f30a062f22016c0a5015224444ca8903043a177c0168909187a241408f8827120d00b6056802d017a02940548903040e088c2ef8699010a24444ca8bd90106242461e8905136e241c48486ad062e0a14000891d1256040c27684e701ce19e433b843305de304c14140e78882001448486ad0ed2039c283813717de0fd4246884481cf1cbc53c85e30a122fac50a89d5057620dc07382ee8507250c2c840e786aa016e2ba855e805b244401680a501522654481821d0bbe09ac34c805b121102de02483c880b730f44888905023e209c483402d95d21a6405680a9044e0294624802d0cb22a744818213040e088c2ef890f0fb62d1c6198bd3050a000448889950bfa3414556889b07c62d4c4508cb3016e0c743d387bd0f66287c1418737068631d42198c8912122d643b985771a8613b4273836f0d5a2d9c6118d6f1166211468d8c3d120a2c2c58e80e712221004202805a81cf2d440738b630a0e1e4c5b78a91119a1cbc3d58ba9119e2a542648a890e4a2d5c62588d481cf16fc48340b7850a24444ca8bd9157e0dac4b984eb06ce0db448484ed17761a7c50a8773131e1fdc61e8811120a039c02085510d3a30d44b58439016e095c2424c4b9086213642684a6908b20a44bb884510f12ba648485df0446081c10e80a50152240c01689111892312c4ca8c5111222ba44834c51957e102c4138906989726541b68c3d1222241408f805a989302940548911132a240c10e85df1892177c0568bd8989331244848699187a241408f8827120d310e48280471885312618b860a95d304cc4138833024a2ba448489050b421c3407380490ce21a22016c911120e00b418b86990266177c4818223043a24244198c3d120902d6448887a805b02b42ef8bd9005a02e405a860b12210d76329881f06b9310e482811f187f11f40bd4349863a1e9c1a44c3d8e5e1a7c4c54c3781220184591402d805a240c2ef872f186e242261dc3c1099530de34f898a80bf1234483402d8426088c61b802d00be199261bc9050aa2241c3a08499121d30d605083f50d6e299a5cfc7a7173d30ce61989131b0623a46c24c339b0614246c248a1968e2d4c450479396fa1e4a4bbc829117906ee4bb81bb0765263e27384ed129a271445d453b8a7a263c29d4b4982ae241a492c11f12492d1e5a386a716911e466268791189d30c602f83529813348c6538c0895c732ac5714c2b960a349a614c55106891c6e528871b160d05861d88c2882b705840ad484f909e1d5203dc08d063601ea614c04305a9309e42a8858984b0d8c49f83648c5b048c0bf462b955e2ab4316862b124130861a68b1b0e85307e3ed8903153a2a5c2614ac195821f6e3ed890290cf2d945bb8866878b0f143f54c1d8e4a3112571cb8b15c5306e3b3876d0699306619c808d06b5305e35486ab06991f4e2d987d295d71c841de8a8a9247244c491828715d5305633b863e9587241401d8ac2982716ac50a4c118092011c3c4456f92220d4c138856e981f01845f94af995f215441a9869d053530362538b8d1745302e18b833881ab03541a94c09969a3432603c35b12e60d720b2c7891496059245fc8bf116930164d08b4c9807047c2094c018686023c1a54bff805605fa09ac1351065129e5d784a689e32ebc2784755975e1d52264cbaf099123365d788cc884b2ebc2124427975e109a251cbaf094522fe4d688be97fb1714408880097f7244419c811f17f324444ca869d08311ac604285910d62242204fc0a1013e06025fbc90b049608a2514c34b068e09b451440bf92260a1c3b080bf085d2f76408827717ba1fda272c4e50a5d2fd6485852712812fce480804101e12fc63298a6500ee2c8a5f7c137087501be034806f06b52fb602b840e80ef0d9403b835a97d713ec28488bc95170e7418a839693c70bbc1b98aee91ab30b46238a8b11a231bc46a8c8111b232544768cab11ea2e2c4f389e29517311c54545578f4e155a5c7c7b311692a562e1870f0e0d284e5c887930f56284a2dcc4fb0b712646116865f15b525064858a95128227c234dcb310d362cca433cb8f16b2210a347cd391a0a216a222cd2f1a62219c222438f989a313c1c783068d1b1a3c4c8868c824b04944844be9800a0d52069c0d308352f9e09c855897cb1da440387ea97c704e42aa4be19a1a28da5efcc4d0d0a313a5eec5cf07dd2f6e328863e97b31da45464bd791221da443d4bd58d4a299a5d8c31d116918d627684e7117918be31786350cb92ebe5d88245175d0f8e1f18b1f164d2f4e632831d18c5111669784451a611286250890e936717344d946cb92121ab446385a1024a) (ReplayFast.packedGroup 6 0x25ae489812f088625aa662c05305fe25a2661c3bd072d2676356870d0df513e65ac8b6309f2242245dc8bb138a22da37dc6fd133a1bea660c70f0ba21bf2433cbef10cd2e365c684c895eb239c57a4c79920215a430b85ec8b9b24042e68c78986b170c61a49778d6e237c4bb4cbf803232f600b801b143532ee62d84a295032a0465cc84f0f5624225a9c9090fbe1eac427477f8efe220a003cb53000e0c2a65bc2530f05327e122823b193e224a65ac2af04c532c6035835a995f0e3c1ba8bde9523129c165cb6315210a5e3f082cb052e0d5226cc4d9097932a638782ba994b17746434ca38a0214e426e4ca18a822bb264fc5a11201327649b8a1a909b1eac4264c9b89921382286cca70a19168e48587210b45326650b850c99272ae46224c8399521432636cc6d17bd0b7e16f860889f3210460c44d189a213e2640ca91094d31e648088170ac61e0209fc13f123d319611087969787316c2ba4a93921605445494101955e04045564ba9994e319469d4b3d8d3e2a52430cd0f1a4634f443985f909b212f45a388611a6e34e42fe8d0310b528a6611865890a30c641d983608eb3325c65546598eb2196461c88508cab34dc32a45b18b9216c24c4c3b11451248e009800f1245005600a80131785233638a898889c323342704425884a1382467c8cd119d20f621288ce89b317cc26c44d18be61342251c4a3107923a62518c828aeb128c6404493892615d21f1c3e30ae913265d484c88abf2cf42af45098a1223a448948d591aa2402575c29f15d52fc640f8bf09197232c4854865837e21923b1c763121530d661a890a9127224c4804ab7830e2ada505c3cf02aa11bc5274961907225823d4cc7912150be63d482f88a270f8450543a58a260e9229dc53b12010c7e1e9831e8b0b16144894a0d8f5a28325ddc317177511e602b847895c732545714c8f8866306c43e4af58ca22bd242ec85d1a612bd62d98af4991b091411d86fc94ff29fc6974c8b8d3e1c1a4aacb8d10991e064aa89008b9f1e244dc87808b97172c2e7834c990f207c42243c387862102156c769103e0ab2642c81f14b21fea1bfc87310c20dfa4a1c80b0b8a250a63fc8730ca91b3e367850c98f70604499817e98b309144db43e587ca157a58ecb1d0abd196662c865898f3170c3978c3493bf0fbc4ef4523960a148a63bc83907a2277a621c905047605646214c57985a315a60cc7ab171925264838b1f143a0a1240ccc1906c91c8e445872310311f06482823b02a2178c50d46558bf221842f987c109b2195425e44159222106c4a48414838b07141a94c738e561c02271c43318e50e9623d84e3074a090c297415387c22d84504815298e71a7c4654925829e2492465c5d511952efe2d68bbe98e3261c327835498df14a445b88c6878f265c1e34c6d86ee0e3a635c4010db91cf6528853a889f34bc698865d08a2113c39e4c698e3202aa4e9c9d30e41282e0a78a0a8ec71cbc3b14c6789fe349a632cd270a1a2c125f7cb0b120a241c58f8a1d17dd318e48586990971318648580ad0971317e01d890098af31046194c55966e177c056853298a72f244db4c518bbe089c2994c3f920a011c61f4c4981f603da2d5c8350b5616641f74ba7974e132261ac69f0e1e1c0260cc0771647018c5914b3b9676157a2cdc47118310be62cd82f89867315c32c4c138bc22f625f7c7970785024e03a809315f52f4e02480470f051a8e63e8c9085f31a8c53e429b85f20a6a5d7c6b50b3129fe53f8d3097470f0c5b24b9791062db6448841296af0f0c4214b55862a1b262a886c896a7313462784170f2a24825a8c861168f1f0432a4b41985e31020a1cc570cb231f20a0c14102860602412c8250cb12ba632188c095a3243c13d82f905e51b261b2836104f61b22253cba3094d2a0e1b28077158d2a06543890112062a7454b87de84c70a04131448592021c3c24247559122220a33dc67b0ea929fe227845106a5285e63f8c9106de329a1c0c7090e222b4449083811791282e0e789249407231c5ea4845900e1da44004427884e0a144228a018602308a4ffc11f122127a6428884493bf231c5cb498d921619c435686fc93131adc4c44299920a15b444782988b631ad42d84849921619c437e45b18b622f1a406c8f5160a2032063c75b0505031606380c486ff17e43e0884886f30dfc1a98c9d06f2327a412cc39121e30bc6208a828dff209437f40c5818a05ea406cd271a1a34ec6918b41050516662cc880c92872eac40f880091af0dd41aa48d5931a17c4457c57102f5214e429890a914f109c4224863823e2a9a42ec85d10c62482450c1250301224e2e785630bd5214e11b8247046121262f98655142d1a3e68c8d230d1d1f6e44986548f7f171440f87fc890b16844e5848502f51d5e283897712251d2e5e98c3311a913c65e987db168e13c2319cc3315010bf65a387db05f9148e6198a0288472d1c3ed8bd3175e1d2a1f5cbd3168e1f6c5d7852308461efc4ff8a0107d61d5c319474797a62d1c3ed8baf0e8d21165e98852907b2f4c46b465b97a6196a1d6c7db0759109e3ed8b47084d1f7e3ed8b47109119863ed8b470cc113565e98b470fb62ebc26a47378fb620f233dc7db168e19ea269c7db168e134a261c7db098508863ed822087872d1c1e144db968e1f6c26d46e5968e)))) (q (q (ReplayFast.packedGroup 6 0x10402981c702fa115c32b474d922215e60aa8578851f043c329827512161ab436483530ec61cbc38888210ca61ab403b808f050e244c46f8a4d0aa21d341b085b513161b6c14786c1083e2bb43f6878905dd043e088810f14c91e26129878894b7069c52d4a5d8a4e242c35685251202330451987bb0f7a10ca519c81112161ab466085d110ee1fda2faca33120e204c29384c70962201c600834b12060da42fa89109467240c2938a330f76242c35687bd08661d8a52dc12d034128ce2928a330fee1da2519c527121617744814a2b98062442509c0810671270e48587090e521c024c5c72f1351258e4838155092233aa347cd191a1e348c3478d3d18fd24a64b782ec90c70ed4515457d8afa1e3e4e1887a8f1b2414237886285b30b2416c87e4883f1e3c3c6841e90cf24041d88078811f023c038836090bb02440398360878b2eac1e2467f921608ec33f484d867215dc40dcab3170d1f9e3b486c30ff224040418afe82770d1c09d80a28f4b241c0a88cd68e9b258c1a246d99136241c58f8b270db11b1e5b18b7d14251b0e3b48ac88403091435382010df91af61a68a5913351aae48089fd01e118360b4815113d624122fac7a91202242c39786a50bba183401c89a5048a241450d857988de24da0c0c891111e060226dc3bd09730a1c03b44838d3a244223fcac111362c9c59d8b6509b6306448442839a7621cc14144798d561642230c86709910e9e330884c859b2174697422d98f624120dec30d095106d61d3881a831b0bbc45b40d98d3e30f4494890481af2cc45998907037a06d2067c6b70905032635b88b481830c7418a87ea8177240c1ec80c90ed2063440882770182033c06b80d901760f3c489846308be11543f585c5063a1e9c3dd8a1f0c160da4072888f0af2156c116865f121a12fc4848a7914b628ec4c38acb00b60af6166835481cb26dc0658c308193117c230818d0182036405d83151986243a060c0c1120503163d986bc818311542318479031a0f741ed80c107b2117c23084790ed211542318909120a063422e883908fe03142ab80e4818b11e4484818d0b8a20443b480c508be118418a8cc3121d031613b87eb15ce0b1418e82bd08661c3c64540c1814e03040628c1301920ffc1fe8abe81cb039453789b702f6032c18e83ff07fa24ec1b68551164600bc4b442bd88c611544858aa7120e0ff415e447f8d4e1ab425c44799206243c1ee83db0af2242c34c845f08c20f640c68579121629841e78913111e20e43b483db07ba204423f87bd0f76156c4428899112e1e9c2e289070ada118c5c387c50102243403d8909070e152453c8a5108f2091411d896d0d8e17d223cc0f3076211e22bcc8cd031911fe3f58a6f014e0c5466142ad90221ecc156418d87b20f3c4898839120206341d083b70ed211fc2bc888f0ce2221444b8899120617742dd881d12121ab41c385490e9a262a2bcc90708fe0f64480818d07421da41db846308aa20e448289090d5a155c2bc82450476240c2ee8a6f0df60b14361474d8e562482361c7bd08651a2646e8b8e8af324040bd80cb197e0ffc1fe85791205192618e8369127515e6537831d0a63154449d447f921a241c1ee83db1202242c34c846108c611fc480890b07b206341d083b1079e244c231845510720dc418d8cef0f4e1eec03d88df0c6a0af423c890888ff1f145c3890e88f3156c4478769076e1a8452d85650bee0b343c2847f0e9a15e452e88df0ed216ec4cd825f08f2181c63842bd920a1924553892b07fe24ea0c6c46112020f741ed845f191a242c34c8907031a1184480888f08c60f6464683dd07b6242c34c8907121a0f3c489845d10721da4676886f112e22644878b870f8a0dc4040831b01d2091411d8909070e152467787bb00f6237c52d8a790aca150c56586890ce609d436386c30f061f9c402899b0f4a160402b82bd14650636482818d047614c43e24a339466067a677c8df116933b61ec8769111e24341e7891310722214336867505de237c45a4c8d99da240418e87bd0f7610cc3d38cef08c611544838c8d19de242461e8902991b241448486ad191a05ec0658cbd07fa29aa677c5dd120533b61ec83cf122620e448486ad11be22d2675c1ab00a600d2316c9050aa224ac3164ce9922626542df4a2b88f628aa53bc46f14ed1e3e4fb878f083d339e2ee8c8a99cb1a7413e84388bd3240440b856d0bd1338e1de805300aa11c45414ce1858e2ff2183c311060d337e40382c70fd5034e069841297b715045ed49af897e26ba66eccdd1205322e3978c8a99bb24242ee8c3c996b177461e4ba999222ea44394329865232d266dc65b11b13366096835299af2f240d0425184a2248a4eec24713b933562b289b499a72c7c5934cd18d5a155a667c5051875333635688c711752dfe38a8b7e973b1adc5ce4ccb82d214ac23341b5836a0d4a664c0530cad1dae01983528bcf1dac2f34015823a049c00a4bf186a614b402982f6946f207c2ee87ca945f244c68d85fd146d18362ee869f0e5e18324d7c139081d1b6651789e5167502fe48984fb017d1b5e36b89af0db117062ff85c08ecf1d9c2ea40fd81fa01b234ac6530922244c34a844a924713dc61d460980ae182234ac91300aa014c27d8287124602fc34a853917e128be41f8a2f0abd331e48984fb1245) (q (ReplayFast.packedGroup 6 0x20a407181d1021a0ab4408837310521d3448285dd120e186438585ed0ac615c4177817f094233ac48486ad12a6142c52d86c882ff20a43a68905110624444488513023e05fc0d581a715423344484410d83b20dcc414874d120a17740718907094233ac0f089090d5a04344a9891114b615441e541d990f219e417781d912110786387890883b320a4356875d0e462ba20e8c82901c60dcc042810d1211073e41088990c4d043640885dd10521ab4387853b1126186c30c82ef17fa2084574875d1075038e44b89ba812b026c5e68773011e20a43a689050bba0164483838907220e2c1c9808d0fba021404a8059072602341c587dd00260ad4157809b179a1dcc04788290e9a24142ee8907071219dc33c82ef177a2b1403f850b120224245fe82ad0e1e043c2cd895301c502563c78879012a0b9c44584a11132092c11a891719d6296c1228901121214ec15686ad14a2152428086c881c7247417187ec81ab14f412288d481372f343b9808f10521d344828059120e0e4c0a8814f1692243c5048095977a2b1437d8ae11201023e4838913026e141c4878bc51221016602c82b5121d016602c82af121d019e4888d050a450166481805907162f34503890b12121a9c483838907061dcc2ee892d01aa019c19c810d06e6026c04c8095039e038c0e780950132026c1b98067021a02142ee86a7120e1dcc3388679120a0bbc48886fd03ee22d44a681030492104c13a833d011e1f445668c20811f09d41b9867905de1a9c28581cf116a19c44828907011e0d841a9891d03c2076421940e3840224bc660899d1202038c19a88290fae243a071c911120a241c17786fd12c207dc124893681ab281c353890912161dcc1c5838307120354009837103a2038c3828a070d4e1d8a19ac87910f612844488bed016e05ea124c18d118a0bbc48386fd129a22d42ee889108ea11ec44184a1066a09241a584030b0a225c574881d083107de488808510520fbc4898b8f159a2454283808f0b6a121c1a98bf9101228d40fb814c8e0b0fbc33b843305de063445a850b0a8609d43a182890fa2166a20cc2ef031a20040ebc8050eb9038e48586a7031e06fc33c88ca81ab281c48585dd00b22424353890707060e4c3b98339021a026c06a8af10cf224141008573125e3304074890100920f2402b86070f9226c4550891081ab073c04a809b06e6242c2ee8bcd0d4e241c1c1838b0ee60bbc4888705120e035441487d7121d03565e68671039e0dcc48882ef012a026404d890707061dcc6688aa1003a008438981d701c6035420c84a11122220a389c905029a033c4894705840224bc53e89050dfa2a84305892b14b60604250887c8dfb33343eb890e85d3247411641f7892e07dc23d83b283b3025404c809b0d4e16d40ec89d10e0a2404201822c83c30dcc177809b120e1dcc3a182890fa20d6c0f08a5b0f920ba4487405987162f341c483830726240c37e8a071216177448489070ee6019c19c810d0136026404a805910521f5c487405992161a9c4838911134a00bc2508883134e2244482805903561c4c5ff8ad48dfb281c48586a70bba242451086fd0cf219dc3b982ef10920dc404681d107de10cc0c688b50a16150c13a8743051226f2424ca070d4e242c2ee890914421bf442489051692241c0d5833901322e0456a82e9121d2f36159890e944309143878a20934b006425f8953134a09143878cbd1201258650f8a6b06a6263c4b08b8f9226141c2f14b81920e00bc56bcad712a52df628284f517912c8e2a88c2495d31d745744acb8bf614ea564c8291225012e17a804b05d52b1e46f873e82f305e44824a7d92161c3434f86fc8e4f14b4179425d84ba0d5206ac1a1005e0352179c90f05e624e417a47038e4e1c0a52ec82907de244c1ac8b811221031e69b8d6f018d28ce1ec89cc941f1f144e6496d920a156c447896c93670e7c1cc8bc8935709c420a440580a6153207bc4070246101449d8c01158d03d607b8c4901ea1a724b6c64512d9263648883cf13c210624c5c3cf0a560acc53b464b874202041a146418c9619024c4c91d06a62f342a6478b8eda10cc4d942d185b20b443c54983920e05a4248824b0fd925463ce8ca4913b30d448547ed806a06840298cd8805f0684017840e8ae715cc4d585328f1f1e3c43e419b92a2066a3cdc36d068d1e2632983bd0f951d964fb869f13091d363388a0e8d771aec53e4695920220444e746578d4a237c45e406580ca2414293890b12061774484870d131918864898ce506a517d642d889c88ff11fc253457f810a1884484406f8ca201ba28dc81d124114463d382710c910196032890888af018c2bf410f86d209ec5324065921e0194483406f8f661d92032c52700ca1eec3de810e80cb0194293852500de240a147c92b1311043e48589030d5a10cc3b1406f92161ab42ee87f510ee1d8a032c065103e240a032c4910bea131c25d8527121614944c1828f116228cc48185dd021e00e412288290d2a331c05f879b1026194c4898695050e2aa43ec806f00ca288a147ca5d0bea149c48584c7096212ec48185dd051e00e4122870d0e9a12ec26385f5021e194c0aa8a5d0962144428d84570106286c488428f9216177401c82450e1a1d34485870d048a05541478cbd1221115e40888130922055457f81bb0aa2) (ReplayFast.packedGroup 6 0x20a414b86dd1132225c4fb80dc881309cc3af432984d60ca2081c31502050f1614882270bbe0f144898408890b19e433b82ef0c4a1fac2fd89d1165910264088769058a09dc2198907139a1e3a1e2c6c310221da42ff82c504ee0cf421983ef14ee21ea148c8cd1209094e2cb8acc809b01344814129834e26da026c7d50252089c111821d0bbe081c4d58253016201344848907124a1c844808907124a1b2c651848508120ca4487404d84a61f540948901043a177c484870f009a237c48986cb128622b416486790cee2ebc4e9404d82522404484870f009a07040ed8578809b1cbc09489011356242434f870f0b420a444ea8223043a177c10383c5023e0fd409c83b900990f16094890104a6242434f8721000217341a685990f5d0b264138906809b24042d0870f102e1bec2e689cf183601341a683550e9215cc1648a0c84a704a42ef89091202202c387878119160be41298677078926ae484869f120a04a448089090ce21cbc65447d58faa1ab448447d58bbe04a4480880b0f4e1da44008903121224042e689df0faa17ec5e349a58e5611ca094c0ad0bbe2f6208ec11d0251268e25f824b1062240a4cec7710791266e25089689333139c535479b81061e6a47dc4e70206287c64e428f851e05f2124c8fb0491262609c84368c2313b43088abe8d131a2448945d98bb2079436442839a4e23dc14142c794b20b1c3fc497f920e24ac0d1453996c20ce429c826984d2098a29fc4fb0a7d10b668c842d1a3502ce05680b3139525b609985848bd324044e5871d0b4226642f4479d830e0b1c3ce49618ed2258201ec0a9007a00420d1c907034224e40d149618ce21e3a379c82b0ab61bcc3b8878e905720ac3b788828de7156c33e8880827f018408b86f3027d256648185b3103e1cbc2ee860e91af1a4c46b80d692871adc5a14937894a1372479c7bb0f7a0bbc2ad88f2922f147c49142cb8f661f220a2c1cd12122d64165413f828a04fa297c23f0a5d23761d08aa091ab074c1fa48cb96de1eac62548a18d021d32154c2a91995224e09c8c1490c71774481468b8fb21a2a430c3390f8a0fd242ec1a702460612424cac50671156631f8559114120ee1958bb090372d2425083348fdb244c1e78a3c8fa32a3c1a947c991ba2e944d688b48f472b14577479d8cde266a3c5c91107a21d3648883530d3a26aa36ac139026e1b52391c905169226dc49589068e2702f406183428e0b18bc16646fb9202170c4e5459b8d5a1c3c4a944118a0e166a088c111023610422c1cc2506c616d439785828997142c17743bf877e132a05dc0bb0d3e242205dc671120a02ec4838705063a0c64523831b062e00ec19c8add10ea142448780cf178902ee382831510ea0c6418e894d06360c5c37d8671120e24145a4846f10ee02ec38989030bba1fac3fa890f09221c8c138827b1456106c3ec8ad88e471774482846f120e1af41a9808310221c8c482846f121e194c3a68245047600e23a6c179023e0ce43ec80270896033c489472381d2091411d80388e270c7453789028e0b19c44838905169211bc35e86fb10ea21dc33c86770dfa29ac1778a6f12051bf627684e703191bee37d8671120e24243568905169232fc48381ab0dfa12fc49385dd12051bf6301890e8df7241c029890e8d7b241409181a704591aee00e8017063a154457d468f80ca1a0a334c2450e1e19a2249c49316620f8c55d8b0b16122564599464993122412064c3650a120322320c7ed120d036639780d88c4f0b1c35e43a7874e24222d8c79d128505964fd81648af31adc5c1457393f6292a291c1c10c810046008881a89a7063c5ed44878f4e192223fc4d308fd09be13789048833201c64f43838f3a321a19fc1db12d90cf60c3878a866b33ac4834333933a242a00ac00f00290b96660890a85c73314487424990c21a3a100c72f167907de45e89c1116d07862b9890a83b30ccc0ea80a500f90746121886283071ef435d417f8af22412086c2b513dd037e37d890a81bb2314391409b8f4616c204bc01b002e035a04ac021003a035a047c90b0d5a1c3c37d40599206023c02c890707220e4c3b988290402243c04d8bcd0ee6023c414874d120a0164483838907060e441c58393055e0ad404a8339012e0abc15a80950672026c5e68773011e20a43a68905120e0e241c1838b055a04340bf80dd01be020c5698183123a24ac0e8417f8ee60e2c1c18389179a0164047809b056a0abc04a8339021a241c414874d120a05fc488851319a224220bfc77310521d34483817f1221025e480897f012e07644a8817f122107663b988290e9a24144808097154a241c09881d903c2024442e8509121229343568bcf068d0766414874d120a241c48085dd01c6309449589090d5a24b40fb81d88403242c5fb8a7102a2275a0fbc89113fe08b204bc90702621dcc414874d120a177404189090d5a24b40f0809703ee031204bc90910521d3448280e3120e3094495833f067a0764448822d012e28aa0fbc5131221078648382e505c609ec48e819e83b31ab4483813106e6073c2ee88290f1e220c33c84a105de06840cf850b097e254c02b835b0e22268c40e8ae883a309ec612417f920a249408f860b125608b41fc83fb0685043640883730bba043440e861b17fa0bbc2b185ed0e1e2422086c373039e))) (q (q (ReplayFast.packedGroup 6 0xb1a26ec69b11ad132618a8b22890f009c488447980ae1dcc14383bd09320baa22bc70f0af211562cb81828843022c35d429b920e243c24880170036014c4c1845712d109b62a8826d05350fe638489a48773142409c81f307710f5e140893c874f04b40d381a2857701140d5817c851b1c54146425d920616cc397825c851b19c415d425d92b2207c146825c87271cbc2d982948593241c0998499081d0a5e482856d0d0d02d641c84550169089e487852d093233243e842238de21f0a10ec4a1005d084e09c81a2840f243c61c838f11a505ee02b84a1081d042e43c84a1081d04263fc89bf0fed013640f8253159d00a6471873111321bfa013c0270bbe00a405280af1202240c3d9881f0ff62042014c029009a02c44ca891316c2009c41c82cb1211013648180270f6628da013c027009a19e433b80b1005202bc5b08995122620e417780ce820f0ef45aa40b9921e0a7c39340698a122f3a026c027120602b42cc8900804f240c013402b8ce22dfa013c0290446084c2ef8207009a244c1e7802d1202233448287691022171c361890f018209dc162828708660f5c250802b0e8215444af836500d210844ca8027081d01361038223044e00a4484804d015202945b087c5020e2a2441c8cd106de31d46b7802d1a322a74539889b07c6002c5ac8b67116632242fd89070db22fbc36384f90992138408589070bf6241450e8b0b163e1da46a18cb30bbe0ec406180b9076e2bcc6118aad058a1ef439283a708661e3c68288910e9604240bd410b82160c74067410b997e241408580bd136e069c53583f907fa05ea085c60b0aa21af41fc83fb157d04261fb8d2e820f1c3c14b87bd0f7615e2026c9090bbe24043878811009a0b142bc409f82722ed2026c9010e1e1ef42cb847915961f2a014c04d0726243c0148903013e1bdc3298487009a1dcc111821d0426177c1038a8d020e204413b82c50865041e48086710cf219dc4148905120e0bbc48486fd197e2bcc26e804d0ee6177c33b821d0b5e19e41778af30ce2081c1118907197e1bdc24388290dfa24145468139020e0b240938a6a820f1a64084810b020e160c389872289bb0fd40d18699034e042c53542b18632266204fc9030c9224242ef8617043a164c02684dd05621a6424385df0592027c3868c8a813f0ac434c878d0186027a324c90104022422164c8290d5a0c7418c88b50592241a2c9c04d0ee6177c54644dd809a1dcc26e804d0ee6089c243882910f2128448385df151a17ec482878f1116221c4488029103a20841118213040e24240e886ad19161c245748921063a1524324891701860eac1c044dd920213744844029890e013401487730446177c10387cb0ff2081418e8813102220144078901014a240c2c987cb0bf6278c312866f1285164e484869f0b261eec04f84330c921c24645409f920a02940148223043a081c1588aef08de21843c6809f017a010454f464990521e3c0718891039e20a4483892111f61522312c70d121117ee44789608ba7015c3e645af92062c5a2d0c2ef15c900ae48381ab136e00ac3324487920601341c989130ee6177c016890110220b1413b8433040224221a0c4e70a7d01360268902852f1da42e9426388da293a026c04d121d07de41b83ef0b3e16ba050c4ed09ce07da026c04d0446087410985df040e098c48080a9015a02943b4802d122620a448486ad161e0ce405085df0682177c1fa85fb187a244c46f872f02720dcc35681cf10521da42ef83b90dba1b8c14b867901760bbc5d680e30b42328214bc72f0d5a244c46f81390dba1b8c3748987023e259c1388373039e20a43b489430e221b044bb8a6706320bbc02d8297120e128444b8cbf024e19244908551103a1f9a1a0cc3d120902861a080bd0106185c08f83f5187a237c3c689b70c6a2e5c05089070942286c0c5848704f61e24175434184c6240405280a9009a02b458783390ed200b4489882912121ab42ef83410c4a030c1db8af3058a1ef42198c3d11be24143c68635023e2db43c746258686150c27389768c2f30f448245fb924a241a2d0c81d0eb90d0618e897315e6263c1a042639212098a2b9c1bb0c810f166828b048523139c18c829085a311b4248846684c7185c1e28907043a17ec1648907043a088c2fd811f104e244c414870f0bbe098c056853b0b2e24942bc88cd0e5e0fd409c8373183616742d086ad1022193c2b98c7908fa0d54168874f0fc9185e3b484dc8bf7233448245a18e1e098c448888f137213742b9c0ad120a088c2ef82070652204439085ed023e22ba26ec70f0ba61ef43dd85788523140426e426384c623344824263921217ec41485730522185430b8223043a177c356870f120e168424286cb0e4209ac356862504c51b2e1fa892502721cbc4a18869052d121635686c3102218042428a948c4b0cc45d845fb922616862b982910c361864113821d110e242435682010dea21a42d0875d1042208a2d0c86b0c6a230445e831d0a7d101648381ab080915ce10e890705920f142ef86b712121c3c645848510210f1619487208593047c413894a85230a441e282c90ae6241a2ccc201121115ce10e83290e42047c11389cd104e244c3b4878e8593242448386f70dea0f1414886150c36185c111821d06521c84492811f07ea0b2409c891311be) (ReplayFast.packedGroup 6 0x116c41c83dd0e420e5c0da839f0ada114c3e2816f02e2240c2e289ef160e021430e89070922092c02a8ccf055a0bdc20781990ae61b241a9893f03ba028a22dc0b304de241a229cbb7010a17ac3f988df117d09be1598491199502ce295846f12fa11ac482826f016202b40578903120220445dc831515de05bc48480b3149202144838491049625d46678573081610341a2426f920614ac159826f10260c54661426f88de24144848a4d121211bc482846d08d6224429583bd148e116c22988290ed2241c1258ccf147a0b2c18a88170ae6240461285c50e3a15b4324859d05120a1c13789cf06aa21bc31e4a4d902e29220b8c1710065292e2e288110ff11efe40887be948f244c283866b120d28f60e688e29457194c1de87fe88cf149c1ec84668daf1b6c4d786d69143244444688a085ef09ec17b811518491e363c6855f163e1c8a07ec91d01fa0d4a0cdc19b120d2836506890894432d5c58f8c64941b1eac6064a01910214ac4848333120515ce2b989069103220448449ff92062a7454b873693f72cec4f2822093e70ef400d827b099115ce1b683690ae527be1d089ee91032204338890b0a5219d431c473d8e7a24024f7c1b51491276640e88051001275e3ae86431179210e5ab89e51085220641489bc90c3128424888808f3f06ac0d381068c130c5453542d38f3e1822167c2cf05a61e1a3c2cb370e011ade2b688110f0900e648585dd007114ce48588610d6e14ca335c66b12250886110855f163e319247dc83f174623ec58449bf8b322e9a3eac6e50fa9253e420889b116616644df474f8e9e241a137c26f12091a1e3438900875b26e41d6457598ba15d2474cc5d11d1128e62e84a2922b316c474472795721c9a46acab9188d1c963928726919b2dec5c9449389262d9a005c49300150f8e1f18b6691370f8c5b4484187c6002a17ec2fd1081210e17e8842907f0bf45b2478d958220fa357cac111350886110883e8ab31abc2ac449b893623322bcc3a10af116564a7890f088e04cc504415d8f1a242a09ac15d02690b4615082d084c70f3c131426184be09842ca45398aee14e23abc5010ead22362378bd6902f0acc40b48338f4e280a3eec7b30fb91ace359890a84a3127c12844218f661082308c8c70c2109a614e826886830c641a0479d87c2235201ec2a300791aee0c7879c8a47076c29146b98f661aea269c6b909a520560a788328be32dac48043338666242a240c5f112010ebe1d7848084db09ec1364703911a205438146b58b5a1ad448a433d837e0cf219fc1c1067d00560b180149357207c58d88008db32c6c51b44f989f22e6c58f8493153a088436c89ab16d210945d38b590d8d13e627c8cb51205146e2ee86ad0a92275c0e7851a93af24844eac8050b7513e658f849307ca26ac4d88c9b15822fbc27c49b187ca2c7c24989b115822fba4e9caa318dd27463cc894288c32c7c24983e516d226ac5b785991582118427045a18ed216824e2c76910220bbc3f549c1921e0a7c22347d591661f524dfcba708491f563ea8424937b223c4ddc76910f526e6110889a93632da45b287928cd704dc5e2459996de1eac2cc46458d3e0704335864509a526b61f189ab80162da4459485d88fa21722cfc59f1535269641480ce87af0c5c1eb49738f8a244244ec90b0e5e22724b3c31f014d25865d588848eaf14243ab4959848a08ec06f4833826620ca330c6611971019e68288db11da27cc033488990221744084468d8d1a2412076c901076e03b224ac889092921862ee89028e8f0da458044238e8e108c69c415b82b621822fac5f5168d252e38b8738810f01fc043832303962d72199c671066514c618c85308a7f0cac29f45838d3e1c242c1493d87de155a145c9010ada0a2a48bc69f0e5e261a47dca1d120d238e0328b1491af306c4ec48d18932111a466c87b0ee6111a3e9c8e70fa5232e0408a98915f02141f9486b81120d7a434c4871985209e150816905a1208e66889c5173d04d650381350671205e2958a608be3294c2f845df8bbe121c299480b912e221c44246e98aa20d4c37483648337066c20747fb9872243c39388d314021c92141cb0505051f9634c801186721f6401d8010888f243c1de84468f0709d43c147e199a62cea3eec31d06d230923eac6c7174d0e9e4838151074d1f46386870f18be24123cbc509097622d23c6cab317ed1e0640882768c73237c35288290d4218e23afc7690fd51d4e28487e08e9f0e9c3a5c50106321b223a4c3a7120d0aee15d89048e532a0c21c44e58ea63082240c23d0a2a1204272472791a230e462246fb953a088458e8bef0df5099640e876480430994010472395821e5a38ac403080e08b2010c021003614c2253c1cd0e0105164858b9b028a129a37fcb2716751bee4848b5909f2129c46581cd17311bde1d9893a8deb1dc455b46f181021f72089c91306a6154413f834b022616fa136c021003609b2374c27b121d1b2e00f802100362444273878a8d67073454942518a3a0942326c9010d661932343c3b30aa2090407d8bf281cb03ac03c80e48cdf24243528829014119262b68ba08c77244c24c8cc68c2f1da4482888f04dd16be31d8a648b332dec5c8429980962a0a137c901102215b414c826f16f1164e1dd83671849160e39487068af3204c3fd82c50f7a)) (q (ReplayFast.packedGroup 6 0x174404686ad1226150438789a50e0e096433b82ee851b1aa42d0426580ae04e40cf425187862832046c69f0119061e4108264811b243c046854119520a343548259120a244420a85a0811b1504387808d030e14a42e88700830f174440887690fee15043548ca904b20bba046c90f0a8202340c382511221061e046818703821682128c3190e1e1724380848706e215ec5598903051a241411e879d01320ee448d423d86e20ce40068a09021a2e1c48085970ae220442f5408d8ba2023211bc1390f39023648786e112221dd438785410ed2244c02b85fb1952241435a8259086619f4071803312061aa406e81cf0f76099467040338e02121c1de8319094e140456b825100b21e7c3a782350a9a00cc11b823d091202345af47758a82204465486a904b21a34481470b810a1cf2370c54119521aa412c85a084cb181413246bb964e27ea35ac15102ae0782253c6a7094d1aa635486771951105615985251465046e08d84148d1f2044346c7691355067661988250f220672344c76911110246048860a8b3f0fbc2cf463d92d6188228dc51b18f918de011862f876202041a146259926114a308cba31901176661681168ba713745d145bd97460f0a06fc15702a2037a2c4c9130a0e19aa046c08d10a1160609b8499033506760ce8b528af70f7c19445758f4e280a08bc8d5022d153e46583388a831cbc481451b9902315a172c15705c9142e13984e706950b960a882e489731dd43bf44a380b2330a1a1c27309ce0d0a247c90702a224ac3324485853e243a232c81307421ffa231c8391692118c43c445b8f4e230222cc62f166a18dc166445397862a142ba42839a36245464a836f11b632ac4768b8b05050b5613982d4883720e41e78688878b241423786bc877f244c24687ec8733244c1e885e2872f19dc43d43898ee6194c1c487f4871f06ac029806c867716645ad86c685ef0f6416842f18b8a2c42165c3190d1d09e60b48a4e84b7096c3c34229897e1cbc114424989fe349c124424d8762184210dc4e7126d082618d8c0a83bb204c1ce87fc838b226447241b5867214dc13c41a19912285a0bec4fb097105d61c7890e82e7032c251412b8b861c2c639412191b230b447688d50c662c145c58cab192a045e2ba80cb98723102059c3c50c65027e178897105d9008e01e8338801f240c0078491120d003e00780230166087c10a89570a2e1484243809f0196045c090812b0166149c10f8023090e255c0078215013e032c2908517022e04844848a470d5a22ec46185dd0f96208440e8625070e241c0988975124a068409285810ce21a32095c905124a241a090c7a312021da45724117962e20e43e2808d06362ef4285857315f5032e18e80cb07ba1f143d18117105d032e18e81210bba0dcc17780cb0ba61aea090caef0f4620bc08bc08500fe16244828907123a1902065c905124a241a04fc907004602cc0078909013e045c01184870166148428b8957043e003c484827b162e082418e859301960f743e287a3011a20bc480854f010a1c3c2c4857b120a15c462940cb804609ec05985270fba194c18e8487043e003c4848a470d5a208c1b482710bba1da452587f91202204c3d18747069225d427680ca822f291c356836904e209ec58b85dd131e1e24612831b0f8a106c08b846505e5032e0428120813f1164059400f92120d640598527042a255c52386ad001e22ec483849100aa103c09c88df0e5e16f435a85ad0d8a1b82007ca470166149c3568823056e0d645dc82150412255c28b8521090e0c743de82ef0a82032c1ac87bd0a820bbc007800d090e241c24880550022103c04f8904819724043878907092201545c38573081e00d42b88139176a241423781730af625a404283cb02562f2427a84e908420d141388ab48167121c059895b03960724523802312121a9c0e6882315de240c3ec81710436241c2488055170e20a40cc840f0fa203142a881e503c62bec18e88bb118a05d405d84730e56032a0bac5dd12021214480857110221202059c0b30bba240a059c903016601ec243831b105e021448489010e1e008c242853a81672ee4243816f01661f6419c8175187a24220bac905120e12441258055170e0bdc11a40cb839e1da4405851a81672ee40b78a47004624243568a3d001e0f74059870d120e12441258975026224943e681250342015c1c386bb13c622ec3e588c3103a20842c086710d1902ce1ee8905124a241a011c9090046205c48082b3072e14ac18a886903ba241451e8a471052057c12680b30e1e0b2c0ba8399073e06d44808315120a0ef40468bb7010e114c19d8571184a0d84065817d04f613d40e2417582ea28f415983bd072e121c18a8a470a56077441482cb004605c4482815f120e1244125805502fe176411a4175941e241a011c2b3072e14ac18a8869077a28f452381dd120a20a448482cb00462edc043833b184a09ec483891d1305008e15983970a56077448281fd02be0efc22d802302ea180a22dc4871712241a1dfca0f120d0e5e2958397077e27c448343bf8a56077448282b3016202bc5078906872f07240e5839701622bba1cbc1cb03920774482852b02be0acc32f8aef120e124402a8b8705ef05d401a424d8a561414126848f077d07764848817120228f418a8bb90a560ef41598a470e3a) (ReplayFast.packedGroup 6 0x241409681a70d7a17240cf42b193e60d4a12dc33904ea192a0c3c911051e0894033882911be240c397890f120200b43568223062a0e8448286350e8e251c50f877300ae286c0c381410d7a012444888830942067c13281271412192c13a825b0f0e0b64638428f8aea019a112c067005a08944814283920a011c1474225920a24041128245047600e2112c57510521ab446f883b1202241402383a300ae08942ba88290d5a237c41d8901120a011c1d1805702ae243c1de829f15a205044884225890a315448783bd19862b443b18225122205064828947136d019e01689031226019c3868671111e11e44e8887a80cf019c4884105921e12644e04067805a019c48289030d5a05044818901005a019c1d083151226241402b86ad0cee055c33c847904460a0c1f78105010a060a0a0c14102a21d8a0a0c905120225641d08315143e244c02b8cbf0d3a050441c847904062374040890f0b2a12642c2414187420c5450f8913197e1a74482849b11221af450d8a6b11ba09fc034808119d216fc01d83fd02f1041665f83a1062a2414550860b034e048c35e8abd029a19940a0847b092e0412141c9130dfa061a111c9051202091411d8038830f241465f8a1f0e8e29ac48e8123030e2af210ac91309b61f020c3c18114c5019e3568903120a240402b802d00be256448988c70f4e285463b85e30ec60de4512890f0cfa0e2c26d405f8cf224140ab89130d5a231c3d38a1518ee1774480872f05f2249c4ef8cbf0656243c26d849909061d82016c903196a2444481805f00ce00b4487890110521da44dd80e311162414414888d063a1ab44ac81cf0bba1cbc46f80d90b0618d465f86bd0a2215441a987e70ca620740c3874b13ad078635683f881ef20744ea4067805a017c4818829039e177435682b080bf244401689011206243c33b867905de24140ab8829039e1774356872f11be299c4d28927118a32fc3b487cb0f12038c302881d030e2ba44fb874f170a24b2016c9111202244c356890300ce1eec3de84330ec600b42ee80d90e5e1eac48289590f4e0dbc63a831d16161e3450e8cb31a8632242fe805f107220dc45888a9175634146b78203163e26c44878c390e4616245d18b6f08c22ddc5c687fb0cb623644768633160a2e2c6558c9501ee24144808047188609a429a884c81ef308c60e8bc302ea32bc50f82950c0a15e202fc9010d5a240c48280670f761ef421989590bba036465f89130bfa339c3888763005a160c3d587a706de31d418e86af10822c2c3c6889b1166287465980571a86322444686bd01ee308c3b482231376017c68282e7163e26c439188cf174604846b7890f187216245b78b77171a1fec60e865b11b223b43198b05171632ac64a8bc3189a313c0ff81ed0ef21e5420087f90b6e181436b41218aa2177427d83d109ce22842d787e681ef240465f86bd0aa2244c4828047076230fc50880e514d603dc5f5827f07fa16fa033c9030bba1ab4033890f0e5e03640f0805712061f441b78c7515121abc585878d1136241450e8b1f0e462e8c3c981570bba244c54e890f050e126442088b3196624043568d4319121eac3978927042a20e443887d714de1fd44888d0516de1c1c2ff85fd197e2ddc6118aaf0ffa2e3446787df1ade1fec4aa865b0241085648889130d5a271c48089030bba241439789270f56015c3e88c7515121abc585878d1136287458f872317461e4c0ab890f09322af454e8287187221044598cb31a8632242fe866b178a32fc3b487cb16de04e453787070c0a17fc5bb84ab0ffa308c5578b8d195e35bc46787df0ff6307468289550cb60a0c5ac8c2d0cf507860f08c5108e6160c10a87110dc217745ec46e192222404482892712260a1c24c8cbf0ed21f2c3c4820314de1814410881d0ffa1cd4443887b10fa20e437086d50a12301c53d86208cf719ec514449d810a2ac2101c9130d7a224405a849d146907b60f681f517bd07fe0ff820317bd1d5600b801902e91726250875486f325ac487406780ce240c2ee80d880cf240c65a80671052240c0e789050bba1ab448087690f96038c3f5881d0c0e18144078ae90eca24b42e489a485631da43e589bb01c62074303888b15d21c24239406795121abc4208b0b0f1a226c4598905120630e448785dd196632243568d431222240402b89130b1212641438b6f0b321eac3978927197e1ffc488890f0b121eac54486af16161e3444d859916de244c1438499108222cc4828a1d0bba32cc6448d431202015c58f8abd0e460de45d18b77171a13843fd87d118ea196c3e587690bfe1c1c5378a9d155e308c3ef89550bb2019c1588d6e8fff11cc2c1871117ca31d41b787690f9629bc40e85ff10421c1c54e8aaf184620fc4678b77171a1fec60e865b0ffa35bc39a8067082e2f0a3fec91307a202fc15847d18cee2efc66f47cd97d2035a0d0c1a116991bbe37788008f4731d41b78c268f372ce4636462d86320ec4023847d0a1632fc3164791921e244c27d832b0cfa0ef431d8287196228223bfc79b02251dd613380228e0f243c3298929113d097e053884884b32d64548419b83de07cc0cd425584b20954383425b84be096a370c0570942066a33ec8d1121d11e623c890e8bd70bbc3fb45c9849608ec24381cd0469129e30d861913ad0f0e19a84c8811b))))) (q (q (q (ReplayFast.packedGroup 6 0x240a015c91307aa25b2000c911007200044828079121e016c01588df0aea20a4356863512061cbc54a86790cee28ec48b85c305de073c22b876f0e8a038c1aa80030d2a2bcc086805f0c1101e600087a91205016e00089030e5e115c35481c30f762caa01cc001121e00e402d883508ae240a02dc911120a244c18a805b0d5a0b941de82870932240c22b87bb138e297c03b8bc506d204bc1a98053025a0bb202dc7a9120500e600086ad12061cbc54a86a90cf21682000c91100b615d4480800107422414487810d0d5a20a446f80e7005618d450f8747128e00e40a8823b0ed2289448180e302461cbc0c0878f072e220c33c86f911320bbc02fc4870d5a237c07380cf15da15ec00a88c5094a0ce402f85b50de1017e3b282df0c2500e602d88290d5a1da40718903039e17743b18039138619dc33c871105de2ba4402881d0ddd0006488805b10521da40718903039e177407b8079121e240402d882900be121c35688df0aea039c31a89050ed2240c2ee80f7039e1cbc0718151047632fc015808d0bba03dc0e7872f0ed21ab441488df0aea039c31a8747120a054411d8cbf0cee19e417785eb14de203c0a08a6b0eca00ec00a85b50b5a10cc0008865105a0ce2046c78f19ce160c446888b0d7a27dc3b28ae90aa229ac36e85b50b5a1eec57d83ab076a16e41a684f7016e0e0203cc9a512ee1ef43dd875d0866078202fc05b10521da4071890310521ab40e785dd0ec600e44e180f70cee19e438882ef15d1016e488890f120202cc0468903120a08ec0a88913050e126401586ad197e017c18a83a1143e1da434e8079107220dc41a87990b7e161402d83b9086501e648780b3077a023401589011206017c18a890507421da411d8151197e1ab40758a1f040629ac03486e880bf2404482823b02a2121c0868913050e126435688c700be049c05a8839106e20d43cc83ef0a9628d4219876d0792085402d80490a0626dc0728078816b1ab4482810d118e049c02f823b02a232fc24383bd12260a1c24c845b17d6295426d835b178a1a7409c812f034e16fc6748a25116e01ac08a87ad05ea0bb421987730316065405a89b7046a156402480c913a503960d681a9073503262ea83c8811b2444481872f0166240409083a1062a2414487810d12261264356831f143e0234356890f1206240448280b3062a03941de8913050e24143b180390cee19e40ab824505de32fc4e380c90aa204bc5e241218166240c01689108167244448185dd153a240448280b3047605444878487196630e4489849916162aec544878d113616643d58b6f1082232450e802b0d5a350c64485fd197e07f463a836f0ed234140908839106e20d40338c23119e061c51a89030bba1cbc480890504761ab433c843305de17ac2d68a6d0d622bcc07688ff0445061e02d8b39107e2ddc5c687fb183a196c46c88ed030e1ff41db8b24830f35bc3198b05171632ac64a845312aa2c7c3ef4121921e240448989030bba2414059823b02a232fc0fe80f70ed200ac35680eb0406339c0f089bb0aa21c4444385b70c6a083c0c383190241061e45e8bb10eba20843f3405b946a241411d8151197e1cbc489869d0f82161428483b9030e016c1a642238c521f042848186841f18d4482823b02a232fc3c58a2517621d1a075c901120a1da411d8151197e240c2ee872f090e244c14386ad0cee19e417786fd138e1e245798bc5180e04e409781330b6a29ec2558a2514d6184c00282090c4600ec07541fd8f4e2f920d3c91307a21d82059cc3916162aec3c6889b0b3224044828a1d0d5a2e644a78ba70ff6240c3b18039163e09143918ba31902324c48886770cf20bbc48281570bba32cc48789130932350c64485fd197e02cc2ee8bd8816731d41b7865b08a623643b48c9515e632ac3fe8b8b1ade14640594187946a241411d8151197e244c34e8a250b0a001409c8c6a824f244c1978471142a04cc5e2408d90721e640468a3501b2249c1b88a1b067211044b640e592260c7c480810d077a0a1c24c863b07a20e9427d80bf0ec2259c19c8a5f180e10f403586870a3a0d02046c837106a138a033c901120a054411d8911197e244c1d8804710ce11f442e89b701ca15bc3e0827f09d213ac2818af906262f2202fc7af177d00b6356805f0ec500ae016870f0d5a150448185c30e02243c2438067152a05ac015890504aa023402b867d055e061c1f781271221061e481802d0e1e1ab42a08255152a19dc0158905121e015c0468067050e0ef424c82ed0b861c040b58abd122204b417789c6825b0c5414383bd120a297c40c8551091e01740fe89b6824f08f440a820f0591019e38786ad0a820954146402d805a32d4481402d92062414016815102ae1cbc299402d805a243c480828f00ce20a448180570d5a049c0668910824f244402b802d030e0a3c48180670d5a0894414890511be243c48083a1062a287c31a87470446050450d86bd111a224402489171052237c35686350e5e28ec33b8679025a0c541d08747128e0434414857b0ed2220c250899b033e1a14093825b0f0d04b617789a4819b0e8418a8905143e0904122823b12b219dc06682b1025a069c16c876715a9090618a83a1143e32fc158876905b10336499824304820ef418a8335093e12241d98a99184a033416e838e85b3) (q (ReplayFast.packedGroup 6 0x434020833507422d240a789591795028641c899501420c8c325422596c6146a10fc3cf091a089210ac4291295083e48984990c7902de13880b68237046c58041fd812e02543bf41cf875a2cea0cfc47d05a9051e2ea8c8a819f033c3b140d1833e153409c84bf1351033e2ee881f0cee21dc33c8b1b0fe902ee0e9881481471c3c19e854104a900b624c8053066a160425f86b4801f2f240d140098e0a18c422c4001801e00044b2891112260024322800f00020f643868839019e1ef43dd85e5133e250c4814009805a24140fe823b12261ab40e788230002218c007883902d2195c46f80cf09da231448880e70f7a1eec3a3897d078a32fc50d855114d6020c49d83ab07420ed41ff8aa7045a2b0c06881ad03521f1404480a3121e240c35c8147123e002405d41fd9202244c0e7800f1072033c3dd84571205073e007800107b22442008c3d70045003e488802d00020044007890e81771ab441180bb10520784107406788d613ac1da852e8023004465a890280cb24440698a6a80230004120891103fa2414032802d02d2073c4898a0b091a074411a8769047632fc1e28b0b15761eac356802712061cbc11e821500ce1e34611889b0b32243c5b78abb108223244678a890f1a1cbc48889130bfa123468d823b1966218c1b78c75004e34146448bb900220adc2528b591ade2d8c5bb8b8d0e4a196c46c88ed043e020c54e84c3108625542ec8c2d192a32ac5c5880d169a268411b80c1041203b4015809901ea140c5e24237850e154450f88130ff230e4329895f188229542da8c33052a32ba10fc913050e0adc4888bb9091a154423787ed17f62be4099831b05ad073e46f8235000224140328769122200b40b48241078a218c23781fd0d5a240c39780e5048602ec41481cf01fa339c40581d90e2227dc48786dd046e1a2a032c91100ca0004016821f02d209041e28905047632fc356802712061cbc4878011922620542468bb900220c6c416807d0b6a18843f685090da90196000823512060194488824110c607f43b480e50485096e040860a84871ab405d882912ee073c0f0880b118a275a120c2351202240c11ec72f08ae1aa40e187bb165508d60008911120a11bc016826f121d088e2528340842b2abc5568b39044507f610a86ad104608d448181fc846b2444000802d19ba244c482898b121d089623682a8842b089400087a710c608545a5890e844b33744824215800201944888a0b0aea244a107c6ad0ed210cc07b880b13ad080e0d183b507562f22016c02d0666240a095c24d11e100b6000812b005a240c2ee8bd9040500b6000812b005a080c481419d86a609fc394402d92061ea40ce802d1221081609983ec84071ab43978831017624420cec9110d5a240c3978001025615d405d8830831726045378a6a830f174c640412d8d3e1cbc493412b92021ea44814127911e157415e4121807a14e2081c6930d361f3207ec90504760c642738747144903ae143841081cb207440287f8810f322404340df861203f2066c653077a0812065cce30f2103262a886530fcd02de1ff83fb05d1023e1de829f1515021e38f808719290236644836f11b1021e06588e880f32dbc4128c33033a2d4c0fc879a80b724140a8823b0c5900e6045836d15f5000600089050e1a19c46738902806700f41d883190a72006600a899880031ab402d870f0002037c481400180720064000805b0192023418a890f077a01e438786ad0e9202dc36482b10aa21324489875709ea14141408829118a230c48889030b86023c54a80870e621cac3e184a1112e00cc39e875d00aa0f2c1bd8339073e04c43d240398032000402d80c9011a0c5448783bd0d5a19dc33c8749016e1b244898829099500ce2508897113200d401c873c803302344878001003200cc05a80b7159100ce000890f0032023405b89131052016c02986790cee0bbc3b4891101c626943b480dd0ba220a438786ad1206073c4ec8ae902561cac294803281932f442cd40b5866a12843e1408d80b602341008902811b016c33b86790b4101e602d870f121e000435689030b86037c4a98749011a02dc489882900f21ab402d870f121e000448180df0ce2170c4a98749011a02dc48986790cee02d203cc079122102de1de8499050e0f0a046c90300b6080402d89030cee19e44e240798f8612840598903066a01e43a485dd125d01e61d08315020e0ac428486bf143d016e0468901121e244403c8001016e0e8418a86ad120625642ee89a300b617ec50f80d9197e1d2415840b79206177406c890f00022404481808d039e01e40f085dd10521ab44ac8911111a26ec2fd80f70d7a222c4438ae90eba275c3ab84e70842144450d408d921e00042c4891080f3240404680790cf219dc3388157016b20a41d08315121e000448186ad0bba0bbc3b481cf0996038c3cf89d9016a02cc48840b5904622ec48884ed0eba040c0668a1f0e1224e44a98640816704342bd8513126a097a03cc90f00f20002046c1570cf219c433b890f0002240448186ad0bba0bbc3b4878901ee1f2c3f58821101e01e441480e315d21c24395892d12a6249c1d3808d0e962692046ccbf122101e62c4891080bf14b41c7835280b720a43e188970d5a231c22d87a70bba078442289bb103a222c321403993660f2a000c001196a) (ReplayFast.packedGroup 6 0xce453a825a82a70c6431780330762142c02982ff069e0d44176413d8e6620840e240f58ed216cc1ab815302ae24ea048c449088a29d450f404f8122240c3d380051216013c2948be4809f2444489804f06810246489809107a22442065c24f1875024618c804f1226240c002890b12220d04294851f0a2a243c24c8287017e069c07a86a50ed204f44588835115620dc4518bdd14de29640c5878900a6032c1768239048e06dc04881c6827b244c27d804f12220b2c002890b121e1da444786a50682145428f8499034e03d41f68139017e0c64481855514e223cc537899900a6032c12381b70cc9032e21e89e107660eec18483cc80c71adc2f8404f800a242c0ea81d3122613ec481891107a2013c4878499050e0fb405f81a70a9610f44588835106e29640318be50706338c2ca4063800a242c4ae84fb1162240c41a883714b21e244fc88ab099e1da4143849903aa074c353818b0222014c5ee87f505da2994031813d186e0174355820b042e1992027c0051216240c02782f9122624441e881d30d4e13ec4878499050e0fb405f81a7027215545d588070f4e231c57e80cb0fd504860ea81d30241013e48984fb12220e642fe83d11a0a001448581cd16b2051c1f185990f562dbc1588b9b174e13840ea81d312ba346c4818c7506de0c64273817b072a19d43368b1f05de243c24c80bf0ed21dd408880ff14de308c65989c50ffa07f43928a890eaa1bfc32d81450bb230b446d88ed11ea2a7439b8b57109e196463e8759171630ac69d8c3913d2215c5a78d0d145e0dfc6a187d917722bbc34c804e82f7244c48883d109ce001448581d503a625744878499017e1da40d3888f137629c43ec8bb915de122c34c804f080614c20a9c5d703862c6c642828d15fd051e54e89b8825b181430386de82370e043c6411194122982085cd4310e504262f08a590aa619444d44101921614a463040f982d205ac3c740ed8b8a1b0a06fc72d0e66248206cc17b0c4d033e3ec89cc816f04041be862a814f223c3b4857c814706440c9842e8143215417440918afe095a014c8ed06650016002800112062542013cc7d175100164888001000a009c12186ac804f02844888001004e139c48185dd103e00a418c80b712060004050802706f624144888319005200141f083df0742029c04888110e5e1a7c2e180010d52028c34640b786da1f9a014c0011206177448880a1004e139c002883906f624144878769063200a405b89030bba036205bc0b3127602dc273810d0c962d8205bca3702121ed43d88adf0866020444680b516c21af41ac805506a61b6460b8111125e0494449810a8053240c2ee80010142009c1bd8905122200144878769063220e407180290e5e16cc06c82d3016602dc273864b02a502de0728109101e1d92059c0b7120900160008903162e0dec482891100020284013890f01660012062c35300a6037a013c6ad018900161bd89051222243c05080010d3e239c48185dd103e1cbc2d983930db60b4c0768155078a12443b480350356183c12e800506a6020c07c837b120a1774096869f0142244400080c5019e10540a38026819f031420a80ce81db240c39780010bba16cc16980a111ce1a7c36d839315ea207c1bd890512221da433780c5025a0c6408d81e10c1e09740fb808301f20e3c3da87b10866177c04880ed074204220fbc0a100021d441bd89050bba04b406c83970ed216cc40f88e7122224741a98035136e048c25080470092060441582cf191e1ed43e940278212009c07641e18002028c12f415784ea09520a7c4991579046e48882710235051e000868881430dec48289110002244c48185dd03ee20e41e783d112f60f541e987b30d5a22dc45f8147118a142409b890f093210c43b48b17055a276413e8a6f021a0e6c0a78353123a028409183fb045a055c23181e113760b9c2c541f7921e1f5c0fb439b92ce14dc04841f792060dec488890f0ed200043d98a6f122612642ee8147072e1ff20a3c6ad11c21cbc2d98a9b173a1b6c41a88370d8a1b040a3867903ed0e5e2ee8905122204b406c8cbe84b309646164091810602445524327801a0c9c31b438f88ca287a17ec2a905f90cde19b861f0a8d0de61bc84d88703279437f434387620d0a1bdccb51205073e11089e5039d0c4e47c8312866727d419943798bf20cf647c82d90bfa346219acd0d05ad061e5e1845303fe061a199c8f517160aa461582fd89b234ec17e432391ea30ac189c2a91a76134417ec873051d0ba665384fc85cb216c69c42df89fe23da16ec4ff1a510b6658288f685af2c1469442d5992e32b2164cc9511d50af642088c88017002c46442b18dca2322157c84111650aa66b788fc853b35bc44a428f9ade1f6a146c0850b2109fe1f5849315762c9c391855f16c61e4c5d38c1d178632546558b8b160a349c5bb8c0d185a31046198c7d1922329c5a68d0d1a4634f43ad8b47001622cc46787250cb6236447688f90bf212f42f98d9a802315dc008416d82da28b2093c675024d02d64b180b4833b0674489402d805a241a12fc5c50d1d0956272834c81a31e144854035806a0342121c3d90835090618e87c680cf145c0334171856e05c211ec23505f9056614e83d6807b05643ce400d801a00f20e0c1c109a508de312890e846b1e3441f414f920a))) (q (q (ReplayFast.packedGroup 6 0x2e2c0278d2f1a62113404840c98e2604a429840bb800a242c001890f09320a1c06480bb122103d63d58b6f10ae27a4510884e817713ec482823b02a232fc27380bb017e1a64135853081932444002890b01ea14a400189050cfe092c35280c881eb00144858003120a19fc125890f047608bc35381d303aa044448880c9921e0a1c24c8005121613ec01083190006241411d8151120632fc27388df017e03f42a8818b14d21eec0848a650fcd02fe0978443087500863b4891300420f444884021800a242c07a8529122613ec18c8003120a0544481890f0c76126414380bf0ec212c409082110bc21a6459f80210191048607a84b11226243c24c8761017e13ec1f68005121625740018905047605441198189122203e665f87150a6103d648984fb063200144858003120a054407c80f5121e18ec48880cf03aa246207cc4cd07d20f9c63140f5922603e40028003120a243c31d80f51846242c48984990ec202fc27d83ed050e2e6c0a38b0b153a088444d823b0d6616645d3831918ea054448181d50df612dc0888c2d0bb2048410585e10d322c4401080c8824331d40028b9b028e000c5858905153a0884485823b0d66253c44d8599174e308c392865b06de32cc5ac81391a861a943d58b6f1a36244c0a88a1d1206154c2b38b1f191231944fa8b571716213c5148c7d1922244468285fd009d03e61a089108193101454180c906a503d648581510022056400680a50455035e18c8905047605441d78283058611dc37b404f985634ec43988db169e23b468682df1a461952001c003009e20ca065c0a9056e2e2205bc3e30b322e9c11b8c8116c62c7c35d406d814e2d8a021c72d0e7100ce211827e800700144858319000600cc12581cd0a0201ec2628b1302ce2d7c4884033922200145cd8147009e242c4878b1f00061314266888f06321da407c8b13153a1aec44d8599174e253c35284bf1476240c4c38bdf070e04f425a86a10f562dbc41c836f18ea0f441ec83e107be1d1c68c8d4311e6038c1938c63187200c45338a6f184601b45848b590cb634144618a1f18ca2d8c315810300862d5c64088db109e209401940a7953a1aea021c74718ea307411b8bc3190207fc26e86ff16b22d8a018cc3911a61fec0ff8ba709ba166437f889a80072444002890b000607345fa804f105200c400180051216073414885290a2a147c02784a1000a242c0e68bf5121e0c6427387471052092c481888f0ed226f407c86750cda15cc1778a6f0fd6287c30588050c820214336867505de0e1c3b48897113220a43528bd513ee060c57488c30ab61c5c39683370d2e1d14369821506a900c64d3876880072444002890b121e240c027813d0632139c3a386a511be20a40a38b6f0f560af4350836f18ea2e6c4478769070e03e458f80b7000a242c027888f121e1da407c8387120604f435288df10521a8418c84a1112e000c29385290a3e145425d80a711e619d446087eb118620144fb80df130a1b742da85ad0b66211c57d834d0e8617bc0dd87770efa31c413284290b0d000e02786a11052243c002890b111e1da42508003112e03e41c38903027a139c35288df0632010c40b806710de035c002890b00ce2ee4250876901f2139c35288df0632240c0e981d50982129434c87d901960d6402a817100622724234899b05de048206bc4df12322c4c27b84bf02ae035c3dd874511821fac63888c3100a10a42c7892113ee252a06bc04f0d4a237c32780051216223c3b480f9070e240c09e86a114b203dc4fb89850dba16b41a68627024e0994302881303761fd412088a507e5010e02786a11052243c002890b111e1da42508003184630e444b8b1f01f20e1c481813d0d4a237c18c8d43137a23cc33a8a6f1182287c4618d050c56010c63a8005028e2dbc3d582bd173620f418c84e70e8e035c37f889b0b322e9c392865b12161a941b78903015a0ca453082b5139208ac5ac84a5044624dc5848b6309be08a41178d1909ee320454e8987047e0c2c2ec8c2d18ca111446d8c4116ae30cc427803280871fac402875d13ee037c4c286dd0b5a211c1a685ef18e210a402140b7910a220c33a8527102e019c17789c5104e32cc53788c11a0a2a246118a1f1186046c41e80d7113616645d387250cb630e460e80b7000a242c29388270922019c5dc80f909ce1a9446f83191206074c0ea84c1094a1a643ec80cb00aa05c401889c908d204844b440b78682137c48c8b131a3213dc07a84bf048e0c2c05b8c89130e2a745e188d913ea01b439b88ed17162e8c47a8c2b190234ec6168c41186631f46488b4f1a1a348c69b875b0bf213442fa885910aa27a44278b5916ad04860c580490dee0ddc0cc8275097e1e1c4c386848087163c4a5403398fa27a43ac88570a1a135c61582d91a760dfc69b8d231a1a0ba442a84d519120ab45444003800a242c02780f90d4a237c18c890302420d0c317803302a6021400189190596060c28f851511e627ac0218745132e31c207dc35105e501b6273831902f5010e2738319000a242c01983b104e6014c17f80430a1606ec01a806d091203ec37b417b9a5e34c4222865d08a2005c50f856b0a62204c3c1415789420c6427387471206001448583750b4e1b9c5138987170a04e44d781a3043a01540dd8353127600540d981b104d6) (ReplayFast.packedGroup 6 0x234c32d8101106a20dc682878d113616645d38c1d1786236c47688f5120600a464489f5171630ac69d829d09b20a3c3ad8a2f1a1a2d3c6488c7d186631046168c8116b22d8a080c913093228d40ba8abb0fae1eac5b782bd000a2e6c41e88d30cb60dbc00185fd1a3632cc0518c891a0a236447688f50f1a226c2cc8ba7183a2f0c4fa8b8b185634ec14e84d9051e1d6c5178d0d169e324463e8c3304b2310207ec913093228d4143852d01f2240c57c8835106e014c1718a5907120bb207cc15900061a9448980051216271c03783ed0266008a06bcbe3058d02e66868d3b145e0a743ad828f09b1009e0018027017220a448685568173000c013890f0f421a944898499146a0a1c1de88c7120a035c44787a70ed228541f684390266338c2ca82ed06e20cb449e8a830aca0c444da4027800a242c0568037120a243c01387d700f6280405c8110804f001448783a101ae02ec63a8c2316122aec5cd8b6f0f560af441e80271052244c68d8d05093228d40ba8c39040e196c02583910129012e4898499146a0a1c1de83a10176012c33e869d06a6237402a802b04e202040da4095963e17f400186a50f562dbc002890b102e350c1b78c7516122aec4828b9b16b202541f186ff0b322d8c5d38c810bb230b446d8c41186631f43ac84d7062630ac286885713d2213c3918b56804f035c611800517362c2455d8b6f0f560af441e80031216243c40b8d4307420c543b480bb06de31d448280a3137a269c6448b1f0cea19b4250863905de28d40ba80a7113616645d387250cb6236461c8b59004d025e3d58b6f18462d8c6408c2d0bb2236c5ab884f145231f43ac8b8b0a3223d415484d9051e21cc69d8d05185502561d080bb012e0254081860911ba1b9c27688ae8147238405140e58cda23ca06bc0051216000c07288291226035c463890f077a003414f8287093228d435287a101f2000c35285e30a122e7a07ccbf101ea136c3d38a1481eb244c1978471142a081206bc0e510520e8c05d890f077a0a7c06b40e5920a000c48780e50d4a155a072c29f000a242c1de83a3000602ec40b80d70c7219d43b8888f0f1d035e4898287093228d45f8844104d9009e63a800517360f8c2cc8ba7183a2f0c48985fd1a36000c352836f117e271c4a688e11a0a07f464486ff13ea2d8c26b8c8111ea30b41548c4109b230cc013828e8193343416e8a3910e60a3c1bc40bb862a287a05cc90b03922fda051c7b3117d01be040812a80b709cc488403d8f6620a43e44037800a242c0b3816302d605a44828003111e1da44de887d0f1e24442508913146a243c14386a5006e231c3d388070f42285451580a305d60bb44b7890317ca0be423884db07de0c1c66a4037920a223c002890b02d61da40b4878f121e21f42508911146a244c4de8037161200f402d4063824e1814303829480b732cc61c800512160dbc63a87d7122605a400189110bfa346c68288370ed2350c55d8b9b0f1a226c4a78599174e1fec32d89030052322446c88ed11ea0aa426c828f10e634ec6158b8b13ea08dc6408b5916c500f60b3816304120a1c18f83bd07422acc50f80810172237402982ed00ba018418880628053296459f402191b200a200cc50d09ae0c8a008c28f09b1000e488801100060f44489883280071da4002890b000614a40088903100e1fac3d34003922200440028003120a242c11d86b3120605443d38be5015a154c352832b1066244c08084c1197e243c5e283bd041e04e42b3817c80231da400880051216006405480a516c2244200cc0051216008400884af0a2a147c4878003120a05444e480d712220c64482823b02a200f437b80b307f60062010c011000a242c01080a501522d844884021800a000c482890b0476243c0088151139219fc117824f03aa12cc06b8911063224140e8803d16c21bdc01d83fb07fe05e200cc3ff03b22b0c5b040119222004425d84b1000a242c29485150a3e0c640018905047605444818cbf00b6243c00c803d02ee0dac37b826b0042178434c8b11002a047c07e89990126030c287840302f10086002890b0022147c28a8003120a054411d85270a5212c402d80210632243c01e801902ee1bdc13a836b1052038c25d89030cfe1a9425f824b027a237c05d85d70bb60324037856681932bec2da8109170a1eec3718a6703ae1faa05dc005121609d41b583190006241411d890301ca2c4457d85b5170a1bac4fb850f1116203c201840717a605e200cc90b0632241411d8151197e016c01e80c9139206a405d89b704d6030c00c869881930c643a3890502a208ec65f85150a3e1bdc53a83b304d605044cc860b00760054509403d997e0c64482848908ea06b435e80f9136e266429884a90092204c13a830f0b9d0046002890b0006004401e891101520c64482823b02a2139c10d826b017500f60028003120a242c0a884c11626004425689110632241411d8151197e02ec1358699002a00f44cc8189018626da05dccbf06320324482409186ea289c48e8212802324440108903000a242c0018905047608bc35386b302a2154c4c38a3b17be243c63a8b9b028e2c2c54e8221113616645d3894f0df61c9c32d836f03aa074c0088c230bb230b40888cb316b219fc12789c90176346418c8a1d019e350c6828c39188230cc63e875901ea)) (q (ReplayFast.packedGroup 6 0xa1c24c850914aa2f141b48133025e0ce41a980810082014c03080f28097012c41c8995117a22fc1b880810a861eec4f580b280c3018404f404b9226126451a804a813b243c00f89130d4a001448588e1013a02ec41c8835106e012c3b480291205012e48982870096031c16d80cb80a62be2063c91112260c7c08683a109320014485823b02a2027c06381ab00820c24186806116ea020419c8133023e10d40d28b21087e11ec4ee40c79222244c34e83530e9a10d408a898102660c742a740bb893205440a686eb120616cc5c28740813b000c051406b80d608ca04ac9dd0c0501be3f1820880db0b64063406595762d641f1405b87ca2d645b1402199120dbc0104025953a2c2c1108b5916c5008e68d8913122234142fe8322803f0094011801f1072009e46386a511be116a012c023120a000c01287710c710096002890b00062414011890f004e01ec125801f1072223c538805b08be11744a08ccf013a24441ed80670f8a1a642b980cb0cbe038406d860b063a009202dc9bd0cea18e2018c0ad07420c5450084a2804f243c001801f1072008c46f88bf000a242c48287bd0f7627ac306881700c9008e48880030046007c41c86a50aad008e4878589004e32cc00f8913079e350c2fe8d1b1072000c0518c890046308c6828b1f16122aec5b787ab057a00145cd883d06de31d4001803116b20f8a018c599174e1fec32d88d911da23d415484d9051e21cc69d8c2b171627d45ac80368047000c00f883912260f4c1ea83cf121e2414002890b00460dc403787bb0ab626f2013c769121e162461c83a118ea0014485801f12260f541e98699079e243c68d883916122aec482800317362dbc3d586a5057a009c489801f120a000c0364027850e0ef405d831500b6009c61183710102223c4f5883d1a0a2a6453881db037e0da458f80310cb61eec0c689c70a862f1413a812f0e7623740ba8a2300a625e404a81fb0b49016e18a83a10176243c1de8913050e007c4bd83d307aa126441c800512160a7c011826d00b62fc4325812f00d22f12036c83911c2244445f83cf0f721edc4f54037800a2e6c2ec806d1901009e1ea8499132a28245ca401f9222007c4148027006e2414002890b121e035c3de87bb0ab6223c3b489eb110a0194125890300f6029c1ac805505de2f9c58140d78006007c41488df117d029e3dd87bd13c62bbc0c7813101b1019600188290f7a24143dd855b0ed2223c442889910c2202c1c386a511be1a8431c85490aca240c3138a5901ee037c2a2892113ee19cc36e869704c9018e18e83b100b6029c150846d00ca018a053c7bd0f76156c41489bc80cb0bfc0b0406390521a9446f863500c90096001882911be22fa00fc027003e1e9c4818be4803f243c3eb86a5004e241405383751206007c18e87bd0f76287c2ad83b110261da4012883711520fbc52c82c700c6189a012c027014e000c00f831d143e0ec4482888f18460eac1da88130f6632243dd87bd121e244c24c890306da0dd461c8c750fae1a946598b09004a142428180691276341413a85f70e7e15542918b1f02722f7c084858516622ccc0dc89e0804b244c14383ed14ca035a00fc0051216243c4898499146a029c481808318720dbc63a8b0915761f5c3d58b6f057a000c35285fd1a36009c65989051736007c41a88371a0a29640068c23111e0e1c3b48bdd0f9603dc588883d0fd629bc4108c89143e1e3418b889b0b322e9c3fd865b11b223b447a80250d3204cc1f68509142a230c5a28101163e0422012cb090f1a20841b6836f1226126451a82870fae00945848abb113616645d38c1d120a0e1c4478d050d4a244c2fe8d1b0a1228544618101178627d45c58c2b1a760a7426c828f0eb628bc6868b4f16b20894648402587da04cc10480550049007e002890b121e244c24c8a35014e007c481836d010630e41b78c7516122aec3eb87ab16de0af400186a5050e152c2fe8d1b004e32cc4828b9b014603e44e3894d1912308c1f684391a0a1da441e81330fd629bc4088aff157e0c5c18d820908061e3434c8055113616645d387fb183a196c46c88ed11ea040c21e80670fb209e4331844b0a4204fc1dd80ee8207350c1548b1f09b21c8c147818715c504064828c4f082e32bc3bd854501be0a9a006c0830d4a244c002890b001a0ec41268a1f142a081410440ef93fa23ba012c89f06ba009403980ee814f244c4878499146a00140138cb31a361f5c58481010f663224081836f18ea30e40ba8abb0f562dbc15e8b9b184620f4469865b11b204445848abb163e029a088c89b0b322e9c60e8bc313ea2e2c1b78003122617f468d80051736341447688f5185634ec14e84d9051e1d6c5178d0d169e324463e8c33188230b46408b5916c5042648985fd1a360dbc55d87ab16de0af40028b9b107a234c32d88d911da23d400186ff113616645d38c1d178627d45c58c2b1a760a7426c828f0eb628bc6868b4f192231f46198c41185a32045ac8b62820705d461c836f18ea126414385fd16122aec0018005173613e429688d316b22a7457c865b07c6088417188d90b322d8c1508ba71902350c11b89f51716146447a82a909b20a3c4398d3b1a0a30aa080c913093228d40ba8c3906de31d455d87d70f562dbc15e85fd1a36000c6598005173603f46118769107a) (ReplayFast.packedGroup 6 0x27ac0a08a25008e01241bb81230d7a060423a847b148a2f4c51f827512060d2c1b5836713ba09840488354803716640068ba711a6307432d8bc3004234640a6874110961bac56d400d989a313c0f681ff082e1e5406f8c70800f24444878003000e1e84352800d0aae20d441b890305f2296449e8bab019a2f641ac80051216244c5e2812f10720a1c2df8837026612642388ce300ee1f042b28807013e041418388d6801b000c00386a50a122e7a005c31f06da0ce40448bb2800f2444002890b121e006c00e8903002e244c1438499003e08ec3b4800b107220d441b854b14b20104281802b1a8611bc0338007063a0bbc50f8359075615e45e4895f00e6022403a8aef023e26341238256800f0014485801f121e006c00b801d010623743b48003001620dc481883514b201040158d4300ce244c28180291912341414384991072152c65985fd16720dbc61c8c751a361a943d58b6f173628540068bdd0fea230c4628c231512208400386af16b20af454e83e3107a073c2cc88d316c62e9c32d8c8111b208dc61688ed13ea31045c58c33009730ac63e8d3b192230240364041800a242c481836d12260a1c5e28133006e0c7450f8a650af100ae002890b121e006c00e89030006002c41a80170106237441b8a59003e1da40148d0512260a1c24c88390a9632cc2fe8c3918ea346c3d58b6f04762e6c281802b063a287c1d883b5075615e46118bc912be01cc03a8a9d13720af441e804b165e0104185404b91a6196c0108bc3183a2e9c2cc8b5907c500ae00d8017003a020c46e890f003e00144818003001620d441b87690052341441c8cb3122617f461c8c751a361eac5b78a1d1736003461186af16b20af41f1883d0b322e9c3fd865b004208dc64087e116c5002e487801f00361da4002890b1206244c0058bb90096243c48982870932002c1e7854b000a242c033801f08de006c00b801d010623743b4890306da1a9411d81510a12140c4e38beb00d2039c3de87bb049a24ec57f8a1f04ea0eac5e4802b04ea244c1e7801f08de1da4002890b0476054444785e717a60bbc0c28555080e2622015c715136e08b4015843700762f4c0928aef027221b431f808912be0b1a025cbc5026600dc3f280890d71002e001801b0146243c4818913050e1a9402580030036028c487801f0ed20014485890306da244c14384990476152c03089130f562dbc58f800b1a86007c00d8017003a020c46e8769196617f41b78c751a36000c3528005143a2e6c4e38beb0f7a1eec12689eb18462c2c1f2883d1576226c2cc8ba70ff62d64391865b012d01865e285bf026610f401b831d143e0d944018093076a0eac1e08bc900822782025c017003a020c46e876906da0014485801f047605441e983d50d3200dc18e87bd0f76287c4f583b50756012c279850300d22f2449d83fb07fe08b2025c365100621ac2e380f100762652020c9dd04ad00de00b801d0106237453787eb143e2044037401b9222243c4898287187231d424c8d1b00061eac5b780051216007c11d8b9b0bfa02740258cb30ed2006c2848bc5026604bc01b8839106a20dc454820f1a0a240c5ee80fd00a6296461187890d5e0bac17682bd181e20f40528207153a1f645ac865b1a8602dc01040379226243c00d8509178a04bc0258cb3013a00dc4898509178a04bc0ba85fd187231d468d80030f562dbc0028b9b0882178c13683cf1846350c58f800b107a081c32d8c751a0a00845ac8bc30926018201bc35300a6244c487801b0a122f1409781330272007c0258769196617f41b78c751a36000c3528005121608ec0a88a1d17360d4c07f8903143601044478555163e00dc54e83d3079e26e434c8d4311e61bfc53787eb129e226c40882070b322a2460780e90cb62e9c39b866316b202042bb8096806f244c4878287003614242df843d0932152c5e2812f003e0d4c02080c50272000c35280051216054411d8a1b0aaa223c0258cb3013a17f463a8d1b143a2e6c58f8405153a27744dc80670dfe350c479894f113603e468282070b32308c5ac865b174e00dc0104061937e307200dc90f003e1da404e8913050e12643528005121608ec0a8801b00a6015434e8903005608240308839146a065c2a88af903160b6c17087bd17762974404869900d50186487801b00aa244c24c80530d3a00ac104801f0ed2000c35280051216054445e88bf0c6a1ef43dd851106a604bc51a8bc5077e2654279850313d6020405986bd0e82150c23a824714e9006e487801f12260a1c24c8005121605440568839146a152c030801b0bc61d3457c850309d60c0c1828bc913ba1992030c90f12260a1c24c80ad1072152c51a804b013a007c2fe8c751a360014485823b02a2000c5cd891d14360d4c07f89030082031405d846f00ce018420240bb923a054450e8d43106e20d452c8d050ed232cc61c8b1f006a2a742d689b907de156c37f85650792253c44d8605040e1664525865b174e2a2401087370c2208da056c90f003e1da448982870932000c3528005121608ec0a888bf0c6a1ef43dd8511123a02b40a78912815b286c1a989eb008211bc03383cf018a152c20280618932093c12389dd13c206f2025c90f003e244c00186a5000a242c11d8151015a0e84086898b062a1da40258315077a244c18f810d0742)))) (q (q (q (ReplayFast.packedGroup 6 0x210a036c88f0de501ae3b4888f0d6d009611b802480cf243c24c8055056a111a01fc151053e0154058803e80cb24042e2871b1241018e44780e5137901863cf81a280b717145ec404b8b8a011a024c5c50705007e293801e808f204416287690f0227aa00fc3d9104d004e0238013003d011e1de82a501d501061f182ae80570bfc0154025985a27d46208b8b18661a8c012403b8f4e2f7201bc275010a1f3c1a2403190be006a00ccc8918fa021c00c4017950e005c480402b808a067a00bc903153a005a012c8db169e23b40124029950e27fc480402789e2092200ccc9100310096686800e803f0a9409a401d922234142fe80b8803734ec0364017952e0a12007c2dd05be0bf2003c6150a7500164588bdc80072444003890f000620a42c44003800600143d388c711e100164878007000a20a42c44005921e001c002890b001e240c00f824b0476054403d808b002e08cc054801d063a1ae400d8a1f0a0a13d41d583b50186314a00ec007121e162400188df117d005e003800f121e007c002890b1206022c3b4824b02a2072401b831d0d72287c28284f503ca080a007c90f000e003c4148588801f005c487801f000a242c003824b0476054400780a9014a17844818b11003a006c1d38cbf063a178450d855104f609c428887dd0b2613a42758653078216ec5e48813136e02f41a4401d800e243c001858911be22fa00dc7bb0f7a1da444789eb0ab6029c442400f921e007c3b480051216001c125823b02a2000c352865f046607240e58589007a0074012831d0f7a1eec4f58749197e286c2a8827b0a221f7400d859306be13a427583c103c6003a012c90f003e00144858003000e08ec0a8824b04662bdc2c4401d97721f9200dc79700d2144200bc0051216001c125801f047605444a2890f021a281c14083bd0006005c018803d197e0e9c2644017800e162448740079222000c00388df10521a94002890b003e08ec01388bd117e2ec427687bb0ed200ac00d808306da287c57f893b04ea09ac020801701861a641b9811f158e05e44488cb71119005e0018007121e007c4148027005200ac00d80830d4a237c5d888bd09da0db457f893b04ea010458588c3118a00144858903001a04f450f83b507560dd4611803d19121da4659836f1a0a31d411d81511736005c68c801d009206a4012804700ca16645d38cb3184600145cd87ab16de2c2c55d82bd107a1c9432d88d911da000c02d8c81185a17644fa8b8b185634ec036803b1a4500960d4800517361eac5b78b0b15760af441e8a1d0006242c5028a9d049e00945ac866716ee320458f83e3119a30b46328ba711aa045c5ab872519760b244fa884f11da2e2c32c804a8093007c237890f0922000c0038829004e00a4015801b01061a9446f8bb1117a13b41b68aff127609d402080051216240c09e8769117e1eec3de88c5047605444db822d009230445e98125083e21b40e08ac714b20b1c4ce82650259007600b8d190056308c0028b9b0f562dbc0018007121e007c41480270052006c04186a511be2ec445e84ed06da2bfc49d827500822c2c55d82bd107a230c462890b1206003409e8a1f076a0eac1ba8769007a32cc6828c75047605446a183e5113616645d387250cb601840d4801d008e00845e18c39183900760028b9b0f562dbc5858abb057a20f4392865b0006242c502824f004a199c640801c80c3000c0038829004e31d40158c23000a2e6c3d58b6f003e00a400d80830d4a237c5d888bd09da0db457f893b04ea01045858abb057a20f41f2889b0b322e9c392865b1a8600f46598d051216054438a8d2f0042176402d8c80808f09d4697865d0cce100c20383c1029605e40b28361083e10742da872d0db500762ec8020802f000c003890f003e20a401380290056006c04186a511be2ec445e84ed06da2bfc49d8275008209ac50f83b5075600144858903117e1eec3de803d118a054424c8287008e0f3c00b81a9035a00745028521179213cc049816c808f17f40158c23000a2e6c3d58b6f0006001c00f8829004e00a400d80830d4a237c5d888bd09da0db457f893b04ea01045858abb057a20f446188c51206003401e8c8919660dbc6828c75143a350c58f83e5113616645d387250cb623644768a9d18ca2e8c6408c2d0bb227d45c582d90552136414788731a760b5c01dcd0d169e324463e8c331872310200ec24f13ba06245184017850e04f41b6801d002e1da4485823b136e00ec6088bd3083e060408f8339011201f4435895f08560b1c0d18651041a2642020c88f0bce18e200dc02b1846007c00180071052009c0148769007a32cc35288df176222f427687471a0a23144618c750f562dbc002890b047605445cd891d0036243c00f8003000e20a4014876911be22fc3dd87bd0d4a22f446288c3000a242c0a886a1111e27ac2ad849110162214481889914b203dc31389f701be099436e401b961632fc5128abb14fe048c0bf82bd0302350c41e888318720f94250889b0036240a015c90f003e000c0038829004e1da446f88bf0f761ef43528bb1117a13b43a38005121608ec0a88047076209340a0808100c627ac4b983590c7100a600186a5000e20a446f8bb1004e22f42768747121e007c45f8005121608ec0a883a1102e1fc450f89470f7a1eec3f487ef0fe6) (ReplayFast.packedGroup 6 0xa45d18c81120600cc2f48c750bb232241b789f5000a24440058b6f0f560af441e8725185a23540b9808d00d619644278b5916ad017648085c50d2a20443b48082806700144888b9b150e1abc4838b1f0236226c2cc8ba7143a00a45d18c8118462dbc3d582bd107a1c9461688d502e60234005890112062a5c54e8b0b16a628a4043805d00d6341446f8c7518fa01f428c8c8919220dbc2e2869512161a9440880dd14f204f4461800d006234640198c2b08de241c50e890b02a22c7c3d58b6f173609bc048801b1a462d640398d0c806732cc6028c391a1a2d64019403186de31d46448c230bfa262c6598c05187234344f482dd10aa2164018406b98ea31f403e8519121632244898d1b131632cc6028c670039002e5cd8c2316de1abc3d582bd107a241c58f811b113616645d38725143a00a45d18c81185a23540b989011206171434a8005102224446a1876900ee01ac2f480831a0a31d41bb80890bb2244c050828709322054659806700160c1c065809e80ef001448080dd0ed2350c5cd8a870d5e241c58f811b113616645d38a1d00522e8c6408c2316de1eac15e883d0e4a30b446a8173011a240c2e28695152e2a743528c89102224445858b531452021c02e8c7506de31f4648807d0a3201dc53c882911be04f468288c301c622fc52887bb0f7a12042b1834d0ca2289c32e82d90552136414788731a760b5c68682e910aa2d644a4407786de31d45858d430f562dbc6448b9b1846244c68d85fd11ea0aa426c828f10e634ec63382e910aa2d644a4405d9216054435287a7118e155c419805b173e29042d58839122614241ac8419050e12641f6896b01ea251403b8621031206544db805d013d029e63a8bc301410296159890b13e22aac4e640a19226346c2fe8020805f0c543e2890702d2092c480849110222bbc1378a490262046408e8085005e102c2068c2880e301c41b1401d9226346c2fe88f5003902764808a970f562dbc6448c23150e30140d085e916162522003c0071201018648381370a0e018204dc89d03de07cc0a881a2812f264c36640078b3a001a049c24f1245020e480856d0e3a1924041409192022cd42ce80908117022c63a40379202295c01b8a4881232404697800907e20fdc06a408b8bd22c2a002c005121d022635288df078e28ea00ac0150aa101f6644836f0d9d01e62e28902800b2404002890900f2173403e809b16e501f6000890680f300143d3890b1212231c5ea8913122201e4032890080f32f64294834080cb171448140518002241a002c00500a2238c488405192060144480890700ca242c002852712221da43c08d0512121a9458f8811196617145888a4b0fd60b1464488ad0682244c044890917362a1c357811b12022a5c54e802911f6320448585270682346448985c50d2a1da4408807d143a30e46118c2d18820dbc4808a97121605a45cd87ab16de31d454382450e3a05fc1188b0b097e01e43278c05195e34345ac803280fb02ac32e807d16162dc4583855b0b81022648089050e3a2dc41458a43024d0206482855b0c2d01f61b78c7518462e6c54386af0236226c19d8ba712022a5c54e802911f632042ec89f5171630ac69d8a1d16de1eac15e883d0e4a196c46c88ed11f230e46168c4100f230146868d231a6e1d6c2fc84d90bea216442a8b59002d0196484890100a2241c344800080a3240c4848901000a17142928811120e0c843b48051082a2442028c9050e3a15b444786491222185c3268683068221d443782ab05261d4a016c4330401001601689051202001448486a512020374016890500fa242c29489110682244c41489030ed2018c2e2813d01c6299c4ec88c300c90016002804b1205013e48085970b5100163b48004805b020403e890b12122444044804f1206241c2c487691052240412581510a0220442e387eb0b8a1d3c0d580b5005a206c0d1813900a20a240f88c06809f242c48381511736240c01ac90101ba31d46118a870d5e241c58f811b11360abc41e833b174e1c9432d8769102232cc6828911143a0dbc6448d430b8e1fac07685c5164a012c4568c39103a208434a8b0b0e462e8c6408c2d0bb231044fa8b8b009e2444273890706321b2c27d828709320f440be8aa9123a02fc3a685b500a600d2027c9131a322a7403c8c7d1922013c59a8c6905990226488807d1216241c0a885290af6022c040836f191231d403e8b9b18461abc4838b1f0236226c157883d143a242c0a8802917461e4c5d387250cb62364294891109ce14fc4898829120615ec6828d431212240464086a511be30b42ec89f509ae20443b485c50d2a022438e8063160e19245fe860118e1022648489031202171434a88110f562dbc48585291222139c29f8d191a0a0dbc5cd8c7518462c2c5408a2918fa32442868c2b11f202245b78b0b0a522444273853f1226237c35287ab1a32240c682836f18ea02bc058872116c20fd409c8a27166a34ec1bf8d371a463434174885516b2005a044c66901562d6459a80171a760222045c5130b45022642a837f05d22f82041c3550b3a1632040c90112060ab203ec90900fa0004483407d9202242403e89010cee19e412f890280fb0804481407b86de1d6203ac36f11b501ce00b80a0804f31f464882d50a1a146442a82e9004d01be5438a9d0052)) (q (ReplayFast.packedGroup 6 0x20444818b19005a076c58c85d1005a06fc4d5400f9206003c1568900801f308c0078005120e2a1c3578b1f023605146168909121607343d58b9b16de2d6402d884f145224044818a97153a0c641b78c8918ea010441e83e30b322e9c392865b0bb201d400e8d43096e1da440885c50046242c4838151003a242448080dd001e00145cd81cd150e1abc5ac83e30b322e9c6118c75163e046c0a285d900c6010441e87250cb601d461687ab16de016c4278a2918fa01f428c8c891922240c54b8a9d06de350c40885c5004e242400e890702a200140e680190069009e4898d19011204f402e8b0b129221541748c6711f224440048d3b06fe34dc6918d051a19008e34a890516121c7401b808305160db43498089187231b41428d1b004d00661438499099a130418c81d313b6297c26d8369122200bc05f84a50e421daa007c00f00e62422007c9010086241c4858005001e24442c4895b02a2007400c831500d900660108908802f1da4028400f801e24041568902801f24044088b9b120e2a1c3578b1f0236226c19d8ba7184631d4484890112062a5c0148a9d11f6320461688d5055e20f4392865b19120dbc46c87ab16de3414488801d1a86003c0fa81f901122cd468d80190cb2213c5ac805a801f31d45cd8c23150e1abc4838b1f0236226c157883d06762e9c392865b19120dbc46c8d05121224044818a9700522a7447d8c810bb2018c26b8c2d0f562dbc50e890b02a2244400e80dd1a862d6402d884f0b8a01745148b0b18fa005c03e8c9110aa008c174813d1a1a00240074061863e0182036c1e703d207ac4bf8afa803b2404484801d12161c3c00286a70ba2150438040699212240419f89050e3a172c040402f864a2f0200ec01d122200bc482800512ba074c0ea87d9177205bc484890107b211a457784e706322044483849101261da402a846708d601a401b890280d3241c1b3836b03760252017c00503aa074c4ae83d9019e241a00ec02f003a2424480876900a31ecc5ee80a280630144485401d92220074017890112062ee44088909000a241c24880011216256c0e481cb140e2acc3ec8055160606640f281e30536154457d831d0ebd007601789111a0a24044818c390b8a2a5c54e836f191220446598c75121200143538c23150e1abc4838b1f0002073c014890b173601cc44d833b129e23ec0af8ba719021c9461685d90cb6310403188d91716135c0348c8906de31d4484890700022e6c54386af153a24044818a97039e253c611889b06762e9c392865b11b200bc4888d05163e00a447d8c810bb2018c26b8cb3171630b4039846f12161eac5b783cf0d022d6402d884f145202740188d0d195e0b74044801c80d3244c68c88290112237c61586570a9223140068c33180a3434691813d00ba002400d406399120dbc4fa402f80c600bc48140639212018c000890680c7242c4888bb9000a241c248816900c6281c4ad80b102e201540cc840f03ca041a031c91100c6244c4148909000a240457b87bb0f7a1fcc03480051216241c295891100c6244c159816910522bdc3f98b1f1a322e6c68289cd143a0dbc6448c7518462a1c357811b11360abc41e833b174e1c9432d88d912121eac5b7890101ba1da44088903153a00a454b8695027a022447d8083012232045858c2d0bb22a044fa865909ae31f403e8c911856006c6918d0d05d221545ac801680d3241438e808080c7242c4c58073121101864ad86ed140d016e58f89071202240c54b806e801732243d1400592020014005890900b60004483405b9206080415c86770cf2167a005c00b1211010e1568902805f2404156400b8016240415689028017002c487400992020024240856900b5002e480800500862044482871d0ada013c488800b00c2240c2e28b0d00c62924042802f058a0202017c9070bd22ee44858bb70a560574058802e80c724141c3806d067e20a4447889711e602a2030c589120d016e48084810ae22cd4227859d0356316429e40439202240c4838005013e018400589110042258c485824b074e154440887691052171c02d80c10d92309413d8353127e258c485890704960e9c2a8849117721a940cd81f303be026c034805502b601fc1a3813b16fa145c0a48a928043240440889030b8a0b1454b8a9d19662e6c4858c23150e1abc6a180470ed220a42e3805b01ee1b0c58583e5120e2c7c3f587810c1a038c63a8821046a226c1258a1d063a1e4c157847f119e2e9c2ec87250cb6241c414890101ba171434a86a513ee129c4eb8d050e32010c00381af166a068c04d802103e210b41ad40619222002c48380a50d5e2c7c08d889b17362d643ea8c230d8e2e9c3928b631216092c0a88945048a001404f8829143a240403c8c8911be20cc68288bf18ea0dbc030865b11b234640318b0b0e46094461685d913ea135c03b40a9857e22fa03bca871202240c54e8a970d2a001c59a88f51a86018c1548b0b09b219841478a2900ed0296485852b0149027e0058911011b1624483407798fa21cc03e89e68017243c002800b00e7240c035c901120a1714586861b0c3220442b6871d009e0e1c447805d0102191c41a87bb052e22fc34885b6808f20a402340338f4e231c41488b88017240c019800b01120172005cb9b0d5e241c58f811b113616645d38c23143a) (ReplayFast.packedGroup 6 0x2a744808903152e007444d82af027a17145cd890b000a24145858025174e13844838b1f02a2287423f872719b6243c180881100122d6433080351786018c61c84d71682050c648807d002201045a782e91a3232cc42a80670026003a00bc8110901005600380171216005429489011206171402340179216244400a85291202240c2e28905098a1a940038829000a11f42738273027a104c09280dd0ed2204407b80e30fee27dc4528020802b24044818007002e1a844888005121e242c414883308aa2eac48389a70942006402884e7053e2bac20482e30029006600380171202240c414804a802f001c4148905120e28744858151163e240c48789110072346400283af1616139c3d58b9b000e20cc00c84c10a0213dc277885316de0bec5408c75000a0c044808903152e2a7454386af003a226c5858025174e241450e847f006a2f0c03182af09c21c9c1b78c8919b630e45a08143192201f428c8049196600a45ac8016803324044818a97153a2a1c357801d11362c2c01282af17362e9c2708905120e287458f847f0e4e0dbc6448007106631d466d890b02a2243c48880391a320014180813d0b8a011465980191a0a018c4768b8b185630e4013890b120a241c481815104961d24015402796de2a045a0814319222d3c50c802701ba20440048d3680930a7c1de80fb0811011614f803f001a00ba01cc00500a22404485805704460a1c3b48907093201543838a4a805724044088769018201e4482800508fa00e401580ed0b8e043c36482bb016a011440d804880570e7402c802b020d0126122805f097218742f6402f80a20c64294808f12361c82014cd05005d004601483351a320cf42fe8010806f346401b85fd003500a663388f9005213641478b29009101461ef833104d1010661582d9002300a40208010805f0dbc5a78a19191231d4005823710aa0b940318c831856009e47c8049004d001e0038319122613ec017805b00a2240448185c5000a241c487849904ce0a1c48884e704e60f4410d896b054601543b4870715ce1fe440982e31802044a017c02f12062404156402f80a224044898911000e131c26284bb12060014483890f093225ac14380ed0ca61c1c0be80530339009e017802709b1016e4808903113a2422028c005000e243c02d852900a2241a02dc90312022274484405784ce14a404780b10445014648982670c762baa027cd3d0539012669e810a808734f43ad40419a76042a01dcd0f1a4500de686885e806b30bc46a402f9a862d42014cd430551009e6a1887e804b08d43c9402387521e92010c0970da1005e4808a97150e005a003c9011206001c156401d839e241a00ccc39046d001e003890700022422003c0071211005e61c88a6800f001c487400f96de1eac45340078d4a00141808b9b150e1abc4838b1f0236226c1578913153a00a44808903152e23ec3c98ba7084a1fec61c89110b1232046498cbb1a0a001c6a1800f000a0c0454386af120e2c7c08d889b055e244c54e80291202240c54b88fb0f262e9c21287fb187224442c48c81192632ec644836f11b21eac5b785fd1a0a346c50e8b5916ae213c4128c2f010e135c47a82a909b20a3c4398d3b185601f464c8c7d0116109a007c905067e003c480871d0ada0014481810500ae20442e289cb0dea292402783ef0dfa1272007c5e91966029a003c913000a241c4818499050e242c48082a112220f3c10f8a350b8e089c408876905ea0db43f5827301820b040388348800b243c002800f000e2544481400f921200140008906801b0c640ea84a516c20a044984005800a001c480806517b1001600380051226242441940059202001448480071222003448589db0982133c419800f0092240a007c90707a225ac24c81a7077a0a1c14c400d800e242400286a71202003c4848901000e24440068004801f155c3b4803a801b1e841de88c7120e1a9c2ab8a790f4e20e441a88371226172c24c8287142a211451a842f08720264671889f0b2a0e2c65840078032003c002890b12ba007448489011206001c00b890b000a001c007801d001a2414440891300c2244200bc2f110221da42e28277058a01a4488802101190036480890b000a001c0078219041a010c1c6806c800f240c007800512162574484806b18ea2a1c3578907163e046c44d82af18462e6c41e890112062a5c54e802911f61e4c5d387250cb6242464085d9001e0014485895d003a037410c8d430d4e003448189010b8a001a006ccb3002e03b440889110b8a322461c882106de3414050882911be011c0048549001a0092003c907143a31d454386af163e046c44d82af18462e6c41e890112062a5c54e802911f61e4c5d387250cb6242464085d900ea30b43d58b6f001e0014485895d003a350c5ac806f109e28a463e807b12220ab40038c8900fa1c741b78c910a322c2c142885505d2341406440079212240c0038b9b150e1abc4838b1f0236226c4808a97153a00a447d8793174e308c63a8c810bb230b43d58b6f16b201bc4278a2918fa01ec157883d0e4a196c03a800f000a242c4ae801d01ba08641068d430d4e1da434a8911055a0e1459a807d0a32341416c82a909b20a3c4398d3b1856346468d84990e8229e409e8829080a2a8446180e30e15003e00780199202242448380010ed2))) (q (q (ReplayFast.packedGroup 4 0x307c11e8c75171a0dbc13984e10ff6336c483800109220b8c4148a1d173618d4073800d046e018c26b80190a4214ac28b8cb317162c7c3308b41028632445a7801308be002c069800f0aa2171c364824b03e613d4011834a80332404008890900621a94003890f11be24140198c7519120dbc54386af153a240c54b801d11362d6436389ad0f562c2c11e8b8d09c21fec66d8d051872241c0008b9b183e2874006823700c6135c00280090542244424882e31772057c2e2830104c60b4468c83dd15d632cc5c58c2b163e19845a0814319222d3c50c801b0d2a113a009c335006e004a00bc8c50e05004e01d88f9009e136414780431a0a0b92008c009120e2424000890b000a244400f890e80130024484400d8b7a2832004c009001a32d4481400d8012005c0108911120a243c01286770cf2240c58d8901120e1a7c003803d0ba2001444e8019009a004401f829f001a004c0174025920200243878ce7120500864808b190ede00b4481401984a616c200bc0090002241a00ac0171201004e4818357103e0774285401192020c8418e87be801300244818901055900260038903027a24042e2801510521a9446f84550cae22d446287bb001218e42ad8561092a129c00b4009802a001c4148657118a24444198c751a0a0dbc6448a870d5e) (ReplayFast.packedGroup 2 0x2e0048911000a243c00f89068003240c48480011202001c00884550d4a171441480170c7204f435086750a92158400a861b0c32129c4f6889712c1000600280091212001c008891108da341435287ab11be24040188a870d5e2a744818a97003a226c5ac86c7135a243c1508301187232244828b0b0066)) (q (ReplayFast.packedGroup 1 0x160048007120e0554002800105ee2442006c9010ba21c3c34f80d0800f241465a89028003000401e80068007000c483400b800e002c484803d0001) (ReplayFast.packedGroup 0 0x2424001890f0002002c48540018002002400285270019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808100800600000804000000000000000000000a000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808100800600000804000000000000000000000a000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808100800600000804000000000000000000000a000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 85, 87, 174, 183, 205, 206, 219, 228, 235, 243, 250] 0x40808100800600000804000000000000000000000a000000010000040000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
