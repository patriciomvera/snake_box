import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a859)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12222408809)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc4d82302)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x123896)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb4561234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0xeb5cf252)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822e45b839) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22e44c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762cc5583b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xdb5af24a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12c828)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc8589310)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x124898)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x85)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xeedd63aa)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x11518f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45a839) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x122894)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee3cc738e3)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc8250)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xdd5b3364)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc53837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19226444809) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4781f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc6d8623e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10f1ab) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12781e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x132834))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xd5da4246)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e470881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0xed5d3254)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722dc4c839) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xce595242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x110a1f)) (.fork (leaf 0x1e22c456891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xdc5b1360)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbf57723a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7506a)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x159eac292))) (.fork (.fork (leaf 0x13224444809) (leaf 0xf4de2258)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xca58d240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da394718a5)) (.fork (leaf 0x1722644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd95ab248)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x4f01e)) (.fork (leaf 0x1722d452895) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xf0dda256)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c336)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762d4598a3) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0xe95cb252)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdf5b724c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f23c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x17e2dc53897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x15623445883) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11f88e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xe0dba24c)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd4da2246)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb5563234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023fc60881)) (.fork (leaf 0x1762dc598a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x12a8a4)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc54839) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10a163) (leaf 0xcd593242)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x1822c456891) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xe65c5250)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb035e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x6a054)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xf3de0258)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3945686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120890)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0x10c16d) (leaf 0xd85a9248)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ba2744d895) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x148860))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x12b8a6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d454839) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd159b244)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x129822)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12689c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11e88c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109145) (leaf 0xba16c2a853)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238460881)) (.fork (leaf 0x1e62dc59893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x104a07) (leaf 0xee5d5254)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c48821) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xcf597242)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e22c456831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe75c7250)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc05792f0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19224444809) (leaf 0xf5de4258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63746d89b)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44e83d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe45c1380)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1762cc5589b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12581a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5702e)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822844e821) (leaf 0x140850))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd2d9e33a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xea5cd252)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdfdb824c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc3d802fe)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14620c11803)) (.fork (leaf 0x17e2dc53837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f80e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0xe05b9370)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd45a1246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb4d62234)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x2023fc70881)) (.fork (leaf 0x1e62d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x12a824)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x121892)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822fc5b89f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1622b454831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb024a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5d03a)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149862))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x12c8a8)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x120810)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45689d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1b23542c855)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x141852))) (.fork (.fork (leaf 0x10216d) (leaf 0xd7da8248)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1e62ec59893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12b826)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd0d9a244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0xe7dc838e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14a864))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xf7de825a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xc758723e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2c4568ab) (leaf 0x146685286))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12789e)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec5989b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c470881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x102a03) (leaf 0xeddd4254)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f636c6985b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1f22e45b839) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xced96242)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b448831) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xdcdb224a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbfd782ee)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x79072)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x15224444809) (leaf 0xf55e3258)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2d44e83d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd9dac248)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45a839) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd259d338)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0xe9dcc252)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x143856))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xdf5b736c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc357f2fc)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x19623445883) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10615f) (leaf 0xc658523e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xe0dba372)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb5d64234)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023f460881)) (.fork (leaf 0x1762dc59893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xecdd2254)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 6 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4c821) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10f1fb)) (.fork (leaf 0x1822c456831) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b124a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x72064)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x18628c41803) (leaf 0xf45e1258)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc9d8c240)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e639c71863)) (.fork (leaf 0x1422644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2d45683d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd8daa248)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd1d9c244)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb1d5c2b6)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2d459833) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1298a2)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f897) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2cc53837) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x13623445883) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc7d8830e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c145) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124818)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5)) (.fork (leaf 0x1e62dc59833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xee5d53a8)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f636c6589b)) (.fork (leaf 0x11018f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x122814)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c738c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xdd5b324a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2e45b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x15226444809) (leaf 0x12d82a)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x128820)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12589a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5a034)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x123816)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d88b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11a804)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0xeadce252)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdfdb836e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4581300)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x18620c21803)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x15623c45883) (leaf 0xfadee25c)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf861c882ba87bf07e44f143dd837a08aa1ecc9e10b9225ec302408d811a12344f043d78b920f2a100c20113c50f56428885913ca0dc416643d184620e3c3708772879f021423889e4879b27740a7836104f9020603f808112c627920dfc7eb037e1fc21e5c9e112fa18121e4c23f0b8215542a643b98ad208aa1d9c6eb0fd50ebe1008a3b03f90e9e4bc87990fd50e8648f8399831227721cbc62d071d0e563b78a9d0ee50e4e4a88aab12990e46449889504550e3e3bf877904610dce4f183bd036a07e21b8c28d0fd625e21b7c4190efe1d0a1b6c4eb13ad0d5e3fd835686c70b9c166829385260a5411443578ffe08c21aac4ef13ad020604085de86a7045c08c822c86a31e5c3cd822a869722444f3434785160a1c11440e180fe038219ac26305450a3e148828f04510cc67498ea2853b0a7466c432f853a335a196c29d19a90ca614e8cd2863b0a74668425384a62fb218dc25317d50c4e1298be88623094c5f3430f84a62f9212bc25717bd0c3612b8bdc8617095c5ed430784ae2f62182c25717ad096612c8bc0860709645df42fd84b22ef217cc25917750bd612c8bb885df002c5d842ed84822d62174c24116ad0b961208b5485b709045a942c984c22cda13cc279164d0b1e13c8b2484f709ec58c428584f62c5a12ecb09050a097457d42c5850a2bda161c9d108e50afe4ea842a8497273c1254049939e012215dc9790dda236a151c2df05990a8636b88ed0e090a7e08789d8853b33340008cce8537184c30a86170c3208c43c8879313ed09f60c389dc82a7274c0a8815284ef01fc03c4269965e2cc412fc46f13bd09665da823f176d095e5e98bd502a327740a8856b13c109565e18a2f1789094e5f0824317c5032625c80c913c503e65d08b9f16e628ac5ba400b80162e6c5c5400b853603e41208b5b05022d3413e8b3d04f22cb412b825504b2097c134825300163a8474f8abc8017002c565425384a62b62134c26915c5097e12f8af084b30964580425584aa2c4212bc277163d03e6120828104c209e413d8b6f16e22d745af8b5916922d2c59f8b39164e2c6407c825d04ae2be457d8af515d2027457340f996122c0c07c89d8853709041408261170a2e1c5b98b7505322dac5ac8b4b166e2cbc50a8b3085332dd45b98b5d14422d7a142c28515ca08cc573428584ae2ba2120cb4f04822d42140c26104fa2cea130c281050a098412e825716162c345828af915f62bd4574809b15cd0a1613d8b1a850309e4594427d84fa09ec13b8b1c84fb09e4595427b9626000c58a4279964208f4591427784aa0984587425584b2095457f425984be0964577425f84d2097c570426984d209dc74f8e9d157509de0058ac884d3094c56b426184aa097457e425584b20954576425984be096456f425f84be098474e8e9b157109860058ac684bf094c56a425d84aa095c575425584b2095456e425984b2097474d8e99156d09760058ac484b3094c569425784aa2b6c12b82591d2e3a54559425980162b0212bc253159d095612a82571d323a5c55a425780162b0a12acad104a7274c566400b939e2afa004c00914c6002a128c00914c2002a124c00914be002a123c00914ba002a122c00914aa002a003c0091482002a002c005140e001a121c005140a001a120c0051406001a001c0051402001a000c00113fe000a11fc00113fa000a11ec00113f6000a119c00113f2000a118c9d513a227ca116c9d3139e27c2115c9d113aa27ba114c9cf13a627b2112c00b139a0022111c00b1396002210dc00b1392002210ac00b138a0022109c00b13860022108c00b138200220fbc00b137e00220f9c9bb001507b64dc800a83d726dc00541e19366002a0eec9b1001507664d6800a83af26ac00541d5931a002a0e9c9210015074643e800a83971c0c00341c78dfe001a0e2c6fd000d070e37d8006837f1bd400341bd8d8a000a0dcc6bf0005069e35c800a83471adc00541a18d6a002a0cec57f000d05de2be800682bf15ec003415d8af2001a0acc577000d055e2b8800682ab15bc00341438ada001a0a0c54b000504ee2a380028273150c00141378a82000a09ac4a1000d04ce24f800682631274003412f8936001a096c499000d04ae24b800682531254003410d8922001a084c48f000d041e22a8002820b11440014103889e000a07fc44b000503ee224800281ef111400340ef8886001a06fc441000d037621f800681b710f400340cf8876001a05bc439000d02c621b8006814f10d400340a58866001a051c405000502861ff8002813f0ff4001409d87ee000a04dc3f50005026600383f30009025e00383f10009025600383ef0009024e00383ed0009024600383eb0009023e00383e9000901ee00183e7000101de00183e5000101d600183e3000101ce00183e1000101c600183df000101be00183dd000101b612b800480d30574002406782760002032c1390001018e09b800080c3029c002405f814a001202bc0a10009011603a8000806301cc000402f80e20002016c06f000100ae0368000805301a4002402780ce0012012c0650009008e0318004804300b4000401f8056000200ec0290001006e0028027000d00660028023000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cdc5a582ef16ba2e7c59f80eb13b10bbe5ac8b4716ae2db45c08b8b172d0b261648b6705de03e45be42e985de03e41748b811732002c5d944ff97de2fe212acc0d181613fc5fd825517f913fe13c8bcd061a0c6c181cbef17ed09e618184ff05ca2e6413c82e9170513fe5d782e517262e2a172c27916fe2df414c827b84ba2d8a13cc25d05922da212ec2e509fe140413c827b09fa0972280c269166913fe2638b4489fb2764581805d160913ee65f8007198113e667c800519f513de683870d1a1113d64ec8dc706023722279c9e71c72244c71b44ef93ce398c24d8e6089db3a0c1288e8485db3a2c0048e8c85d30b245b682ed098e0a045a442c985d213b413482c889db131c5a34269965e277c5988269079e275a275cceb0dde33b20edc1db13c113664ef896109a715842ef44cf93ba065c0288398898f2cfc0468b40898b2e7c5d0853b0a6a08c20c4cd371a96353469e8d3f1a62292c69441878e22210c208873e80d327740c380690311130e421841b0e1e1cfa260c6d50e8d12fe30b8615071d12e63c184b8897b119c2f444bb8bca277a25cc789046112b63d3846308b112ae0a8808d0c06076a254c9df12c61782253c4a10c5e0fc2252c7cb13c9128e2ee89de894318cc31b838e893f31d463b863b13bd12762cb89da893725bc4ef4499818e0bec167449789da275a0fcc9e303520f0c11081f8829b05340ed4495815e276202ec05d13b9124e190831f045112461a4834d13e9123e0fd8203147e19ea246c7cd13c9122e45489e688ab1fd422a87ea88ef14dc29c89f6869723bc47588e911da08c4298853313ed07a670d88f11c39044e4f48343148e0cf2087c9e3044e0eba080c34b08dd00de63a81e918ed00d66b287c11acd009629e853f13ed00862d485a513ed007e387822a803b007c00e80250042043c08940218466007c00e8025006a275c01b89db004204044ee89e9077611da244c68b0ce11216408880b04610da64ee83a106d2120e518818a88ff189c4fb447d91e623d44fb447793b204542268027047227844f1897b0d1617244d086750cee12bc2c1839107ee252222fcc29187d0086012801f003a043c0108112838715a40e1411382262762229c9e9062a0d7c23744438faa2792215c9e9062a10161b0846e87f31fd453b87f287d707ec4f14021806e276c010891113cd0086012801f003a043c4ee802113c6009a1eac9dd031e28cc1cc41c392f60e4401dc8df153a238a01cc13b07f1009e4ec82270229008622989e112fa172401a89d7006e276c34589dd021e00e4012803b0006008400e801f0466276408a8239044e110c4f48301080a10ac1b0836907aa009c37683eb0fea040c22f402793b200d44eb89dd004a0074087801f022a08e422989e10b9200dc4ed868b044e110c17d830113d200e4013803b00060084119800f03860d840c5833b02a20d2c4f383d70902121c1c782310dc211dc3ba41c392fa275c37683d509ce13940e184af08be1fd2215c03b006e00d44eb89db0d1627842e4897d080a27a44ee8039004e000c010801d0466003c0c5833b02a20d2c4f383d70902121c1c782310dae11dc3a1440593c2276c202842b0c1911de383822b08e7160c238c5570a99117e1f0856907ed0f56376897d08520f543da848708be1fd2237c33b13d1091e72582471c99117e22a839111c9115e51b81fa88ab04a40e54453821e009400e801f13ba1132228c9e3043e0fea227ce1b1c3a23e447d8230884b1bb44bc8424889b27641178114889704544ec4449929a2a4c4a94447859e2934165408d811a2762222cd611aed11066ea82451bad10fe736843e87971b6c4f341bf8c1e2782087c2330006007c00e8021006a009401b810113ba276c4eb89d9021e023450b8227047227844f185c90d1627a40df83cb13420eec33a8677095e160c2e4897d07ee0e444a443cb93c217241e541bf93ba276c4eb822713c61a2c11c8a1713c217240468441134219dc2c183f7037d11064ee8239142e0234220444393c612dc4cf8674879727841e5897d10c62a6c30582cb059e055c3da8a4d0fde0d5c4f24441837e1eac3da82ca87df0fbc73b443f87de39d221ec8eb11d227da21dc97712e627da21cc9dd06560c9c0c5443792f6159c46d44358ebe1d4c3a044338dba279a218c8dd156223821f5c12f07d510ae0af81590b250fae1f58230880b10144ed442192f21082214c85910860b32212c3f70fd50fae1f581c70e7904064f489d9011a0404013801d10e208cc21243eb825e0faa213c9dd06ce0e62212c9dd031e0e641b4815106c20aec1f08ab10f66108637687ea880f1cfc550873c87ff20344fb43ef9ce2092473941bf93c225f41f787f1037e0ffa202c14302aa164a201c5d30ba208aa1fbc7b307ed10063398a930cf10ffe1ff83cb0c16055c09a823087ff17342e5822a839f05440e783d687fb12c42734107820e08aa1fdc9e3035a0f7a1f6c84307d90fe609b859487ef1ec4115418f831e27721fac91113cd0fce098815904610fc63bd877d13ed0fbe37387ea87af0f5c4f041c382660e3c11881c30e790fb6428885913ca0a2416643eb838608c21f4c7f315521fb20e5c1cb0461078e63a81e318ed0f5637683d487cf1db4550876a87cb276c2c9874102be0e3a1f1c6db12be22a20fec1fd13c5) (ReplayFast.packedGroup 6 0x70a217c23f111e174423941cf811a08e40e74309935210ba11dc9a508e9070611d81c0849b0c24126404b8612012a12ec25d0bb90a1612e8b8f050a13cc5d3430584ba0c142768b90848f091c27745d9848e17622eac5d50bb1189670c8e288c43385c714460f9c32389a306ce171c4d182e6f88e068c1337c470246079b660cba302cd8d1b45180e6c58da28bff36346d045f79b1636822facd611af117ce69c8d4e8be334ec6a745ef9a7635422f6c3131a490a7664e829c8bd7327c14e45e798e6321a2f2cc71190d178e6398c888017002c61b45e1801630d22eecb8f060909762ee825d16c917765b08b7a85db39ec176431b9cf20bb2186ce7b1cfd0c0e73c8e7e84f309e460f42c584f23072005c2790016308213dc2c5180909e62ee830306360c3413d8279179d17761628c088bb70b1460342ed9cfa0bb21f7ce6f07dd13be72f84ee8bb3397427745199cb614622ebce590a31091e71a82468bab38cc12344fd9c6213f22e9ce2f09f9131e71684c68b9f37dc27ac5cd1bcd0cbe6e2832e865b370c19644419b82110427a8dce888311046ee45cd8b5a17346dd84f51b9517362208dd88b5b369c2d4cd930b4f35f42d2cd690b43355c2cecd410a0b34ac27cc4eb1a2d0c4e67483128623339c188430b99ca0c2a27bcce1060d13ae18e84f709f2337c2758cee89f313e467e44f789ee342a14eccaf05390be665682f885b732ac16d44fb994e0b1a18ec59b063a13ec6528505196913ee27d8cc28b37323c2cccc790b2f318c2cacc4d0b2730f42c8cc270b1f304c187c2f517fd0c165d2828485eb13cc2c7830f060a2f1c5d182f48b1f2fbc5f844f3971a13b65b08b7684d32bd4134433195e609a2176c33105da13b474442ed85da3a42198c33109e613b474344f385da3a3a123c2471c9213cc71f4247848e394a27ec4fd1c8e13cc71e44fd848e3942263c4c71c8a13cc71d44c7848e393a197c32f09ea374a197c4411bc10cb619684f51ba10cb62208dde86530ca427a8dcc865311046ed431386260ca42758cf6865313e4682431389ee344a188c311062613ac67a431389f2340a188c4f71a210c2e185831109d633ca188c4f91a010c2e27b8d0e860f0c1c18584eb19e10c2e27c8cfe860f13dc686429d853a0c1c2828cbc860f13ec66542f9865e0be42828cba85f313ec66442db865a0b6c2828cb885b713ec66342c786520b1c2828cb6858f13ec66242c5858a0c4c13d8bcb06150b165f78bf4850b0a14188830705f22f22142cbef17e509a616d84c704d20b1c14282c509f9158e2b189de8b1b222c4f3458b9c82247c7214581911e15642e0853e827b08fc0a4813c8a23000438986e90d9112b617189e512be1442180c4ad06022762256c81305a111de11e80a9011601e2238c23d09590d2e11f847085d323a4475847706950a864318871092a0b4a08ac005054100a617489e8804727640148023022915fe4ef85e714e2179201cc03913b5100620089e28afb18344f0457b8c1227822bcc5e313bd15de2f089de8aeb182c4f045738c0e2782003c0070d7915c62ce89da854b0a944f2456f80021b222b6c8ab13cd15ae124899087a70014382425184a20f4a072c0e513ad139e27389d689cb13944eb44e989d2275a2a6c67513c5152e33889e28a931f3c4f245478fa22792122c2451105151611f813c854f0a9c4f242a985522792156c2ad13c90aae15589e48a87090c2c04541847a01e2074c0e913ad038e07189d681cf039c4eb4033846600ca0c5c18b13b905ee0bd89da80d7000c035417d82fa276a1a1c34313d10cf619e89e8867f0cfc4f4453f847e15320efc1df13c114f645689e68a7322bc4f345378b32276a299c59313b514c62cd89da8a5f16544ed452d9162279a295c251135d14a633b89e28a4f177c4ef4459914e279a085c10b13b107fe0ff89e2875f0ebc4f1441f847a11621edc67913c50bf633989e285cb19bc4f1400980120f6a023c047083e276a13dc2fd05ca2ea45d58ba1173e03e429382e5175203e45d589d917162e3c5bc827b16ba03245af452793ae047c5c48b8f16f209ec5ae80bd16bd0b961728b8a8a4b363c2428d9082f305e44ed426b84d609c41144523818a0304114452193ae1a14236836c8a3f0bac41e82ce874f1bb41d3451d93ba052413e451b93ba05140c9818e87c70f8c4f34111822227621a0c9e9068629241a044fd89fa2c1a172c2e5172513be2778e668a3313bc732426984d22cca263c4c71685145e4f286db10a61f3228ac9df08d6144e4ef86170bc514464f282eb0db61f52287cc750c3631da286cd8f10023642285cc750c4231da284c08b13b1141e002822c8a0b32cc11c8cb08a07320c6428c7518ee31a451e8c608a0334f43c08d3e89ff18144f044c18596287c16a440985260e6a02ec05d13b10d161b082e886770e3c260823085df031c1df8202831b06344ee42e98686290c19d42c98ffa1fe44fb429986ce0d1211cc9d904722772140c9e3040e0faa0fdc9e3040e07ec130c1b7036a08a212cc0cf01de1cf212bc2b51002279212ac2330811094e4ef85e7150a178a120c9df12c203ae2ac85de81a327842b386150c11002e12a84ff04a6095c13c8bd104b20ba4164800b04c20a041208bb117660a640758b5f16ba2e845cf8b2f1662034426689d681d7))) (q (ReplayFast.packedGroup 6 0x217e134833108ea3242182c33104d20c1217ac33104d20bd207cc33104d203e2187c33104d20c3c63545d58b161752123c58b048d17662c585d889fb162c27e45d38b16174a305c7850c1518263c28608865b1cb4196432f8e5a36d4197485b8f0a37b21dbc7851bdd0ec625784b304550d7642b852a846b0ec41ae82ff046a0edc00441df829e077a42ac5031892314a31cc6390c6a08c2425c9df0b5e211e30b8252907708c432086e311c1039e48f846e81cb039c50480e48e9b1ba43a645478a922a542a3483986c2052c13e483392f61ede4af87b6905f276405781108ae301b4116449d93b615c4541849c879f0f3c4ef482d8b9225f44a4482b89021fba414c641110a00ea412c3c30669208e44286410a71208611886df08a920764f1821f03fd206e0f48e22902b1a4c297481384d20cc4608830490230cf452b833e9017218c41b480193ba087c3fec14f031908062da85bd13c206bc10f82008ff30fbc2eb843f0fbd1fce01d86ed087a247446d47f18e0e1c2c11545b78b6e277a3eac68313bd17864388863088d002e19885e10fe2303c3f487d500151fc6162800a8fd31d8c5fd47859bc616346f243319786279c2b18bc484d309a43c289d7083a0cc2396cdb91b6e1cb43f2c85913ad1f7e74082ec8fab09ec13c473793c602b411387368fa702ec379404f809e007401946c593c602b436247d19742047c5cf40ff81fe027411546b38d66278201ec03d00651f3e53684e885871f3453689df0c2a0b0a3e6c9df0c2a157c25d46999226279a347c68f0d320fc23e5c41d00651f2629381590af1056e02080328097012c0ad47c793c6081c0fe47c593ba1f0e11389d88f7b09f403185dc8de30e3c37882308f730e3c11886d70e8d1ede442894c8e471c8c3a347af875a0e6a3d3c08b00f11e8e4f1821f07bd1e7e3f586f90fea04a41184793847e08aa3c4ce0f1c3d069661181a518490a1660884ea84bb0e3c3ba40f984ba03e4142471f840e1c7c4ef47858662011c1344783871e1aea3b7cd1d1a611d9661185a318491d8e611819b18491d76181831a8eb3312c6294757844e07f23a7c443025e12323a6c6cf0add1d2e0d481ab04511cfe4f386db12261aa239cc76f15361dc239bc9e3040e07f2399c157033a10c2398ccdb08663372396cdb705e636e2394c7f502521faa2a7c54f0a7d1c5e30987168e4729a43a247218abe23bc22c467f93c2185433f471f8ac2276a38ec53f04551c6e0ae84ba8e331c644ec45518456154429f4719844e042a38bc61913ed1c166c38d9c8e07121c115470193d209b435046ff85f6276237ec9e3044e0f7a37dc0590c651be637087f5038e1dd2358c6b106ae1fc237bc22107f51bd61c782310dc21dd2358ca7709021ac2379c2e305991bc636b874281b714bc06d853089ff121c27f46ef9c26388a36ec2fb09811b2e12b822c8d9317542e983ef0bae0c0c21f831a8d8b1b144f146c78ac214ca362c207021d1b0e30b82308d830b4452282cc8d7f314c63446bd8b5614ca35dc741152a1d0a35cc465083d1ade4f4836108dd1ad623587d68d67185c24085748d630d5c11886e10fe903be4eb84170e8219540778a6d092d1abe230841e8d5b122c0ae852c8d571b6c354c73f01ba1d1a352c9e50db625b424646a18d4227a2351c9d710a2106c4eb846d0d26139a350c36708dd195607780dd09d104b6293812d097507364f386410ca907260e481cd04f902e64f2896d0a2d02d605a80b904511a7648f833e8d2b247c1b3876a8d23279c29c8641019e037c2994689836606c42ee467f8ace15f2311c1ad0c8516b61c786230b5919e620882548cef10ac4ee46758b0a160c1154673826604d4003467188260952337c14b0a89198e4f3896d0db615b21a5c583069516964f286db0b49197e118838f0dc61dd232ac9e70a5a14e436b855f0461071629c81c50915193e41c884108790b0e2af8576810b279404282c28c9b221c444822a8c971b442b74649837e2a1c2ba46438176189a320c8ed11de08c2288c6d10a210216042825f84be275a31dc239043e1532241c9dd09060e6231bc263017200fa319c03d017200ca317c1b3036208a2316c1490a8918a60c981970459189e10f82070405126e24d89e68c3b22144f3403f807e00ca179c2f310a627922eec27304ea08a22e7c88d111e08aa2e6c5b513bd16b61f8861d071d16a644685a78dce15ba2d2c9e5107a12322d0c9d701d2284c071459d9bf238422cdcdf91c150ca66f48dbd065116666ca8da88b2f35ac6c245959ad635fa2c9cd431ab10b1e1638d2c89f7346469644f789f613da2c8cc7b1921163e63d8c968a0b0c3c63244f9989e319227acc4f18d50c161828c3e816702cc60d44f39802306a277c0b3182913ae6008c14863b0c1c2e78e0c860f0c7418385cd1bd50c7627a8dfa860f0c1c19485ad1b7d0c1e18385a91b550c1e18385a71b2d0c1e18385a51b010c1e18385a11ad90c1e183859d1ab50c1e18385051a890c1e16384f91a5d0b1e27582c7060e0c7467144eb89d6346a163c4ed058e166c65444ed88ea1664649447588e6165c63e4473861e1654633430f861e164c628430f860a1644620430585ea163c61542f581660c3c60b4277847a0044147827681670c1417a8c0280f308f4059807f035601e20e1c07500e2) (q (ReplayFast.packedGroup 6 0x2a4c4f183c7103926e617d80af059d0bd605e89d917161f4417a47d3877e1f4a4dbc699067d26d611588ad0add26ce14b82ca9353210c42c82d492ef26a405ecb5d16be02f44ec45bf98aa31a44bb41af835e16fc4f149b1920e34d24d7c9e510a211b425249ad85c602bc16849ab8b7216ec11549a981f22e2a4d3c4110e8926961a7833e93470b6c63f8c948e63144c398405f854a017c15642db928a0b6a27bc94509ed0be64a282f88bd725142f5429d928a0a72163c945058d189670483131c260cc43128dfd063a37d40f48e229343278c10f83de9333031402a803293270e741cf892293230e7c12847cb80b21f2a4c7c9630f3225324c6c99f0f5625223accc830a06143c3ac498b92c2277a4c4c983090e24624c3c9e9069e0cf240ec9e3103a28743d14981984616ac612478b9a7a1e2c69f49779902312427c497391b62ab446e4971928a382427a8c7f192a0b6c68e8d311a8e35746b78d831b3211041898e130c4a13e42c884f709f6164c2ca83291bfe383c71285d3048e0fbc3ae843f0a32131c2cdce1f1c4207a46fa859a92df257c43945c393be11942e1852692d7267c201887292cb267c43f495782a21c722e0c5c10b8608aa4aac5690a7d254e3da8948928b328c1078ca084f309e46088c18927b277c4b08526927712cc33c471d8b9e1c7249cc3bb12670a24379492d93ce158436d892b88b22ab424549278936257c15440e193ae08a405a80e0815302a413b492593ce15b454b85388b7f16fc4ef4923833206544fa492188c6107a48cc7eb154a1fb248bc8310e1a0b3248ac8710596031c4ec49138786080a402cbfd09e6276c6168c2f0ec6303c27547a193c602ec103845793c6115c0fe46f78dee278a28ac5150e631f2411843b38f620eca380c7b506690ffe40283fe8c1727a41e187008bcf259c2b545e38bce178c63a8c7718da318451e8c5e8c1320f43d08836891f277c4b0812c825713a409584e6876f123c2a5432f865e0eda185c32f0c110b6e16d830a858b0b14618427984f230ca1dbc3b70c150c4e1db8e0286230c4439883131a4d242e1888d22920f0c44690432d9b620cb2467c0cb119d1a6e05e89d88d2f02f44ec420f8d2e277c34d820f13ad1a5e4ed869713bd23ce05e89d8919b024446646c980ee1b22411c82313cd230642888f291731e644604865869e21923a6c7070e99082e103820b0e3e14ba161c2c313bd188e1df8622880b10144f445a98f6216a2288c8870a2100fe133803e84ef003413b466f80aa22e22a3c3190cdd11e62a389e488bb16cc22e8479083d24162dc85550b0614fa481c1af0cc20f7a279c5db09e518ae2d9862a920308844f048ff92f2254a47ec87110c6276406382d091f7258c4a748f992fa253a47bc317063208a2479c46d11e523d620b874491e71b6c4b687d68f6f1e644bc87b691c725e41c948d99b5e0cb2466c8cd13cd234e02c8032919f033411448cd8c82157c2b648c78ab214fa461c8ed0dca237a460c963112316d444844a393be128c293462b88ca18aa45fc2fb05ad032605f80c3045102f605e80c913ad181e3038608917302ac01e42b9857214344f248b793b20444507844a849710cc125485b9b32110642d8dad0881206e4eb836d14ca125a15ccd8f05723642090cba1173e04844ec47df93ce37cc6fe8e150c4a17541f787df087e175c388c81b0ba50bf617e8a8f0a95166669e8a4b1a7d0ca62cc8328803f1c4400f452991422772172c9e305ca29ec2944535823e14d44eb48b58b66121c35748b1896211842d9862a81cb03944eb44a39516128a457c9e118be143c6348c7e902b276c20d881483c7032c2ee4037806e078c4fa455d93ce157424548ad8f521eb4115462b8f5a121c20f450b98ea31dc285862b13ed140e642850318be31a2455c0c30065103e20782548c7331d431c8c76815302a40558228915336747118daf1c260cb4453c3b71c0122861b3827c8a571a1c486852a913b19f421e489b899613241154897811a1faa44ac8630fd522464be8954827f04fc2b6488d93ca0ab450982a68913278c33a8488911701cc037888b13c5220644089e6879f1a1423684e684bf0f3c12f488b8d0619d42a548838b7a258c4aa48818ada2a0c296487f8b9225ec4aa487d8dd615ba43dc96112a921e64ee818b141a063243bc70f0c9521ae43589de90eb08bc13e4873910a25e44aa4867910a219a437c9df027e149c4b089e682fb158c0be486b8b7a13622b1c56313cd21a61dd8334820f028c0de810690cf25e41fb89548f8f14046a345b785c60a3436041c78e8e1aa40e38230835f16dc0d789e0823b278c1e180bb0f8d046e08d811d13e921964ed89e70ac224542974785868e1bca396c0af018e275c06483da8d93173c325458b909a215c4fb433193ce162c70a862510361b2213dc331182227744ed8bfd0ec609ec60c8c2c863b162c36442698e5a1e14134873106620c72303c72d0c0d0ca63c2872d0651131e2c584c6860f0cc43c2872d04d21cc41838e1088831cb422045db8662176a27bc73109ed0c2e398830a88eb0cc41348475192d0c4639883108bdb1cc42f642c586620b12430c33104f502ce1348331016509e61988278858f09a41988731058d141619882690a0911ce198826908e513be134833109dd13b6198826909d9) (ReplayFast.packedGroup 6 0x49e103812694fb03e42754a799a6a29d66a58a0494e735ec2ca4a4585120b7c16a4a23811615023c5c8ef08a915e60578a23059913ee52085790f1613ec31c859081d30eec4f440b981d2038c2d0825f017128064c186ed12e517ae44d8a6c8b8f12bc2e340a98022004c05443118bd60c4214ec29d062117b62f585ec87df0a742f6430d87de0c32181c3ef060517d650085f4944b28046ba4a05940235ca162c2c5140909e613c8a0485f3326c17c4a03985e280a026c04d13ad272e4e589d6939f273c4eb496b8f5625aa4fcc8f313f1283e41e887110a6214416889d7015e2762505ca4513c527fe50589e4920316f4480456f910e15ba2d3c7970b4d251634b8a0e8dff12dc37f43cb869e1a641e58406919b025446646c980e61b220ddc1af03750c8e2c6832290732224512471b93fe27922e2c71b13ad07c647981f0823320e44ee406b8b8a22242b4834a8087010c08c819700a201aa27bc94509ed29c617180b891bb054446e4a6f851226b2536c83d101520be4ec811b105d29ae20b835694d30a2417186c08f23275c42883cf082226aa122c791048909964eb82e90c8211a438d4179882e05e2020c265008103ae07589de8d73121c35c4a65845e12aa42fc85f09ed1a0634686810879298e6458a2894c331fc2c745198a3216fa36ccd7b1b0511d61ab86410db208c2177c40312dd0a8e14482a285b711d416d4221835a088417743cf879e275a52ac9e10ad216c42bd4a3d8ace0d5a519c0a1045518c624087f6893f31d463b849f0c61281e2fb8d870c0e3674377c8d91c12279c6f981e90ddd26f61ab88c088bf117c27a49459892217a402cd6f1b0e360c40246e593c60efc37248059b3a366446c8a3c8ebb174c263894482fb174c0be46e5835a26f236cc6e50db20f4a13dc27b14051a3e4028a028af33524503451994be31fa091cba102462e7a21fcd99048e11041f78dfd14661d720bec247098e0fbc28c830d087e0bb20bdc17b02fa2952093c227040504965cf8125024d0e5e4ef83970d1e15e252fc50f18c1297611789dc94b70cbc409483b91da1b8c47241e7845e042a049c0990126025c41d41e598ea31dc31c81e703ca141a52cc3131c250afe02e82be94af08141014a55841e128a512c5b11449285e50b84e694a72774608876308e5206e5fe89db13ba30443b1881a8f8f1f1c5034a4f93c602ec1404a4d9a622902525cc9905f1291e70d88f11c3929162d786850a99290e6168a029483351c503481b89d6117a30ac8511035150e2b388ef0abe18542a14a3f88be315251ec32f0882189251cc45f09f128ce707843f1c3e131c28c4a318a3210fa517c4411a3a36646988a2d9b0628ae6a38a071add282e4af8a0a9453325416d4127824e27d2276c4ed09ed1bbe30688a70dde0c7240dc38f1035289e20b8740944b15a4463403f80aa02ac01f4a238cde0a4a250c4a1072d164e27d85928d9f1b3c43e4a218ffe11e250fc6d91165134e4ef896d09a5186e63a861b18ed24064f181af0b6a24041ef4a1d843e2782490c9e3018e1bf2318c63113ed20ae3ff882a8b8f171c490497592ea27da50dc5610945283e25b86f713b114565438a0e819f277c236871b09ce033c28a4a1982a2076a50bc0cf06d928564ef846d0481284e23680eb92da03aa41fc859107e0b32490c487124127e625b89f88b4f1b4c2d349ff88da27fa508c131046125161238519128925be3cc896e941f024c04b89c8941b024404a89c894171b6c2464a0993ce024404a855f1045274e4f386d9138515be36986e90add272632088e500761b8c2b38230930b159c01d481b8d76105c19d417986ae1f5a026c81b092e10740bc401d803a0132163c2c70b2525c620b8230922b218c48a421793c6081410b81fc928b0fbc21f875c8b373824707859a8baf175c21f4625930a1892409c98513a625c23efc9850fbd0cc64c28330817b272405e8812863b261418e4269939202f44e9894504d10c1e4e989c9017a2514183459393a6164a23ac0bd139211d22fac9d30be911164e98444816702f405942c7817a27241634505817a27242824473817a272423944ef817a13ba276c0bd139213b242fc0bd1392217a182c0bd13920c1207cc0bd01f1117e4e4845e861f272405e830e801727240058c4718b90fbe4c283ee887f261421f4a0793a63572502c9c91889280e4e48c429403274c6af49ff90a21a924fec38f0e7127ee11f8292894f1bb44724397894e0e5c1f8404d809a00ca4fcc9d905f60b2a16ac2cd144a0b524f9c2fb018e0b2a361c6150d8527c634d80c70a990106020899893df148c16547f9930a17643fc46438e96190a4f6c9c9017a13bc22f87e9060927ae27c858f8b1e0b6a4eac94f155e254a2ccc5991a51261673489851cd5274e6a989d31aa61e746aa49d393ca0a346aa49d198de140a4e7c9df0ef21dfc1c789cd88ce272e1f9871a83e308e40f8854c8e370db453383548dff23cc37f8446833b067438d461b8c36079c4f043f38a4e0fcc2bc49c9987206bc61d49c793d20d3c19e485593c231846368854934f21444d349c5914e384a389c7130e2a08aa4e1c9e711da14b22c8c59109ed22064f388ed1101270604d8770937f31d40f28c76840316f44f180bb040e08024dec9e30442031c1ef49bb85a62924168481d835e)))) (q (q (ReplayFast.packedGroup 6 0x279c488892c94bf0f0c19f489d8b7a258c44e488f90a2106c203455793ce24442ab888f07c523e62e488f894b7067c11648fb8b7a23ea4b7c5bd12dd293e11783cc8c5713243154a2182a209f24b5c9e1045e25aa506c28513df1fa452149af9c56174a2b9c5730af62a3c4f046dd84da1b724b8c96d153125ae4f083ad029e076a0efc9e1075a077a142c4f3050a280a481c39110f9153e2b2854e91c30d9c23748cf85f627ba457c5b906a113d66248c5309ea277a449c8930e9922764a78ab11295224663f82f890df0f144f4483391ca2a1c47047c988461dc23dfc90714f11e864eb84b314fd192632489e08f231a7c2be478b940a361c6ce8a5a8dcb105c27442f593ae2dd417a46b5954a26ba12cc27504b117ae6a585f48b27164428789de8adf277c282850f0b21129e0638227120511764f3879913c200f441985b513bd114669485010b250b7617382d485a30b7417b82d0887f314c457430d861a27a21bfc5c912990d8e2da898e861b098c4c342ed861a0bb201ec03d13cd097613080ce84b309cc22e413f81161772074c6b513bd024e386833c807b03a44f4809313ba38ac01e89e913ba024c074813f04b900f61b083670b1a1d3419c8321063e1b6c48f89df12da23341b189df06720c8418f836113b60d9c48f80b5007a0dfc4ec866f0af2124c149825914e10dfe190831f016a37cc4ed876317fa129c10089d886c7275c428846d11820d8c22885b90d0a0ec453584e686c7277c4eb871b10a225b4190831f0b1a1b6c4f089d90a46291422388710dda11a45008511131215a43f842598366097c23b4201807e0d8a09fc9db153e0d841b386db123e277c624896d04b214345fe886104f2002c62b85e313b62a7c68a8e2b03d214047048d290ec636943118c8b07de17cc6bd89d917161f4405780f909e6290c6298c6f0a06292c4838d351a9617d42fb843f13b61e844ec822f0dda25b436d870d04ea1a242b7828905260f3c1008979110a0aec18d887306fe19044ca899b0956135c3f788490f7e221409e813f113a21ba2b7c8850e1a25b436d856f0dda283c3ba877f12f21e2c18d456f8b62135c320831a887f24cc6b2871b1be628145ba86071822206c6c3860d061e14646ce8a2911b234744538d311c26290421f425993ae214423688c10ff6276437285b90d0a15bc38687070e160cf41d889ab0d3209644e5456f93ae277c34285b911821fec236885112da1b6c2b784d707621e444e5443f9c4635bc2e98d83087d135e3bf84d68a23260c50689c9071e135e39c84a9814a1d1209fc13f0279128e1c7847484bb27844ed80e913d227741b08a9f0db6247c4ef896d0952276c07489e913ba0d840498a9f1c560d9c3b1891f17fa135c4f0891f1402159c4c186ed13b61c34139827508ba27642518a6f10e220ac12e44d79be6129c39b89d88953275c42888c1140211a43fd8567071e08c420b83cb0e8a1c3419e44a78a0234a468a8c5f10c209e400589e113be143c2f28c4918ae31b464185ed0be6304460c8a4318a622bc17c89071a6a352c2fa8a010ad214344b68da50b5e27643e880af126635ec6b2871b0bee2e2c5028b750c0e27b46c38d9d11b2204c44288910946322c3f8866d0d71128e4ef85af09ae28042b485670dda25b41e7838f08ea1ce43ba888511220c6c21180a510ba21b44ca88e904561aec38b8465113e12a222ec9e304c2293a092c12517410f3e4b681268173046c05c41fb8b1e297c16d41c7919a0e3a0c2c68504a5049e2358a20823b1d3c0e384428127024c07489db079e1e84093403d823a07ec0c2803c879f27a448f89dd06ce0d844ef8a9b13c1061e38b84ba824f1444384895f133e25ac03885ea81d7366419640cf815a049a049c0e913be024c4eb8945118211b44b68511107a033c34283cf0f22105c3e48356819f1b944ec409393ae277c460896d13d227741b0883d0db6247c07489e101d6163418f8321119a024c06784b70a420f3c0998970819f024c4eb896d0a2220f44f188cf019e11b44b684a6819f2ab40d780cf041e043c4ec40eb93c2275c4ef846d12da27a44ee83610a221c2441e891f01d2276c54f80eb030e1a142d783cf10961f24251841704622aac30a41878a221c244eb8a9f01d625b436d89e3154e06d40db85dd067a061c22e8a7688a3278c4678450955b24844ec4aab9132024a553c92113b1061e19e8699030e2a6254dc96d0e1220f436d88630dda16c454d4aa3921223a42964a9f84c6271a54dca010eea159c1c74a7792da1a641a787210c29296e46c8a5a940f02bc45f460990e218224c8c90b1a691bbe6cd832c8d9f06cc23b46b588da1a143e4420d841a26422d8c7ff0d6906fe53b81be8aef193443b822a804b2e840128b9e830f1a641a7818688d311a43ff87d689af221c36744b58c0e1bba258c445140a281a12cc9d7082e096424b40eb88da25b441e86db096a12c411585590b6203ac2bb84d7097e1d1254cc22b0c9a1564245420784c2081c10144f589ea146254ac4cb0992226c3268a918da621f2546c5af0d8617a228ac5530a7d129e34b84b5128a12c44ec89e104561564251820f021e277218dc979094d0c0e181831a812714540494a8b8ad21c4a541c8af14512a06208822a94ff275c4288411079d284e12d88be8b73277c2dc86851425) (q (ReplayFast.packedGroup 6 0x299c3a14add833621e256dc4810fd9144e233851295b321743ba4ad79306120448c44e98d0a13a41b6841715ab119c3204ad382a209f247cc99f0f5620b647c8aaf10592b462de8acf92c22532566c9e304c2032437e4acb93be16f44ef85610d06123a564c07f0d9d2b1e43189790dda1eac394437f92f60dfa435c25f10d515762b089610a71072e2ae81cb0a592b164f087170b5e1922561ce231c26229c46c8ac18db2367a269c4d313bd2afe34c833c901f01ac4f3402380d20e64011822c900f201c40789f690fb1b4443e4abd8b6a277a55dc1af035a0e4a55cc50d1acd2ad61878a288897225c2254ab39b36110243dc5bd10f5283650689de954b2774314822d028e21e254dc9d7032618a41a980838106039250dc193028a0632506c5bd0d061362503c07f01c9261e4b088538f5621ca424c9e30cfa1a7c2a6459b93ba0d9c54d417d9c1237fc707859b1c4a05f23f0c12d033a08c22e1c9df12da170c2e7478f93ba0d9c02d892c8f1b27a41de898685371e3c3c6829a8eb3176c4ee8c111832283239fcc5310aa31bc3ac46a593be1a4c50d451985961a6a022c46d10a21f5a017c02f008a0b2a187c9770bb630645218c55061e14644ef450b81f2206a281c69907c511ee2e9847a895b106c488859e88ef0b8c5034265836611dc4ef825f00fe1a9208ec86f132a266c4cf8a9313d238ac6d28aa513ce37cc36d826502f21c34136826304ea09cc6948d150f3212b408e89d8895b382444281e90f6e25e455186ed006a135c39487f5155a12b226bc9e70db6221455189790f6e1e6443889d9025229bc5568443095b0e3c0ae8356806b1bb42868d7b0a02276c4ee8bfd10c209e40058763182230645218c590bc6214c428884916ea25dc40d8c5518de140c2f685f3095a2ff443082790016276c4ee8763182230645218c590bc625dc40d8c5518de140c2f685f30dda14346bd850b13b22e2c3e880af04ba2a9c1878c8b120e31fc69a8a291a9634742fa8d310bee29043038a250c1a361c6ce88d9114e384c71185d3048e0c0c51884c71c3e383c6fe84411b32360c6b78d65006a0a2418087f4895b278463086430b7e322c17c8a29120e34740c48d310bea29042fb8a250c0e361c3068d9d11b2229c7098e230ba6091c1818a31098e387c7078dfd088236646c18d6f1aca00d41448a0f0fe9057636d85a90f3227a43a284d70e7e0294206891f06820e541c483210716124c43880b5047a27644dd822b14de12b424687e10592097c23b89e10ad21a7c1ec411d90de267c54989e9154a279c132817915661e64136827504c61c3436d89dd015e22143db86ed15621a64245852d0ac6057445e8641156a0e3c08e87750602135a55bc25f00fe11e255ac293071a151a559c9d902531ffc3cc87b712f21bb439487ef10e229bc084812908f1047642982e302392ac64f48361062a0d02556c9e7012223bc556882894ff27a41ad861586920cfa0bcc265154a267c549886f02f227a44ee879906ce11bc30a89d882f31e6413289e7154a276c4ee89e9133e38ac549886f156224fc21586ed14fe1e644f386db03d238242808d290a1a37cc4ed89dd1b4a2ff4430827900161d8c6088c19148631642f18699069e122c2968d1502ba05e45ba89771036315463785030bda17cc4ec8b8b0fa202bc553830f1272241c6b28d7b1a6a11142fb8d4b0c0e28143068d871b3a23644538e131c46174c12383031462131c70f8e0f1bfa11046cc8d831ade29046988d1d13be146462481fa94ff0cf434e8389063e0c841c58a79098202d4171851710e2097c1f3805d0c66124c53f83a695631edc4f346158b1a1b741c48979129915b63f885a689bf11943f8417990a20f2c26f817884cb2a4c13287b713cd13964f48317080911a6139852284cb275c42889e70db62a944a08469128224d449f89d7154a27744cd899510de185413289d713ce1b6c3a683b10ada275c428864105d2105c272846d13bd15b62b68137007509964eb885113d2276c13286990796274c20b8ab084cb1d3455989d710a2279c36d89e9123e1a741a0870d04c609d4249823d11ea0992559c9d710a2279c41d8ab1082e13a4174831a8c2b279c36d89e908560d8418a870d04c60d0434c848b0a5a057430a426584ca20a4558856d0ef204dc4d3822a91eb1dfc47a4ab193ce1b6c132882904622ab60a1856c9557043432441fb88e607ea553c4f505f1217e630885e83cf276404581e6954b258c4ef4a5b85fe0bdc49147f9845217744cc47e593b22e2c3e884ee8c3f187c2d645d99a2a114223dc5d90ff2175c4378302883f11ec20f42eb85d61f92374c6e90c9506966118c2513ba069452d410b811a042a4d0c1af0b7a0a024c6c979131917360d789a10b9a278254dc19700a6120a4a9c28912a51bfe13686fe8a6314c44f3478f8e2e1e3c14d4a9192be2a42536c70914d92a462e7894a951f216416a4a2187761b724aac39112a902ae11c8a20806702ac0194a8d8526233a004c23700112a1e19088e094ff02342a04a79816a0b32269c46509a529de3b28981046118c64c183570c6211d2538c67501b529ae2358a8c900b34c45028a41100924b6117851c9057221c548405780ae08b22bfc9831055156e4f389df0a6325b4496415f93be156c298815f0afd24162b48904925b) (ReplayFast.packedGroup 6 0x20e4115830d096612bc4f089e7107208ac386887d0f610c36246829900aa056c186869d0c1112361a786990da21c1c1c780fa861b12dc1de86ff13e60a5c38d429980020ef41868a8d06420a62186c3bd13be1a743048a4513ca1e5c236896d0da61234186883f0c770c8414946098e0e1b441f6842b0a2116964f388850cca19b44ef89610af914264ee822f00aa146a27dc66b0cc215f212ac42304a912d66f98d890c0a2b0425a431d9ade362430286070c1a2b0c18e44d7865609f2253ca4109f61e1c69e448b89020ffc3fb4437871e19042b388e6886311040ceca731b3504064ee81510ace287413e406393b22774431848b0b4a20d425384d70202278c4f483c30e2a2484304805d0846018c1b38ac70cbd040626b84a70b4a20d424589e313d20f0c38a86ed12f2067402e89dd13b2248411380c713be06bc0fe820f00c60d8408089e1150e279a0cec60913b904062b38437086224a40ce406393b2031c4ee8227078609f4031810105821774018871882030544237810106560aea26bc4a70916278c43189e907861c5437680a10eee1dac3bf826d0a12025426b833f0d322bd44ef4509894e028443187150dda1ddc3bc877f158e08c226bc6ed0ed60d9c4ee44a7891614243d589e90b4a20d426b89e313ba0f0c4bc89d9094e031c37e89df0c7619c444289e68ce308cc13982610f5625344b089e68c77247c073810107162b3c4f344d793c627741e187150dda218c304809b0ea62764063822709ae277c0fe869d041e1a6443284348c13278c1e180710ce2275c4ed873713b1169624589e30f56218c28489e907861c5441b869713ba17344ef898713cd14264f4883d13ca210c4eb881f108a122c284872b0efe277c5638af48a13277443186ed13c602ec26b83c30e2a25e43d585cd0a120a244ea89e68a13142445f89d88a131dd448f80e713b2040437e838b1291135e4f183c30e2a09b416087730eea01744ee891f0e32276437e822700621ef2245c9e7133e1eac4bc888510f6277a1fac5850ce10fae4ed86750a5d0bce4f48361062a0d0a178c5bd0d0a18ea16bc9e9063211ba140c28908ed099613182f08107275c1a9808304590946170825082bb11842e2412993ba0d843fe40fb95be1d1a038c70b0cf1011e4f2808f012a0d5c3cc8548806b106c34584f0805f2764023879906420c7c05a89e712be0e2c1c483bb006a01c43cc80350e1200ba038c93914f20b2c28b88710f4a097c1d3808d01f6150411582290aae276c33789dc806b011c3cc8321063e02d44f3895f07160e242c683bb0e1a177411e85a70456155c4ed8281006a20f44b2826513c100d61dd838b06420c7c05a80470bba08f4136879913ce1c342c682750b4e08ac2ab89db05020c541778995133625e46d284031a52098c68a8e2b0db6257c44981e91c1237cc0948aad071e11d401a815c808f1e64190831f016a279c4af831507160e241dd82330926011c2a0808d13b21b3c4f082d700de01c43f842d7805e098c1368abd10e60e9c4318a0f10da2774566899509ad011e11984930f320c8418f80b513ce1b6c4af83890b1a0eec12f8ab700fe277c4ff85170b4a23342988301059a1b044ed870d134227640948357071e011a0e3c38f0729011e2118394805f0e241c58321063e02d402389e70776163416b89db0502071c17982e313fe097c2a0895f005e25944f08508805f00bc438838907160c8418f80b50a8202341d341c7838e0b3216bc53113bd071e16b84cb0c11011e190831f016a279c36d895f07160e242c683bb045208cc3cc83eb05ce0b8c17989e70db6257c2c6874f038e0c8418f804713b9071e3a281c713bd0fae30489e30502276c1f583f50e3e122a304c2cd133e1ba41774047808e1fe44ec42d7859a0b5c4cf860884ff21c413f83e6950f25844428aba946b083c34283ea8253257c09442c5858a308c13c886117fa2fec51a8c248093275c20e804880c301844eb41fb83f6277a536ca9913cd0c3e3ca8a9485b70c1416d40ed85f621c437683e6804703b40114305860a0c3a4aac07112a9240e1828ab482bf057c4ed48e191c227a2435c07712050db6384870d06da0b2a24ac86309291f563ea886a8abb15744f3461f842a187a527ca4f13b9286e50d89dc8dd3221c374487d910e21f252fca5f13d1269654389e8925b24b44ee494b8f2a29b2178c9a513d10836178820c8d731e6c35c48939546279a390c72113cd049e09389e4879f0f3c4f246fb953e27a22bec9511552252a148c291159106fe4f081bf0af9042e11c810a85fb0bf44f1426f84de1bea3d2c7a51125171e3cd85c686030bac18046cb8d96363a522c3bb04c629121b6c3bb13d101361b6820f00991e8e4f1874b0f45116e4ef89e70abe17042e7819d1249107e22d841e8aa7154c4924af593ce22144b081cc91ff221447f424384861492579c9790fe92bc63868abe95df177449c4a33827628ca576c2e105b2248a24ac871092a26ea397c72f071e1cac0954aeb845e2762365cd9105721b2a574c5bd12c22542573c9df12c20b0a289c51313bd014e029839895cb10cc3a14ae393b6155440a457187862b8a08bc9dd04521fe402a816b07a9008e08b80f301ea03c4011406193ca0b8c03f8ae101ca0aa4030857095c709b44f94ae193ca0b8c03f82a495bf))) (q (ReplayFast.packedGroup 6 0x1bc20e0c299086906ee4ef896083730aa415382eb08661d12043c6ed0ac61c3413689dd06c20e3c1ca805d0eea235c46a8087084627640dd823d13ce1c340dc822b0ab2277a0ddc5dd047e151c4968119037206bc4f0823909fe08aa043c26d0e1a0e3c4f3866304621b5c1e987cf0462279c3c8838f090a11d413a89dd06c2098c386826d0d8e279c36b89c30d32292444089db068623dc002839500ba10e4314807d06320d1c19382f304e616a4043823d13ce026c115855913bd021e3a282eb0556092c12781c113b2293c2918227010e06ec2a047cf88ea27920dcc9e710fa06e42d44791950a277a363c8d111961dd2331c8c5117a1dd22a9c9e101161a244b5447f93c211fc3c883f0884f22240c7815107420aea198c8ef0aa50ace6f98dfd0fbe21bc19842af85660abc491440b93ce257c449401b93c2146c50d891f0dda0a0a00cc05b084d005e00d8019002e0d8455242558816095224bc7cf092d0fae4f385590cc50f1e1488492848b276c039806f1222104c1f5422586060f1c17642238d320d3c4f389db0d261b1a10dc2230436084c112858b048914a64ee805b0a51126613684988c2b1d2c51143ad863e233a1acc3590c2905364f083ad0299289e01e89e4943b22144f3473793c60f0c39b425b85ce096c4dc4a1993be25a43e6428380ba0a0c1f342198432295a44ac40d0e81090e12186ca900f201c6c7468f8dda225230fc88510f517c66308c688bdf0b8c53c45ad8bde17c42cc8d3489eb2e2c07c868f103613d2275c97709d511fe3be877b0c3e11fc2d649d584e609d44ea49f3871e289c3dc487593ba053c43a453d93ce1b5c476853c8ffb23d43bf84170ff927ae17484e893ab0984531862f087d1c5660c8a428cc3292c17c8715191514f629e89e689eb277c62484f5145219840d68c8a931b247c2374177910a26320aac15502ee00ea4dac0c71202277a495c6ed123a1db236fc92b13cd1b3636f86cd136926fe6368c82937b34a42808a4c92ff25fc4f449a189261a824bfc4930c1512c668a8907096113c623684f0925324a44ee468d98be14120c2c9df0b7a061226bc68d132a0d72258cdf31a52140469a85f309610c9e19384d692cb163448f832711c90cae2c681510656237a4a2c6411065149e34589df1356158423085269253052c0c681610a8918b60a4862d02c2063248ac0c713b1186e342861a85b70b6c4ed48e7816e1dd245fc885107522be4f4835f04da11ba44dc6850ae1219611886c309021842411c9db083614ca0a1c9e711de02540488979110a20a418d81430cf2208a332c9df0b7a12ea28ac5650a29168e0cd85a313b5007e115801f0cc90ac66c782b11b21212e02e891f04f914f62968a850a79167e2b0859e908b16344c6483f989207ea41ac6990399205656988c68963352c2584807900e364230dc4670b89163e48f83428a5f276c33a89110ac22052029c9dd032e014a27cc9db0b062b8a16dc41b0a5d0a1605e8c4909f225dc14284f513be163c16d861b0c7200140d2481f8dda25fc48e88e48fff277c34184d282af050c0ab47fd952e1d020abc15709751fde2b083ea8f7b0eec17943c982a20524114823d0cea08ac1c883c8894f29042538d3e8eef186c3bb47a5951214ca0e9c76b03a61dca3c3c9dd00aa293a0adc26702b51dde287863913c2000c4df822c8e9f1e642db89e48e3f12043ff87f68e2b06b421fc9df189210fa373c22b0dce26d2360c52500061b2a33cc699123e0d0a338c00113b919be00089dc8cdb1acc1c74665915a21f2330c9e118be143c4f5464786a226f2313c799152118262e789610af9169603e80870a81123613a866e861b1c3421542d98d322ac2165c0050c510a6654b87448003279c000420586b60d944fa404185ee0b644dd40018c8e16941de800111e606b431389d7008209d4332870d04c6081414985dd13b2022c2a0825f0966277c4b085270ab20ec437483f6840b12bc25989df047e0c8409e83b10ac6279c368864d12c204b44668527071e134426a8744808316941de88f3000206b410f820300820c8409e8171067901062d283bd000223cc0d6862713ae277c02089f90cc2279a020c5a5077a23cc00081ad0c4e275c25984af061a277c33689e70ce2279c47985a5077a00044ef81ad0c4e275c4ec89450cc201042d283bd000223cc0d6862713ae276425984af061a087c1018055133205941b4842b0576054402a899902ca063a020c2cb05ee0bfc10285a5077a23cc00081ad0c4e275c4ef86690cf216941de88f3000206b431389d7096612bc18689d9128a191c4f38571091a0d3c0208298891b191c47985a5077a00040d6862713ae279c2b884b3095e0c344ef860907da1c1c368869d11ea1a6424686410abe14f233cc3b11072279a102c4b3095e0c3410f8203040a082433286690cf20ef40d6821f14fe27d41d2839d0812124c1fb808b1432231a33cc8af13c919c64bc887a8cc30a5c144871a8ae3277c233884a861b19344f34001861a275c4f0866911e616941de89d913be279c41c8661036e06d437685dd0cde0974249800101ce226c577829313ca24542b883e71312027c11546618b4a0ef44ec80cf061a275a32cc2f30686247c46d430d895e12cc25b89e11306199432c88f30b4a0ef44ec89df0cfe1acc33489e70c9a) (q (ReplayFast.packedGroup 6 0x1dd402689e684af08ac04f83950efe1de412b8567071e04d409786490c7a1cc212bc9e10b9215ec25f89de84970eec4f441218242048c28384c4845b29ec2e482410ae22b9c268821b871e0a644f941e3860e09a471041cb933e277c2e489868383191408e41bd92be279a0ddc07b07ee21aa0cecd670b2e0672081c10307b906e64f38961110a2bd41188a97119902d64eb80b5140d061644385a7037a1d3201ec56313be061434c8531068200f43cc418593be25b436d86de82f7239c3b540e19c3623c470e408993ba248c43c407d8d2e12dc1ef407987760c541cd406193ba016c1b5887480631ecc4164023804600c413680870e1a0e3c1ca8061009a1e644f2406180460a54018826d153a247c043870d04c627741c7839500ba292437480e1039601840e580e10e1a098c3748885052a08f454e805d071e292404d80a5045608c43208005022a1b5c0e1848513c206ec0d989db06d218a403e80890a820af4154892706f20742030c24b13c225ec03085c912f61c34131826d072a070417586e9052a08f454e8a49084608ac4ec80c1005a095c12640618462078c3788829000a04544ed869902a212142c7821b031501364ee82951262251c0bd891b123a247c02e8263071e2924386806113ba0a54498894702f6250449b8885153a247c02e8263071e1c340d9836900f2029411886411052001408a86d702a2121413e81bb13b600441398197032608b404485410a5a249447980b503e21a6439d856313ae136c26e804c80f3098c1c78a490e1a01e43d8824a80c32784030809b014a19040e183f680c3070403c82eb102e0614001842313b203044dd82f705fe0fdc0e1856900d623ac4ed81b9052a277411c869f00d20e642c5899300c106e61ec808d04ae15020c2ca9d04c60e3c524870d04621bc408a8679090a0de40dc417b9236247402e82630e1a097c03e807f141a277c4eb89db030a1a1412082a713b60e3c30986190b1607044f980a5083a1a6411882cb02f50a9e4f083690c520014118842307ed095e1bd838b054a19e4572424d8182225c2a0402d84be01fc016824113be28d44eb424b852a08f402e81b30496108c115840313b20304045829113be15044eb868504be0902125c295153a098c1c78a490e1a08c40f186f1000a04544ed8699090a163c1b4821b86f218a403e81b883a319e429641cb8e1a098c1c78a4900f2029423a40e18e1a098c1c78a4913ca01e4052847480f3070435d88510d32275c017858e804700c444282a7006200441368e2b153a247c043870d04c63044162800b13ba0e3c1ca85011a52345413a8a49068e038421180a5014e07044ec8b8b17420bac06080f90eb231642f181cb1ace086c011826304da0e3c386808700620e54070821b014a07044ec8b8b014e02c4211888512f201e44218da510ae074454e81cb0f620fdc201824b16e6138c2708240849735ec6b380f90eb22e8411e8c1113ba27b41268c11058a002c62c85e304c6345462a89d10bda39541368e2b123e277452489e118c208bc2df89df05f214bc50d86c1096101e656889de8047275c5ba807f13da31544e885ed0be6111415588171b4a26ec6bd83f700f201ac12589db1b1e039412b802280f3004413a83471492275c6d28d671caa098c13685011a5234544f08c61011601e42df8c8b05f228a44838d1d1a6206245208a051ade12d2155c88504b2277a153c9e512be1e644bc844884b325e4568421b9492098c1368a9d0e1a0e5405281c10396359c60882c500162e2c07c875918b2178c0538ba10162108c72a8e2b13ba34546c882590436210c42b8da51af62bcc3d883f708060a9c27184e104810a9e5b989ed18aa27442f6824d18c216fc17c84b084b33644524826304da2a743868395014a07040e58d67058a002c62c85e3014e2e845c58e2b1a2a2dd44f68c5513a217b457988171b4a35ec125424d923a070c340843d0d3e001c30989de8497395455384b083971eec3e08af281c30e3c23a8263071e2a741188115090a1b5c0028641002209d41a38885123e277402e827314921c340dd89db039625ec0e1882902a2062c314807d01c21c34126824b054e0aac24d82eb06fe1d1404d83f681c30c94191858f0cf205ac0b387b901f60bac07041cb93ba01744f081cb045e27620e5c91f04fa05444bc88288377244439180fb05d6275c03f8927039500c61368e2b123e021c386838f072a06ec6b3803083c72444378403193ba09cc13a8a490022278c0f187a318be27846468c11058a002c02e826304da14046948d150f8a27645c5806907be2b3407c89df189200c472a87590a1e315c39f8719087e17942f68a4b058228a42f989071b4a35ec68e844503121b042fb880483771c34136826313ba09cc13a8a490022278c0f187a313c20e3c1ca81bb014a1f1435d89d907be19e456689df035e16344bd89630f3225320ddc70d04da098c4ee89e30022078c48f838f072a01745248231000a1b540dd89a713b2275c4908227006201a41a9802683771c3413189dd04e609d4524801113c6078c3d189e1047a06ec29889de8377276c4ef81bb149221444eb825912f60e441b141bb867619e42c681bb159a27620ddc97b06c5021e386826d071e198c3638087124a279c0dd43d38f4a14da127c38f072a108c04d865f0cf2) (ReplayFast.packedGroup 6 0x2064f3846f123e02044ee4037803627943cc801113ae12bc25983910e9a08aa00dc6ed0022275c25784b313b229ec479801b006e277c2de8289013e279a01bc3f704561fc436489e68037277c2de88f30022275c25b89e90a0204141dd85e10dda12bc259839113b229ec4bc813713c200dc00889d7095e12cc083801113ae12bc25989df026e27844ec801b07160df44f3858114ba12aa083c107045500de1d383b3084a1fac6b3801b128224c418a849308b6279c2c0852f0cde14244ee82e513321b0411780550156109c1dd816b047e247c0c0817f11b615a44f0803706f20dd41bd833d027e076a01bc3671a5205b45fe886104f2002c13d8c590bc6291468a88550bda17cc222816513c208846458a4b120e34d46a58a050bfe31845c580f9103616fc5148d1d1a6229046b78d891582369446c832f18aa0eec0b5825113c20d9c694818306ca0eec0cc803704ea0ce434485dd0812079c1d28a5a806f31844f08da51c5626cc6bd82f7006e3124409409f93be20e412089e104be06cc511401b80f600444eb84af096629ec25b809d13d2041447983bb0bc20a2443489df026e31844f08b7312ee176c13c800b1892315c2f185bd0a020b3417089d9088e0bdc17f8d151c5634a41c88b8b1b4a35ec4f385150a5e2854120866f08de277460887591ace1334645836106b608bc00d885518a62e841f78a4b006e1b044f6809e826f04dc41c89e6826f041c115413587c2247c23741078dda1ec438386c913cd04164ef89e911e600444eb84af096627640838943128204144f341138e2e001a082c27304ea1c341dd887d0e3608ac144823f107208a44f0808b0d120412083c01113ae27a413982750e1a0eec4ec84b312f223cc4f3813513ca0a244ef85bd0c3e0fdc11f8839045227840458689020b00b42a040ff87e227dc48d877481471a243d7409d813a0eec4f4409f920e16b422285f71a6a352c3c5409d93d200444eb826d13f20e2413688e113b901360bd879e802300444f48107133e013411f88f315de27942ab81c081030cf42028503026e25ca026c1071282279c37689e912f202043f58729020a0134386826d10fa08ac04f83950efe1de40dc89de809b1bb44bc8107128202043f581050e52044c4cf86450cce24bc4f3888513d20eec479893313ca0274173804d01ce028c36986ad0a5a208407f80dd01ee271c24e40ff81fe1db447089dc813b279c0c286db0fe208ac356809d0f0503fe05880a50df61272051c22b13b2028c04f825b0ed502060898107133e250449789e713d20eec479887113b229bc4f2824f01020bac17381850db6145c07f8406849f24bc4f3888513ca274c37689790e1a098c36d86ad02120dbc0e04113820e267c32289e713d20eec089887113b229bc4f289110239044e4f48699020e267c1dd801111e6095c4bc8107128227a449789dd06421bb439486990776163c0898af10f7a050c37c824e84af2bbc2ee89e5005e0cf2127c17b0461041e4f481070d32279c44286ed077600444bc88f3049e279c44289790f32220c4ef424f93ca0b8c1448495049e1eac43d89de849f29a4577823f0642277c30f858f07ee027c1f3410793ce22144bc81070f32220c4ef410793ce22144bc81070f5621ec4ef410793ca041c4f483bb002223cc534893315de0b8c144870d04c612544f48321047e279c1dd89df04d2258450483f71596093a084c79904620d5c02381090fdd041e4f289e704ae27944f389e9002223cc083823f0ba22bbc4c389de820f140468a8bfd10c209e400589e513d2276c3378c8b1ace279c71581e91be60eec6bd88f304d21ed43d587b112621d3c08383f71b4a0ec4694809f05c627645c58b7505ea12543e8850b0166280c1ca8c5518b22774608877f13a2178c3b18903149617b44858d1d0be606246988445140a29046c38d6f0c0a360c560860711b2229c30789df141214946cc84411bfa385471185d3048e0bb451884c71c3e1674194859518921144529815884d322144bc887b13bd095e4f483bb12f223cc4ef85bd130e1c0430f424b90e229ba0e5c29f10e2112a0acc59310bd02061698383059d01361c0838905990046026823d0fe227642e88295009a08f40518391002227943cc897913be220c3228081038101360ac89d9013e013400889e50496072c4f4826302b2276400889e513be258c3cc81270496013414a86dd0dda00bc04f809d04ae00444f289df12c61e640938091013206e212bc38f0ee219e435d41cb852a13044f480ed005e247c2374159802227943cc823d13ce20ac09a822b0aae0702040c555120a020436789e0826b1e6441582ee8153276402d81e6809b08f42658391002227943cc899f12f2220c4ef4011849623cc008870d0e1224ca008c01113b20a444f081cb13cd00464f4800d00220a3c12588f30f0a29a417186ed092a276414889e1009a023424080a906f6277c09a89df013e0e543bf8779037104d609a823d072227842e489790cfe159c328865711722b8421981bb0aa104d61c787750046279a026c9d9052227842e4800d00220a3c17189e9049623cc53484950dda08f44bc83b30fd61fb4498825713b20a440068011051e0b8c4f4824b11e629a424a86ed12f21fb43f589e10b921e1411e856907ae15ec328813512aa05641c78087072a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb407f89590c320de423e81d515b608c2279c4b709e5161e38487070e1a1a143f883b108c2276416a885905c6139a279c99f09e515d64b383788a93279c36d89708347068c2a4456d91e624542a5453793f215b2177cc6118d214dc177457387520bfc00445719b1e0adc6c843099a3a0c222b6ca8f09cd11ee608800b05c2178c1f785f3088a17dc30389e107020f345258e09136207a423d44e9947e13a22b5c5f90bf61faa2adc569140112f625e86408a2b029c28a45578dda25cc4bc455589a225122a9c0b1014a14ca2a8c96110cd152647488eb05d2162c12743258bba0b5218ec9b1088a2a0c18e430985f20c9203dc0a113ce27a442884d50db625b415f83090b12161c03a807b047e29b42ee8abe863b347453a8d3114820c7229bcc4914710c766b3831c85b70b6c4ed45358c0217f44b9434593d20c541a24179915a05e216dc56105b5135605380a509a911ee3068a7508f514b629a82508a5715842564529814e1b92293c55f1249145605283548a1722145744509946238ac26343f3814e0fca283c889118d0d2e444834a8a07024404a84ff813206e2142c0111ca907965c580f91892314c63489df13b20a14530812303c911c6383844a88c711c423187e30fad13ce3d58178874f22141d344f185120b7c509447b9b0e22a423d44e998d20b920aec68502b9138e09a8c4b0e7d13764f4836708dd136e4f4826d1349135634284f089a3226c4ef4443845622b4375887687af278c1df83d6808b01143fa89d710e2218c50789d9135a110a254c2e3092a0fe435887730f8212a225ac5dd0855003e007862f0279126e24d89e682f3210c0bc449b80ee01ec3f8844a821325e408444978d4e282a239c0a50e8511ae28989c888b7277c4b0848f09761ccc118426f8ab609bc4ed445193c602b43ab444b8da216a221fc85113fd10ee2ba80ab0af50b7613182dc81671f4405983b3149622443308c8b18d2033c5fd80bc88730eec1ee44358bd6109c183432594ea0c94213c5991a6110262ba80ab0ae50f7e2b089e685b7276c48882da87bb27a42ee842a87b31d843aa8746859f0e3c44a833a857b0af45018c1109d50a8643882a114a20b3a1ebc9e3018e089c1ef42e59892277c4d182e50a1e318451c439191de19041ab846b0721057e0af812d0462190450f41a58b22069451c43d393ba016c11380688767290c3f480f8874f257c3cc887e872327944b68548871327741138528829b06c40a64383871e27041c1415993b624440ac4383871e1f24378438185a621521bcc56b101a2024118437589d628e20acc41302b10dbe4888561083202c4054436b8f5a1a3a1b1c9e9069e0cf210ac7f10c95084e6348890842315b411541f79336084c10881f7042a10ec30f40f981f2280c6088a7c86b729f451f435993ca0d4e36d896d0d6a1c6a09fc2cb05a6178c09a813e8663222440a410982122792059c13701650c966a68a048647353451243079a9a17d2182cd4b14490be64858d3685eb241c2d642ef99020be2172cc8114510b161628c5685c30b1462c400b858a002a13cc27918ad0b4e13c8c58859709e400540bd817a315215ec97709e50aae4bb85da81f303e427942a78c5a27720c0c4e913ad028e4888180805b2924051402b805600b214ec6cd045502d6182883e8027004c05a400d801a185214ac06f0a4d0a3e528842a85071c4c37341fb860a07ea0b2c16513c509fe444833084d30d644f442659142277200cc01913b9096e1e189b484af1ef44f442518c36275a127c9690a5508b63d5874e840309944f441bb8b962552039c0730375079e48f8282802f005c4ee41db892e275a0dec91f04fd066638386e883131e5c41541838b661ae20c0c5610c821b6c4b688b282ff1c3c3d4887c82f31c24405416d84c60eec10041658966222a0acc9db0d061fda0a2c7b3116904fe525829c826f03e42ed413593c2317c28789be820f16bc03a85830aaa2552082c9d917161f4405940a987a6276a04fc47302b102766948d310f8d020613689b8806f276417d80a8802300444eb84b3006e0fdc257822b0fe21bb436489e6806f00dc3348c8b0cce197404e801116e625dc2ed82790016275c25784b31716276425b8da514f635ec4bc807b047e160c09d89dd0eb2206c4f489db17fa316462a83bb0bc62744525831101021bec4f3809f080a0c342ee855304821354116409f8022275c25b80370272160c4ed89e9095e12cc1c88979013a1bb409d89dd077635ec5b98da513b22e2c3338669191601ec5fe89770bb609e43ac8c59103631544e88a4b0016178c18880810cb2279c34c86fb0cba29ec01d813511de1c34247824109aa27ca040c9e9077627743b18e2b182234a41c883151c120f8401d89e71be6247c47688ef03d20bbc13284c513ca359c68a89030a02241c68e85f3031234c42228a051482361c6b786051582360c30388d90c1a229c7098e230ba6091c1818a31098e387c7078dfd088236640ce8d8f1b221b0422882b50326277c3bb88790b22051434640378022275c53d8105003627943cc80370ba202040de89e702f221ca040c0370036279408289e907761bb400889d7095e12cc1c88979010200dc00d89e5020a27a41dd86ed0022275c4ec84b712f20e2c1c4837d101e279c28c89e1085e21c44ee8a651231) (q (ReplayFast.packedGroup 6 0xa2437680a7064e1d9c34e85dd00450c9e41983c70e1a11f42884199846219044a281151186207c195880310962b1411387dd033104ae40384b08227243454b89090d321bb433c80930eea20cc4a2851110ba21b447580a70162044c2c5407393ce01344888bfd10c20b2c4f489db0ec6279416d8099066238ac1448da51af6359c03988f3050a19c443489d91716322c68a822f01f20b4c2f183ef044212c4525832713a101ce4ec89e713d201cc190831f009a24444ed869913ca0b6c04c828900ba148c095800506b60da434e86290d1216942ee435b91da0c6a193cc1106b5088602e851b0d8104ae29182890d0a04aa039c9e7009a24444f489db152e1a644f282db06620a24376868512c22afc33c80930df609cc2ab897910762764472889f02ae108c47a847d00e5013604c89e505b6279c4f4801b0a7a2764522844305b6279c4f280990662004429e89d9051227a4342804d063e0c84291812a809b27a44b0801b13b208bc1db82890dda1a1402e8979093601344b0805d123e1d9c073851d0bba008c148808f064d013615d815105de28cc13e84010cf61cb43118941064e0884294809306020132221c9e113061acc11884170846112c3af8442889727844c186b3071e27cc07d858910ae1b441158569037e184c3f944438ab61fc2095c12b0d121774148808b0a82097c28a85c51422094a095c52305121a1402e85ef07da14a4118852d0256113420e808b0ff10f1e2f783ed03010ede297870708950cc614489e904da136c19888cf13b102660488095013206e20ccc3db033228ca1ccc9e1130619fa101c6850405081e11382890fa61234139820686630c7c26e43278a7a272c23381cc864b1c5c0df42ef80ba05440c742db93ce0682130c64d13060984221427f923e0d9c3ba42618ad200ea114c25f1395080e33a852a83e706b40d1413d98c213a205ec0bd0fd228fa01ec03d027907b643783c30a99055e0ab812d046107ae01f83c683c304b441a41a3843e245410141a18b7a267c4c341398232143c4484119947e0bba00dc01b0b7902ae3768d91048614943ed819711de063c1d088dc814307ac4ba403793b2148c01b82288037028400d886f12f2142c4f340a180360eec4f4401b8142006c32989790a16279a050c9e90036028402e811904720f341b080ab061a0c5445782f30d32279c4f086a70d3e194c3768983110a068409c896106ba249445e88eb087a11fc56c41a193ce15420c9c6990a9206144f34141828215a432c41198036194408c885109aa02844f3896d01d104664f28119032503a62dc80e90c8d064e4f489e70642163400d80a10ca2194c34284f30aa2258409c827f0276249415d81ed0ece068c0d085dd0046119c2ef4119803627a44f3896113ce1bb405086530d0a25e42a88143047e04e409d89730ece26342ee848f0045006e00d89e506a6279a032c26d09b9006e02e82db13ce27a400d81190b1a08e44bc896109e636943b18d7b1822002c5c5813718320ecc17085e30d0a1bb41938e2b00ca247c1b3833912ca25cc41d88ef02a2063c0c9819b0d8214ac5fe8a7d147e27440f981e10cb6265408e82e91916359c52583110342395456884b10f6a0b7c16a89d883e71a142b6895308521bcc2948ad5139501964f38e2b00ba0b6c4f4801b023208e419386ed0b1a25e42798da50ec635ec608800b171604dc60c83b305c2178c342827d01560cc4034839904020cac03288db032e066c68a88ef0ece1da43af86cb0a56112c5fe8a7d147e27442f681f30cb604746458d67149612c472a82891282115439484170846086c4ec822b10b208f419241f38dda163446d81ed13d208e4342856d0a962ba42a881a3063e08cc211820704a220a20d0c289063e0c842f7818110b20b544ec401b896612bc32b801a823308e402e89e713d225e44b0888503420d8408c8405079a0d0c19885dd0e1a278434c823d0896282429e822b084608c436184810811068616d89e70df6345471581e90dda08e402e89e912f225846f984f31b4a1d8c2808d7b1822002c5c5813718320ecc17085e30d0a38240a181f30cb6322c1f781a1123e0d9c4b98d2902a217cc0c7819303361b042958bfd023a29f46b38a3f088a27442fb8a4b0c0e26c43068a751b0e367446c88a71c26388c2e98247060628c42638e1f1c1e37f42208d991b0635bc5208d311a3a2a0c17285350be1068668a8c1100160b842f1865b19160fbc0f089e712c2050c71588850dda08e402e89e912f213cc6d28d7b17161a14055846f06860cc403483990076236c386826d0d3205bc36088eb11d21d9c3a9844b17fa047407d8a7d1ace228c51f89d1149612c472a894108aa1ca421189f30456162c23081a10bd107ce16d89e713d225840a188850dda08e402e897909e61a142b6854b15d2254c130891f12e623940a8818f03e608844ec41f38472182c3428093067a09cc13a8207139e1dd40f98301076d09862a5846f06860e64139827502ce09821dbc1a30301088648f8167066608841f687d313c214a42aa426184c20eda00dc01b0c1101ce0538685015e148c294815d047e1cd4039822a8b272904191435d8d0a26544ae835c8b1321343bd874085b70b6c4ed891113cd11f639583010ee90b6e27c82db0ca602842a889e685b71a1416d89e683ab) (ReplayFast.packedGroup 6 0x8044ed409b85c60a2424a89830dda1b6c4b686df0e4215641ab89d9148a0b540228ad70e1a1eec167835080ff0b8c144849513c2260c37686db12da017441e87950c561c242d886410a62080c4ed830f0aee04c44ec894b0136265c4ce83cb05860d0c249807f04990b1e1b789da832b1a0c488859e82af27842d784810c2e102208dc6750b3d008e4f280e513ae068408d815713ae279414481a1023604bc1b2891f00460b8c07286ed12f225cc4ec80af045e0b5416882ef066606544c9820d028608120abc9db0d0624442b08553048a158448886830512247c17186ed092a276416a870d04fe1de44b081570dbe1b444d54143874a0e6a097c31f06420ce42f7411b804606844f289d700ba27640578291125a2bba011c9e10b5e06844eb89e505c60a2407286ed092a260c4ec8a2105aa1c3416d8023123e09fc500817b0ef21df425f856704621acc24086a70d3e1fb41ff812f0d0e094a011c9e5051206844eb89d913c2039417182d504ea26b44c185af00ba03c40118961110a108c1a086990235008e171828913b20b5438680af144227844c184950dda16bc02e8961110a126c1a081430d32046c047817b00462bbc11f82c685b7279414489d713c20b8c24a89db0d061584035824504ef126c16340f193ae02bc17183210926004c0788276858f1c0c21242c386ce247c4f085af0dda260c500827f02f6159c3be86f50d661a7c24542859306121c1b5415792f225840ab89728443193c127843c83db15d41f840078cfa1a7c3098006839f312416341c58d320bca08dc53d039a1b0c0e740e5823603940e289db0d0624442b085530f320f3c44280a2838b039408d86db13d20c541b082f308de080434c870d02ba25b43cc83cf110a07320aec0b708e5039608d80e513b61a0c4888561048a170c1f1411b93ca25842de888501ca276c34189110ac2154c49281c50fc103964f489d705120bcc1a6836100ba039403c89d9015e15cc0d082d102b903964f4831505e60d341a489d705c60e8c1d489d9015e046c072807f096a052c2a2817102e616820e7c4810875062e232879b08f103d64eb80af05c60a244dd836107aa062c07a814b00262bba0e5c26d08ed05761ce899301120f540a581cf04ee2bba098c2750c65047e16189f2809b00d408f804d096612bc0c982f2809b047c00d8035068a214426a804d13c216bc4c183990d6610ac179870d0d320cea08fc9e5006a006c144804d13c216bc4c183990d66047c47984b713b227a4522813107da0c04043413193ce0c3416c89f2823f013400d89e10b5e260c359839913ca0a2401a89e9068a0d8418a8341115e10ac34c870d010e09cc376838f10e21d9c43180fb13b226b44f386d713e60e0c36882310602029c291815d0f25013601a805d13d2293c4ec4035809a00d425984af13ce19342dc821080f725e44c74035806a27842d7804d10a2135400d839913061acc1c7847513cd00d600d868513d207b403d804d0d0a0174376879912f222744ec822f023a2764428846d0d4600d4057811f0395026624985dd0c6501ee2de868513d2279c4ec804d08da14c44ed809906a6006c09882910c46124c03d83da8263279c4b6885109aa11b434287a10a420884101855902621902110c96d08da0d4446087fb07e504c609885e88407279c44483ea83db16f40f64199910a0fdc12c410180ba05440c5407393c216bc30b8aab04a101be22f82e4809b0134437806f12f2142c4f3406f809a0eec4f4404d809a279c039806f13c20134257814480df27644f2804d13ce01ba04cc275091a2664062841d07da139a037c22f051212bc2dd89e90dda1184037823d00ea1a1402e84f312f21ecc442855103ee107c4ca8113071e0404117828913d2017448f884b013224b4195831f0bba148c17483c6820322fc18d82bb04620ba40a884170a2a040413e8587092a09fa09fc06509b60eb2089c09109fd026648f80e7125a1772039c96112f21ecc4428448809b006c4f386ed009a16f44b08979110a11244a887b1132a266c4ec81990d0a006c4f3804d0b7a22144bc896108921ec44f4852f00e625444cd89951c561ed472a86ed0a020b6c6d28d7b1ace279402e822f044237cc101822f13d214bc4cd8995110a16f4342805d123e1d9c3a9875f109624b4100815100760ba4089813f0132177209fc2d5020212cc09f420391ca25cc174815114660bbc132872d033634a419a82031a2a2ff413d8861050a19c41d88c8b0ad211ea142c6850e5a1bb44f4810107b60b5448b88fd04e609d43ba8643139d06664f086b3050a25e400d85bd0d66278429788850d0a247c3af8201033200ec0e181511466212c11383b107b50a164b989c90ad2108c1fb41999236278445d8641037e1ff44268716827f199c38e4113913e228c07d410190b20b8c0c04099891e008a039c88512f20174048809511de20a418d85651466247c1d8810107b501362de89e7110a279416d89e71be638ac144850113d207a46d28d671c120cc4694804d1222276c5fe876310c201cc608827b05a604d404c88f3050a19c44348b8b1916345453e813f149628fc2f9831c8133276403989e7009a278404c801b13061acc1c789e9121a24244f282db06621bb43428a45022606644f48685071e27945228113063e0c842918a970d32))) (q (ReplayFast.packedGroup 6 0x84a0c5c857049d02664eb8417013105b605581e482bb279c3208527071d056e34c8342823f134408f415780aa056a0a0c40d0e8504fe2c2840e826300d4002412f8dc61de408a409b89a629c404d412b8016178c62482c4824f0c8400741139a2a34a428087be821334744de40b7932e02da082c34d0419040635383f081eb054404440f184da04fa072c99b092d02ce1828427064502ae5d0853b173d02965c584ec80a301441ea40998a76076a03fc09f0bb1001603f800513d201741e68aea80ff026401180b313ae00144f480a513b222144ed86830f621ecc33a807f0ac21e644f282e315521ed42de822f05aa09cc13a86ed02b20f24425883b08b5026602e89d7004627a4098876301661e644f282e31ace1ed400280a51b4a38ac6bd8e5516ea0aac16589d9020a08bc36e82dd05aa02646948d1504e60b4c28086430bc63044527851b19161f941f78a3f0be627442228a4b136229d46c386050156367446c8c49065e18940378a2e81571b0404880aa8167008c05340b193d2017452740a7910a0962052c5bd02ed028e3d98608800f05a4177400593c200144eb89d9015e008c4be822d13d201942c68ad0800b2784011896101ca275c4ec80af16ea0aac082809905a604d41658c5f13c2143c2f2802312c216f43b180a31b4a02941718d7b12fa02cc6b389e9000a008c4ec80a313ae02bc05289e913c225f4171896100ba0d840ab888506fe044c3da86f3092a021a002c50b110a0dfc3768c11133626543da87e505ba245c24a8a3f1a2a31a42f68891000a247c13f883302f61dec21b843d0d3e1aca002c9d705c6008c4f4896113c222141bf87b5092a02bc4be850b122e26544cd86ed1c56395402e8157000a029c058817b000e246c09540059052159c0808231000a2a6a072c9db110a0dfc03587b30f6205640cc40bd8b7a00c430440b3804616f43db40a5804616f43db89e48147278401188f8813b25ec285409b92da1a0c2b087ff025a027204cc9ef0579020e23789b70b1a14f2011c9d713b20684057808313d2008c344893313ca25b40d7809b13ae27640d080af010627a40118689126627940d8816d0db601740d98579013210ac55f82eb014a02ca04dc9db0d0615843ff8911025a09142a9809c810727644f4802313ae06840418367144209b41c3846e8107275c01189d913c2068404d808303d238244eb802313b227840d080e50a022dd41558b8b020a0ecc16981350596178c33083111a2a0bd469489b10bd602bc6d2850f18be38ac4f48763017a275c0d08083004627644f0818513061bb41c580110306028c211822b0326050441c40a3910a1e64097824b014502f64f28d67040e24e453a8c8b1af627546088d87189234743f28605147234c42c884a70bb235bc0ce8ac1065a110419783130c1a384c71185d3048e0c0c51884c71c3e383c6f98dfc8137276c3418561122201ac1228553013627840d780bd030a08aa04dc9e514de21c413b4085947203c2041c9d7004627644f081a1010a27640d0808313ae008c4ec89e1034203944f4830d038a1b6c0ae809b0db605744b68799024e2bd2041c9d713d20d8401182f3069a2784072830d038a15cc02e837b12fa055c57a89d713ca0b8c14480af00ba000c0ae801701ea10cc0c58082810b276c3418561122209142a982bf085a08ec08489e514de0a2417188710ac21a0c0d7896106f61f545658665141a1f3415486c3010a121437087b307f10426084888500d608420c5c2af1119039605789e902da2914131806713ca271c072415f93d206dc4d0410b8732042c0684109835e1ffa05bc841049d029605b80a50e7903c62c885d881cb276c2b0868313b227a4131805d0c6e0b9c05782dd05420a5c147863b0dda260c0738abf07f225cc2a98a3c817b260c376879b090e26242bf80d10ea211d2051c6ed13061c7c32089c900761d4c2b3863080ff02c4052849c808b0d840c8402393d20174011807f017a02dc0528423058e275c4ec804510c60802022c1310146275c09885310dda1b6c4b6879912de22144bc840b03ee04744ca867d0592062c02289fb042102f60118185017a039401180b300ba275c0d08131004601fc05189d8817b276c3418561048a26ac3ff89db0ac21a0c12289ab122225b433a864d02bd02ce36d896d01661bb436d896d012a025c08440b38166163446684a281671b6c4b68641110a074418d40a393ae29bc057829101e200f4577409d8c9a028a03fc02301ca2dd415589d71822306403f8d6513b22e2c3f287d1076602f416180b701620294612809d10c6080204ec09d04de019431d8a20813b0b1c2808b75055627846088c1907660b4c4e882cb18be143c2f289d701660c4469485f3088a1f4428681e91c12033c6458a83132229d42ff8da518be27845ba8df30a62181c5fe860d0ade347c04e8d6f1b12367446c88a71c26388c1268e1f1c1e37f42208d991af6360a161c9d701ca008c03f89d7005e2784097424d89fa091c2848302825f1bb436d896d0f3222141c883cf03a2251203fc9e113061bb436d828905c6125403f8091016e02944ec81cb0402291416a870d09521eec3a2407f80fe0a244f089830db625b402e824d0b1a04bc4668157094509364f0853101361a6422e834084031bb436d883d0e121d243a2827f1222) (q (ReplayFast.packedGroup 6 0xa3405340a193ca16f402689db1222010c0588177135a221407688bd0ab901364ed85610d0627942de800500860b8c117828912c204b425d84950cee1a240ef8635010d00164f282e30b5e013400288f912fa258405080cf014212344f2800511f202bc1b080d113ca001407b828d014d03de4f2800505c6013424a804301421c3404e899503d9034616b8784819f04c404e86ed014e22144cd89950f6a12544d681d10ee606f43bf877b097e057404a81d5090219f434f83e90c2219cc05cc15115b902864f2800513b61a0c2b08245020e0662016c20110f1001602682e3008608bc1488289092a074401681310dda0f9c34a8005091a124c05b4005809a0b8c14480a103a212544ed8961000902de073858f0d120a9c2ee402d809a0b8c14480a103a2125402180af06c20c542b9814f12c200144ed8105005a01341718289092a02840e88961000a02a44ed402d85a20b34016839d011102a608283610ae60c541448043052202bc20282f307ba00b41398349001e0e740b881730f5613cc05c40058b5e1a0c2b08911023e12ec00284bf07290286171804d051212540218263148a07ac050826301ee2912050c13113061bb40ec89db00d6060c34a846e80872784054804307760272040c70b07a20e3c0a04043808602a44f083a6808727844f2804313b2013613682e301020a0447c404393b2279417180a913c20274144849500461bb42d781d307ce074448e83950efe1dec25f81590d3e03fc0e680430442013426584c904c1013605489e1013a008c1ca877b0dda0f9c48e85af02b21a7c07f84bf0efe260c05b8221009a04041bc85e70abe150c06881550fba163441b86790e4a1162021c9e10b5e02a404e81d30046279414482e3092a076437683e703a20e543bf84bf0ef624740ac869f01fe07347048d67037e2ff4430827b05a604d43b18c11171629f451f8191022634540678d1d137a35bc6c48ac10f02010c12185011a52143c62f800b0bca17b42f984450bfe38ac48d848d015e1f444c181e91b4a04dc46c8d7b04e60cbc6c1825d1b32322c22083130c1e384c0be8885065216540e7818b03aa159c05041cd93c2260c44288d705b215ec24081cc83b31bb413182dd069e1a74384876a83a7279417180a913c20274144802313b606fc0e8c70d0e120b520dfc6ed092a0f9c48e85610d0627842d783950ef612fc0ac869f01fe12ea0c1c82703ee1c4a09bc2d512660a3441640f7885623e2054c9d913c2267c1e285af026e1edc054826d0dba09bc31d88e081530f144f085af026e1edc011896d015e260c4cf86ed037e084405486db030a07440e9813713c20f1432986571072060c3f880f683a70e64359815908ea076401781d310e20a843ad89b31402145c2b484de83b327842d781590dda0e543b8887110da217448d851f045907464cf8137078a27842d787b70046084405481850db61bb44b680af13061c3413a80f707321acc0ac8475072a1dc4436885d123608b40ec8301047618ec45d88c903a108b64f087470e8a075c2068ac50476121c1dc40f793c206142d787b70046194c31f86571072060c11583f5023902a637685af0f6e008c057898305ce098c01f82dd05421e7431d80e714021dac3b6856715e21ac41b180f701ba276c2b080a88423267c09b83c513c216bc3db80230dda0c5410883c5048e0b72108c22d13c216bc3db8885078a008c329863f0cae20e40c187f104220fd408e422d845a27842d789830d660e640ac84750db61c3412c873910da217448d88d70476243442786a8845b074c438828f0981074e4c683e6837f1bb44f085af0f6e02bc4c183c505c60a245378917092a03b43b9891915ae07743bf81590bf20f4431f824c826f02bc4f08983133e0f142d789e505c602043768137026206fc4f0899f078a27941718081026e04c437680af0b5e0a2448b84950ee6074c3bd81590d3e22144ca89410ad602820dfc0a7110a266c4ca87b5122e12543b983e70efe1dec0ac822d0d3e00ec2b381d482b327844c183990cd903fe4b3896901fd04de4cf83c513ca0b8c05789e10b5e06fc05387b50de6125412c8b8b13c2143c62f8137059617944cf83c513ca0b8c04081bf014e1ed416e85011a2a1ec43d98e2b1caa0d846948d7b1ace369411c86530cb620e46458c1103320fbc60c81590be60ecc00b844505a6133c6f981350d96292c2fb81130c0e361c6ce88d9114e0acc2208d991b0635bc4de8d1d15063124629425993c2260c1cc86b3010d06fe4cf83c513ca0b8c04080af13c2260c2d7828914de24cc0118917092a03b41ca81dd11ae12fc2bd81bf090218fc043824d8abe278425f85af143212ec4b3847e823f1a94270811e8497025c535424784c60a3a026c6ed0d2a0c542b9840505e60b041a4834d0dda27844c185af072a0f9c14d88d708fe06fc2bd8249047202344174023809a008a11dc9e10b5e0c920f6c9830b5e1bb41178129149e066c02e8543072a0f9c3bf8779097e247445e88d710ca1a7c0f641cf96ea34a40e740cf950613d40678c8a845b23ac45d847e838f218c38481c68427016c1388032841b16f430442078efe154c3b9420193b6106435e41f7890e1faa01ec1b10079028605087f283cb1bb443180290e121a520cec0f70a65064e43783bb0a1506464f08c5f0a1e) (ReplayFast.packedGroup 6 0x1a144ec8017010204943608b8b09de28fc0c889b10bd6077c6458a831a3a004c05981bf0c0e07846b38d6f01a623640f1821d03e207620f1c92907ba08f452380e51af6360c42d8dfd01e6004471184890eba2ff462481e283c321443cc88c10d560d5a0efc915043207660208490839b1b6c6b34079873a0e8c03c41a593ba278c1df892113b10626712875c809f2794236804e8147279c4eb868510a21e844b681890b8e1ff411582030ab2028c320403793ae00dc42889e90776279c13686db039a27740d241d38a62276a0e6c9e713be275c4f481cd06b1073e0f489e68287074c4eb4137873a050a01bc9e913ba0d9c0e7826d13ca0a241dd89df13ae2764117878f124226dc00c833f08de0c7c4678523006e08cc469813702d613e20eac9dd045e016c376818a83a7105c07786550531073e4f489e513be07361dd89e104da0a244eb89dd06ce019426d8083063e276407882fb1242016c29188430d0a1bfc2d780230472089c2a6409993ae11841fe402393b227842d7829f004614b404c82308397165c21840d38db2034a0dfcd7b01a1067e0f48e09138a388c2ff885b0c0e03dc0cf41bb91de2612027c9e50f32013a0d2c9d913d2019426d8367063e00dc4db8999083a101a078c0f113d1067e3ae8dfd033b38240f48788832f278c06486f683170cac13e418584f202fa0c1c1230e0905fe136817d818e0bec223417985f6148c2234177818e13c20b9c2e9007505c66fe859d03d2387a0b0cdfd01e6051c05b83030e2202c20afc6db1222223a0aecdf30211055646c814d90b603fe6fe80f3028e053407f4123824602ac121414d83d2388a088c0f70221051e0f480e4827f098c15140fd9ace03746b78501148103766bd80d11b06034c08440d991b20cbc07b8a59016e388c07e822481af25f44c74051832e089c028405780ae165a042c147033e0632036c13f0579015e2778084803f00144ec801f0d8a14c44ed40438a020c1200fc9e9000a278c1de801f13b202b437e81b7044e0dcc1358367075e1a840508377070e084c02180d701aa036415282a9116e0f4c0368056803f007c4f3402781ba067200fc9d913ca27a400286c513c602b41de86fd0dda089c1b981b715de218c1fd89e113060a144ed8561075e083c384817f1222081c00f800513c6276411380ad13d20dcc1de86fd036e026a00fc01f029a247c00289e313b2089c05683bd07f6278437e81b7075e0dcc2ee80e701060c7c24986c30ff208cc02a80d50456009c0468a54829b1dac5198972803f244410588390826007a0a5cd6713ca216c5598d8f1b220ae42ca82b5034a1762088c0b702210506068859506161bbc082413f8fd21c5209bc4b702f1001600289e68203188408040ff816e03fa098c4af028904b60588302825737f4071411f9a5214042f9411185da388c07e410b8bee1c14084c60711b2041630689c5020302dc71180ff860603f62e980b081ef0c4c30740f386263852072c8a70c1d038e4538e1481a736246cf40d19b0e180a067c2cb0bc902fe16585e28017002c2f140b79caa1752058ce550bad011602289e6815f07844ef40a9866e0ce40de84468147023c12540a19476057a03bc0770429026e21c89e8802b00544ee408b81ca278a032c06513d102061da857280eb1a4c295404f887e2792006c0bf0019013603b8294808f12cc09f404384e2013a01fc81113d100f603a81ba805f0a2c3d3402393c2260c0854005800a27a200ac14b10f1004e68a8108800b00141e283bb0b7a2584442857c801f1dfc0ae400593b2001400785bd0f6d003e002802f0086003c0118013091a001405786ed007a039c14980ed09820db443184dd0ed5004e009800f0086001436d848d12da08bc057870d04da008c0c286ed007a00fc2ee8293047a022c367825f002a14c40024015802a056c33c847d0d2a289c3ec84a4802b005439085490102011a00ac871092a034c08840138df6003e002818513b6158434182451356244404d4005808608bc05789e51ace0b8c6bd800518c2003c09880130ec6123401f8e55014e16f44b08885034238ac3da85b70afa369416e82cd135a245c68a827310e21bb43b986430d2a1dfc3bc8c8b1822286c267863902561b2c1f784b1149626fc1708a4318320aaa009c5bd13b6158434182451222003c09889e505c602bc00a8013001e04c44f282e30512072c0e884950dda1dcc4ed89110ac21a0c4b086df0e4e1c9425d812d07c900560538177033222143da85b7014626b42c1854f122e21c406d8014807f1234171822f05220a2424981cb03a21254376876b0d2a02da00acacb07a1004e00989e5001e04c401f80430522124c0f28a448027029c0bb87b505b9003e4f282e3008608bc0578361029e16f4026848d001e258400a858d0632211447b857d068e1b744d6899b132a245c43886ed0026028434280448027004c079887481430e544258774808b1dfc250815d08ce094a00ac00f13ca005414680a6802b2794171804d001e22bc24a8043080a0d841a1834d0e1a056c4b085bd046a053c11780af110a1bb40d08a09010e15f416889ad1336265443a812901120174079816b02ce09243b980e308ce0e5a007c9e5062a010c148804d029e001411782f307ba02a400a800f029a29bc0b080fd0089013602689e50142)))) (q (q (ReplayFast.packedGroup 6 0x22642e78461127901f63e1807c80f3278c03c83c313d102ae184810a812f37cc4f38d7101a6360c46c80ff10b62ae40e5407993b224844ee40779a6203f201dc0d31b060552016c9d70d0a1a8c08e402b93ba27842d789830a8619fc2d1823900322762004c9df0012140a011c9e10b5e185c24089d900b61022006c9d7011e025c4e6400993be00241e080cd13d2008c497899f13362a4c4a0893f126a265403b89d713ce0044015835905121a144ee89d9005a27741178359051204dc3d782f306c210ac006823502520e7c139803714b62bb44948523137500b601a86ed020e00b41288133021a1fba016c02d05aa039c42c8041063500ae4f3837d062a0c8418f89d90a46277423889d706b20a243428035045e00ac2f083ed08420104255803a8057275c38685dd139e08f4511839504be00ac1808a8109cd01de066800913be27a44ee89d70782279c1ac828904da267c1b389a508de0c7c46789d8805b09cc38689dd045e0e3c4f98739072a299c48f858f06021bc4291812702920a9c2b1802c80e71634073404193d6275a011c9e713ae277c066868500120f044f08e2b004601dc02089dd006a051401b847101121d8c5fe811d1716359c01288390229009670489e703d2267c6d28df30a0234a468a8c5f16e60aac4f0850f019e2774608806d05a604d42f685f3088a13ac51f8191022606fc303860d132a266c4c185af13ae194c33586b319162a0c0098d6f01a623644e28e230eba06746fe81cb0bb215bc05584c515ea04bc4048909004901064f08009078201cc14489e9062a277c4f3807900ee008c71580cd0b5e275c34282ab13ba304417981c506c201b4215830d04e62764040899f028a00dc0f084711b4a1d8c1a4834d002e077c6b381250d82322c0208df30a0234a468a8c5f16e60aac4ef89e10a1e033c16981350bda17cc2228a4b022606fc30380cd13ce00241e0867517fa13ac51f8b8b150615bc00985d91ade072c0698dfd11b203cc0a38171065235ec2ca404187b608e400d89291276148c115804101ea160203bc023019a277c4f085af13ce00244eb8657095e12cc333807713be03344f085af0012195c1e08073051227a418a897d0d66275c34d89e713ba0714202830d13e60c0412c40778c9a20e4376815913ba0ec43f88077006a1b4439c839501f6077448d885d0fce075c562407393be279c1ac89d6804703344ef89e713d200240c089dd04da0a241e089d70dfe276417d89a90d0a0d9c26d805b08de020c18f852302f2008c4188239028601cc118418193ae0d644ef40398e1a1c2c3f88af101ce00e41f041719bfa16740b88188819b06044ec40cb819a032c4bf418187ae27720b9c88512c216d44bd846a8013275c0d289df0012126c4f385bd12c214bc3d98872827719d408ac0710455041e397867915e21ce2044c145020e013e33a822b0fe224ea01bc4710a5d00362de84af0f66051435789d9011a25aa004c9df0a06279c0448037034a27a44ef89dd0b7a258443987b313ae013c1448885002200d41dd89d900122a840e887f110b21564127892503020ba4436892a8013277c01b81a513ba27a41dd808913ae00d4008849b0b7a258443987b313b237cc4b78d671a52140468a82ab182201b416980bf03b204ec1c085ed0be611146308e2b009e07a470484f31b4a1d8c342800913be00dc0d289dd13d20eec04489d7006a004424d85bd12c221cc3d989d91be625bc6b38d290a0234541558c1100da0b4c05f81d902760e042f685f3088a38ac02782f10dda13cc6d287630d0a0c8418f85230152286c360817306420c7c29182890dda273c1ca85e106021f642ee8143022a08a40064173991612245258bfd022613ac09e80131ade034c46c819f1af6360a004c173051204dc48a81f30432010410489cf040a0e541a0887109220eac0044173991612245258bfd022613ac0df813d0c0e004c3068d6f01a623644e28e230eba06746fe81cb0bb216f44eb86851892273c51c8739072a164448e891b0cf221741ae849e827716f44b0887312f21bb400889d7006a0eec34281e5122a273c0dc80110b7a258443987b3110a275c02789790e1a1fc41f685e1107204ec0e1824f030224ac0b941e5910a16f44eb86850a9a212404585350bfa246c46f88eb0b16093c0b981808113279c4eb89df009e07644f483bb062a0a243d7839f026e27740a78361034a13cc4ec822f046a022412b842b008224a423441d993be140c4f389df034a275c4f081d9002205144ec89e90776013c14481e503a21fc442c88390276070c1278a010302247417441e593be076401b81a513ba27a424d83bb1822078e4f089d7006a00444ec8b8b1a52140468a8b73055601b416980bf026a17b42f983a71ace11140f485bd12c221cc0a28e2b1c12317c2798da50ec637cc0dc8c8b0912292c5fe811309d606fc51f8607150618340098d6f01a623644e28e230eba06746fe81cb0bb215bc09186d9033d06e64eb804f0512258400886ed0b7a1a1448a84d1139e0e5418087d9028604540dc41d993be06944f089d70b7a1a144f389610f9a27a44eb89df13ba00dc0d289e7009e0a2403c84710776095c1a683490d3237cc7158315061a0d8469485011a2a2dcc1558c1100da0b4c05f81350bda17cc4f0850f18be13cc6d287630b7a) (q (ReplayFast.packedGroup 6 0x4740ea40a986c21774272811714bd01e63b1837480cb03c41c3806480c321443cc895f0db6189c03084af08c5018607e894880a735ec075400993d2275c03c800909e5010e06880770212143438240098012279a01dc3c3018e111a010c95b121a135a004c00900f225e40c989de8013002403c89d7007612cc01084710762277c05e8667107100864eb8079007612cc2578021001211c420180a91a2a00844ed89dd0ec62dcc5fe82bd182213ac03c803b0002322c09e8d1d05560b4c51f89d114960be405f85ed05ea10d44eb89d918c22e2c6bd8da500121bfc009804300a6275c03c803b0dfe002401089dd0d3627644f08471076208fc2598403171629ec6d28b7306c21e1c1a3824104be13345118ba10bba0182029ce09012e38ac6b380f51ade360c0e5885b00a61762054c9e50382189a029c12309ed00ee4ec80531a523454155802117fa0af416980bf13b627743b18c1109d628fc4e885ed0a0217cc6bd8da500f200244eb803b12fa02c470481e9110a025c0dd8e2b1ace11144ef850f006a142c054899b132a044c06880b5123e02e471581e913ba35ec6d2822f14361b0408640b998be2e2c6f98b73057a13ac51f8c691af603444eb80770212298438281230a0902d64eb814512fa22140dd8a01063615a417487f104a227f2058c03b13b2014c6948d15055600845fe82bd05a602fc4ed89dd0ec630442758a3f13a217b428085f31af6369403c800913ae005c7158df303d2025c6b3844513be143c28180a90d82044c2fb87050c0e236407280b7060602c42e98e2301c637f442d8d831ade004c05a80a712c222144ee83610ec621d402e8c4900de322c27d883900e20fda05acc5f18d229846248a3881571e6401688fa81532244624845e807727640298d291a2a0aac0108bfd057a0b4c05f89db13ba1d8c60884eb147e27442f685010be600246d28079023226c42f580a900a614046948d15055600845fe82bd05a602fc4ed89dd0ec630442758a3f13a217b42f98119136217ac4ec89e1045e35ec6d2807900120d8400b84cf0d9617dc4ef85bd1c5637cc30380690026010c3db803a815338240f48e2b012e359c0898b8b1be635ec0688b7313ae01dc08481830169025e4bc888512be1e642244069971631845b984eb189228e44f089d702da07ea030c5011a5234541558bfd057a0b4c05f89db13ba1d8c60884eb147e27442f685f3023226c42f58d7b13c2318405a8013008603446f986071c560cfc04b85d909ee322c0d181671001014e03c8009143a018403c89d700a61a144ef406193ca257c3cc89790891014e4ee836704da3454155802117fa0af416980bf13b61d8c60884eb147e27442f68d7b1b4a01e40048061015238240f48979017217243db8d6713b2016c0bf8c8b08020bf452582390d4e265417a805300d238ac03281271be6111436580aa81730024054897903d2382401089db13ba09b41b389b71a2a0aac5fe82bd05a602fc3b18c1109d628fc4e885ed1af636944eb89e10232166c17a89d905f6016c0bf86ed0f1e08bc1328069191605e40a886cb027a0a1c4b98d1d05f226a46f984350bee38ac08a40a981722762030c02113b600244ee826d143a0d9c68a82ab17fa0af416980bf0ec630442758a3f13a217b46bd8da500f2275c0808c8b14960bd44ec82fb00b6111c4bc8df300c21724715806504d202a419f8e09069a07a43db8d67088a03142e48653131615f2062c9f1133626540938309037e06ec08480c50e09049e17d89d713be2a0c05381d50f6a04764d48040818b27746c78d9105621b0415b8069043a08dc4fa406193ba09b417d8447018a37cc02d897906ce26dc3b18d7b1b4a34544f0813d0f1e01842cd822f1a3a0d1c7048a1b04ca0be421a89a903d21bb436581510bee25cc715811582121c141ec81cd061100ee6b38d6f0075040650e84fb12c2277a060c8f70d6d02e617d826d06be02a6223846f0182031447b402193ba01e400489d7015202e44ec802100d611c41d889df011300d4044402193ba25e444289110d16278411784710dda277c2de89610ac20d7401a8ae9014e266c3d98675095a066c027834b02a221e40c7891f03ce0c6c42e88eb087a00840d384bc8173275c03c81008153276408a89dd06c202a44eb841b00f200240af847113ca04744f085c913be1584018801b095e12cc333871d0172065200dc5610b9211c44ee868b0836051433a81950802066c00d8879024b01c44ab40318b9200c40b28608823b27741b0822f0f0e04a40b781630a8e0d1c1a0831711ee148c511825f141904564eb807902010446136836105ae05e207acd67002635bc06981bf11b20cbc07a410d8e0a0572054c9d700f227744ec815f13ca031c113891307860024238810d110a1bb4088800104b605d40b489df141a258401a80a704be118427d80890f6a04ec28389e1047e054451185dd10f202a419e411180f204044eb410d80f227744ec8471018e089c48989d706c20434000816913be28341ea818d08c201740a8842f027504364eb80790201042e09880368203277c5068461006d03ae6c180eb1572050207fc9110da2130a07ecaaf129d03d60f48a59020221bc08840d981b207a44f340779ace3474184807681e711841aa40cd8b6a1ff44b0820f0a262b9c10d87b90822) (ReplayFast.packedGroup 6 0x17b42f985eb037e275c2798da511b20cbc71589e71be605840e585d913b2164407080dd0a0638244ee89db0ec62ff46088c5f16e6275c00b81210a0a2e2a00ec00113b6006400e867113d1007600e89e88057258444284fb0061007600c89df13c225f405589dd13ae279c015866b0072277c4f08009035e00646b389d7001a27744f389d90a0234a468a850f16e60aac62f80cf182201b416984e30bda17cc0008bfd09d6276c3b18a3f032226c42f58113037e31a42798da5002e3124573802d024229840098d6f01a600740e585d9014900e601a8031907201c40cc402b93be00644f3809d13c100064eb801913be2784000810b13cd00064f389e113ae277c00c800908e21584015856113ba27a423889e1035e07bc00089d9028a19d403a819b011227741b083d510f20174092402b8062266c00d8667007a0ec200dc019001a27a44eb802113ba277c00d891f06c200d405a401b8036276200cc00913c600640d689dd005627840da81b714761bb44c1856713d217741ee89e7037601cc4b9402b93ce00244f18019035a27840da81b71476277c0d789d7071600ac4f3800900320e2c4f189df035a275c1ac89e9036a06dc51d81af009601243868709012611bc48f89d9007627744f180c7044e0c3450e810f0576059c17780ec8057276c015841b0d261364021846100720122025c9e112fa278c02186b3041e08e41d780c713b101264f489d90bba031c55f83ed13e5010e2338846805b2774608807880570f744ee401993c600641e189e8804713bc03740198032277c00481af143a01ea00ec8d9065e38ac6f98160803327a44ef850313c627640068009004606a40d585dd1c56359c64682ab003a2fec15e82d30032312439f8a4b0226314c60884eb0a0234a468a80bf07de17cc22289df13ae06bc4f38c4912f238244ed86930836278c0638c8d1a2a258444281e9001e24442b0894d1b4a123c3da838f085235ec39e86d714ee01bc6f98042804738ac6b3800d0a0234a46468d15055600745fd82bd05a602fc1f785f3088a00644ed8c490e7e292c08981bf18a630442758e0913be00240d789d713c2317c541850f002635bc0698023012202543b28ae7089e28e46fa8591061617640298104804700346b38c8d055600745fd82bd05a600644ed8c490e7e292c08989df18a62a0c0098d6f01a6278462f8e2b0a0234a468a80bf07de17cc22281bf182213ac4eb8009035e279c2878c491c121a4c20d8d67191a278c4b0800f122213642898da508c203640e585d90b2228e44c086f10c82070c3f8401993d227644f1800913ba008c4f38d67001a277c5b9801d17f60af44f489d913ba31246298c8d1506004c6b789e113c6089c1b08c111c56275c4ed8693001206bc4b0800f1222158457385131b4a208c042812113b6359c1558bfb057a0b4c39f8a4b0226034c2808d291a2a02fc1f785f3088a06fc00c8b8a804706a40d587870bba030200ecd67001a14046948c8d1a2a0aac4f18009003a31240c283ef0be6111413c81ab035228dc4ec80c713ca277c0d789dd1822085c03684570e7e292c08981bf13d202a470489e713d2177453f8e2b041225840f4800f1b4a00ec17f82f71af627d42b887051be6042200ec9e713c627640638e2b13be359c00685011a52323468a8c5f0556278428780cf07de17cc222897d001206bc4eb89dd1822089c03681fd18920b4c2718c5314962a0c0898013037e35bc0698b8b003a369446c81e9065e008c4eb8009035e277c00689e313c225f44f480c713ba089c0fe801d1b4a32345b982ab182201b46248c531506004c6b78ae70ec638ac2878c5f00a2005c3658df30242015c0a640239c1237cc06e401d92c2210c38480cd0725006646c832f1222359c6f98af502c2260403f81ca801b00344ef81d3003a00641dd89e8803300344ef80190f42275c342846d10a200240d789e706b227a437f8a1712da03a200ec00d13be00643cc801d10de227200ec00d13be00643d089d7001206bc4f3835900c227a437f802c803327a44f18019001a279c00481ad035e1eda00cc01913c200344ef8009035e287406b4019801a278c1de89dd06ce00240db81b504d6275c42880cb12fe0cfc3e583ca801b27a400683bb0032278c00e89e7004609b400689e513ba0d9c26d846f063e05e44ec402393ae276c20d89df0d0a210c07f80990a5d0076006801d077600244ee806513b1007600683bb04da00344ee8367001211bc19f831f13b2016c00e89dd13b2016c4ef8367010600244db801913c6279c4eb84b71086260c0e48023005608c438480ee803b2784317848302d6266200cc00d003200240da81b704d606b451d89dd08a602844ec89dd00b20d9c1c483d31156030c00e81530096012200cc009001a06d40db826b147627741b380b1092601644ec8227115600640b5833e8163003400489dd147606d40db826b09b9003e44288e2801b279c00689df12c200240d7888512f20e4a006c9dd13be258400481af001a21bc442857c801b277c05c89d70d0a00841b3896104da279400481af0dfe26dc237800d0b1a15f44cd800f06ce09b423789e5062e04444ec400f814e25e457a87b5082e276417d8537001e26a405887410082278438581c3020502e64f183c304da27940be89d88163275c4fc89df05f6))) (q (ReplayFast.packedGroup 6 0x177437987850bc20dc402a8033011a03542264009982227a400383c3000a312400582c505c635ec24c8d29003e1cdc5fd89db1b4a32344f08c5f026a143c0048a4b0022345428089b1171603e453e86bf13461dbc2c98017003a23641978df30a6200642808d67145a052a003c00713ce007c4b087ab13d2003c40e88fe800f007c4f0800713cd00264f4801f12fa02b4004861d001a279a007c961001d001e4be87ab110a0032001c9e90786000c4f3888513be25844bc801b13d200044ec80c7120200244a640038002000c00d801313b1000e01289e713be27a44eb86ed000e27844c188b1004e1a4c1ef80290b1a0c5418f8321037627744ec80c9044e00544f4802913b2001c4f089e7062a27744c1858d037600944eb89df0006134401a81c6802b008400a84d100d600d4011401593ba27a4190831f062a16344c189d7159a1bf402a81af002a2514320891f031500864ee89830376277c4eb86931162218c047802b123a246c0168acd096e01ac2d780350e26011c1ca8021050612e448788a5030d00b64eb841513d2000413380550d3a0e842d582228057218c3768a01151605ea014c0010052277c4eb80270d26009400389e11162218c37689e7123e00ac000834513b900ae50085690e2605ec0b9402793be001c4f08983004a279c4f489d713b6009c2c68315037627744ec800309a200d40e3402793d2276c00082630f1a0002003c9df000e27a4190802513b20c7c0cb89e70341008e1188713008e0a72010c9d70d26218c376841501b6009c29985830ee6037c0798712800f27a40008263000e27744eb81ad004a01f44ef802d07be2afc073833d13be275c34988630dda279c4b0888500c6008c0578853091e05ec40c8020800f00b40d68979004a218c37689e713be27a400089d7069e00ac2c7870d13ba1dac1a1821f06c200d44b9800703fd00b64f4800113b6098c015c78d0001009600d800113d204fc48a401b93ae277c1ac89e6803304ac0e780f70032006c096400393d20c8418f89e3077a00040018acc8047126c2e0400b858a002a00ec70501a6143400e402193ce15844eb86930a721a44320841503b500766b38a2a802f35ec00b401b9c4626ba00cce2b016d005e18380d0802b010c4ef4013877e05da008c311023d00362da8ace80131ed43d588248007030c0ab400193be140c4f489e70012000c1c2838b001a00044eb80190d1227740738a1d00220e344bc84f30dda277c01089d905aa21640098009000600044ee81b10366026a009c03511ca0f9c4368040800725e400c89df13d2000c0c989e68007279c4eb801913be277400180351c12003405387b3006e1d8c4bc850b1336025c6b38e2b004222144b081e909e636945b982ab182201b416980bf0dda000434285011a5200240d78d151be631240228c530e7e17b42f9844500261c3413a82730ee61d2c3ec8b8b191604bc5258077098a008a009c019012e359c00685011a52345415589dd182201b416980bf18921cfc2f685f3088a314c6f989d713be000c01a8e09014e1ecc01b876312f2142c4cd87b51c5607a42798da513b200545fe84eb08be04e408980dd1ade004c0378069191619c4015401593ae006427982d510b20084442847113be00240d78561122219d42ae804f0a7e010445d80ed0a31000e4ee89d713be003400c80a70f6600dc3b180971ace38ac2798da516e60aac608806d05a602fc00085011a52002468a8df31892314c39f85ed0be6111400a8317003609d400e874b17fa322c2758a4b00de044c00981bf1ade181c06988d902c2072c2ec89d91716005c001401b801200540338019012e359c00685011a5234545b982ab13ba304403682d3017e275c4ef80a70f6600dc624873f0bda17cc2228c531be60d843b18e2b09e636940008083007e131400d802519162ff452584eb022601bc0df80130c0e35bc06988d902c2072c2ec809f1715005600c80971ace00342808d291a2a2dcc15589dd182201b416980bf13ae277c44280a70f6600dc624873f0bda17cc2228c531be60d843b18e2b09e636940008009080a00540ad827504e62ff429e874b09d61314645806f1496004c0898d6f037e034c30388d902c2072c2ec809f171500964ee8361029e05bc43c89d8803b27744f3896108e227a41b0814f0d0a106c48889d910f201340cd811a803727744f481ef035602a44ec401593ba27a41b0814f068605bc43c89d88007048404f400193ae277c000835913cd00064f489df13c2275c000801900220514006849b09e600241c583851822277434281af13ce140c08580210ec60074045801b1c562ff40128001003200444eb89df0d0a278400489dd070a279c281810b12c20dec14481af06c20714186842b05e627640f08273069a020402189cf15ea27cc04380fb000621641808433055a148c02f8015055e2a92012c035016a041c0738b8b0e1a028c0f180431ace009457a883904aa08aa00ec6ed03ea06dc0da85dd088e1adc2378035037900064f48019000227844ef897d0326279a000c9e90002275c00c89e1096612bc4ef89e708e208341d886671071000668a800d1a520aac4ee8c1100da0b4c27189df00022ff427589db0ec628fc0c889b1003a322c54180131a3a02cc00c89e112fa02ac6b38d6f01a614042878c5f019e) (q (ReplayFast.packedGroup 2 0x64bc89e90002064c4f3400193ca00244ec800700020b7c4f4826305aa0a3405389e68013279c4eb835913d200040038a4513b1001e003800313c5001e0d089e6800b001c4f1800513b9001e4ee89e90786001405d801f0b9a001c4f287b713cd001e4ec89e9000e0f0c0028451015a1bb400481f9005e) (ReplayFast.packedGroup 0 0x9df000a000400189e280030024000809713cd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800080a000000040004000000000000010084000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800080a000000040004000000000000010084000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800080a000000040004000000000000010084000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 86, 91, 100, 158, 174, 205, 207, 215, 231, 234, 243] 0x804800080a000000040004000000000000010084000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
