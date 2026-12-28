import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c48851)) (.fork (leaf 0xea1a432845) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe95cb252)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a432849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc2d7e23c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5602c)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c440871)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110619268)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c236)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd8daa248)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e264)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc9d8c240)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xff5f725e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc037e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x17a2d4568a5)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2444688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd55a3246)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7a0d416825)) (.fork (leaf 0x1722644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1328b4)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3686b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc658523e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7506a)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12781e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de33c5788f)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13583a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf4de2258)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdc5b124a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2644b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd260)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x117e2826c)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 19 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e234466851)) (.fork (leaf 0xea19422825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1548f8))) (.fork (.fork (leaf 0x104159) (leaf 0x105e04406)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc4581300)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6a054)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e88d)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11161b268)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12589a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x17627c4d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x10c611266)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1da1b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcbd9031e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1005f93f0)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x20220438861) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x17a2ec568ab)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb7d68236)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x124818)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x109e0c264)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc7d8830e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12f82e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021fc3d877) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe37a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee35c5b897)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x113e2043e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433849) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x85)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12d8aa)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b324a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20238440861)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x122814)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff260)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe7dc8250)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1a233c668cb)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1378be)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234466851)) (.fork (leaf 0xea1b432845) (leaf 0x138840))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1922a444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea5cd252)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x5d03a)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f44087d)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110e1a268)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbbd702de)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x11318d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0x102145) (leaf 0xd9dac248)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x720dc1a833)) (.fork (leaf 0x1762744d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcad8e240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xffdf825e)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x114a27)) (.fork (leaf 0x2022043c871) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de39c578a7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x115623444)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235462855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb6d66234)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61d439863) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd5da4346)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644a889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b264)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc758723e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x16626c49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfcdf225c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x104a07) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe25bd24e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3545a895)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11361f26a)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xd219c32829) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbfd782ee)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x20238460881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf5de4258)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdcdb224a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xced96242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe75c7250)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c678c7)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd219431825) (leaf 0x118e2a26c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb4d62234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12a8a4)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021c437869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd45a1246)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x106e06262)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x11f80e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfb5ef3dc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba24c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x111e1c268)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf3de0258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce38c63867)) (.fork (leaf 0xea1942a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdbdb024a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x121892)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x10e195) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1308b0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x20220430841) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe65c5250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11762726c)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb8d6a236)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd7da8248)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x10a60d264)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x120810)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfedf625e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3785f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17a2ec4e89b)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e80c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf7de825a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e43b869) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda1ac32863)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1348b8)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11ae2e26e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe9dcc252)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd1d9c336)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc357f23c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5b036)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e440879)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619430)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xba56d236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf15db256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd95ab248)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762744d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xca58d240)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xff5f73ec)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x17e2dc578a7)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11562326a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x139842))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb6565234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd5da4246)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xda19416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x108e0a264)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61b435863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc6d8623e)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x79072)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xfc5f13e0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3345686d)) (.fork (leaf 0x102a03) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3544e895)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1358ba)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbf57723a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e460881)) (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf55e3258)) (leaf 0x1141bd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdc5b1360)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14266)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1942682d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xce595242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd3f8)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe6dc638a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba354668c5)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11862926c)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12a824)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xde19c2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x123896)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x110197) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x106605262)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4d82302)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6b056)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x101153) (leaf 0xfb5ef25c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe05b9370)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11161b434)) (leaf 0x1de33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x110a1f)) (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12c8a8)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdb5af24a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xda19426845)) (.fork (leaf 0x1b627c4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x121812)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x130830)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4768b1)) (.fork (leaf 0x20220438841) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x17e2ec578ab)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x116e2626c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1a433847) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8569236)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca15424845) (leaf 0x124898)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22e44c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x109e0c416)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xf61ac2582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14227c4e89b)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11462126a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21a433829) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc157b2f4)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf75e725a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43b875) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b3364)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd219c32863)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21bc3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x122894)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e27c4b893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11a62d26e)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234466891)) (.fork (leaf 0xda19422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11e23445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xeadce252)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd2d9e33a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x154878))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x105e04262)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc3d802fe)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x6604c)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12e8ac)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc4087f)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110e1a432)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c71867)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103145) (leaf 0x12581a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1338b6)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2744a815) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xffdf83ee)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x2022043c841) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622bc568ab)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1a433847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11b806)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee5d53a8)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd65a5348)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x1722844c889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b414)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xf61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe24e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c4f897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x113e2026a)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc05792f0)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12d82a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152874))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe3fa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe75c738c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c6b8c7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13783e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb5563234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xecdd2254)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1422644b889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x107607262)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f88e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x73066)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfbdf025c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe0dba372)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4f88f)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x111e1c436)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf45e1258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ea1d432855) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43284d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x115195) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x101dfc260)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe65c5388)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x17a2ec5a8b3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11762744c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ce1a433847) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb956b236)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd85a9248)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x17627c4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10a60d418)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120890)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfedf63ea)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe3dc024e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17e2ec4f89b)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21a433829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x11e88c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x4f01e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf85e925a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xde1ac33863)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10fe18268)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1298a2)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11b62f26e)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7c22e42cb85a20b2c0db4367929a103420a8087086606f216ac2dd05a90d8e4a0851d0d1e19820d2c837034a20ea1adc94312321b821abc1cd0c2a184a1aac15508450d4648388f68673188c33e4337907a27dc41d43339296245441b4331920a2344497432f913a227c0dd43298fe21fac0df431792960d0c41b8315922a254a189c87f110e257a185c84506150b1e1638825061721240df42d585aa06da17ec623113e184a17ac68713ca1a0216cc10b021a06f2166c91512950b264a18231133608b2163c9491042069c41242c5868a0d040db42c386360c840de42c19b4e36da0f4c1e9183d0afe0f48c1c857b07a460d42bb83d2306215cc1e9182d05be0b78b34856f05bc59942b582de2cc2159c16f165d0ac60b78b2c83bf077c59342ab83be2c92153c1df16450a7e0ef8b20852f077c58f41e183c22c2214ac1e1160d0a2e0f08b04850f0784581428583c22c02141c00b15f10a061118aa284ff088c550427d84462a7a13dc223153909e60f78a8083eb07d4538427583ea29ba0fbc1f714c509160fb8a6083d7294c12281eb148909ce1228a4084cf24f43be426592721d9212fc93d0b0d097614f894c84b3253c48a8779116108fe34389d10d0907e630f868483e71a2c30b865e83e3181c304895e83db040449f41e99826000460a402f928e0bfc017830683cb160c4a541e195fa073457f41df96362c740abc6270c52250c0ab894e82df2ca40e88b2a81f32ba4573898d157903b656880ed15a5002e0058ae315a22b4c0b7800b0412088c57180f915262a8c55a800b044607bc57180f915ca2b245658abd15622a8412c8a9082df2a9c4c58aa881f32b4c5688a89130a2a2a005c25d01f2088c5528209152e07e454381f514ee05bc0f081e503d207b40ef800b1b6a36cc503400b801628520efc1df144507b60f88a2c83d307b451d41e583d2292a0f0c1e114b505be0f98a6881f3088c10481ef03ea07dc55c8abb154e2aa45518a93152a2a245458a8314e2298c07c81eb03ca290c5228a3f146605bc51840f994a6293452780f9047d0976111820903de2b345678abd048e2ad45518a9504b32a0453c897f14f5091e55e8aa713122aa2122c245145e0704518424583ca28ca11fc5d7127d088e54c81cf153508260f781f9150907be104822303de07ac0f28a5514ae293c5218a45147e28cc0b58a30844707dc532420983ea29ca0fcc1f903ee07cc53341f983ea29d20fbca5d0006297a0faca6b038629b20f9c1e103de29620f0c1e903c229220f4c1ed03d228e20f6c1f103da28aa0f8c1f103e636cc6d88a0483e7002c50941f183be28820f7c1e103d6291a0f0c1e903c228da0f4c1ed03d228a20f6c1ed03de36c46d78a0283df002c50841ed83be287a0f5c1e103ca28d20f0c1e903c2289a0f4c1e903d636bc6d68a0083d7002c50741e983be28720f2c1e1144a07940f48dab1b5227f20f4c00b141507960ef8a1883c307840f28dad1b5627fa0f2c00b1419078650d81df9276285a005c9371411002600489c70015077600489c50015075e00489c30015075600489c10015074e00489b90015001e00489a900150016002896f000d0746002896d000d073e002896b000d000e0028969000d000600089670005073600089650005070e0008963000507060008961000506fe49e893912b506f649d893712b106ee49c893d12ad06de49b893b12a906d60058935001106ce0058933001106c6475800a835f23a400541ad91ce002a0d5c78d000d06a63c58006834f1e2400341a58f0a001a0d1c781000d06863ac8002833f1d5c001419d8eaa000a0cdc753000506663198006832f18c400341958c5a001a0c9c62b000d06463088002831f183c001418d8c1a000a0c5c59b000d06262cb8006830f164c00341858b22001a0c1c551000506062a7800282f3152c00341778a8e001a0bac545000d05ce29f800682e3142c001416f8a12000a0b5c507000505a600385050009059e00385030009059600384ff0009058e00384fd0009058600384fb0009057e00184f70001057600184f50001056e00184f30001056600184f10001054600184ef0001051e00484ed0015050e00484eb001504fe00484e7001504f600484e3001504e600484e1001504de26d800882631364004412d8992002208dc4c70011046625f800881f7124400440f587b20022079c3d7001103c6164800481df0b1c00240db858a001206cc2c30009035e160800481ab0afc00240d3857a0012068c2b9000902fe15b8004814f0a1c00040a5850a0002051c283000102861408000813f09fc000409d84fa000204dc2790001026613a8008812f05ac002409582d20012044c1670009021e0b2800480e3058c002406f82c20012036c15f000901ae0ae800480d305640024067814e0012032c0a50009018e051800480c30284002405f813a001202ec09b0009016e04c800480b3025c0024057812a001202ac071000100f60378000807701b4000403980d6000201ac065000900ce0318004805f0184002402980be0012013c05d0009009601480008047009c0004021804a000200fc023000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x251a2fec1dd125d17ee3dd89468bf320ec4a545f7906e252a2fac8f912a517ce00489308be323d44a945ef8e2a25122f6c8fd12a517ae47d89528bcf23dc4a940ff81fe24fa07ec0fd127d0cde19b894a8bc7070c2ab45958bd624fa290c5ed127d10f638b8944887317bc49f428b8e22251213ec70d128907de21c843d12b900fe01f89470a422502058c28b01622bc45798ae915ce03e40898ad115ae2b040fb8aa7016e2aa2058c27d15a2178c2ca80b103ee2b0c555827b0a86153c13a82450ab609cc51e8975147d178e13e8ad10b2a2af456081f701632a9c0588aa889d7331c2758cc88baf251438789eb0e2513ce4a2872709e5172617082e7036d171e4a989170a49171605d80b9036d170e4a58779066516fe49f826f009a03f22d7cb6b0d262db22d5c3eb036d040e081893e8a1f07043ca85350a1d07e634581f88b3b0bd40c9868f037d166e01a81bc8b3325444d9845c8ab7156c528427d84fa2b6a236c46d1af9165e2368d7a8b2b09f456e454f8a9e29f22a1c5431519164e3dc8946840b08044cb82048b2332141918c8685432eec3788bbc833725244a682a10336068c132458f998e212c664458d928e0bfc06a83008b130b141d983aa8b0f1d0c29586868b0b2fe40ef8bf68b072f245e58bbb177a2ebc4d38ba68adf32143f98c868adb1b844a143038606251a06ec0df130e03722b5c91b122a253c157842a8ad31d0c38645678b621c322afc71f0e1d120e4708483129d14c64a38425860e25cc181437f853a0daa141c943045e089c214805b0a0909fe1948531037d09e6482890112bd091e4a6829d095a1032111c8471086257a104c0e712e6038a0f7c943046608ba0f0c9430b020d6a0efc747128905be312867c81db0dfc425894881d710944a740bd8382143a005c55f0ace05bc0ef81f51632078413f8279001607bc104822315f22b9c57d8aa7048e03ac5538ae7017a29e2075ca81152a03b45548aa715d22b9c5448a8b01d6173449f40ed95462a445508ab7159203b456f427984f22ac414180f9158909fe14180f904fe2b24570800b15f5159e2a58b428abf2d545a242958a962d020fac2950abe09f457081f504fe2b2a2afcaf704fa2b6c5688ad315ea2ba44c78ae684fb07d45638ac5048e07de0f58aac83eb07ac13c8ab283d709f42af856703ea07dc2ad81ea8acf153c53f455f8a862a3a2adca4d0a72293a2aacc05000e301a2a9cc3f000a310224ecc4d093a313416d8c4e893b251c3cb8c4e87ab127449f8cf507aa33da24eccf5093a33da251c94d1a9e11a46a8446d929a11b46bc84a31aed11b623689528aa3365c0ee8d988503367c0048da084ff09e455b82810a860824549427984fe15442a782788aa3150c548454f94f2021453d454b92822cdc4a28641167115264a58c310ef630ca113c2271285151e4a683df06cd15164a186250e7a1b9a12bcbbb04ae2ef22a1ca8901262a2a2a0cc7f1922324c6428c8718f226d463843919286189439e83908a7f06fc29ec1cf037914ee30f86828a631d843df452990ee21d44af44459a6a111469b433d867a1fcc4a341938cfa064c3404527867e0cd40de452591ea254a118c2311285128e251894c8a47196c4a045158c822512289c1d903b606da235c947060e00bc4a68415081a03bc235451185b200dc070446b810e06f2068c0d103791186230846b12b914363bc883e8a17038c393894081d30b640de803701d114260ed80728a0f02bc49f4505886610d40de450385860c02280c821129106ae4a5883f035620da116c227045a01ac27fc237037913f6393872b0786020c06f44fb84c61c3a27cc1ff12f6080a234c46912a113de4a48383094a0a841b444f58d561aa44af44f3928a18f438744f18f3206ea274c9450e4e13a2236cd771af211b4484894887f7251439383fa89df251439f871289db1c9c38744eb90a6213c0df44e9928a18e42cf87430e21139e256836a89cb20e44a544e396e22e1a270cbbb04762ef226fc6370671137641f89d710710416082893e89b7251431c871689b320a44a444d7929615f419b44d58ef2237c1da44cb907e276441e444b88962572264cd6303aa35920d5c1870355131e69a8d37119623340df44c592961de448a8836898724fc083c26f020d0796083893e820324fc4c181008127024c0f2893e8983328465844bf9a02074c68144bb9b0612ea25ec32f129d075e0eb8d8c8977075c6c5437186e2252224ec89512950d5e31b862306ad1266150894c892b24443a489308923250432d81970cb1114e48a8452891f16742ab4419924210621b8c36f135a0dc2246c6390e6e1a3434244858d1a1a444af447183aa11c2239cd35086e34da238c45f085e11d4249446d9aee12bc6bc44678fce27443f244538ef220da228c9470f6e27e43da41d79b0e075c6c444218c4a22c220bc417127d107619788f48833189437044178bd6276c2f6440b831606fa204c9450e4e0fee31c871487ef18840dd43f58cfa279c33f43e18fda1fbc4af43db928219644f3865687b3243c489895e87af10444d68412877b20f44a541ab835606fa1dac7df13f21f721d6c8d305a22532163c2c712910e9e3a187108723250c48b86e08713075c2654145828a2532049c093128616144a5425987ce0fb412c8952870f075c1c184ca85a3) (ReplayFast.packedGroup 6 0xc2c0df87610c611c0e2be85e28dff1c9c36944b18962253237ec7ff0ff6257a059c0b3016a06da37dc71f0da718e438c412b893e1b4a094c12b0252257237cc64704f918d613e89e90c691bde46f816e8a2f145c05e46f18c8a190c0dd46ef91b21a4434046ed8c7e18f40dd45198a3202f2374c3e507c606da373c30113560c1213fc27f128d12be257849f0bd500a6014803301c91b960db8513025d15c62b8855689db250428a84ec8dc70f7c4a646e183be18d2369c4af0bcd1b4616b80b50d9516ae1f485aa84e309a4138895c8d9f1ce438e8650851f0a3c31546cd81060daa1bfc949095e25344a482c507620dfa257c4af12991b2e018817d09251b262d485e287930f2443d894885d30ba417581b68d8f020c4a443c58d8e21b41e289488d8f21cc4a3425d84ba1d8c4a346c5928a18e438f85ee8663251432285b504f9077643781dd0e5e0cc2361c465059e09da360c1210d7f01fc07142bd9a2233b415e46bd9996336a35dcca719791ae66538cb88cd7322464d466384f631d232fcc6118e915566308c7a8a9315542a4465d97822f5a32dcbc117b9162e29f8baa8b0b2e545d5455f972a2ec2288c511170d154e5a58b62850b0a145ae449d96962d7215cc2a70b0a322a153c27b0aa631da13dc49d04f60a9c15c8c28893b1274631427b8ab609ec3358bee8ab715443318bd88aa3152c32f8bc28a9714fc32e8bac8a7f14fc32d8b968a7f14442ad8b888a230ac42a58b7285630a141588b5e850b0a5c1428b4c89a725140bf855f12810b2e00b8015015e1442015c00f001a070402782cb00550eb61d68950867f0cfc3fb8801066a14fa264c9450c8a1d0c2d6870c894724ac3bf42a59256162a14ac4d3054907ae0f5829484e707ac56b82730aa22bba14bc1eb052e132456c446d894611b22a7c54f08d91ade6998d408d6b34c46a046b39a6634fa358cd311a7d1abe68b8d248d4b345c69146a399ca12fa350ccc519ad1a766618cd68d37331466a469999863352343cca119651a166408c948cff320c64a46779906325a33ac2bb18d907a65f181e88ce72f940f4467197722f32337cbb717990ade5dc8bce85572e3c5d0400b80162dfa14acad7052d07ae14a81eb155d0a565558ac28503363c14042759b1e364a058c0b116cd002e058800b16d107d613a8b4e816319bc14a82b7055602c40fa8b168cdf09d45a9466d84ea2d42140cd910501075e6c281d688db35cc23645979ade165a251cd4d0945153e6a584a28a87351c2a744bf99e6150a15fccf1057d0f5667784bf07aa33ea25fc4bf1a0d16166398553893a317a15dcc2f05750ad661682b4856730ac1594549984e0a9a24ec2b9093a154c61285491869154e2a98c42893b127462841e997ea07a214fcbf3053d0a1e5f882868aab2fb413d42b98cd60ae42aa8beb0b0a2fea2aac555181119ae5ea8663977e197e5d4865d9726196e5c2855b96de152e5ad82b1850a2d2214bcaed04e50a162a8854b05620a5c5878aeb0509152e2a58b3a8aa32b54264caab157d091651f8244858328f4122428185820a042a88d9c85030a046d242c1858213242a88d9a89930a046d144a3899235842518d56899313246b5454f8a9e357c2518d548a9f13246b445438a860f5467f4543897e342a15fc2bf07aa33f215fc4bf1a110af615e83d519f10af625f8d0485770aec15e854918790af62a98c4a8577127462c42b5856a0aec2a48c3a8577154c62442b5893a315a159c2b3056a152461c42b58aa6311a159c49d18a90a9e15382b30a9230da159c55318890a9e24e8c5283d307a4153858518050a9e2aa8c10853f0afc14f858518010a7e2aa8c0e850f0af4143858517fd0a1e2aa8c0c84f70aec13d858517f909ee2aa8c0a84eb09d415a80b116260a9a13ac54b167d09ce13982b3053e0a1c58842738a962cf2122c27b0a86153c13a824504e6156a1f6c3ed12990ee66ac84831ab50c1e67583b919d10a26448894a81a300044a38307005e03441444509894212c447d422d845a250a0a7c1c301221422097c1cd02f6053c097455980021e743ba875a8aaf070c2ac85568a771a2c29d4073838601dc0394659928a1d0c2b3465780020a441f182888cab2214448888f0a0e0eaa004c0091261123e0e1848e86ab24544a7891912360d544a1425987be096224ac009092907ce0f9894085fb073417e46538e9a00244718897126104060808104834b06944a543d787ae25321abc89f06ad194638889448153073c05444238846253a327c6e71285192e37289428c9319844a0436b86d62522320c0010eb518ee0ea88ec8c6f22cc4a746358e262512319c70f128918c641389488c5f20fc4a5462d9046252212fc09304bd18ae00082888c5320944a4454d800615320e9c1d31135189e3df89468c471ef44a3440d881a2532310c1cd025d0da61b4894886db0db44a4436f86de25221b9c37312910f760e983dc8c37070c03942ff85fe251a249c1c10055105620a894c882310444a6440f881e2532209c413129910ae215894e885310a44a74427884e253a0b6c1d102d911760ea849284ef11744a8422b8456250a114c2291285001e0038276845f08bc4a14619860e251a182c305128d0c0618089468c2719744a046118cae2502307c65f128118363da89468c1319644a046078f6e))) (q (ReplayFast.packedGroup 6 0x251a08fc715023e049428240db81b606f2473ccc70f4a3322472c943174a0a84470cbaf17891cb64a0851f0e59081e2568083040d1d5655e87548eb70b643ad44ff846a13fa46bc0a9046e250a469c42301a610a220cc4191285232e01882fe918f25140dd85b304f923164a684ad0536151a3c7c10f022207dc16c478588c61e3a2c1cbcb0b062e945d7464b8f0a1bd40df43a7874e2512225cd351a6e1114225440b832a192c20584e4918321fc1c446c790d21b1a281c94708ca140a45fc465128d22ee05580ad036d109621b844d129e06f4465842487830f044ae48b9905a347a45bc4890d8522d622681bc9167253c24084229163253c2408428915716d42d981ba81ff03f44c380fe914b024c2fb4887928a16d4443489b910a17da1b6c94906e625f41b6489981aa0cac0de488782b605444438944912b1cfc2b6489180920402198c3311289221e38f86ed0c6521fe425894a8a07251c1678502826704cc11a84f890fb00dc3dc4425800606fa06bc0d701b610923bbc947129a0a7423546418eee190243ac88509a916de2d385b70eca21d2117c943045e260c1154875806e0f0c0724873878620ca437c51504ed21b6196895c90b7251438f85d690b3098c0fe48578126041242ac94503be18d2286c8850a1920fe31c83a6907b00dc0de48399072251241dc5b1127d0cc639e83308ecb16c43b248398e7a1b1202cc1ed00b203f20d4cc71191a323c2b78c5d0cbd05d63138175035206fa41bc953104a17aa41ac0df00be0382419c947053a119417f407183fa01c410044398a6e10e2418c10f0222257237dc7430df51eb64a68465048d10764a9891708391d5607c82970f5e2b423a8c5ad0c7e14cc28c43a78b620e9a351c1d1037d18b64a487ad0c5919b64a285a70bad10f62cf843c860f0c1c35142bd8eaa0c1c15e43d5860e0f522a4c7510cd909ee1e48548848b1d441e4824504f631ea159c3c9056515463a882450aa22f7215ac3c9056919d61e4867483eb1d440fa40b18ea202c2153c751079209141534663848a1d441e486628b171d44122858a8a971d44122854a857309143a883c90572326a142c2450ea20a122adc751048a156a2a7c2450ea215445eb45118ea2091428842b18ea2091415842978ea2091414b40f98ea2091407c453f8ea2091429f8bb08557002c15543b98772153a236c3b908d9150e1dc85428d5f1d5435746a58eaa1a9215fc307057d12fe1838ce7097d20be3aa8d12905b1d5468a44998b4616940dd425d84ba12644a4462182a61882414c94d037a141414d840e8ad315a44a24827876e009a412c7531295208e4a78155045d20861ef894e903f13845e447638eea1d8a408c62d13e618a2406c93f015e040a405c0d703790cfe642833f190d200e1db803101bd1fee5dd825517790c164a38321006e0c123fcc949010612b41b447f592a624642f847eb8af21392386c94907660dc22ffcae90bfe2b9a277c94509de1cfc4f4870c8e5b1cb430447d9848a1d4415885af09c50c7e18e831f12b91efe3cf87bd910a219a3ddc083010a14023dcc0e112f603923b7c76f12951e1e2c88c7918b6319235bc3b91a5e1e1c35b846d0a861ede0eb859709761eda3dac7910f2a06ea005c751168a1ed4005475592a234341f68d0e8ea32c2c0a28b0c87730ee44a843c98ea21d544a44307860e0f244a347b79b2a0a023dac1f501611c1638289488f67016402b80e2878f11fc2114045808a00b424943bf877e0f1c4ae47af95d2044c5734761928e21a43b041a7834e068c31747ad93a61362021c02d0086124a247c57b091d11a6234894c8f530a4c3d3c2af0c551e9607883850379105e49f8581082d180e27a854c8c03180c300895e8c3b1a2c30e823e8c47188c313477f922a1dfa3abc9470fe21d5a046c9410d16185c0f989cb0c9101d604680748f33049c282478f88be25720c4c185031214823c6c68b037d1cae2fb872b0c5e061c0df478b929624643c4c5810bed1e1e69d8d3d08e6349c695478597761bcc5de4273894a0e220f5ccbb199903e60f580f904e51e0e01f851f01bd0b060e48123000d0916160803f04891e066328c788d4f2dac3538b6c804f038c01380de8e9f252c3a789428eff252c18584dd066e1dc42bb81be8efb15f40dd44dd89ba252a075c94f01d626bc214476f909215dc2fc476b9a3634aa151c94904ba24dc151476997222e623b2c10d127d1bd65dd86f51779065632581950ad91d8e3af86408ec309740ba423d929e08a421484310a0a10bc11e895c8ebb0b9416f81b68eb7023c05447598fc227d43f14757928e147446985928eab308424c8c228ea7245425c894e8e471c8c4a543c999d20f24675475198420974611474f8af217e40c5864a8e2b10c438a474d8c5e061c2fb4747923216040f081950c95188e4e586228e7714dc49f473995d22b9c399c121024e06f2398c1cb08b91cbe0df830b0eda210230dccbf19a101d603a861a8e57252c3b6862f03521f9a391c723061617e2392c329037e1db43f34723929627642bc870a8e332784291471781da06f238ac42f12b91c3e387894e8e272e645d745938b2627cc2fd47118a6e1352387c42f08f610a2383c93f111e1c1a385c94b061606fc3b6862e8e0f24fc2c085370b29022e045810482eb181c0ba86268e0b) (q (ReplayFast.packedGroup 6 0x9ea4fbc44d089e06f24f9c73d0c3927c639189428d97013405686ca8ae316a42b849ef84da07b24f6c83100b500ae018802a8cd700c424946638cc60a9c33589e78b22316a4f2c65f0cd52786424881093bb251c1db82fe81ff03fc49f49db92a6241c2f349d9894e0c7a4ebc2d9020127563a285f28dfb321437e8c86882310444a649699296223c4b449d383f206fc295859c93a30ec43bb47718ee213723f5c94b10921faa28dc9410d1e146c29149cf8afe017a4e5c57d0d91123e2ae848e84ab2eec12a8bbc938f05340b649c58cc619aa461c8c31192257a4d3c7e3139e1f9a2cbc597129526063fb81be8b2f1de44a5888f0b0224842fb44bb8b2e12ea3ecc4b108191ade4d386b68d5f2e0c4c087d88cd7326433542459706260435782448aa326045c185508d0f326434344c199321302331c9811706198a2c5c9811706162a2a5c9811706152a142c9810509156e4c08b830ab5153e4c08b830a9d14464c08b830a210ac64c082b081f3260407c44e39706138a29fcb83130214fa155cb830555002e5c1800b171e2e8a0ebc9a703ad12ee4d384ba9387326464e49c197062e323dbcb8317150ae664c8c9e822b09ac08a892e854f2e0c64c8981054e19ac4d482b888db269c23687b6937f13845d249bb800a1e324dccbc7172216124dac24d12b9196e32d8286936304ec4b849af81e2025c0de40db80ca00d406d49ad925a254a4d4c6bd18e1269e4a589a7129e35fc4918d80934f35fc25c8d8093472ed42c149a1927e141402c83cf07a61c52095c49f12a612c409589fb0bd5095612a82510379207e4a18ba71766207a4cfc4d112a5265e1488411882a265c208499d89fe08124ccc3b71309265611b807d0409264e3a185ee932322e4696479d8f3a1e7c0dd48cb8786232a4c7c3c31315263632e827a8a07251c0de80370a05262e01b830884872eec1218bbc93132e442708b9911c1261e4d983aa930b0f4405783aa9307260449f8ad30f5e0ac23aac13b025d08c627f8230852f260414b875493032a9c05b8aa892d72e6c5d7896a92ff14dc44787e88bff1e9c63e4297852e03e42ff8ad292fb25340de829b06cd25e64a287210bad149e6428527190d1a8e1438bc517b50dce64286a3190d01861b5806106e50a1e357828684f71abc13d429f8d5e0a7a339c6af0ce507a635781e8854f1abc15346638d5e198a15cc6af057122fe4a686e90a0a0f5a10cc793117e254205dc0bb009a124a106c219041a08124bbc51f128117d64a989070be90d461a8895292eb25340a08435082525ce2c78cb68ed32f242c182a10ed109fe4a3832904fe14742c94971895a07f21f6c3ed12a1242629789088d5b2dac3568b6c92df252c3b68845099525b629b8743032520066428801190d25ae2708bc48e0f1c1c3a5893e884b34d469b88cd0849183e32489cb0c1d25a63b7870a92cf1c74394895e92cb14bc347868092c7253c1e3847f00da10aa065c0c701960bfa4b0c2350405256e043841492b3098c038475b80fa1d6a1e3c3c7129d22ce4a781551165255e11c823312b915ce047805a8aaf15cc2ab4955928608d40a6822e927b1c6c39b85ee8797042c47b43c187960f0249dc8170bc524e649f83d1009e124c06381ec8d5f2fa41318be681631abc058860b16c102c60588b788c172dac5b689a316b1109669a84251a6d145e2d2851683ff181430581be813307f404c81fe926f07f449ac9a503f524ce4a2873d0c8e09f2498c5a90b5a06ea02fc55d0bc5015e02f806300ae02a2492c94707620a7401748b7995a34ec41bccbf1a5a334449388b8905f23c4416cccd199e163c65b86b88ef71dec4a5482392960c2c0df87710c5d105e49f888f082d19c639f827c856f19c415b8bbb177a2ecc5d389a717492026434886689bf237c26f46a5816e18ca1eacc85190e16444048946847b08f44a142838506253a183c30707a912fe25f83d4856712fc3524287850e0aca357c0b116f50f5641686ae879320b469042bb87aa332c66f42b5856a0f2415d8c6e8f530ad463547a7856a31a21eac3d5105d0afe67182be8cc300fc33044b99296249425c894286ff241c1bf42df85be0d043d44791916e2542366c949095a1b3225ac4b5106d10f64a2874308791d4e48c8943122a1d4c41147638f221d8a3a3c74712851b3e36789448d871b0c4a846cb85ba1b2a170c2e10f4d035e06b89468d471fdc29388010d4510962278424902320444a445938b26251a31ac63512891b9e373894684cb097413245538a92154a497c93f011e040a2f6c9150bd924b648385ea925724642f5492987e206da37fc5a70e7a1bfa265c4cb12951e9e1f787a6924f338415f491b8a6e19f2488c94b0afa0cda486c03101c9242e4a589190bf12426347868291f724fc0818977020923e618386a491df23bc4a5858f1291016e49f810312f2079202bc05700b6080247bc07d041123ce66688f1905e33741ea406380c2019c100405f80be018c100478d8d1e1e323adc01b0032004c27f875a91af024c2c088d691df331c1c28cc891db006c00c8738867b321419e8c8691d715bc4a346bd990a26d464342bd8d7a0af23cdc9450c721cf42f744f18f3613c2474cd191a35165649f888b0b2921ae43588668f2f251413e89dd0bdd0b6e4a78435029a03aa092c2db0f2e) (ReplayFast.packedGroup 6 0x1dec3f585eb129a2a5c47f8903096217c41f680af007a11a454a88cf14f2070c045894f113a227c45584f10c6a202439a83128117122449f805314fa250c39e897508160b6404541d5801200e41e8893e807b24fc0298a7d04ba251c4348a65015e1d8442a80fd147a024c0e884e50bee21840ba40399286159a004c94b09a2254c4a189190012241c2f54009929613444a18a9b0012253414889ab12a624642f584b10fea0fb4244893f07a2014c53e8999015e1b0c53c803d00aa23ec54182d8801313444a589531286246454d85eb0962122449f83d100a629f40578039153624fc057894709a2254c4a589431232133c26683d104ba0ebc43d885705de13444a18489127e014c53e873d127e254c4a58943123217ac4a68903096217bc131871d0f9a1f443e985f70c5e0024049822311f6075408682d901862a440a08a928073261404e835905460a541a58349007200f402a80fd11f6077c4ac82d8953b28cc07e495992b217ba549ca9303f5215e49f80af09120f440298a7d128624443bd87eb065207443e282d910ae17da07ac94f0136027418c8427075603d438a4a9b929613444a98943123222542c087f509de063c498819f111e17da54cc7270b3e194254bc25d01360a4454b404b837a0b0c0258318952f251c434862294f305f453c4a9588d209da311c94706321e4c3f982ef8c46251a176c2ed05de1ee2549c253049e06f2548c93f10622574136805a951f2a145a246738ce612ea546c96715171cd42f743dd82220f72518cd430a85052e0a588b081cf01f40734761929624fc057886510c61d8431785f70616024c0e88a3080af01f402b4a8984c61c9c06f460d8616147430649b98d5e26e246bc94b0bee137442588d6950f1c7c31948e1973223845004a858aa616bc50c4641865e190251ec93f14fa28f2541c94d028213e404b8412950324fc53e89d68817252c49f82d9037a23ec0018093081621142724a7f8ef617da53ec0bf01aa0c622b9c93f021615ca53dc94f029610d40754a49846a292251dc93f02fa05ec0db85c5147529e60bd81b69493050427c46d180a21b42488c05307a21fcc18c46ab929624442d486cf044505de35584f502ee05e41118a4894ef1c7c5394763913a1d8a4fdc5eb13f6179a53ac93f021624ba539c63313be17ba538c5a70c6529be5e2829e94a71e9c5294483890625424c1cabd130529b664882b894d72634150893894cf24e42c58a6694d315bc62e4a6785422632532c9470f261f043134a6398e215bc4f24a61875e1c5234fc30b0d3e088a39dc83101c5165624c897885031cec2ca41d783ae0a024fac5f913ea139252bca5712891c4644787108ac321e42b0453d8cb614f414349e18a6a145a2b1c56313c1297e66682be94bb1ea463e4a37999e0afa392c3290e4a14bc3ac45618ac228da0b7c6f1037614d439e816e8e4302dc2d883cb127d19b64a287210cd9239630f86368d2f239450041ff95d207fc57346958d2a1a5c4af4a5b943e280252cc9f50fd5295e07c829715a62af421ec7210879295607c849c94a731f4528cc91135d293e65a86b882532ba40948ae6882f24fc29b874b082d293662d89ce905f1aec4174a1f97222e642af8a1e949733046684a498a52074a4e7c5550ade285a4dac5b3148924e65c8854b131a26fc2a7422d8036023c11648b78b46273a343cbbb177a095c4da4673916e150a172c0b505ca24e215ac673056907a60f482b48ceb19cc33a427583d219d20ebc1d704e90ae615c868693830ae465749af857232b2058c0b113810a7e5f0829e8f6f2ddc3db46718ce22512285c2630a15159e2b389449197232c4a348c58b621bea330c01b002e2312015c0ad00550f8e0a2866085bf0f8c16f47518f2a1d424b5c96b1371197603389ae84f7197413d4a47888e112416c4a4590d21ef24f7c93f106227bc4ae4a4390960f72520c93f1062203220cc9430afe1cf420c4891927e043444846d58dae1b5440848c3918634da44ac9430b02225251fccd1196a32fa154c2a90c5528f616c81ec9477024407e49f780f6053a2a7c54f04f517564fb8d348ba317543a485d104460cda4fec8f919a227f24eacbd11401247648e89d4945f2f1432d4115822a24fa4b5ca2f12d528e665a8cba916f0ae445b455183a20c2a143c551050d28de4248630946b138c2af465d8b16138432e41eb83d60afa4e1cc8f138528ce0ef85ee94630b6447d4a2f8a7a2f12133c77b04cd28b656980f8942b2ba45738a150e7119c64988670945714bc2a6405f80be06ea3f0c3e10fc1260648389528a7b0a845d344c7930209ea226cd351a6e131c227844d0a7928a613780fc944f31c463c45678e7e159a512c3c91a592606402865c900332146438801130106a64e186bd0351288e63c8a16944302dc13e4a1f937213845e24a1d816e09f2134c123023d07be4a1826903dd286e5ef829e94332dd43db4a17991a270a50ac1d103fd284e24e84e2800f09a40034a11934a08a24fbc9f71a6d283e2718b9a900b138c2c243d5990a321c1ea880512bd28366338c7894171dec3ef4a098b0a2632503ccbb140b32344e18ca88c970954002864a93732e6c5d288e5175e26e2501ccbb11e528065ed828693ff138c5cd8bae93fb249c35888b91a5a34ec2a1846c93f312ac4ae455b8ab6)))) (q (q (ReplayFast.packedGroup 6 0x14c4a78155091202bc1e880ff15020c64048809b14f206dc0dc83f1012a01bc458821d025d07be43b82ec807b253c07581ef0e2900ce01984d1129600f41f68953122a149201ec033129e0f7c4a6403398b6002426889531296253401982a3122a0a54138894710d224fc13780531296097424483d101fe2a5c311809314761dec54a84e5109200f2151c033129a03d4004427195a603e449f826f00a6122426684cf015e0f445e8857301fe29f40808891147a0524088810f09fe050415184a7080209c441842a38a9202c40058b91173a0adc13a84e10126175466c894b1a32254c48a858f196a35b452481d9043e08742928361174e350c6518bb3168a2f245428a1b13121e9c5008c650a8231fc4d78677197e13043508cd111f2249c45c86b30772075c25d85431a7634b4693850512ea22b43c288c109c90a564a9892c84e3071c0b640f581ea253c0aa893f04de014c24484cd099e02bc1e88101147a2a5c088840b14f503d64a78155127e09bc0298489099a133c05783d1020228f4087811114f603d42054033928e252c01985b111121e4c404420394f209da0e2c1c7008b07144ae40338912251c0198a9502f605f446788d108d213444a9894b17a2133c266894d18b600246b68a7304c61c9c38f871d157a011448a89fb0a4a23fc44f889d126218d43a485d10446259c294888303a60cdc35587a10bc214641974045929e05540228509080220944584045929e055424482971a3233644a5858f196a25d410180d9129e0f34188804484070d846518147174e246410182210a26026c45942038406084c1198237047222cc075870f023e25743bd83af1132290c26e4203840a080c03b8403036e026c01c414789c22e442a480b1173a2ecc5e48a1b0f4e253c2398d29055619bc13a8d43168a2a144c48a01021331942a08c7f135e19dc65f82b90d4227f2022c039080609c2019c4d11296251c4a98033122a1494447875105821312019c94709a2254c4a58a730e3e1c9c55e871d0e52098c2448009129a346426784cd129e03640aa803310f6011448c8355104a243c4898ba7013629ec075870f0e72100c20082710732051c08f810906ca25c40ec836082132f4462d8b9105560a5c2a480b1173a0adc13a894707aa13845d98bc914361e9c33f894f08e634a466c894b0b1e32d46b68ca30546130414a8699069623e4358843715a2014c13780af130a04240488348886f2f442708b91052e15240588b9d17662f2450d87a7151e26245008c650a8219cc4e7898d0b0a1abc5a24045928e21ec244800901b2253c268895314e61c7c38e872704c6133c266894d0bd6142447f880f09ba1dec01c8403086e09c40a3811f0f9a1f043eb8593007e19343dc863b143a1d2429440338012253c0aa84d112a629cc38f8263129a097439a8009129e055424480d9128e13444a9894b14e61c7c3938abd0e3a1ca4131894d1a3235b425888ff006624641aa882512262e9c04d8a7b01d61c3c1ea873908060e6435e8ad100a609bc05782d9021202440478a79008a1b92019c489001203644a3894b04ba00cc568805304de02bc1e884510a3a223c4b481d105b2042404985f70f9a1832019c94d128e13444a5800914e61c7c278875500660d84651894f08e6122406c8d2917a2316c5c882ab0e4e2af414b854901622e7415b82751a3233642c78cb51ada09746a18b45150a2e645da858314361e9c228851d0bf91cd62f587bb104a03ac20184010e090b062be832e84e310c421784350e2a255c13881fb00fa0b040de4705926a216235ecbd118b62e4415582970a9202c45ce82b704ea13845d98bc914361e9c33f894f08e634a466c89471296163c65a8a8f13122804632854105721a6447c86b10ce6273c4c685850d5e2d12339c94f08e634a466c894b0b1e32d44e08cbf19a2249c45c8d2d1a7611b46a185428733055426784cd079a0e6438a895703de07ec0ed851300fa29e4022c045037918363e082ee80672534244800901b2251c4a58a730e4e098c26784cd04ba0a241e6838b07321dbc019845089e325344a384d1129629cc38f800903b2122468c84f106c2328c4a7847301b234a45e88c5b17220aac3938abd052e15240588b9d056e09d466c858f196a35b46a1860d0a3a2d145428b99176a160c50d87a70bf9183612e84508bfb1af44b4867f03a2130439c86990d5e23e450f86b114020ee463281d70a8219ca1b0c35906c20a4c2b3c0b3075513c624480d9128e252c539872704c6133c266825d05120f341c583990ede1144019c94f02aa147401f8783106a1ee404280830e0a07440de8033024600d4238811f06262572205c4b3147627bc0e381b8862712cc45840d981b202fc01c42ed920617f2100c3290c19022e4ae895704b6080201dc08703f500e64a78155084d002626889531296250c48c8009129a022c1488039127e17c41f68489007602ac53c86c2807700ec004803907a224fa01dc4d112a6252c4a18919001217ac0458039096226b42f883ed05da253414889ab127e014c1f68489113a227c3c888ab14f2215451e80ff00762a0a176c94f129a26ac14c893f00a6250c244873d12ea1e5c2f782d904c60bb447b83190ef6102a0eac1df00b5022e004803903aa252c268895312862464244825d127e014c4a388690c46) (q (ReplayFast.packedGroup 6 0x2f14500809f1946042466c85b30b6a219442f862307420e4c01e85930ebe0b84049803f03762a7424981cd01b106364378599082225d421784330862133426782d9012a27bc31d83af04c61c9c07187b300ee0d9c53c832b05c2028418c4147928e21e428f818d0ebe051a0c6c5a30e4e1bb424c818d0c11051e0d08606824f13940ca8813101e080206cc40b1511027e40c881d10360bbc3e687d1099501b60f08686807b252c48c894712220bbc40984e50faa242a014c5a90b5a134401482f1129500a62cf809f17a2138401e8b9105562af414b854901622e7415b85b119b202dc2688d6d129a0024244894f1a5211cc2678155129632d42c78d1901b22e9c5d98bc914360ad46a182770f222d14266845f128e316c5428127028e1e9c4c48ca314020ecc256808318ca150463f867705721a6447c86b10772075c25d85431a7634b445c892719a232fc4e089cf131a16143578ad100a62614137806d03720d4c014875b0a0a080c0de40d989a2254c4a5894f099e25342398d290b3e2f4401e8b9105562af414b854901622e7415b85b119b235b42448175123212c46a182770f222d14266845f18b62a14093827517322ed42c18a1b0f4e03643bd878b09ba177c40c8ad11946180a06cc03911660ffc06c409f807a2534244820b129a134401e8489152a027a105c6c3128d0786192824c813f250c4ef8953129607843fa818f0f2224c43af809e807b00f44a380090b3e25342328531063a0edc28a85a90b5a02dc2688a7304c6252c178894f099e1044218828311ee0474266831e84070ab4213403d97a214540bd817d0b3e2af414b85b119b216a42d680b709a235b44a6800914e6098c2ed894b196a163c01e84d112a600242cf85db12961454539826302f605f42d88cd9016e35b44a68489040605d448c8581129e12c40aa820b129e0a243c5877b11660884109820500ee29e41ca82e084171624651820b0422144c11080a108450846524821115a2014c2ef878b0bf21dec425880f10260c64488875b0f9a0b0c17742119492350c4a784cf08e634646948b91157a0a5c2a480b1173a2d145428b99176a160c15582b717a2286c15a848908aa13341c78411085e10cc09380570d5e004c0138a1f00ee280453c87a901421aac0258c5a841705f41708a790a2601dc0398211040900f65d382f1129e00f41628ca3041600244a680b70b3e1454539826309a216b42d4894b05e20e5401e420b8d5a05ec0be82c51946253c26784d10b3e252c2c78cb517a22af414b85b119b202dc6b6894d0912144c05080391a3210cc21a814718b61334105804a8d5b11541c78d190822051c62d8995050710d4161898b0a09082e47b811d023d00f64a78155099e05f424482e114f2144c03b8073040a082c1078283004e0ebc1dd803c85e3254c19782f08c071abc52d86aa8bb71454539871d0e52277c26889531286252c3fa81750e8e078448c88ff031e19c40cf84dd0f16210c18588930bb6173c4af851d100e180a355c94b196a163c08446a7827613e2344c13b036d11062208447106101b6036840f00de01a40dc467392b61032096c10f02220b6408dc141081a103c2248784812b24fc07f88fb04da044408682d902821034207811b0f0901b604a806d0371046e224812d0236111c16c82a30379193649f83cb04c618ea128c14104a207ea31dc93f00a628cc0f645fd8ef20cca216c2ad085917863a9894a8ba31c9c53844ed8b4e13b227dc0ad092513c612d895c886f130434c440b80ee06da202c4b31061095e27f832b12ad08064a38849040109365dd8bbd04ae0954126832b10d907be39481ee85f71a9c35681be85f31e3434440dd85f20bec06e4349950a0d2414b440184c61c121f8c68f0c250c4e40783f0824f253c0aa8ae915ce23b409481270a0a0c4a1f8c81305dd0f5625984288733252c49087ea86cb252c1858771037d0d8615681bc8697167c55e431f863e118430c400985c600221a4c4e915790cde01f84508623254c17bc90713f5015e27f805703790bce203840509f10bc648a852485db205c42042c183b21d52151c07d015109c60db85130ea9080e4a985c7113e227449884ee80671c9c01940098c7200220bac953125504be4a7815511610366110821309f1027e4a9894b1286246439f87f509de17ac3a389310342067c26e87eb101e05d2019c4990c65002626889531296027c48a800907da1492004c03309a2252c04f8009129a0a444d5829912a6245414a8489025e1d5406c893f00a61b2c45d81b70122130c16c8a490a1104be0ed820281eb1a9c356882281b3036400484d112a6252c04f89150066253414886d10a261d540db81c30b5a0cbc29240d9801200cc268894b013e254c48a8295129a0a6414886d10a261d5405981b700ee29cc27d8727040a209c27f409f8066002404f894f01b20f7c4a6409f929a253c368893f04de014c1e880ff012203d404f892881b329dc2688033129a0a44244800901b21b441db812f129e0554289827105221b442898755036e01dc24480d9076e12c45248503046e08141318a7284e309c445884b90bd509c62018435080213e411b8502825f00cc00482f1025e253c13883df129909c601986d105ee0bcc004894d0522144c3aa81b7016601dc5448a72825f24fc365893f04de) (ReplayFast.packedGroup 6 0x11f4418454f909a21444af454186f6257229ec8df12fd14662c78ca4807b253c01e81bc8a1b25340de829906cd138e01b810d01c112ae1438a0088db2214229414b929e06f4282814a888722940f24423999e23c220fc26f0ae5102e286894a864b0c944ab43ff865e15640dd43d59072250a030c06108d50d6e39b874504450d0e3c9880884ff251c3c9827e866f2e6440f8bb50ed10cce1318632865700244a0431f8aca21e4415431d853a0dd2189c50505c306f427f89c6850f0a5c2a48b6114322e6c29f896b00690a0e69d82718a8611b2136c4d10a4909364a086390119084e2a5853c84232e9c2a7420b918634d2101c88f0aee2102100c93f012228a205dc1b705d202ea0f9c93f15a61ebc14241e18b5609c20d0c2890126174c49f80af022623ea0cacc5b14c50636196845c825b16bc4a041278126179407e4109928e0ec441940fb92a624542f840d990e6251a069c3df07ce253c065c5c312a5027e1a185f080b3245c2ba86ea80972af449f8ad30f5e24e201ac2970a922d8450c849d09c6287c5c8854b050e26fc32d400985c61344004803507da276a01ac4d100120c4401a894f09a200244a684890096002401a86fa809724fc029885507a20a5425c8a7b015e24fc4a7805903da043416c803d8a0a0ab42154035816e253c004871f09a2254c4a68489006a250c0aa894b052a20941aa8a7b11a622c43bd82af007a00244ef86c4807b24fc029826f05b215cc08084c30a0a0a24049809100060ef453c830b152a18e40f9403589a2254c004890702ea252a014c141086a103a004c63912962e44155804b15a603e42a480b1173a0adc49f83d109a2254c014885500a6253400480af03da016401a89150196012c2688953005224fc42a83d100a603fc049894b17222b4c07c854901622e7415582b7006a24543bc84e5007a254c3ed87d10a32027c17840cb928e119429889dd01960b0c060814101a6250c11a81fb0a11034e2e3817507da1f6204fc93b13f500d64a6893f00a613444a9885507a202bc0f6810d00b2175408787af099a252c56980f91ada0024244894f1a520f7c4d0803512862e940ba8919176614242a3840f1a3211940a08b45128e316c0de8a85055a1da44888675013e328c04a8cd917a218cc50d87270f4e2af44dc8d4313aa1aaa04ac793148901b65248056809700a43a18634805313444a9894d00520fb41ef894f129624542f8403d8bfa252a01cc14103f500a605b894d001200a401e806d09121344014893f12a602dc029803d129600d448a83d104de03f4049877906661394234894d08ca00e4569846308be218c66c8d190b1e016465a810100121ebc4488bd10baa012c6938d4318b62e4407c854901622e745a28a8517322ed42c18a1b0f4e0aac15b86751ada14942f5814710322af465186af14b60422036c411127e014c1e8810100da034c16c81410886112420684ab099e20c2036c3d100a6122418c80fb01de0b6422484cd099e20c2025c4cf055a20c4253812c8073251c48887d1062617aa01ac93f07a2014c137805902022534244894f099e055401a82af1476012c2cc4035929e00e418c80350a09012e22f8463129e24fc44888310a0a0f5201ec029016e13444a98943007a171c44f889d0932012c2688953007a250c2e38bd1172200a456980f90a9202c45ce8ba5176625345a28a850ed2286c44f889d09322af449f87af0d5e287c50087a908ca316c632854105560adc15a8c7f0cee0ae4231845f0b0a22ac66c8d431a32245c1e88053016e35b4004894b196a163c3bc81750a121a6447c80d91a4e01b40938093099e11542328c5b08c611a466c8d19127e03fc082809504da0444069844b081e042409d8ca30b12207440d8337017501b64a6846508be118c62d8c650a82250c2688d1912a6171c44f889d1156336463f8677057232d44a5858f0d3223e45e88d4300d9012e24484d112a6250c2678009082221bc49f894d122e0f44029894b0ef205d428487d90282012c0698095025a024c31d812704c60edc165864d0379012e26889531286245c4a68509127e12240298009063203bc04a812d0126049c326804a824f250c4a5895302ea245c19984e51026203c3e287d105dd036626889531286245c4a6894b0a1224fc2e3889f113a22ac66c8bd11a8634641e88053016e0024457806d055a107c207814105b207b447d81df01260d6a036c94309a2252c0ba858f196a251c62d893f07a2014c6b6894d09120c64488809f194626bc65f8cd1124e22e435b8d1b11e2333465d8ca9139e2634267806c807b2e440148ad301f215240588b9d174a2ecc4a182ab056e2d145e88a8517321da45d78a1b056a02dc2688943129e24fc1e88053129a0024244894b02ea12c40c684d112a6250c05b894b02ea3464258891917a2350c4a6894f08e634a449f83d100a635b4004848908d2119422f846318b61e9c22a84cf007a18f438480d90ef60ab404a8093024d036662d89471296163c65a83d100a60c64488806d013e2f146518a010212336442f86230ebe22aa01ec4cf09a2254c4a1894b02ea12c448c893f07a2014c05b894d001200f43bd82ad025a025431d80930e02049a01ec4cf18b6251c2688953129605d468c858f196a2534239893f07a2014c05b8d6d0012122418c891100da))) (q (q (ReplayFast.packedGroup 6 0x19ba145c9450b3e1c9c3a18639051524460058911173a0adc5e88274923b03e42a4491b92920b14326491197a209d447a8b91107120964a18ba709c22092484c943174a0a8441242dd8e3e0b741ab89171156230444e85f091fb0a6429848f5974e250c00584e10cdd1846308894091d3253c1ef867e91cb252c3bc82cc91bb1bb44a0454b896212843c142118a9608420cac195128d236e1a289f68c1f183c4a04201927e0f4410048ad937a22b42d548c391be2422460c4d112a11cae0b9872a9163237c4b281f9037d110e0f68289088508465358210915b251c14e88ca81a30a440684201927e014c10048a5812e13e2228c94708d225dc22843c5878a1e142cc482d8d7620b20b7c8df02dd226e02384c291331d8c0dd4041927e06f416c80410201225e26883109127077c31a4385870a0da21a1c5b106850d8e4a0878d0c721c7c04681bf0a3a0d8c445c523028a11a4206488982ca058439e862505f1182601f86088fbb22ec16c807f1219081e0a084ff040d143e65286bb0a1d05ce0b987dc91071e4c39241a98352285a3edc4810fb521ee04189708cbf285c4e189a90cbd19364a483c30c99184e01681b689cf28b43b6407b929201ec27346118c22184a43bc32f12a521ce4b289e3121121b6574811315cd21864a6829d08ca0f7c33983670586263a42cc0b704f91bce379823b12850a0e45c8282864f0c9c192485796b216bc41d4497866e286a23ec4b9092e17c2101c849040511d623a847d12b915d62ba85848e1f1c3c356485592961de444d467f929e0ab421986be8cef19dc33f89a918f910e621c893e9083085c10f80fc893b0a5c24e483f80a60f4407f42258972089241dcb61143116862d08abc8da720fc4a2459b895a292216ec73d0da5036e4a382dd1195035606d82d901aa0da22c6c0e10b1a166a41ac63912810eee1dd8a60905707741f0426b84d629023a9c753128d209e241891a904b2ecc5e448238aea282240bcc710ade288a17cc63905f1156e5c884e10ab51f9e25c85f68f571eac4a9422582ae089444a417382e61f9a40ac5790dd51f86663837b1991196e1f680fb0fc1162e2c584e10cb520260a089608f3f253c3cf8414900f12c425087048fef1c7c04189b08feb07244ae478f8256253a36dcd191171191e4a484a507020da231ec9410c7a191a154c32f0f550a3614682a88c4304ec31043358f1e10ec21f883085031fcc19a8946833324fc3a185b10501065e0cb81990db51fae0dd87b50f4113b627689448fd3053421447e581f6253a3f0c6e3129d1f6e1ef8598850734b4359828285a31194168461193d218420d6c7dd035a1f923ebc9450cb218e44a047d5929e11d421786be8c9f1cf413e41858c9e06142b643db828a0f6a3e6c4b109421c123dfc52b0d1e0bd229ec88f0ef21d342fb83290afa1ed429e479f919a23923a5c5791092210231bc94f12421de431b4521927e14dc447874b0b0214822cdc8350b361b9a378ca4710611a1e4fa894a895f13ac00186ac893f0cbc07d44878962127c0ba4479897212ba1e2c479090e2572191c29b01da0da2115c0930b0208aa05ec79f110a1bc443383230a6a02f44a643238c8a25120b5c2d712a102f60b589470de21e7c4a882d7078a1de4442846511be02f2113ca11044d02f64a387dd0fd202f419186868f5724542f846f18b6a2512313c8f10a1f293c667416b82d6251224dc49b0be105ae2da86270a1e16d43df879f0ef222143d5816b11be1fa2313c15b02a21bc2301c94b0af2212448c8a591215111e46d84468687222c1a14495928e0b5c4924447912e12521c4c9470c06189a084c94705ae042211cc239088e0e2237ac043036d15d614b85748d5f1abc4a046bd929a25d44d58028897312e44a7892312951aa627086f51285172e28f87270b951426250850912a511b6049846d1295150605881f51689144633d86bc89ef205412e836909ee150208dc11b129905de35481768427084c01a42878a220a1a05dca79017512ae28884aa86570cac4a84147828e2502019c033128919060af86408b2b16544a24507910a141a20fc41f127d1eee53b8944805300a44a645d18ba225123d9ca9912891e8632289e0887b10f44a247218b4e1c822b1c56312911e2646e891c8f0723f44a942fd8c860bf2093c1df024d07be46881ee85830fac160477194e62512356c6ad198d1db654289408bdb17b44a9476992a6245447a42319286144c11840df807e037a370c26f10761b8213cc2790bd51d8649e89448eab29344a3475388ca00ba3a4c2bf199a333c2c78ca50d711d1e12e87ba8e6b12c4163472d950e251238bc94b12421e22387c1d109d51c263c6823e8e0b27ec4a942cd859a18ba37dc99312891b96013806c8d8725142ca46bf929e10ac4cd84268d7b1cdc33c87e08d6f0b8c2fe42298fe21532033c06700ba08a2283c289111e141c4c346ad999223bc38b46ab8eda0ed43ef87f70c311a1e01f83008c9b252414e86cc84d3253403f811f8a0a104208ec11f04d20474282464792821854396463b929a0f7c38a83d68c47042c35f4603939217ea2fec3b31309176e0598803036d08c611889428ba7252c44289150ef21d322e1cd6d079223a435b459383be1e5a2c1c9450b3e25e22bbc647128915d65ac8941168a16bc509455988ea) (ReplayFast.packedGroup 6 0x11944a783df0a0a0d9c13486bf095212942ac80e4861b1dec23343038eca1ee2180c94f07be041c18685050cf90a0e4a783df15a624fc3d784ab18ce1d5450b846518f231c423f83d10601038623980d91292328c2c78ca91976334466680e084ff12e416d41578fde1fb44a981ef07c20f6447f85ea81cf1aec04b8cd301c30afc1598282817f253c23f88e8801b007c0118941128a0c0c4a089450046007c006827f194500364a5858f196a055c5e8894512821c7c5c8817d168a07d442b8b990b5e2d643938abd093a25844138337143615dc32c804b18ce23d46548cbb199a25fc68c8bd1168a07d44a0817d10ae209c4a2871f17220cdc50d8497173216bc5ac8727157a12744b086770aee19640258c6711ea11dc4a5858f196a1a64159894d0fca115405f8457127e008c01081c1057e038415d86b9061e25144a6894b0fca11544a0871f017e138400f802304c61c9c4a9817d0aee196449f80e708ae2f445a28b590b5e012c5698abd172200840e084fd001a10ac62e89af07360c02215cc7110da27945d3860306e50c3e4a38195135e0f4418043039292020c1d98a8884ff020c1d98a8882af2f444a289410e3e2e440be8b4503ea215c5cc85af16b21c9c55e849d12c215dc32c804b18ce008c00f875509fa06a40068a2681c325346a185c2817f03844a18953128a05f42bb894113e6253405f846908ca251c434860304fd02fe4a6801f0046098c4a089450e4e05f42bb8659127e039c4a181c1126616cc20e894f07be27cc39e8457017e12c40ba894a81c3251400f802304c6250439385770cb224fc086839301c102fe4a6894f0a0a104412e89750a1a06f44a380bf10d21e4c215842705de12e40ab81850651039e08580e68603253c4a6893f02020434085850508221afc05f82d912ea053425884b5085100364a58455128a25343f2894102fa254c2bb86591292115c49f80230042007c0128011001e07040068301093e26bc0ae815f128e231c23689b103be0c3a180c9490e4e1c743948263129e15443e988d911c61f1c111863107960c041c985db0f7226ac04282d906062042318c94710d20bbc2678393099a09743dc8335082115464a789490e4e15444a789490e4e098c1e5830110d202541c985db05961c044d58085037a25940e8873512e915464a38869012a0e6c2678393099a1c043dc8a8912ca0cd4042841104ba29f4318855105b10c3e18780fe860712c44ba4301929a253c18184cf0726133416187b9060225d408789d88fcb0fb41ef87e4936b163c65b8cba936326bc1db8300935f106c24f49ab929a0a6420880ef061126864ba897c9337251424f85b30c650d963df8364932b25142d88568815b1c7c2004041927e02b402049938036006400982630e3e015a1d1c3a319b124264848b91066d236e63288da89b714e426d498b927e1ebc55e8ad317a225042d78b45009609ec41c8ba6931325043c681bf0a3a184234fc69f129109361268940922f18e44f9424d8e3e0932438c94b111e1e2a436c86d054d1c5e4a5888f0e2d20b643887bc8a1f319c2aa4421922e108204bc82d0a1d00ee04b803a91d7252403c8368865b0cb44a245278a4e23aa23bca6d08ee0ae237cc59f0e861be2161c947037a0b0c37346e9852e215c5a346e7876e1b9a123c94d036e1ba409d8246930b16bc52a8804925b2d64496497f99a232fc47eca51125611de4d48c78820f24fc1e88890815724fc048805305b202ac083445d88ee1172224c947063623f2139c70305e10906120844904e50c0e4a3831b05320c0a4bcc7430c72274a4bbc15d02be00ca3dbc4a713f1182e4a683df0821045e2ea811708950f7607883dc852f0a5c50c87b70c1612724b8c94b0b022562373c0370dcd25ae4c6812d1009258651a86a310c2211e270893c8d3f0ecc3664695968a03e21f7cb450b090f1e1f782af078d19f64a7847f0d7d0d2607c834915a5136e029867c865b1c9c26d4325908e1a5434f425784ae0cb427f4257864a095a4adc827103d0f760fb80ef07b925664a5888f0bed220e4428882927b2e94402456d92861cf42b6493b882626ac207493592862e9c2708baf14dd03e607c8a190f6e182c52a492d923a2d843db8857168e295224bc2ab092d24963578827056e207c492492b992626ba488cc9313810ae664982b88f5332444e046778f5219da47ac7a918fd1e9e3d3867691b71e9c63f429f978e0a7a430cbc7140115062a08b9c907f15045cf400b8a82002a058c0b11739209e0588b9e8d5f02c4005455f8d5e157a2c2c6af0b09154e3578b9a852f0a5c2a94549852e152207cc0f90aa514f629e894a8a231d14288458b859e2182143c2870b15193e0bf85ee85530aa44a9449f893e254a191c32312911146327894484270a1c109441b8f2626d2051c46508a1026e051809b083610523edc7db12a11fde41f893e8f43120441346c984c61fda310c1d90c4108e62538238817302e446d464182b619022bdc57b0d91126e1f6849a8f2b1e543d0453f927e2b4c3d7853e8f7b1e4c3de434b86962b4a229c45312951db64a289410c72295c2a480b117a220e447a81e9143624443b68b4492530b0448d4497856e125a492ca1b03d1125e24b81e892232e7c40f428b92822444058854901f20a5c569828b1579248e4a18ba709c2)) (q (ReplayFast.packedGroup 6 0x1344478402f928200bc38f86390ee100be4a7894d005e0b7c4a8848107be24fc05783d100a61adc2678345099a29e43ed845f028e041c33f841f020210140a54147928220e44a1402f805e250438f86390ee100be4a6894f168a2b4c07c81f502c6252c4a8837b12421344478895b174e0a5425c8907090205543e989db1366133449f87af196a163c63889410e3e11cc6948d4319b234645e88925143600bc4a38c5b0ade1e9c2ff8a6d0d3223e435883b903ae12ec2a18d3b1322249c30d87a9102e31942ac814706f6058c4a58951129a248426888f1129e24fc4a0871f099a26cc483848102aa1f4c14a84b9005e251c1ef83550ef602bc0be817b0a2a16242f782890cf219ec1da4147875a051c2eb402f92a2253c49f84cf015e0ecc4a083df07ce119414e86cb02f614542c485ef05120f3c11e8439005d08f6137894f02aa12041ef823d02950dee0b189511296250c26888f082c7058c4a086390f7501166638cc90d5a0e0c1bd80448a371dcc3c5416392a2253449d8ca5129e2d140fa89410e3e11cc6948d4319b234644a5893f15a61ebc07c8cb509a22f444b28ba712b6249450d854f128e316c43587a709821a7435988f919521ac440b83b918ca075c12685590976147c2a18d3b1322249c30d84af09d6005431c86c50a361d1446881628a9f25344a7854f127d10e649f86cb02f60b144c784390fe6024453c867b0cf2282c31549659072250249dc9411072250a2a7c9510c9a0f9c365854e91d3251c62d88e88d671a7465d88f90d5e1ac449383b91322075c69d854309750aee66682ba87930f2435948b9879234ba42ec8b90d65210e45c8d2e8fcb3304669469d997e1a72357ccbf19a519be357866e85570aac33742b78d5e0ada005c00b056d0ee66b683b8897735b425d45e3810a178a3e9c7050fa51f7600887dc840f005410344a5894a254a192c8430649015602a894287cf21744a843d587ce1f92193c3d5127d095e19382568dcf1b9c4a344218842253a147c341051d24862688952844f089c4a14621927625321e3c3c7129d157e2a9855e87cb0f94310428385061d722a9c2970aa5058e4a0894d07be331c66488ef0e1e1ab4426850502c62484291814111fb11a41eb442991fa10a22accad3168a03e455e8558926b019c3ad443d887a2af2499c93f021a122e023844285a7253c24582d28e1b24fc0578949021601fc47d805d0e19248e0238a750a0924866638cc909d6214427a460989821a6a17fc795130505fe0bf84550c120bfa2a7c17b05890b262a7868680ab024402a82c891fb12e453f86be91e3254c48c82948be7238c2f9443f8126290221dc43f08761ce2474cc65102e32a2396c5b10e7e18d227dc8ab0e590b9e029817d05ce13ea3f7c7ef0e1d036e4a3829d01b5103e12e840e91c304ac3bb443f8e7210fc094489b8016248a436c7ef089921ae62d894718e215bc5294199812606620f9cabd03e5217623287da8ebb31c452e87348deb1d7437a41a998ce31e40d4485594d22712416cc5d13c91c6e38d8a8a90231fbc4f246f3977a1bcc5dd47f5803a006c29347ef82c2058c40047ed82ce05a440047e78026005429347d3929e17ac37184b911a51d5649f8101099e0cd239aca5114d2131a324c649175d1b6e490857f10a917d64a989150be91a8632f8ca88d2f233c2914157974e055c4a146498aa62d12318ca0f1269185e442879d10d5171649f85c5040206da2f0c0b903c1176e6528a50832f250430b81970c91174650b89108b87169c4164587816e18ca169ca7b00790a3e169828e8ab3039c2a98bae850729741414555998e0e0c66444c798ca131a2a8ccc719921c3c1c1837b0fe9055e507815689fb283c51a423d811e08f2263c8f511f912a636d8d2c894b0cbc2e34477927e023c08581e488af250c27f85e0845b250c009822c8873005c00a893f05b202bc44d442b911a17ca18ec4ad06390f563a18438874f2534282860a86331a3c2c3430d92862e9c27084c686072954180c74315a50afe40f833710722e42141ca510f0e24aa138c4e111c1025e2d78a0f0b5e2f4404b88390d2e2e9c0abcbaf01cf138435140e1828a183a04bcb9112c1009604b88f08047279442e8372804325042d78bd1168a262c1ea804a801b25142bb800d0c662f444a0817d168a07d442b88270f36207c50d892516b20e9c56985af0ba22af449f87af095619dc4a1898b18ce23d423b85ef0046008400f80250382252c4cd80e11a3216bc55e81df0ade25341418d43196a218c43287370e8a35b40738d430ade34a44a78cb51296217c4318865157a35b42d7858f129a055c34c847307be0a0c3d48cbf19a20acc35882711a7634b445c82bf199a32ec6548cab19460ecc181830d032a0bbc2b980bf103a0c3c0de40e7929232941d98a51197e1a8465480e708ca0a7418487f3061a1d943dc40e79a52253c0ef893f08e60f7c07381950ae602fc23f83d1020e0c040de812706320b6c3bd87e681c315dc0e0800d02fa0e9c4a0879b128617444a5899b1a52253c65a8bd1168a07d442b8827103e286c4928b5915a616bc55e893f0f5e12ac33b898b18ce23d423b801f004a31742aa865f122232fc3508d191a8635b4070894c861f12d416d430d8766253c1ef893f08ca0a74184826901ca042c180830d053a) (ReplayFast.packedGroup 6 0x154c5d744db91e6146426d44f78dda06ec3da851689b71aec31344d394721f92070ca5f01c228da243cb45025a24e2123c341048d121614488e488df252c447851a80f7252414e807a88b725341ef87ac87630ec416283aa887f16fc0f042298a5a08a21aac355129510362a48b9101622d1414b8337173210340964381885e11bc398418d83960632170c01d0d260b82129c08104a60e040544439929a11941d3442d8a0a10b40de442397222d1414b8b9905622e444b0812c88431f9c3f7441f8fce2812206cb91146a0a7a202c2c506390fd64e889468637251c23282cf05320c6c30c43e38a7216721ecc73d0f2d0f160ae841c80f70ec403d43838dfe2e9a1bfc88b0c1d0dee242869712bd0dde0ef84da86db31c450d85ff0e6a294435186f3067d0a7e5378847053d0da6446878886a30a643cf41a9835232a219cc8df06722262190c8df0c4a0fd20c5c18b0dd50b7668e88b885ab31c442a82a681c3038438742c9929e1dd44a7832f129e237c210407b92920d1403d42798a921ba2134c953123217aa0f8c83f103d0776190898e836324fc56987af0abd05fe3dc88f7107904ae0f881be82372d1414b410786ee0df44ae40e190221ae203cc6b90575011665284230d7225ac0ca402f808a01e401785b112a2253407084d112a103861a8834307da0c442698947129e119416b848104ed01e60228079062213444a840d98dba1b7c2fb407992a225344a783df090224fc0178045015e0364137815500f213444a8407992a626b448384b90fa604bc21a82d9073601e206cc0451296250c47884d112a102ae4a9890f052901fe0ef85ee80c324fc0578106808b250401788c5008901561ec8278808b046c017894b008a01544a4894d0256251c14e83c3110a25441ea8465082a19cc16b87530eee01fc1b487a511c901564a7895109022534022894708ca252c1ea8599129e03840aa802f0e3e1b844a88481008a251c49f894d08ca252c1ea8949053a0f0c2bb84d10b0e01542588487096a1f4c097843505b202ac023850504d229d4033839706e10156017871f129625442bb858709a605ec07086e1129e2534022894708ca0f544a4829d078624fc20a8055129a25240228947053a252c08d895107aa119420681450e3e15dc268864f01c2253c1e189190dba1c6c3a08175120a116c0bf80d90ea60f8c13481b105920da202ac05505aa1ddc030839714e901e6491810080ab25241e1807911d616dc1b5865d00a903864a78951129a01144a3871f01c2077c32783e681c325344a78045128e252c4a883d508ca12042cc894f12a2250c49f894d129201144a3829d005e252c08d83d508ca121c20a84330ce60b6448c86cb0e3e05ec2bb858709a217ac055804704d20dfa055c39b03d9011608d804501560384017871f0dc224fc02983d108da03fa070c02f023602ac16e894281572544017894d12960f54022836d0e3e1b8431c85871292175c0ee894d0e3e00bc4a583d50912253c31c867f110e17bc2eb85b306f629e4055843508aa19a407083d683bb15cc4a78489127e041c1e88599099a218c282845f03b90dee00081bb0c2a19a4307436d9072250a0eec94f099e0554240812f085212cc21f4045808a0e840174045805e252c022836d129e05544a8848106f6046c017894b127e02bc4a683d50736133438681dd097204bc46983c5029507764a58793110a07742f5890107050f16023875487071444362437b89a225421b6c83912850d563bc8716808b21d433c86c480071544001804485cf03e45a2411b933e2542017c9411296046c017895112421c7c1aa889d113e0b9c12043559296254401784d10f550b9e31f87708483223c3be84c48237046c195811b12a20dec49f83d100a609bc4a486b7068228ec4a680af09a224844a5802f122a17c41f687910766133c08084cd0912166422f84690fee024c3bc831709ca04ac08787c50fa2090401f80c109ee17ea120c2e7129a0d042f0411b805e252c1c18953122a0a544a08949076610141bd893f04de02bc0178951129a046c4a3846504820d141ca88ad14ea2382120c11b128e252420283b3127e02bc1aa83aa8237254449f8949076610144a5802f0706254c48a877906f609bc057894d023600bc1c189530512114c4a589150be2227c3bc874d0e3e09041268328848309043da81830bad09063bc846682370eac53a84cf099a0d041a285f1025629e41f680830582078405d804d0b7e110c0498111021e031c27283230082046c103834d043a09041e2435592a224fc36583950512252c017838312a624543bc837b04de02bc49982cd129a252414e846502560d541b684150ce61e92202c9b312a10e0e268895086f7250441c894286ab254c1f683eb0b56179c03c837e858f0f84177423d8d6a21742398d26832f346c421402f928200bc31c87ba828f14543b8402f92a225344a78941005e2524004894b0b1e328c5a281f508e612046948d4319b2346449f8ad30f5e03e40a38155196a13445e88953052a23c4492890709722e9c4ad87d31436058c260869911f21ac41dc81d70976150c69d8991124e186c435875d0ab20f9c4a48565120e252c4a0871f129a253c1ef851509a616f42e081970c520b1c42580030eb6052a0b1cc710d0a29a43d34147805e25244a8894b1286))))) (q (q (q (ReplayFast.packedGroup 6 0x2942167c5d113ce16fa161c941198e3324275884d10a20fc428e88d106f504d631387870c31025e5ac87188047008c2af894512a2251c4a58097059e04d44a684650892225c28d829513b620d44a184b907da0b6c1cf82c31282047e36287bb023d04d64a38951012e0b3c011894512920f0c4a68465053a036c4a083050c721c7c35288390d8a1eec4a181df0ae60c6c1a282c5115a04d41fa88bf0f1d07564a288870b0e127a04bc9411072252c369858f128a00bc5ac8b4503ea25042d7883b196a157c4a8876d18ba2f444a181f114361e9c1af8ca3086e025c66c81d4812f328c4a2802f16b22d140fa89410b5e20ec2af8c5d128e2f4433682f7118a008455e89830a7e025c12181a908f10d7e3698941129a32d44a580230abe25444a3835d06be0d4c37189450e3e231449f829d08ca251417b865b0bae253c20a85b70eb61412371ccd903ab225c0ea46d3928220e44a38949078625144a0871f0c7225444a684650046250c35286c50ee2077c16b8345072a22b453a84ad0eed161e2d9885a8abf26dc01143e382ca058449f810b0ae604040ef83e283cf0ee40f344db89b6252a2a1c77503ad008e011894310722502011c9510fde008c26883108047008c4a382d7128a150c4cc893f0e861b144a045439296008c26887ef196a33640ea44958c361ac449383b91322079e3c481d683ab25144a9890704d217ac25c858f18e234a44a789470eda31740178b5917a225045a285af0c721eec36281f5107624fc56981df03e2039c52a8a1b11b61e043cf8619129a11cc68c88f90d620ee40eb84bb0c9e2644493861b0eba174465187e7053a10e40f3822c8047008c17b87ee8047008c4a8411f83be15ca011c02309a2254a011c7ef129e008c4a382cf120e12d437181d5129a02fc16d893f05b2250408f808f058507564a288c51281047e4a286390e3e1eec362858703a9008e4a88945005e2d643368abd0e5a09e43f78c711a52253c08f8ca3128e1db462e8bd112822d142d7871f10721b4c15f898302ae008450d879f11b61e043ae869d0bc2253468c847309a211e465b8cbb0fca0acc35883b903ae12ec32789910046297a23cc94f129a11cc68c8d290b1e292c15986b10772075c25d864f1322297c65a8cba823f25443f782f7023e11e44a0411f823e1fbc17bc8c105ed047e4a8894b0fde31744a289470eda2f44017894110722d645a281f510ae07c450d87a718e217fc31c899515a6039c3c0893f0f5e19b455e85430bc21b140ef885b016e00844a7894d08ca0f7c239829d1a3234a42c7811f196a186a08fc2b30d6213441dc81d70976193c4c884950736047c53a837313ca157a23cc945129e1b8c23f8947059e0f0c31c871f0d8a231435281df0ae625342c5829d0ea611e23f7c9470c9a25323f4ca0d0fbb1a744f38a04848f25344a482470c991cbe0a684288e57252c3bc89150e55047e4a681cf023d0fde4a784350fd10c664a58603122e18e4237888f0e5e0fdc18c4367929a119414e82cb06cd079e0f3845a86cb18e43a183648fa71de448a88df0e55008e0118cc88c0303cc4ae412b8c0204aa23cc47900790d864a780eb0cfa05341b047a98e1e23ca397c58112321cba38cc941168a2612073cba712861ea407343f192821474347871907e11f4652a870c8f8b25344a0863909d612bc28e868f0282148c21a88fc807b0b6c01e455f996a157a1f8c3f112811a6623a86be87e314741f8453d91be1a6429e41ab8c4a246444280bd11be1de42a788c3065e06aa3d5c14513111ea64968b5912822d142d78a5513fd1e9652589b50fc90b461688950808b251c2b78ca5140e011217bc2f712a5071e0e381bc8f3f1e9c09686308c27184c05d479198e2297436d46e9940a1ba44c6477d944a1ad41dc877d03ad090e50d82428f13193c25d477d89761dae32e8d190ed51dd6493836d09751d5641b864e8e6b249c1b6c9910c9d090e3ae824306d9002e2a0800a8e6320fc005472d823620fa38dc695107d1c5e0a08019002a1414170470d89fa039c49e88608dd31fd43f382548dc332d42af46698c36134c2c786688abf157c2698cbb0e9106ae0d588bc8dbf2e9c4a184e10cdd1b6e63886190c4e1ace53487808d2f31c450686968d4315241738827168a154a2a1cba71286150c34b469d8a1e1a822f0c5e112e60ae2011cc711946252452f8a37198e23bc01186b8835331c40d4469b88e6349c3b546998a7627340fc46978ba229a42df467f8abe29a42b2467b940a29a43504669994a2812324c2e70c91198e65a82b88cbf13f414f424584260844633824485c3005400c82e0801f006400787dc878b05641e242c982b6057c164465d9a7a28c2327cd3b146118ae63388f48773350c1dc462994da1a7215cc2b90d391306260869c8c4f29b434c461985721a622f3ca6d0d35178615c869a8aa7154c4d145c1941e268a2dfc65f1221159632f8caa8abf285c655455984c618ca207c4b1081d140e33182d486f70dec4a042418482252a103c01d040d0c6e18d85028aa31cb44a2453f8a7e24fc56987af0aa5153e36d894a82c70ad40b1447b9436125c0b1438197221fec411433b88f60cec1c0405f8932017a2a1c12d04f5146e4a9890704d114660aa82268a2f120c44140e1996a0382121c2430d4514565ac82a68a23) (q (ReplayFast.packedGroup 6 0x1f44bd841b08c610e2093c5b112890476219811d02fd01fe01484d112a625341ef894f122a252a014c029076e02dc4a0894d08ca13444a985eb0be212c41f6812709a2254c2f584b10be200a4347807f1289049e4a189450b6216cc2da85a70c7201fc49f832f04c6253c2f7897503be0e6c53a850d0233043443e407f87da16cc2da841b097900a643180b7168a07d44a0894718b613444a985eb0be212c41f6894d1a3200a40178b9101620adc4a28bd10b6216cc2da85a704ea24fc5698983065e2af43d786a10846253c0d8829f0f4e236c1c984cf07420e6c1d2807f001231c42b787810ba2178408c845512ea049c65188190cc20b6447d80930bf1049e4a3856f129e11cc6948a050f4a0acc35883b903ae12ec327819d1321046662d8b4503ea00bc5c880b1056e09d42d385b113062af40d88ad3127e1ebc350829f0f4e251c4a080090ade108c46d8c710f0217442f0894f090225342398d291a3221943ed83ad08be1d5c08c894f0b6224fc2d3894d099a12c4432885f10c602dc041881d04d6181c12d803f06ea1ee43b2810b10620b640a581d1096627c208ccca3140a1e9415986b10772075c25d864f1322252c2c78a5f196a32ea03fc3a507360e842678393129e12042d8893f0b4e253426684b1128e219442f80b71282252434f8083024e0a6c1b7807f0fb60eb422f8607007e1ee43b2810b106204640a5407f927e12c40bd857702fa11540cd897504c60b6403f88fb03da017402389a0833b07ac4a5419b929a12c41d980830c460b1401389a1024e11a41354049928e06542b786e0805313442f885eb18b6219442f8863005231c40cd8b9100921e044a380290ade31c44a08b4503ea215c5ac8731107e134468c894d0be2254c62d8b91066e19d4342894517a216c42d985b50b4e286c19780210bfe253c69485bf032a11cc331867f09a60acc35883b903ae12ec32789910dc2252a024c9410b5e2d645a2804917a616c42d3893f15a62af43d782128337254c4a389410d8a221c4d68901128a1cdc4f587450e0216cc415832f08ce0bbc0cf819b03460c143b386150946183c13386670cca1d62093c25d103a1b32024c9410b5e2d140fa885716b21a6c3868ad30b421272014cb45128a16c456989410b5e24fc3d78b5917a2169c55e84ab03ea215c41f82bf143600843158c5b0a1e16fc39882750f4e134423d8663128e15bc04183b3129a16cc2f889530b6a0cbc4a7847318b6143c69485b1127e0f4431c8d1907da17ac258886510be218c05b894b196a19a415986b10772075c25d864f132200a440c881d0c1a18ba014cca50d3a32ec52f8cc7199223bc427885306461e34014894b0fe21f043e387c90e1e17dc3408049024d00a6177825d033a099401488ab0ece06f4257818f054a018448b825f0ad911ee4a689450b6617c44a985b5065e253c2398b450b622b4c4a085af16b22f442d38abd095607d442b883f057e286c010862b18b6143c2df8d290e6209d43d38d191292328c2f0869d0f4a0acc35883b903ae12ec327899108f632d465d447b94be163c4a541eb996a163c0f540799292328c2c78078883716c449f85a7016e0edc390836687f70b640de80e30eb61a3c4a14367929a138c35e83fa84d716e4041836708f5050e20d80bd05e104fe0a1813f04d502d652a8285168e13a455e405580aa254a021c0b5008511ee06f8606878f0f1c28940578026006400d805688c712c43a3441395a60b9a1c4c389082510ae0fd84b10bd5104e06f85fa86eb0a6c083837487f71194286406386de009c031880a87bb1dcc4b843bf89fa0a7a043c94d010e0504310424f8e7a187432e8722849307dc1e783dc844b238c0b6c91f085504c64a986a50be101ae528892b13521aca034c33708f500ee4a8806b044a020c39e86a5128200ec4a086390e7a09f435284d10be2252c1f685a90b5a0cbc4a7894d086a04c43bd8870807724fc26886b7099e0fec04f868f0d520fb44a6859d00de01a401d8141021e0444209816d049e1e12098c94f08fe04c44b1422590722502098c225084d01ae035873d0262227444f88ab0c6a2502098c6a500d62544268894d02821aac1f6873d003200544a780830d1e268422f8463086a250441c85510c6a1bfc03481fb127e02dc0758249049e04c41df873a8d1f098c34746ab896217aa035c9510d4a13442f8406980d601a40fd46a9896217aa044c4ad129901be03780888d4b24644a5469b81f22d642d787d08d1f1e6c4a0429392920a4c34f4089811207ea337c6f30d52192c194851d0d1e28aa14fcb91025a0a7a32fcb91123a02c4496833716b225045a285af14aa197a32ec9191295010e175817d00850a8633782b705422e44058455f8abe2e4232dc639128118064a287290f35145e13c8517125916e603e810b01c516de1e584388b3b02bc1d980e28b0f24fc3d78ad3084612ac2afc02f16b1150e24e8a550a2f2af43d98ad283972a344a24087810e22920e3c1cb038d00be0178944826f046409b860089f71aac2ce44eb898e0ee430d8542887b16e455e40e792822d140fa8857128a18e42d78b5917a2039c0ab8ad3087a127223cc64f0d3619721fac4d112a10f8e6638cc90d5a214c0e8851707ed0dee50682ce86bf224469b844d0baa22841f1430589f6251217bc2831352) (ReplayFast.packedGroup 6 0x119401781410be217ac28487d915060a4428981c10d9621dc2be893e814b0fb41f140a18a5e222204ec79b128100061cf80a7014a02741a3894b01420e3c4a8894502ea253425889410002251c232846b021601f4285879a80032f441a0894912960d1c28d8b91000202744a28b4512820a5c0fa80b1066e286c24b8175096234641cf83a119b20e3c050858f194632d405385af0d1e1e6c3938abd06560d1c4a8894512960d044a489410c721cf413e879b0e3a1c9c1cf868f02ea0bbc15c84b102620e3c0508453014e00042c086710bba177c1e2818f0ede06942fb8375129e0be43e58813101e05ec2f982c68657161c33b843711f232d44a5858f157a161c1df86250b7234644a68951075a15bc46f842503ae316c0bd8465023218dc20886731169075e4a5858f196a131c30d892710ba0ee40eb84570c9e065c0f68a050d3a1e040258c7106562d621dfcd19129a25444a78d2908e605ec3588c5b09d50b9e5c883be852f03e414b8ad308ce2af20bbc177110213d20c8c00f012902864a2893f0e7e0d1c4a583411292114c65180a1014e00042368931129a2544237829f0322063c4a78d29112a1e8423986bf086610d439c893f0b52252c2d6859f157a16c466c817515a224741738827056e25444a58d19127e163c65a898117220cdc4a08b4506320ac4004840d18e2058c5e88437084623e4141849488df0d1c4a8845304d911b6383894a88cf251439f848f0dda1eca231cb450d3511860eb8457845a12ea129c25312a5097e12f8952807700ec4a9424f849e254a0a5c14b12a5114e352895286330c644a9444788de254a164c2c912a5090612089528837115c4a943ff88a6254a1fdc8e512a50fde320895287c711f44a943bb8936254a1d6c60312a50e962238952859b0b344a9439388da254a17ec2fd12a50e461ff895283df07bc4a943838ec6254a1bac90b12a50dbe3c5895286cf0e444a943578ad6254a19cc4c512a50cbe1ab8952860b243c4a94303913a254a177c8ff12a50afe48289528573240c4a942a59226254a14fc89f12a50a060fa80b1104a0cdc1aa84e684f315244ad882504f202c40178b9084d72d141534267804612b46518949094212c45e8894509c22e4462e828b12a233644a080090a82201c4a78d2908e6252c65a858f02ea2e9c4128a1b0f4e10dc47c86b10772075c25d864f1322249c30d84c70d461c4c28b8301125907b60f6894a84cb2514181854283cf1aec41787a514be1df40cb8d27047a11cc0f3425392a200243a186390d3a317429b825284bf2064242858882db1d040b642538ea20ce2123c4ad105108b6268895083db32d42c78a0282ff0edc0bf41eb8216043428641e3929a117c4d041ab8c722502038c94b0ef21372031c07100c5068e4a680c7018204440cfc957040906761a48b5917a2251434d870d15a61d0c2a14035968a03e45c88b5914aa13f44a08a2f006a025c1c18abc8337251439e827c8333251c1db831a829f2d6452a85af17220c3449c896f122e07fa039c077029e066403940d981b218d20bdc3cb06cd052e3bf894a823f006400a894d052210e208ac94b0c3a06aa076c94705320a0429840298ff203b4317402192a60cbc2f6400f80520084007894c8043250c35284d112a5003e5a281f500fe2af414b88270296138465a894b001e316c4a38029097202dc4a084cd128a16c42da83d5127e2b4c3d7855317a2286c0cd84d112a6127c352894f1a522e9c23984cf0a221a8c46d819d033e2d6431c80210a1e16fc0bd80bf05b611fc1e881bd020201f408f892f022a013c0ef85ef04c616e44ce83bb0ad6144a0cfc94f025e09bc0aa89350a0905ee4a085af02f506765a28abd15a607d414b8827127e1ebc2a98bd11436236c4a784731a520adc33a87a7196a252c0858335025e0d845ac8c7107c600842b7878113ca189c34b85650c3632ec3a484bf0d620ee40eb84bb1a320db20cdc4d1001e316c5a2807f157a25142d88ad303ea0a5c413893f0f5e154c5e88a1b00c231c42ff87e7025a260c2da814b196a252c0148953093e1a944a78d2902ae11cc3c085d102f7316c5a281f5157a0a5c41382b70b622b4c49f87af0aa619d45e88a1b0f4e31c42ff898302ae1e0415c817b061a157c010417b98b6251c531856519761abc3a484bf0d620ee40eb84bb0952193a0a5c5b31289003e01484d112a6003c4a789151295049e0ec86a680ff169c4a2400f80fe2524007829d1299003e05b83b7024e24fc4a285a7023210e4093893f005213444a986a5128601fc4a480b9128a169c26783b7016e006c0858623011e1d6c007837904b6094c230824680ff02dc1db8127127e00a426889530d4a250c4a285a70232133c03f8941129a1194266817b04c6096c0ce802909a2254c3528943024e24fc4a2817b04c62534232814b016e0edc2d3811900fe12e44a082990522066c01484d112a61a94093893f128a253414c829d04ba05ec05b83b70b4e04640a584b910be12c40f184d912aa21fc1fd419b8d7a143416c890d0a26066c116419d882210e438a83cf14ea066e0ef86390bdd05ee4a684cd029602dc1db8127127e00a426889530d4a250c4a285a7023201fc25c87210412106c2db8111021e1f34253829908ea0fdc0de414b816e0edc093893f128a169c08c807f10be))) (q (ReplayFast.packedGroup 6 0x2d140f2898283430ed414f83830341079624c832c80bf06ec49f80af0f5e2b4c52a8285168e2af443c84990aba017c19685cb0126077c08981e483430e4c5ac8941168a260c43c879509ee12642ae805f0342172a1c9cad314aa2d121c7ccd90d2e179c47c86b102ce193c4c88927196a186a1bdc7510b520bc21bbc63912810db618a88850816219c4078704832f34644a68197047a11e40b340a191be02821b5c3dd12950d8e49f8119021a011c2c9844286b318244b98628833b16bc0ce434f8b1e28fa1a6c4c70c1104d61a589a902690d2e4a58cb502d10d1e5c882710e1a15ec45b8982863f224469b85d511460c1e085857306ee040204bc09713190b1e00b893f04de02bc16c848a83bb020c14e81dd13390afe26089730c110aa640d85ea83e320742f5411b927e18e432c40e78ef61de4459405592a21344011856f18e201544a4811b0eda1a144c0895119462f444a58cb50b1e0644134843719b2225c0f88a1b01ce1d74150c61b03a5046e08d8695157a2b4c2c1424f928a1d1436241d3924e074a105c7e3134e14e442041d3860e06ca0daccbb09b505e62e8824c82d3189c314858f0bb502ae68c869702d218a4055416998e21a5c506824c82c31ac40da40ab91f2249c0d940559282216c0b4894500aa250431c87ba80ab2544007894b12a202dc1d98179130e02ac4468055128a25040178b4516b20d2c0fa85af10762f4441c815680ab01544a6894512821c7c0178639198e3324046834f069a213c42987371162208418f40559a3225344a580ab111a22044a280b70766008c4a0802f12a205e44c38cb519b22d645a281f50b5e20ec3988827069617045e88a1b02c61c7c31c8c7114ba04d447c81d302c22af42de8055128a16942d182a880ab253c0d983df124e186c3ae8ca503de0d741ac837f0d221a3402a4161928200bc49f87af15a616bc5a28bd116b205844a08839174d074e68c894d111a2204011856f18e21a5c506824d124e06cc0e980230ade281444b8ca483a732ec4798197047a1d843828167057e082c327416194ce09ec4a140ab929625140118941005e254449f8363129e32d466c87af15a62f445ac8b4503ea16bc41d834b0e3e05ac4a68d1907be1f141b588f90366249c30d80ab1072055a055c941005e2f445ac8b4503ea16bc41d8827128a0d2c2e08a1b0eba32940b088e311b202aa0bcc94b128a008c4a0802f12a224fc1448363129e32d466c87af15a62d645a2834b0e3e05ac4a68d1907be1f141b588f90366249c30d817902c2238c46c80aa82f325040178bd116b22d140fa85af1076209c4a2834b0b82286c65283470eb902ae4a08023128a07bc5e8802f16b22d140fa85af1076209c1a585c1143618e463886c50ec220e4055805506b6250c5d380e707c214a452e817903a610f413d416197a200bc5ac8b4503ea25042d7883b104e25141a585c1143618e4011856f18e20db44c0894517a200bc5ac8b4503ea25042d7883b104e0d2c2e08a1b0c7205ac0118c71049e25144a0863902d6008c0b082a10f461c92127c30b049e250c5d380e714ba05e413d8abd0b460b1c3af87b10fd618f4011436d98b617fc2e8878102ae21cc127436b996a25040178b59168a07d42d7883b0e62209c2e08bd11436058c21b8791194a055c4c0826886c725140b589410046237c19783630f6a060c19c43638e56254a0d9cd19129a253c694847303650d466528cb5098109964a08b450c720992138c943174e09c21a5c49d06962952161c71305850d1e4a0883901cd0cae4a483410525018e1318062860b125c2b7868485df15cc01e42ed812a252a161cbd10d45096613186e484671b4448d422d85da142403641cb929e13341ef869883570bbc18285ea82bf2d1c0fa414b91be25344a289510c3e1de412c846502960c541c987cd039606ac4a0815f02a2057446381df0cb214ec29c80ff073a110a0e5c1d105b207ac1a841b58eaa059a003c233000d04fe47c813e83671ac40d9413f8d6204fa0d9c36d02cd01ae2e8806b0f0232940048c70827f1cd40b3406380c60daa09ec1b50366072a046c023011a0b0a09cc13d027204fa0eac3f503a9039e01780e682d313444a8416788c208b41dc416582ce05940b482890e150c7e1b1802285f3252c3e9895285db114c20d42258e82089209ac1350db50b1e18f802285430fc4011424d8cd2252a115c29f01f506fe1818768835f158c01141ad8daa008a046c08d0045064e3ee81a882f30dec34b41718fd206a20b5c24d0045052e268895081db0a8436f40718a661de444780ed0a66223c3bc814b12821d444a8816b062a01c42f5414b928e237c1da40ed8e86191446f82f503261f7c0bc814a814b0edc041840480e325344a38465057212c429985ad03820c5403888450b2e250c3bc8203074a223c4a080a50c7e1b3c11188d5035a1f7c0b887ff01da1ff40d786e70a6206fc0de82910922144c4c94229817a0bc20bbc947129a11942d5899703c102964a0814912861de418a8959014a05da0a4c131078a13bc1818930814b05240178235129a166c052822a82ef0eec053412b911e1de40b2852d0a3a05dc1da822911aa04aa052c949005e25340528465028212e43bc85f10bd6142405387d915060a4428981c10d9621dc49f85a90e06223c17640a7929a) (q (ReplayFast.packedGroup 6 0x1fe41ea80f1082104ce00d8017129a0a6421c402b852209744a8802b0a260c444a5842b0456050c05e840b0722212c1db81c30eb606dc3e68133063510162ac817e866304ec1f587ac8497092c19884048057003401540ff87a203fa219c67b0c560bdc2694385837e00ca18ac9450e4e18e432842f18ba20b72040c94901020e1208fc223023d03d611180f481a3088c0684279904a09e40588abd123a13a456940718446252c18a807112b215f4178405f8446017a04bc223012d0db6111836c8553088c15441f1844607c20a4c223029110ae11183148357088c0d541438446050a1c1c2230705079e11181e684bf088c12f442184460a7a20ec2230ef9094e1118252845b088c11643bf84460efa0ebc22303ad00ee111803a8043088c0104115844604544a9441b84460bc220cc22308551036111845285f3088c17c431984460c62202c22308390ffe111844687f7088c2f843c584460f121fbc22305e10b2611182c884d3088c13443f5844609021f8c2230be90036111800c87c7088c1fd43e1844617c21eec22307ed0a561118294879f088c1f1422b844608aa1ddc22307750eb611183ac874b088c1d24131844604c20dfc223037d0ee61118782859b088c16643b58446174c4a942fd84460bf202cc22300b2254a1c8c223072103ee11180fa83df088c0f743af84460a520bac22302e90c461118310873f088c382439d8446276a1c9c2230be10e3e11185f086eb088c1ba436f84460dba065c22301950dee11185c686cf088c1b3435784460d5a1b0c2230a490ce61118338865f088c197430384460c0a1acc22310ed0d5611189808573088c15c42a584460a921a7c2230be10d1e11185ea865b27940da43058f4e236c1a543019292328c26381f6849b32d412642dd8bc20d42161cb9112862e9c27082c2851f25040048176850b316c0ca85150ac9093612684210c3506d62b281b484e7289435a876b02cd0956638894718b615bc3c08178849716cc228424985ba193a0cacc5b0a1e1a742b28ca500120652121c2f706a108f650181968453224427f422389a225420fbc34f129504f609e822282e32e441f784230f021ba40b841e5927e0f444eb417788c625020b6c01b002e133c05783d102cb013c1b083350201039612483af03ed00fe01f851f01c905861d9884b06a619541fd415b8b561eb41478688823f252c18a896881eb09f40c184a481a3252c17884c8815324fc02780fe813b18e434a83010a2d02164a38465089101de2a7822880bf0c5402f83ed0a49017e04e808505e202a44a8894d013a0bc403e83150a12119402f83b705ae11ac03b82910d96078420c40a9939624fa04ec05f18ba25344a8894100121de46388bd108ca00bc5c8807712f601f468c83150b1e05640ad81c10c7e01c405e893f15a60edc16b87af015e025c48e8b4506c6261c05880f90baa0cdc0348a1b0bfe02a40ba80010356142401982b914f207842358abd02f602742cc8ba50532108c2c28d270e3a120c12a898d02da1bf41c740a9929a01f42ea8cd918ba00bc5c88083194601dc68c894304e205dc3ae834d0a0a23e465a8d2702c1017e4a68951128200243bc807d010a0c540a1838301520edc49f80af00be056431f83630baa2f440178b91129a25040048b4515a603e448e80b1066e286c6388305127e02bc3d78cd9076e15bc0418ca312f634642c7850900662af40bd84231a4e29743ae835911f21ac40b3864f1322249c65a861a80bf25344a08bd1005e2e444a88009168a02140548ad301f224740588337143631c4182893f015e1ebc0a18cd9076e15bc0418ca312f601f468c83150b1e0bc4284805f0b462af408c817b084617546938a5d0eba0d6447c86b102ce193c4c88927196a186a02fc315129a25444a080090a4a0bc45e8802f17222d1404280a915a603e448e80b1066e286c6388305127e1b2c0a1856f0ef2119403b807d1a32163c2ab85e3084a04b42bf83471286017c52e81e1014e0c3414882c7071e0e9c69340a986f601c41394097812e020c651807700fa0a2418a83d10ef21d3402a8b9118e232d40b28d19129a163c4a8894718ba25041db837305161a145e8843700f21b2c2d5839b072a3364054894d128e119416b80d08153349c4c889270c3629442ff8a1b05022d1204bc083194601f44a68951099a0f4c1e78289062a0f443bc874d07f6212c1ff8093015201545c88c71196a059468c858f0c9e059c04b894112a20f44144831507a60f3c3bc874d01ea253426683fb10960ffc04980a90c9e059c5a28bd1028633640418ca3010a01545c88c71196a34644a6858f03ea0d2414080b114360c1421b88f9047a249c30d875d04e21c341a3835505fe0bc204bc94718ba25041b9828b0d0a2f4421b8097129a251c23282d7076e01dc03e8d190d9616ac1cd839519b223e435880d11a4d025e46f86390a8225e44588ad30e7a24b44a18ba7104a09c438987810486281430d8cbb14be0acc42e4079994601545c88c71196a34642c788df0c7215044bc88b115a61cf44968943174e209413884e10e261e041218a050c3632ec52f82b3032e01e404b89e481a31f6c53c811f01a102a6212807d1a6a111422584250de2092c05441a19a6a34dc2ea844f058d017e3bc88df03420a7c1c185390a6a017c5ac86791282) (ReplayFast.packedGroup 6 0x1e60fb81d28057250408d8035172200345ac8541168a07d44a085af10760cdc0168bd1143618e40ce824b009218ac24b86771286003c4a8894b196a0ed42c7842b045602541b6840b128e317409282190f3a212c42283b70a1e052c3e683d50eb611ac3bb8619100200ac03c408198e22f444f282d518ba2af41c1897709ed01de259823880df0b7c05c81b6809325042d78b9117a2099418640258326009435c83c9057a09240b3400f801e2542023c2cf0d2d00d64a88941001e216a016c00d128218e42d78b59005a2b4c34a87310e3624fc3d78949095a25444a58b4514aa170401a8943081a20e439e868f0dfe05d41ea8b910cbe2af410982b5008e253c44283b30c3a1d3c024894b07662214256808312a21e4c05785b9004e05ec19489a10a0a11a41c481a70f56103a024c801128e317432686bd02f60c141d18076808f250c006873d0c72045201ac94b128218e44a48083006a050411a8047085608ac0ea8419066606fc4554047929212b44a08083006a0504056863912a2253c1ef843505c21af44a3860f008e015436c830e808f252c4a4800d12a2253c1ef84ad1282020c01a8141015a074435e89470f8a32d46528b59005a2b4c34a87310e3616bc5a28a550b82316c33a84e10c7210d41708019002a268423485230a3e2af429f8a6f0f4e10dc68c893f0f5e0074189804710721a3c0374047974e0a1c263861b05662e442ad869d17a20a9c0244035808e00d203bc94b1a3223e400686ff0d1e1cf465a8639194a25241d9861d095e21641df4047928218e44a8800f033500d6270800d16b200b4569871b128216bc34a8b4514aa17044a58731127e1ebc4a484ad194a254431882b5008e19b401a867701220d4403b842b0102252c2e180468103251c232829d07860b5c3fc87530816035c04081bc812302442634077801a25042d78ba716b200b45698b4514aa011c3368b91100a138449f87af006a2524256807717a2263203bc94f1a3232d44a58ca512a201dc15981b3013632ec0248a5f11de1ab4293806118e2170c416409b8d3a02462e18c5c80ef32944a4861b09a623bc34e81a900e7162c62d4047801a2d640168ad30d2a1cc438d89410b5e2d1452a85c10c620ad45d3893f0f5e329455e82870cee011c4a08951001e216a023c55b0c560bdc1a8804712a2003c31a4049996a32ec4a587490365011e016893f0f5e00344a085af168a2af45698b590ab6011c0168ad3001a2d6449f87af168a25042d78abd050e34644a58cb5194a2524024802d127e254405f80af03be15cc03081bc809331c40d483b3141a134c65d82b3015e06cc52f804902321ab2023c02d127e02bc4a483b312a2003c4a5842b128218e4256808308160c8c16c80e30ab100b64a085b10e8618d2006c00d128216c43a1863480531d0c31a400d929a01dc4a1893f04de00b401789510582003424480471292020c25680730136011c4a484ad1282020c04880288137253c05f815507be141427f81bd05a6109c0a08a49096612dc15781fb0626087445d8261038e27b2048c94b045601dc4a18141015a06fc45585d6805300340398047005a06f44a4829b129610ac44283b30ef200a2039c93f00a601dc4a1826f011e03fa023c00d12a200244a0400d929600344a389510322252c00689470ade32d46388077174e00bc5c8894309c20aac62d8ad3123a02c441286750d0a170c55e84130e2629bc2ff8169110a1e4c49f87af005a32945a2858505861e0412a8a0519762f444c680e113ca12fc35c81b3008e252c3bc8885001a251c3c9802d01f6065c45382bb02e61c3a023cd2704e60aec35681d105f1010e27f8038805b00b400689470686252403b8951129a250c1608043058a0a4c0db8513016601ca016c077128625444a6893f021a011c04d894b001a251c2e180af071a130c3dc8091005a07840c883970525026e03b893f128602bc080407f805e2e44569891d0162104c19b8bd1143501de4a8800f0e7a18d44a0400d929a00344a54067886e1e440048ca480af186c0e9835100121e42006c00d12861034284895107aa2504232800f05ae13bc1d4893f00ae088c03b4057929e120409983e712ea07ac43784ed080900de232894901b624a200dc0090465001e12d81c90246001a006c00d001e2542006c00d04c6175a006c94d12a2029c240846507be0ea402b83b7001a005401b894b05ae02542cc84ed0b1900361d4802f1282224c4a882c1014e0f7c2328481003608b42cc87d703b60034276893f036e0a442db40578752250444980a712a20f7c232805702aa12044a4894b01060f0c14e84ad110a039c3fc859901b213b403380270a8d015e4a880a70902006c25c84b5096e12cc258894b07260fb44a689410d7a119403f8951001e00bc05384b5096225344a88465128212e41c983ed09020b5c2cc886f001a156402b851301360e8432b407f837a00dc19d807f05ae0edc2cc886f09da156431983a91512163436387bc80ff00dc05b807f0eca1ee41e0825b0392001a053c94f129625344a08951003610ac11581bf07aa1de444280bd11560ea41cd85f707ea224c53a80f10446029a078c2c70379006e4a8801b0266254200dc94f076e2534232829901e2006c4a68299076e0e7c258894b129a2544232814307aa0b5c23540f19296)))) (q (q (ReplayFast.packedGroup 6 0x126449f80b901da00b44a282eb05d2144c364879a81db036426780ed005a24fc1e884cd0912014c0f08a7904ee124c420810108be068a076c6390d1e010c00288b081b300b44a2895100be25244a08635016e03741818421126224fc4a583b3107202e424c894d000212b4041840d0ef2036416081e104de02ec0e0804d037615fc2218687018e0c8c02140d9805a251402f8949128218d405b80dd0842252c3bc8839010625342068321014e03b431288df0d1e15fc14487cf0f861bac10580d881db03742108945014e252c2bf83388003000414940dd881a0e3a061c00d05c6027c2fe4097833e00b202fc94500be252c31288df044a10341bd8347078a029c15c8377128215fc11f848d064a1a1a04ac02d0476049c49f83d1040a094410b821f101a02a404a82d880ff0dec1e283030ce1017e347802d128a2544206826d1282052449f826f06060f1431a8499016e017c2dc838b14e9017e00680e9005a25144a8840d129a03b4638802f04da0fb44a081490c6a0c0c1e28499157a01fc5e8893f0f5e2b4c26789b3016e108c52e8b451722104c48e80b100d20d1c16084cd1a3204b421280970282149c4a5834b0ef223e416381bd018603a44a58d19005e2f444a2808300be328c07840c38186253462e8c5b01ba0a6410484410821030e0eb8ca304be20640e084e50c7203d204bc02d01d225144a8894d01da31c452e802f100e25040a48d1917a203ec074802d001a25144a8840d129a03b46388a5d005e25040a4893f04de34640ed89a5043e10640418ca305ee0afc47c80c301d200bc0418ca3127e2f444a2894b00be025c62d856f03ad030e081843f018600041d540fb949221ec0fe85271946252c1a5805f11f203c662d81d681db2514004894081d3003466c40e1883e1752006c00d1289036611d820481af249c11e4095836e000404a40a1996a328c180843703a501e64a5858f196a143c2df861900f102562d581b70b920a3203bc9490786020c4a884ad08ca0354184406b98e2297466c894718b615bc3c085d105ba252c12681d2805b25040168077128a250c31c893f15a6251441c87af17a20f6455e8422805b250c41c8943128a00344a880950c720f6455e806b12922f4403b8ad3123a2e44058809d092e242450d8677194624fc0508c5b098e0afc5ac87af19b200b44a18095128a01dc49f800d12a218e41ec8abd00d6252439e827d1a3233645e88ad3123a2e44058809d092e242450d86771946028462d84c7057e23e45ac87af03060d9c69484870d3a134c49381ed04e500b606b83c5005a074a06bc06b1292250c2068945001a254404a863907b22af41368bd100ee2b4c48e8b910162027424b8909143619dc651893f0142316c26382bf16b21ebc66c80a703a6134c34e8486805b121c01640a7860605ba050c63912861cf4057840d076e09b41ec827d0d1e0d1c1f684b102f6253c164836703060f140b74095928a01ac4a48951001201dc569891d172202c46518bd1168a03e4484806914361d7415f80a7128a250c0358949172225440048bd100ee2b4c48e80b1168a03e40348ca31212286c3ae82bf18e2003449f80af0f5e33645d280a1012a25144a1873d0811025655e858501ae0edc08c864b1a32263447c81a9141a10cc4938095032d035e4a2806b12922e444a8800917a201dc569891d016201a4651890914361d7415f8c71127e1ebc0068cd9174a316c0b884d3124e12fc05ec1ed032d029e4a2800d19b207dc0e94095801a33640f6406b92a2250c03b893f128a0034057894b081a253425684cd00d60b5c232829d012a1b2c04d858912360f4c1b0826904be0fb44a78415066a250c4a28077127e02bc1d980830a161e6a04dc331129902564a6806b053a250c41c84ad00ee020c49f8945015e0ecc206873d0c721a3c3cb83cb059616dc4a785450c4a09440c280e9000a1c22035c9470ade2e9403b8ad3123a03b45e88c5b04ea250c41c8b910162104c4848a1b1a321c4c041893f128a00340578cb512960ecc3d78cd90b5e1cf431c868f0f2e2af4013859d022619bc35188db060a23e404a89470ade316c4a2806b128a250c03b893f0f5e2b4c5e88ba5013626342c28b44813734640068cd911f2316c65a894b0a1e06541268cbb124e074c0cb80a10f5102565ac8575131a143c2e8824d124e065c13581b4812315fc40c868680ef250c4a2840d12a209b427785ad0b52252c44a818f06d606ea006c00d129900d6569892c805b1a74269402b996a0d2c0bc813e801f253c4a1814d078e2552006c9410c72003c006819b128500360158d19001e00d45c8800d16b215045a281f5128216bc41d83370c7200b403b8ca3012a3174145894b0b1e2f440ce8091143619dc263869d069a134c15981b314be32d465d4091928218e40484095805a21a400787bd129502460cd8048808f15040fa883b066e286c3158ba7092e19dc122804705ba07dc0e94077929602540488077001e250401684f30c2d0256015894f001e00b44a8813305da251a048c0351282024449f80af0766003c31c8333008712b40418623004e010c0de4091801e25043a1863480ef003c4a086390ad20ecc00789410c721564256808312a200ac4a783df127e133c05789770bae16743118027015a043c08889a102821e1416c837d00ed) (q (ReplayFast.packedGroup 6 0x594007404b809606dc289815311a608a4117404b805a253c49f80af009e05b40f24023805a008c49f89510076253c1e88061129a02fc41a805b12820b6c38b871f0972183c36c8346807700b44a88ad3123a001455e8413104e24fc1e880af0f5e2f4402f8949194a252c65a842b007600bc3b683e116b20e7c044894d03e61b5c4a08b45049e20e436286390b5e154c5d3815703be1cdc1af8a1b0cee15cc01680e91a3200bc5ac8b45011a09ec21b862b11f20bdc30d892710ba065c0b388f30c9e32ec4c8869d00e6349a01dc9410c7216bc074895117a2001455e841315a624744138b91066e286c24b805f194a24fc3d7894d1a322d142118677012a2d64025803b0c56090c47c403b81d200b4270895117a2017c4a48b91129a2d140028abd08262b4c48e8827066e286c49f87af08463294025862b05ee00ec49380af129610ac1e8838f017634dc450831e817703a4016893f0f5e2f44569894d08462d142568d1917220f4405782e3099a32d426784e100c2065c42e81670c9e264469388a7115e0c1c0f189a10b16115462d83e50a1e06d403782a7009e124c5d381011082068a04ac00d005a2524256893f015e252c21586b70682020c05c83b304de1fdc3bc81e114f20b9404980430646139201dc02d127e32d44a58005157a1ebc0308ad3049a186c12286ad00762e9a02fc00d005a03a44a88bd115a6001455e893f0f5e24742098827168a154c50d82b7056a250400485af0b0e19dc5ac84e10176328c35b80b901060d4c1ae894b196a331c3ad83111722012c68c862b018a253421589510d1e1cf4312805f012a2052062cba7048a031430c88f8818b003401680e900c2254449f894b129a17545e88ad3000a2af43d7891d0826209c2a98a1b0c56346435b835d056e0ad433b80090b5e2d6412282cf049a249c05e82850b22162c05440bb805a03a44a88bd115a6001455e893f0f5e24742098827168a154c50d82b7056a250400485af0b0e19dc5ac84e11a320c445c8804b0c560bdc15f88f9129607dc49380bd032609143bc8ba707321cf402f40a99a4e00aa042c02d075e0c4413f405b805a24fc05781bd14ea25040ef86c4800b00140ef87970c72250201cc6430f2d00863158052803b0a0c0784005929a0034016893f015e15cc03085d515a624741e88941168a03e441382b7000a253c693895105c62f442d7863900422d6452a85c114360ad402d802d000a253c4a8893f015e2f44569891d168a03e441389410b5e00845ac8a550b82286c31c83d902ae15cc00e8897009218ac69380c5019a0adc15a86770072328c17b80610baa3464078405b8202013c4a5805b129216240e6838480b700b44a58b59128218e44a882e307a202bc02d8977046a06643ca83f680b700340168d19128218e42d78bd112a20f6444b8157009219dc3158053194612b4093858880a70bdc07840398c7212b407a894b028a0bf41c2401d92a224fc06784cf021e033406280c9128218e42668727129212b4084894b0a3e040c01c80f5003a110414d814507b603543fc860f08d2041c349845c804300b4006893f07a202bc100805300120b04080894901921adc1a080ba800b00b449f80af0ae6016c016894b12821c9c03086390152254401680e900c2252c00e86ad128218e465a8ad3123a2d1407c8827017e2f440818b91066e125c50d8005010625246518009051e0f645ac8d19026619dc0248c5b086e0c0434e88f902290016016893f12960b8c04280bf020610ac1ef801d128218e403085050e4e0f4405780fb019a040429c804f000a0084210838e81f700b41ef847f041a10b4107821d040902a60de871712a20f7c054802d07be050431c80610a0a11a407d88d1119e25d41eb860b0962252412e88790c5a14041ad85bb062903ee1ef811a8153148c28f811a80b700b44a08727127e02bc2b983d10fee04e405480fd00b614e406280cd022218e407d80ff12a2133426780bf060622a421088a7115e0014361868301ea106434987b704ae11c208dc02d001a251c68c82670d79045649380bc804318e44bb879509ee1ed4010840f07b9040e4a0832f037e165207fc951005a003449f80af0ae601840de814d02820f4411480fb07da250431c805b019a031406780a90a0a11fc4c3894b07b208c41a0835712920a5420c40fb805a250431c893f015e016c06680c507a202a42b9806101f600b449f80af00b604441e881390ae6018428284a70a9612e42068227029a06f44a582ad0856072c4a840fb81f60f7c4a840fb92a20f6407d802d128218e43938061003a001407a839d048e252207dc1bd029a0f3c11340f5926e00b2002c02d12820b8c042851f000a018449f814502760f6c307806f129611a41d3878d129209742b04039805a24fc1e880af00c208a401c81bc81e303a415f81f7027d02f607480bc81db03a434e880113ca20bc0cb4001800218e446f81f90f7e047a000c02d16b200040248b45127e1ebc5698ca317222f4404e82710c7216bc2708ba701da064c1228797157903b60748ca300022d645c88541104a2f4450d889b03d202741388677009218ac17b82bf09a6249c25f80e903da065a06ec94b085612b404183b306461de426e4001805a25144a8805f12920ecc4a680dd07da0c0c21089411072000431a80b71262) (ReplayFast.packedGroup 6 0x7fc50d8175016a09c418686770c5634640294009928a00143a180090d8a2502004c945000a00242748940801300b45e8800316b225140008ad10d2a2e440028007017e1ce405a812d0e1a002422a801b005a25145e8800115a21a5438d8b91066e286c24b8677000e02fc171894f08e634a4315802118b607746518d1900a50086074807880372af40968b910e722f441088b44801300b40748007017e1ce40018b59128a000456886950e620b8c4a78835000a2f4423f82d112822d1462d85af09d21eec13a8abd0cbe108c49c87a711b601e2003c9451282252c003894908560014001800906aa06bc0b58364801303a40018b59000e252404e8731107e16bc13285c117a2286c15a800115a232d468c858f0856328c31c8005172205dc33b843711f200245c88bd10c7216bc002807f0619002631582f703ee249c05e869d04a631740ae853c800f00143a18009005a12b40418005000e006c49880ad028a0bf200dc0050c721d0c2f740098c7209f2003c94b037d000e016802f128225444a28005001225244a682c1099a0cac05984cf000e0d1453c86f50042117c011802d12a225044a28009129a252400382c1058a0704002894b000610ac0df838f08420fd2001c02d01d225444a68021137a117c01782c1128225140048949000e0b14028832b068a29e405986f5099e2f445c88b4503ea02c40008ad101f20cdc50d84970036316c3d384cd194a00142448cb51296253c05f81550052167c55e800301d2253c5e8802f17222d140fa80b101f20cdc50d84970f4e13344a28941086a10ec4738423098e015a001c12f0442085413881b9098e000c02b40238046037405f4023805a25242cd84ad01060ecc27f81bd05e61fe43238379011500864a8894d128225140048949000e0cac1a28a790912252c2cc83ed07be253c215838e800f0034016895112822514004894907662534160832b0166133c2568083000a1224171894b0d3e0dc42b383cd000e008c01d803d001a00b44a0894b12a20b8c2448945000a00bc004894901062534256832b0d3e0b0400383b3099e0dc42b383cd004600ec14d84cd07f20fcc27c802109fd00f62cc803c807700b421581db14f209dc1f683fa804700b4144802f095a133404189451296117c1fe840712ae03d4056825b026e25740df8771070e135c46e4007801a00b40178951129a0b044a08945001225241d9832b05c6159c1e6808306e21a7c05984cf095a1334244894f07be001c016894f07be00bc266845f07fa101c011812e800f25d43ed817d14f2144c03a803b12fa100c003818d026e04ba01ec02f1292020c1d98945028e1be4031403b8106026431d402381ea096c09b4021831a255a007ccb502690006006895105c60f44057894b000a000435b8941001e10ac010802d000225344a0800503b218e436486fa804316240e08779018606fc210835912621c0c0c086350bd20c5a007c02d12a20004011894d128202bc1d98005017e20d43a184e90086098c2f74001805a25444a48001129e003c002894d07be11cc41a847f017e34a40258b911296328c68c80af12822d1401d8b9116b215045a281f510ae0cdc131879b17a206740248925143619dc010403b80b600ec05780190216013a01dc03d0a0a06f402f84b90cfa074438b877b09ba13a401d811b10920c2c62d83290a5614741db80310a9a044c3dc405f805a012c5c88951129200044a7800f16b215044a68835000a25045a281f510ae0cdc1ef8473017e34a44a58ca31a32016c282867d055e144c0368bd1033a12c424b8a1b0cee014c0ba80490c55016e016894d12a202fc0578015021a013e274803b02fe316a01dc0e9001615040fa8857066e19d44a589490b1e2f440ce8a1b00750006025894912a200143a18941001200042b880d0809700143a186c5128100ee3d380a0804700143a186c51281003e0048940800b25344a5800512a2003c1ef894f07da24fc21583f101862522002c02d12a2003c1ef894f17a2349c1f682e315a624740028abd0826209c49f83d1015e1ebc0308b9109c2133419b84971436133c22c84230cee008c027866b0926040462d810f0222045c06080c711b604c45d383ef131a143c074894b08560eec04b833d1a3200aa011c00d005a03a44a8800f07be253c5e88005157a104c569891d104e2e4419b8a1b092e24fc3d784230cee2d144a084e107d60fa41f682e307a202bc2c485c51292328c5ac894b196a0dec2d7858f086e2e9c0248d19048a18ac47c82cf049a064c08a400f805a2b4c48e8005157a104c41382b7127e1ebc270803b129e34a400789491946253468c847300962e9c4ad864914de0ad402d8b9105860fbc33b802300a5016e0168951007625344a5893f001e252441a80bf07a202bc0308085037a29d43ad81df109606b42f7404b92a200ec4a6800f1292103434783af005a253c23f804b005a24fc05780610442085c177404b881a02fc030850900d9008e3158bd11319003e01d8951000a008c016893f015e0f440258229129e0ecc267894d128212b4021812704c6096c037879b009e003c08081e5096604443c28974809700b42668083129e133c156867d066a039412d859c801f0034016893f07a202bc26686b7068202e44a7847f009600b449f894f099e0f4405780610032))) (q (q (ReplayFast.packedGroup 6 0x240748001002e2e9c1558541104a005456886950e2629bc0b18ca5007a0a0c1a88a5d127e14dc4a5888f196a251c12a84d503a500560018005005a2514000800901d2001c00c8015194a005c5e8801f004e09c45ac8541104a286c0248a0d08662e9c155816305060d4449384bf04ca25044a88949017200fc0ec82e9196a25341958513004200da00cc001001225140028003000e00b40748017003e2d642a0882517a2286c013827114ba0124506894112a2252405c803f03b20ba45d382ab02c60ecc4a68d190656144c022803100420134419801907be15bc2ea80a8809b00b401f894d0656144c4a484ad1282254405c81d905d2119414e8673004101160018945000a002400380e90002329400b8bd1003e009c1388b590a82209450d8049141a10cc5d382ab02c60a0c1a88927097e099465a8045032d012e04e8940807f25340168005000600040048007128a03a44a889490172012c1748017174e0aac00f8b590a8220945e88a1b02c632d4652832b095a29244a081b7004e01241328271141a10cc141892706a212fc0108045032d00864a28021129610ac0e08639009e252404183b30062193414e8077121a25dc1ac809e804300040048003000a001c4a280e9194a005c5e8801f1292009c1388b590a82209450d8049141a10cc5d382ab02c60a0c1a88927097e32d40d48cbb0c72099425689511296013c04183b3129e34a41ef802100620a74544883300ee107401f88f306fe1a2c257404b800a00b44a4894d095a29240168003000a000400480e9000e2514652801717a2007c4a4802704e22d642a0882514360124506843314ba2e9c1558163095a049c11b852705e2249c25f826512a232d404d80368043000400480e9000e32d400b8ba7004100de0228196803f001c00b8bd1003e09c4013c941168a0d2200fc01f004e253200fc003000e002400080e9003e005c5d382ab17a2008c50d8163194a0a0c1a88a5d196a09540e94027803e253c4a8832b07ce01ec53c4021808a107200fc02d12a2007c4a380371299007e00380090002000c074802d003e24fc13789490172005c5d382ab12a22f440118a1b02c63294141835114ba32d44a5804f0ade253468c84cd06560b0402588f914f2184c365804d18b6095447484770f02249c65d85d50056065c69388f302aa120426787e10aaa1ab40e281b8803f00b44a8801f128e00dc4a6401f80021c444a5401797a2005c2d78940802f00140038945000203a4027894901060ecc6528017129a12b44a08b4503ea1cf43478639016203d40a0813b06921e5c19b80691306009c00f8a1b128e252c65a886b0e221ab41a882a0803f013c4a480831006246a00bc94b0002001c002840d12822d140fa80b1003e0d2419b80690e1a0b9c00b894f0ef2010c01084e4803f24fc447801f00a2253a021c02d00021b742bc80d8802f000c00080e91a323294141835111f229744a88cb5129a0154021801702661ab4474825501ad0156002802d129225042568083028210043cd4043928a00b400289491282013c1d9873d0c721a3c3cb804280a300144a2894d12a20f7c49f8949128212b402780830766148420b868f0d82037c01380e301ea26843028145028211a430889bb0e65012e025802c809f013c4a286391281013e4a280af127e1d0c510404b92a20cac0f0403d800e2d1407c8bd104e100ee1528652805f251431c89770fd500960168005000603a40038945001200045ac8541128216bc04e82650b820b9c5a2819d0506186c5e88069057e249c25f88df03f224fc3d78ad308e60bd426f86f70e2e2e9c024833f141a02040124029800e247405880f9066e2f4450d4023800e209413c815f016100864a280010e7a103406c8625030e062a00fc945000224fc29b873d01b218940c480588037286c43580f0801f16041ba400989c200b2003cb91000b000402a400398e200064a68951128a20d400287430f2e00b44a08001129212b404183b30656001c4a7847f07be02fc4a28743106a1b1400185130ee221641318a890802009c071801f028206f40328599080e1fe2001c02d128225143a186c512920ecc3b8885904b10006074802d17a225140028007129e000c41a800115a200242b487430f2e2af45ac80bf07be11fc01180b5099e1dc413188590e361a5426684e112822d142d787bb00422e4432f8939092e18ac023867700f2088410d8c5b05b603ac1db811c801300b40018b59128a00045688007106a00143a18bd1017e0024131865112822d14132859f0b5e2af4010802d000625140008ad1001225040028743000e20d41318651017e003c362801a801f00b4074894b17a2000c5ac894500022b4438d8009128216bc34a82650b82286c39882b50cee00143a18007129e20d413186510b3e2af45a2858f07be02fc27084731a5218ac0078d1900f2074c0298c5b03ee328c2c885d1095a1e6c3dd8087174e2e4439c8244804700b44a78ae90e72173c2e684350e5d008634a894b0956055c5748a15081a16042e781a4803725142cf8abd128216bc5a28bd112962d6449c804915d228542c085cf108a0dd2004c02d00062d644a5894500022b4438d8695000e253c0028bd107be11cc694800903a204b4103843505b6328c33e84b90ef60a5426e8b911012211419b84970962) (ReplayFast.packedGroup 6 0x10ac3438043017a06a4024400f800e15044128337001e00d200bc02d000e08dc009800b0a8200440068ca317a234644a682a30eb6024c49f8ad1111e24b40658337129e34a423980188027001c00a8017129a004c4a784731a522504008800d19462f4468c8b4503ea02c415b8019104a0cdc1ff82968033000400180151436058c00e4017802634a44a78011001a328c5e88ad3000e000c00a891d01620adc4a684731a322d1401481e914ba19dc0294013800e000c0748015000225144a08011001a328c5e8858f1a3225343bc842b0026349c1ef8481168a07d405882b7002e00544a280010ef201c200bc93f15a602bc0148cb5003207a433b828300ce07dc47c8927017a23a41db82d708ca04cc4378363037a1af42844013928200445a28017000e0004001802d002a07d405882b708561de40068ca317a234644a682811436058c52e8053003e251400a80011a6a34dc46488cd03de004c2268019074a04aa00fc4250406068200cc02d002a24fc057826f0eb629d4425828907c5005e0038001000600545a281f501620adc008800d19462f4468c894d18ba1e041408a1b02c6297400b801900a62814009886c8033000c00a8a5d0f0200346518bd11a32253400b80e100a5005e003801501d2328c2c78cb5050210dc50d88f906020452008c01115a6005c4a08007128a005401d87430a6e2f4404e863904e21bbc00786010279005e0168015128a00640088ad3111e2b441378155002e01f4085875b011e212c00782270972235c34387730afa17942ec88dd04f9005e003802d002a0064240894d07be0044569888f003e055400689411a5211cc56880af19462f4468c8b4503ea0d2405882710b020ffc00b842908ce0edc08c8504801f223c007401f802a00044a2801115a61de4038401b8096251200cc01115a6253c3bc8945000201c400a4011929a004200bc007002a000419b8069003500460048945000e2f443518941168a00f4008888f03622af4393879a80230054003894500020014016803d075a2d1407c8bd102ee25044b782fb0e1a18e439e81310f2e03641f68abd1306253c211858102aa12045748ae711da1e64214400d802a25341d9800d12a2005c4a38109013600c405282c51096141c00c801f00222b4c01e4019927e2b44007803c801b00344a84017928a00540168007002e24fc4a88ad1007a16045a280f917a205dc4a08751111e13344b7836f00420eb41ff80d30ef6039c4a782fb08ce1f5425984b70e1a2af409482b0802f001c5e88011004e09c2008c009002a001c016840d12a202e45e886a3168a2504134813103e20aa440c83ed0d0e1b742c0804315a606c44a78177157a0b04240879701460ba4437400d801a00544a68017127e02bc00882d701360064015802d002a10ac4a6829d08ca0b5c2568083076600c406d80370446058201bc30907060c7411181c1072a09b41f6829f0ce6104412080ef127e1d6c020402b814a0ec4425828907c500660018007000a00040748945002a005c49f801100322d644a6829d08ca02bc65a858f17a22d140fa80b1056e2b4c01481e90cee1e4452e84cd1282020c1d9894f099e182c19a850b0f36012434b81f703a500660068015005a026c16b80af01722534365826f014a0ec40ad884b05121dec1f184cb077a18bc4a7809309721462008c0070002000c00a8017196a163c5e88b4503ea02c415b8ad3005207a433b879114ba316c12a8781003225144a38b4505fe05440ac80e9124e251c2b78c5b1a3223e45e881d3000603a44a28007129a25042d78cb50ef210ac1cf819706c2004419680a706190066003800301d200044a28015168a005c569802914ba32d412a892718b61e044a3856f1a32163c5e881f501620adc0f486770f2223e44a0802b032e0cb431c85af0032106a015c0e903a5004600a800d005a24fc05c82c105d202bc40c825f059a1a1c0088289012610fa00cc007002a2f444bb8983061a10340488268802f005c00f8003000e000400689470ade2d140fa80b1056e2f4462d82750d0a009c3888337143601aa00bcad1003214dc00b4021802a223c21583e307060fd440c84210771007e0068945015e250404183b305ae026c00f8945015e250404183b300622a2431c86fa803f162407b850b0c721bea00cc0070002000c5e88b4503ea02c415b802903d219dc52e809b128e316c38887810032253a00bcad1002e25144a087430c69005e0038003128a00545e88b4503ea02c415b802903d219dc52e888f0b5216b400f8005128a00240748015000e167c55e85ad0b52277c447894d168a25041d98bd105ae119414e801716b216bc0108945002a000431c888f0ef210ac46f820309f500864a7845b02660c640a781410e72011a00fcc5b0f02007c4a280150b5a16a4447801908560d641dc881907c5007e4a7842b06b20ee440c83e2803303a4694894d08e6251c2b78d190055005e4a285ad0b52167c05b8017129a116c0a0800d129a0a7423282d7099a0ecc30583e7086210bc0be84cf0b12029408e80f309e1005e4a7841a802b001c0048003000a251407480011292254400b8ba70556252c65a801f16b215044128015127e2b4444785370d2a1c4c5378163129a00f452e801905ae026c232829d1236232c024856f09aa02aa00cc003000e)) (q (ReplayFast.packedGroup 4 0x6a40f38503157a1e5a007c005000203a40038009000600544a2800b127e1ebc5698d19001a328c5e8801316b2150400d806900220cdc50d8283057e23e42c7894d001e03645d38941168a01242d78639116206a43f681e713ca140c62e8abd00720e0c017400f800603a400a8001128a00145e88a1b05061cf40fb8927017a06a4024400b800e000400a80e9000a2514001801308561de468c800d19462f445ac85410016006c0348011066e286c14182bf11f2163c4a687430e22080c06c894718ba0dcc3c08a0503ce01244f2400b800e001407480010006251400a80130a8200440068ca317a234640e7800b0216048449f8ad10a42223c4968ba700460c9c0348a1b0b3e0a0c55e82bf070223e45068433124e074c46f87110cb631744b680ec8017001c00180e9002a00044a28005002e212c0098b59001600440068ca317a2163c68c8cb5001e286c0b182830f2207dc47c89270032001c00180e9002a00040068ca300222f4400980171096003c50d828303ee249c68c8cb50b1e002c0b1879111f201744a6801d0ef210ac1f184dd051224fc40680af03be041429c8001128a005465a858f017a23a432d8024803b00040038003002a03a40068ca300222f4400980171096003c50d828303ee32d42c7800b02c61e440e94019929e) (ReplayFast.packedGroup 3 0x252c4a88003000e03a400a8001001a328c5e880130a82006c0348011066e286c14182bf000a07dc0e9400581d2001c00480010006251400a8013000a1cf45d389eb001624fc3d78ad3085634640068ca317a22d642a0801b00d2004419b8a1b05060afc47c858f129a06fc1a78421128200cc2d78abd03e60c340d481e70a062d12002c015128a003c009836908561de44a08639000a18943a5879b035608fc440869112cd001600080e9000e00244a28015000a000c00989410c7216bc5a2800b127e1ebc5698d19001a328c5e88b590a82006c0348011066e286c14182bf11f2163c4a68ba70092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041000048000000480000000000008000000084000000420100020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041000048000000480000000000008000000084000000420100020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041000048000000480000000000008000000084000000420100020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 44, 53, 58, 86, 91, 123, 175, 178, 207, 210, 228, 234, 250] 0x400041000048000000480000000000008000000084000000420100020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
