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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x257a1d6c7730fb90e9e20889ad08250e8e41e894a873b1f7c4fc87dc8437086c4a44399929e0d7c15e43978e861c421c6c943122e1b820a2c1451299024e04989430b0a252a1c4c3e707da0af44a94087810e15a44a44387929a103420a8075086608f216ac2dd05a9084e41b821310750e0e4a189190dc10e0612686150c250df648388f686f7188c33e4379907a27dc41d43779296245441b436186c21d421bac90511a224ba1b0c6f90dee0d4a1afc89d113e08e21a9c7f10fd608fa1a8c91512a50d3e422834e8437086c412834f909208fa16ac2d5044d0d36311889f0c250d2e34389e50d010d26085810d04790cf648a894a86770f544a58845107d086e4a488210436209219cc3450682089a19bc31b064208f2199cda71b6d0a0e1418c1e86630a0c60e432f8506306a196c28318310cae1418c1682ff05fc59a432982fe2cca193c17f16610c960bf8b2e862305fc596427b84f62c9a187c27b16490c3613d8b2285f709ec59042f984f62c7a13ec27d16110bde13e8b0685eb09f458242f384fa2c0a178c27d16010bbe0058af885db0aec55142d985762a82168c2bb153d0b2615d8a9c858f0a1454042a7854e29c2162c2a714dd0ac61588a62857f0ac4530428194a60afc1408a4485870afc52042b392760aca14fc29f12990af64a789150ef222c215bc68713a21a1214ac61f0d090a1e080893e8507304c0008c14804b24fc07e80250205010e4a382ff00860c1a044c5670112252213fc583129509f657e824d15fd09ee58d8b1d02af189c314894302ae253a13ccb0b132a2c320bfcb2904b62caa07ccae915ce263455e40ed95a203b4569400b80162b8c5688ad302fe002c15c82bb15c603e45498aa3156a002c15d828515c603e45728ac915962af45588aa105862a420bfcaa713162aa207ccad315a22a244c28a8a80170b1407c82bb154a0ae454b82b7150e0a9c53b817f04f609f413f828304f2002c6da8db3140d002e0058a1484f309e45114283850e28b213fc283147509f613f8a4a84f709ec52d417f852a29a207cc2bb05720a1415382b115722aec5538aa915462a4c54a8a8915162a0c5388a6301f20a0413e8a43148a28fc519817f146103e65298a4d149e03e415e42c585760ae41428acd159e2af41608ab515462a54161ca8114f225fc53d42c1957a2a9c4c48aa8857f0afc517824714610afe13e8a32857b175c49f42bb9532095c54d42b9850a0adc542428585720aec142828104fa295452b8a4f1486291451f8a3302d628c215dc2b114c90ae61538a72856f0adc158829514cd0ade1538a74856329740018a5e854f29ac1248a6c852b09ec1428a5884f709fc13d8a4884ff0a0c13f8a3885070a1c1418a2a850f0a1c14a8db31b62281214ac00b14250a1e13c8a20850b09ec1408a4684f709fc13d8a3684ff0a0c13f8a2885070a0c1428db11b5e280a142c00b14210a0e13c8a1e850309ec13e8a3484f709fc13d8a2684ff09fc1408daf1b5a2802140c00b141d09fe13c8a1c84fb09ec512827d04fe36ac6d489fc84ff002c505427d84f2286213dc27b04fa36b46d589fe84fb002c506427b943609e649d8a16801724dc50440098012271c00542758012271400542738012270c0054271801227040054261801226e40054007801226a40054005800a25bc003425b800a25b40034257800a25ac0034003800a25a400340018002259c001424d8002259400142498002258c001424780022584001423f927a24e44ad423d927624dc4ac4239927224f44ab4227926e24ec4aa4225801624d40044223801624cc004421d8f16001a10dc789000d08563c3800684271e1400342118f06001a107c7590005082e31a8006841318cc00341f58c5e001a0f9c62d000d07c6315800683df183c00141e78b36001a0f2c595000d078e2c9800683c3164400341df8b1e001a0e5c58d000d07262a88002838f153c00141c58a96001a0dbc549000d06d62a380068367150400341b18a7e001a0d1c53d000d064e29d800683131434001417f8a12000a0b5c507000505a600385050009059e00385030009059600384ff0009058e00384fd0009058600384fb0009057e00184f90001057600184f70001056e00184f50001056600184f30001054600184f1000104ce00184ef000104c600484eb001504b600484e7001504ae26b800882531324004411b898e002208cc4c50011045e261800881b712f400440d989760022067c48d0011032e1ed8008818f0b2400240c3858e0012053c2c500090296161800481470b0400240a1857e001204fc2bd0009027615c800481370adc002409984fa000204bc27b0001025613c8000811b05ac002408b82d20012040c167000901d60b2800480e30584002406f82be0012036c15b000901ae053800480cf0294002406581460012031c0a10009018604e800480bf026c002405d8132001202dc09500090166038800080af01bc000405580d60002028c0670009012e0328004808b018c002404380c2001201fc05f000900a602e8004804f0164002402580ae0012011c055000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22c44a7458d9172253a2c5c7131289162638789448b0f209c4a44585907e252a2c1c823129115d600082888adf20944a4454d80061532206c40d12990dce126812e86d30da44a4436d86da25221b7c36f12910dc61b9894885ff0dc44a4424785fe251a015c24700550bf617e8946882b10544a6440b881625322b6c4111299103e207894c8827104c4a6442b8856253a214c429129d109e213894e8ad7096c0b6449384e2124a034c00300d1117622e8950845708ac4a1422d845a250a114c229128509de0038276845f08bc4a14307860e251a182c305128d0c0618089468ad31ed44a345678f6e251a2aac275125d154e41d894a8aa320dc4a5454f91f2254a2a5c0091261152647a89528a8f1c544a2454591fa254a2a1c8fb12a5150647b895281ff03fc49f40fd81fa24fa29fc5f1127d0de61bc894a8a7b09242ab453b8bd624fa288c5ed127d10f638b8944887317bc49f42f58e222512168c70d12890ac621c843d12b902c617a80b115e22bcc5748ae701f2044c5688ad715820ac455380b7155102c61688ad10a76144405882b115862aac16484eb09e60b1415f84f9058628f44ba8a3e8a770b445688511157a2b0415880b1954e02c4554447b998e11ec6644531928a1c3c4f5871285c30b8417382268a53254c48b84dc86ef252c3bc83768a4b2dac3498b6c8a470fac1134103820624fa287c2470f2a14d428742958d160a52290c85710b6257a025c04b0479146e4a889b308b913e627c8a5085a30b4456d43e187c235f228ac3e11af514461688adc89e713cc53e44eb89d62a3201cc94700720144180450d8402265c102450b990a0c8c643450997761bc45de4507998e212c6644505928e0bfc05083008a070ce41d983aa8a031a840ea823f000a08f227fcbf904f22fda27ecbc917962eec5de8baf134e2e9a27dcc850fe6321a241c6e11285037606f898701b9109648d8915129e0abc21543038e861c32177c5b10e190b664708483129d0b1e4a3830712e60c0a160c29d06d50aee482890112bd0ae64a6829d095a1032142c8471086257a13ec0e712e6038a13dc9430b020e0a13cc747128906ce312867c82ff251c0d981b70f6903b61bf884b129103ae212894e817b091c287400b84f213ec0bf827b054e2c6413e82d9058e002c14282b905762be45738afb154e0b040758aa715ce02f453c40eb95022a540768aa9154e2ba45738a89151603ac2e6893e81db2a8c5488aa1156e2b240768ade858f0b1c55882ef01f22b1216cc2ef01f20b645648ae100162bea27dc179168509e65ab8b5509f609e45a344fb854e2c54187832905ef05e45a042a785ee13ec1688ae1054e0b6456544fb95ee0b4456d8ad115a62bd4574898f15cd0b461538ac7158a0b04158c28115590a9e14082c715650a0616884fb09fa0a9c15884f9050113f62798a7e89f713ac54744f9949a14e452744f7980a001c60344a3987e00146204403989a100c62682db189d100e4a38797189d0f56201893f19ea0f5467b440399ea100c67b4469929a353c2348d5087c325341f08d79094635da1f0c3e112a513d66cb82751b310bb66cf80091b410b661638ab705da13ac15c8a92858f0b6427a84f3058d13d62758a9089e729e40428a7a82f32cdc59c817912a113c64a58c310ef630ca277c94d07be0e1a276c9430c4a1cf437344eb9512024c54544e99286189439e838c89cf187c34144e590ee21d44af44459a6a111469b44e38d0207c40e2823e89c3209c4a441d783ae25720f8c67d03e21a0219fc33f066a08f226fc1d50329137647a8952846308c44a144a38946253226dc5f9047d13660ec81db044d13564a383070086253420a840d0186135226bc349006e038226ac0750479132e390872500760382264c235027a0812263c0e9007513161a4823d006e03a2261c1db00e51306057893e897f253423383e9081912f621984350479077e49f85ef03be17aa25dc337060112de4108948896708dc11e44ab8106037a24ec34f104d07fe0ff897b040511a62348950893304fc1d34497929a10d409f84108923253421a813f0825123e3cc823888ef2514393847687c335dc6bc83e112122522246c9450e7e1c4a245c7270e1d11ee429884f047d11de4a286390b3e1d0c388446f917e23144af446b9072252a231cb71170d11865dd823b1779117e41f89d710710416082893e88b7251431c871688a720a44a4444b8ef2237c1ce442d907e276441e43cb92861d2c2bd83ca8843112c4ae441f9ac609c46b2441d8eee22c220dc94b0ef2245441b4107927e09bc0834417820e24fa1ddc23f0ec220a213fc27f1285040649f8983020109fe4a786250775024e049827f127d10266508cb084c334041308d02880b360c20244078dd2250a139c2731b1910161398d8a87f30fe44a44403912a252a1ffc6370c460e02150c2a112990ff6488874912610f6e48a83da87970f2c4a143fb8b3a155a1e3c921078d0fe61b789ad06e10fd631c87370d1a1a121f9c68d0d22257a1f7cd35086e34da1f0cd77095e35e21eec7e713a21f921edc779106d0f664a387b713f21ed2139cd8704e636221ebc62511610f361af88f48797245c1e3c6250dc10f064a1894b0706246410986e503e608fa1dfc1e7047d0ef63f687ef12bd0eee4a1894f122e1b821dac90f1226)) (q (ReplayFast.packedGroup 6 0x1f8a371cb6b0d322db2370cc210542308a36dc9150972253a36ccce9079233aa365cc21053e308a0f3c5790aa6079c2cc442f886210ba364c58503c61542363c34901c1068e0d186848d8b14dc49f46c3806a08f2043c0870aca037a360cae915ce1afe090812704791af665f8cd0843b252c3b68585043a1f9a35dc353047e1db43f340ed81da08f2217c42f12b91ae65cc8bae8d6f14dc225455b8ab614f2289c5130179082e4a1861d0dda166a0fac20b03ea166a1ddc94904360d3c2b183ba8d6b0d3c11f87610b0d1ace2be853c8d631c9c33e44b189622532357c7ff0ff6257a355c71f08b51aa605980b5044d1a9e16c84890fb91a964a3846d0076091a343c71f0cfb18e438c44af893e12ba33bc1991326067a339c2d908fe1f72334c64705a1198616889e90b15197e23681430cbe05dc0cb465f88da050c148865b032d145e28b80bc8cbb191432182388cb705d4113465991b21a44340463d8c7e18f411c45198a3202f21f2c3e507c6089a32bc02f09550c1618089ab060915c62b885568cab0f7c4a64495892a12ba325c2790b1512be25785408a470fa429144ab84be12aa324c94d028611cc14e82b91376102a320c7390e3a167231dc25f00ee037a31bc947006618ba133c2670b1518d62398143032a26740cb4633837606fc11e463181060daa317c947053a11cc12342c1929212bc4a6894906720ec416044af895e2532316c25f026e065a018c03102fa00aa315c5a90a790f261e4887b129118a617482eb044d0f16314886d078a2522314c873128d0a7e14f8763128d189e4a48869096d186e4a286390e3e151a30cc9450c8a16d416846178caa19242a3437584aa07ea13ac86f04ea1cbc1ba461581ce25f4070461388ca0b3c22e461180fe038a2eccca71979175e6538cb88bab322464d45d398c231d227bcc6118f5128e27b84a28a032f045eb44d789ae2eaa27fcb95175513e65ca8bb086230c445c3417982f22d8a278cb4b16c5100e0bc8b5c86572d2c5ae430d859213fc64542c9859213c463b42c988060b24186832b1851100e2018c62859313e416485d917dd13e627a85d717b113d627985d5178513ce26b85d31759135e26b84f9172d135e18884f517110c4617c831116e50be60bc82f916bd05e617881791699134e00d8019015e135a234c69903a2140220fc9450c8a1d0c2d6870c87f7156c124857d07f50c3e397827510ee2344485892e854b134c152428185020c3a161c28115ae0b0c2798aee85e30a04178846915b10f8620f83e08c1f34c46a0460d9a6634fa304cd311a7d181e68b8d248c07345c691460199ca0cc22feccc319ad17ee6628cd48be7330c66a45f1994232ca2f7cc81192917b66418c948bd7320c64b45e9865a31b2141cbe30505178e5f282828bc32ee45e645df976e2f322eecbb9179d176e5c78ba08017002c5bf432980162df2187cad705e10a061878281155d0c3e5558ac285db363c17642f79b1e364a058c0b116cd0b160588b64801702c40058b68854f0b145a740b18bb60bdc194830f01620a9c58b45db858a2d4a28ac2c516a10bb66c882ec84e7361413943e19ae60f82275cd6f0a29107e6a5841e87ab351c275433199e60cc2197ccf1065d0986677826107aa33ea130c2611a0d13fe63984f18806317a196cc2f06590c9e6168326864b30ac19244a3984e0c32201c32b0806128c61284f11869128e2518c428807100c628428397ea0a0a17dcbf305f50bce5f882f289ef2fb4164432b8bb20cac27b8beb09fe2fea27bc4f7181117665ea85d7977e17565d485d3972613e65c284f596de0c465ad82f982f22d22178caed058505e6279817906220be45878aeb05e105e60bc8b3a89e72b54234caab157d0afe51f82be866728f415f42ed86660bb427a8d9c85db0bb46d24333866611a427a8d9a88d30bb46d1441f883e35842348d56883f107c6b544eb89d6357c2348d5489d7107c6b4433186620f5467f433184c2342a197c32f07aa33f2197c2611a110cb6196832f09e230f2197c4a318950cb62018c58864f0c9c19684f118750cb62518c48864f100c62b4325864a0c9c2788c38864f128c623432588063152186c30d064a13c461b432589463112186c40318a50a0e141830d09fe300a186c4f718210bee19882fb09fe300217dc4f7181d0bce19782f309fe2ffa179c4f718190b2619682c909fe2ff2164c4f718150b16162832701622c4c18642c582f22cfa161c2c3064a0bec1798b10858705e459e42bf859213ac27982c5057e0b0c27c43ed87da25322e8cd5905b2356a2accceb077233a21b0c8911295001e003871b06c1130e25084b111f5053e1248091098504be126817b029e04ba2abc2490ab2155a273c68b09cd17164a2874305dd01ce12480ab012201ca2dec2ef128912664a6843509310a26000829107c60a221fec8851122223c26083aa87130f7c1c4400980120ff21a6c24d0699104634c81d115d22b9c30281210a0102864a680a1018610420b6c25b086a052c0dd813f02d916de0cc8991033516be3a6800911c6225c498410182020412109c21312950e9e1d3894c87ff227c1ff459d8e222512054c2570151108e211894e8b371b9c4a145998dca250a1b5c36b1291165e000875a84e309c447645959166253a2c9c8bb129d1646002878e8b1f) (ReplayFast.packedGroup 6 0x181e3bf8606865b1dfc6904327864e1b2c1968c6e8e4b0c9c6354715864e31a2197cce3065d12e64a589250972250a160c90705810b7e16f83410e2918c64a484ad0c6117de3908724896b12d42fb443d928a1d0c21e473984be1ce2027c0ad009d165e3c885968d571aac4a2455f8abe18aa320c6411289184e309895080630b740184171809a05c2300c7f7067e200430047a9889e1ea23b2c765129119863308944860b0c144a344f18a2a13c240ec93f011e040a2a2c9150a89206e4838542902b24642a1481383f6050a358c5a70e7a1ac2216c42d12952046670832e901f252c48c8552901b24fc08189770209202e2ac860282e302b40b88718901300bc073431185f20c44231870f16b1201e403894b0a0e2522100c93f020625e420b405b80b60174100427d80fa09f23c0cccd04c31e0466e826080d7018c035820080c301840328200843b1a3c10e46e7803e007400b84b30dcd201e66383851991201600f801d0d81136e26d85f490071cfc49f47fd89f6251a3fdcc85136a321a3fcc9450c721fd639e85468fcb254423687e4891f1e6c24747e58c8e11723ecc88b0a6e1f823ebc93f111614ea3eac94505a227742a34797929e10d40a6870685b70b6c3cb89468fa710bc08f812509791f464a18ba50a121f3e5d78bc48f9b12b404182068db32af436c47cb806a06fc0d046e786921b9a259c2350965108e211809f085119fe30f88df0cfe27ac3414657876602d432b43c7878e250a277c945047216cc16842b1929a12b414d84ee821f043c08882b1069113f65e584fd174a2eba140c2810dee08fa210cd351a6e111421046fb97761bec5de43bf83e616641df846a8977251c23284ba8f8f02ac05682268f5310dc226894f047a232c3d440398a0a00e411e47c58efe347a3e0c1750f591efe4a7848108511ef62da85b304711eee4a4829b06d91ee604180850c4d03fe07e898701fd1ede04985508c7b22142a8436d92920dc44be836c8917251431e848a8f6b1cfc24147b388ce10323d8c04902011eb623687ac8f171e2c4a247ad8076065a25dc947059e12ea3d4c003047d1e9e04984e88f4b251c4a6829d09a908be442844a8457250c117898304551e8e12f81fc8f43251438f85308f33098c0fe42bd91be0af21cbc639072d1e3e01b823c8e771cec4a2478d8b6224fa3c5c73d0c311cee39e861a8e4b1c9401a80e08db731c46468c8f09f631742e945ab8b561aca2fbc9530db6150a199c0df00c203820eac73b066507465b58b6d03a2075411e44db8bee136a3c4c947053a11941234071832e01c40cc4787928e0a5c18347858a6e10e23c1c10f02222572343c7430d0d1c5e4a6846505711b86032806103f50f364a9891707991b6607c82f10e562b4228cc5ad0c7e14cc28c43978b620e5a300c25b047d17a64a489070e2d176e4a285a70a6110f62cf843c8ab3156430042618ab2098228ac6d90a29128e36584a2864b1b2c19243278d960c9a162c6cb0bd10afe36c82c4854f1b641534179857e1b640bc40b18db202c2164c6d90d960afc16444d78db20afc26b44f38db20afc279430d857e1b64365830d1935100e15f86d9080513d615f86d909ea2f5a188c6d9057e0c4217cc6d9057e0be2178c6d9057e0bc207cc6d9057e03e22e8c00b0bb50f862e883e087ab17441ea46078dc2181a301c6e10c050cbe2ac832e8663156467383308f031b84689477f8dc234523bec5a30b4a08e2150c87d0aa90a7e14f82a112911dde086803501cd054e0a983728ed7253411e84bd0536103a01fc197007e0672181c30312891b6e36d894a8ed3252411c875f096d1d9e2308bc88df71bf437d823e81cb03944b880e28b2f1dd42cb47658b0627cc2b74763927e02bc081475d814608f231ac03b04be18d23adc53711be1f723accbbb04aa2ef23abc57908d51d564a189170c4a166a1fcc94907660fe22ffcae90bfe2b9a386c945091a1cfc4f4870c863f097c06f431d863a0c7c4ae47538f3e0d96442886681130a7c1b28089096d1d460418085096d1d3e070897b01c91d364a8846d02e611723a4c07d046e081239cc1430e711d1e01d83c309550b0e25682c28e7300ec23981a08e67142c63c8c5b18c90ca63c887950471002e36c832900162d64387400b858a002a370c9511a1a0fb468746d99616051458645d18ba22542365c6cb0dc225222acc5590db2251a35ac6b512911cc62928b468e5f00bc233872d8286065a395cae902262b9a10ac2150b19013e0278719805e00aa29fc53f032614ea38bc949053e159425b471585260abc2ba46f9806600aa2c7c0c7070a08f210ac2150b1d1a2e045823c86f324541bc421d8d1608fa0f1c551043a16140f1823e86671a3434042c381061be2140cbbb0de62ef207cc28101f20b0a15fc333007a0afa389cc6518f11c46071802901bd1c3e5b581c316d91c2e297823e83cf252c0f3894286f3252c1a7845f06f21dc42bb823e88bf117c4a54707929e03ac4d784288e0b346c695470380fa12f2151c949053e24dc15141a3836618940d1470196d61a845b6468597222e62104c9430c3a1a1410484068dff250c30e859b04121a1237cc14303f91bde5dd86f517791ba60a1841283e716640f9848283cb114c0f284b68b2f1d7c2cb42e585ca0b7c11346e7811e02a2372c7e113ea))) (q (q (ReplayFast.packedGroup 6 0x24fc3c18762878f250c2bf873d078d1ec649f810d0f61247636b86d50ec901ce03b807290a72ba457388530d811ed64a185810f690aa66688cb5197d053e154857482130244084407b80f6053a27ac4f50945246e48d8d3491972474465495984f20b42280ccb519750eee1dd883e88c7118c27c44d789ae11842804957928624842c0874b0c4a120a0cdc19d12e2066a411c82311cd23ae64788ea925f167c39f892e92ab132c2a3494198ca24da184c3b7061104ae095811712b91046231841116d924f64a684151326103a2f0c1c10bc1157e2bd855e927714bc2a6406180c208e23f0c3bd0fc124e6483895288232d1c20847fb8ff6128a429c00507e121464288942889b113420a42ef8e7e0bba026c1bd00990cb61968d2c8ff7243428044eb990a321c42984ea8f5323343d446db91d61fec36d493798f22492401c937015e200a49bc0b705a124d605b82d0919300ec464412382461f4a208c463062210445b54933886a043c0cc493197be0bea497c7210b1524b639e87d49257251c01d88f292532dd4473492788d22db2492cc8d11d509a613482769237113c69b491188c62e6a486c46309fd242e6338c78921313fc45948fb991a23ac654428186e60014140478196d62db40e8825702a51c0e65d878085e72f6c179452788c62e6c5d7444f889a113c11e41998e9e00d438180e4809b09740cc4031809a02b401845138a4e144a189c3130e3123e611c85d58afa157a285c50b18b50eee4ea83ba8b23174c2ea446f88de21642c848f790921d92479c947076e091a478c8a1129903fe07f893e91df254c48385408ee30d240804245977609145de4757929e1dc43ab48cb8e8a152a357cc850d5e321a460c8c112991d5e46585948d43252c42487568d332d6420184630e620c420a9c6990d4208fa09bc13702a50dce5dd8255177906d609b83728327064c0da868091db05342b548a182861bc2016c8790ed100ae016802a8fef1dec2ba44eb8fee08fa242c46f0b2110162758404863b121418e46f189621032188cb8311420c422eacc990ba917c664c85f0881332642044179914205e226bc8a11706135a279c8a1170613ca201c8a1080513d64508b8309e90be645082f881f3228407c44639706118a2e8cb830ba1002e5c1800b171e2e8a139c6f104e51016378840491d7326464e48e997062e32473cb831715239664c8c9e91c31a4413845938ef2164a015c0410055235e09c8372828f051c1b9430d928e0edc35242c99706326445082c90baa231418648d388c22e92464c473032d0bf64a3847305f9231e40d895283fb050c0fe48c58ff631c2378c94b0de2253c6bf89231b011bc66bf84b91b0113f65da84fc895f127c4a984b1095e27ec2a142458de209144a1425584aa094411e476792862e9c5d98766918713444a948c1882a265c2b648bf8966143245dc045047922e61db8894916f1f1469648b58f3a1e7c11c48af878622ba32dc1770cb522ce28084a28977251c11e8037097522c614e8306915f00dc18448ad8a6a1f8a455c76f0fc5090e5dd824317791d260a1874891530f9c25086e88e93097c3a448a78e9208f2452c9b3075522561e880af07551b662d38894825f04ec0974231896608c2178c8a105e21b62450caa7016e2aa244dc537111e1fa244cc71518f91ba64a684670dd117fe0a1882885e30bc407c85ff15a5114e4a4886908a5225639382f4912700d401381949123253411e829b070d221e0868614910725143908530867f321419f8c8690ff0bcc5e28bda90fb32143008c8690e704e4206406386d6018c1b846cb9292159443942f38d960bca251c6cb09450bee36582fa8bc71b2c2f142838d960a0a164c6cb05910c36365830c8d8f01c436348739292241c25b45a18b4221c443343e5929a089c09c894d07ca12f41d3486f817601340154615806a1852436c9450c861712435c95107be218e233845c84330864106850c90c3254c483854e86fb0df44a946ff929a050421a84128d0b141c65b40db979213f4284868481b3036c06c841283fb12b40fe43ed87da2542104c9430412276437f46ad96d61ab45b6442d92961db4422842c90bb14dc3a181f090a732144008c8690a311845e241cb929621240e58552909b1d2c31286ea8c0b34d469b88cd0c0920fe0b281670d691c7638e872912bd20f6297868f0d0120ee002823e907301f40744837846a080a417c075082914ee2be853a8dcf01f4373422d80ca08b22b9c08f0401155e2b985568457250c11a814d04551c6e38d87370a8d20ae085827c8d972fa41318be681631b2c058860b16c102c60588b788c172dac5b689a316b1181669a87a91a6d145e2d2851687e31814305823e82a707641f881529053020c12f81fd104f26940fd453f8b0214fa412c9450e7a191c16842ab855615d2289c79b0a25013e0bb804e81bb0f0c01d80dc838316a42d6823880d707040de895c80c3157429e405b80c201ac02d80a890472d1c2788b7516ee1c3c5ac832a904315bc3b283b98772251a40fc2610eff33346678507196e175a3bdc77b1295181e3bc894a8c07252c1a7823f0ee2161217fc94905fe26041b845e18e7e0b422eec5e10bba2eec5de8bb3174e269c5d2455990d2219a198c5590c0d0c96198860285e70bcc19242bf857e2de2365c0b116f5) (ReplayFast.packedGroup 6 0x19e43f046a785c6275a345c7790d4d13061b0888f09822292308c29b127907f60a184ad104e07f2076ccc9100e03b21b7c03f0d150a5e01e8300814f252414b8787014e0bfa1b5c949053a18c2078c0f101d1048e147836a823b1f4c091811d09790a2e30a86110979063e0c7818d01bd019e4a483b300f20a2c072836f00ce1d72155c10b0c210a2e4a483b300f20daa13bc28b055509b60a283a6822b09b408a827684830d24120878293af0ecc44a42318462250a458c94708ca22c2144c2af0511275613c87d493a725142cf888293a324a42928822939f191c4a249cb88ea11f43c1489b91be226a4b0c94f12c208f21c3c94d047a0a641c349c9806e043407049c789e622cc3ac81d0938b22141ed414b929e08f425e814a8f6f1edc20b43ad910a0eb24dfc945137e17124e1c5390fb927060dd86330692263603f80e485c30b844c649bf8c8e11724dec94d08ce21ce439894c937701e407244d580c613524dcc48904a526d64a2865d0b890c7e2d380b7063d26be39b87450509080e12c8202935b122412949a989021d320ffc25f0966016c09e81fe897f25340a184be8ab31e4c2ac40db97321d9c5da80da90f7119c0a1863302e6066a1dcc87b077123b625e823d096623b24d3c34901c9093e253824e9347129c37441ab89a213720d3c88f0aee2102066c1ab034d032606480cd032d153e1f683e70a9d267603b87a280d70f4c1e7806a90df089c314886e93330a6c3194997927e2b4c3958402932b25341ef84bd0dd104be291812e9027316c10445e58126179407e422984c6204a037c08d00de08a23c4c2630286065a33bc94707621e22038c67700e222ea4c0c953122a1522040c06d010208a2397c25f0e5d0dde1bb895292d3254424385230a350d0e1a1854881bb020c12f80dc89e72af449f8ad30e5613ca4b0c4bd055a10aa207c141086a103a2d0c79312c1123e24785a0905f25a402d47a382861e8a223c95306be2602220c441088e1e0a224c82f081904a622481290236111c1a480a90479264e0a0825184a207ea3ebc7270fad0dd603e83749323097c4b2498f881217ca0dcc1730c6606e24c6c04f044d0496394812493170874344486384c6218a4c4c2ad0479261e2cf8abc90370b8c40d498592a6260e48388a080b712cc02d823c9303245426e40a980fa02a2097c22709b204ba2aac7270aa920564a988148f7f253c0aa87be8aab1df42c4412590ee155208fc11f024a08f240dc81b09a2252c4c083ed12a6245426e49819036253c1ef894c903725342448252854b254c40d42a3854a0a8a431c8270f311cd635483aa8aab240c2aa407580ea07ea127c24f03f51006393859f0b39094e0b9886282fb1004215417b82fa05ea127c253049e08f238ec71d0e6a151a4bfcd4307a9052e0a587be856b01f407342a5854a0ad202dc07d00b525f62be85508f9f2e643e782f292f313c4292892892ef1dec2a84573927e042c2b94969846a25a20bdc17b044d25a60a081fe925f1c7c41d4597913a165a450c54313f6150240ec93f0216207241dc58913be151a3ebc5a70b111b2e5e282fa88a31bcc41d82548347068c4a1892f12a2120422886cb129d1eb638a89688e5b00ec1db80e08b3316042cc41a7834e0a1a16cc2d912a11c8e64885f0883b13ec62e438d84be1eb2104cc7109f616420fac6f70eb20c9a0d1c94312961c8c4a789511242189449782d912a6251439e838d078e13b40f0894d08ce07d40a181a283eb253c322865d06be10720d1c943129e189449081a3041207d411f83ed0eae15b2391c94b1286254449789bf08a21c8a34fc34f0d3e0a12391c953123223c42a1458d84be1cb210ac77d110507d62c6821503ea08fa365c953129a245c294854307da2282362c6c50fad154e43c86ca88231c8c2a342ed927e2b44208427384e60bb2235c55313ea11aa4b6c96d12891f8e1a987e28417250c39e820a8d6f223c35b475b8ef2223c3ad497588da0c2247bc7430c8619740e0853a861300ec18445178a6a145a2b1c56311ed0cbe666832e92e71c9463e47e38a5e1f8a105c9430c3a1bb410546bb86a61aec29786e492df171c2ed41b582ea06d209bc175026d06ce32e82390a6a1cf40d9430d928e0b5c1864593929e24542c9461f928a1c842ed44b78c3e1652203c55d096d064e0c9823e8417101c4ec820a8fa31f4417943f195d20fc457346978d2a1a5c4af46a193ea1a824b6c0f905e22b4c55e843d8e4210f24b5c0f9065525a663e8967992223a22ebccb50bad136e5b58b6d0dc607445698469000a14dc44785770b3e1d0c26d4941928232a24b2c03b076e037a497c4d112a1207e2ec881e924f00ac11348e58f060392469ccc119a1074e5b581d316d913d62d9896089e72e4427988b311a613d22f1c25d085d0c9e4938b6a82a72dac0a98b6c85ef178c193428385060c9a162c283058909ce13982f68be323942f8492d91ca32ba474c8e519590afe15f88e8816302c447442fb97c20bea473cb7711cd17862f08944915324b44a244c784c6131a177c2ef128920fe0b4883e8d0f119c4a645198b621a1a158c01f00360ac224ac3ed0929135e497894487c722a44a642df87c60b7a159c7950a3106fe3bd82b280d300d408681bf008e01a2251c4d70945258e223844906912586434836492b7)) (q (ReplayFast.packedGroup 6 0x10a2bbc6470a35135649288eb118a174a264c9d90d5a0a021b5c94907860daa1d8c077132109ee12f84c884770d7c4a940eb929e053421a80ea84530b6c171875a843702dc16842058de608ec4a141a5929a11cc4a4829d10e60ec431b833909a9067647e894c80d701ac5a38727128901ae035895109a2254a08cc10d006a03a2035c979054e170c4a885f500d62d645b08929128a1c0437189d901f22b444a5894d0e421d0c2e485c704c6067404181fd095a08a408c8942833b050c233894904360d3c25884e10ade0a7c1ef83eb061a253c35a86b70aee0b84274807710c50466228810992321662035c0f915a225143a1806b04de2754337827b129501ae26684d10b7e236c4a5894d02e225143908173015e098c23381430f12067406480d3035a06943cc8205064612c408c881500d604244a148db82e225143a184d905a219bc13d894a8beb1c9c4a2456f89c215bc14f88f08b8714dc4a28743000216fc2e1894b111e17d42be865d05a1225604c88949073042c41c48cd928e00ec23683b705ae1412464cb590a4a1fda458c0db12611a6623689be834f21240d343178a720c5c1ce463d929a0f7c24b44ff8872253223dc69909fd03b623d80ec8bdb252c3bc863c855b253c1568433051517ae2f585ed118a31f23c2c785127d03f610b821f01f9226e3bc889a91430bc419548518b02223c2fa483792a211b422e480190a20bca3fbcb6112510e5e1cb89448cfb1cf433e47e1847e0d4c40088b080970384282804a8f07191c43546fd82ee21aa199c5830eca2332135c26b12b501c6070833300e1083e44788f90ee6083c3ee46c58fc2251a351c9450e86116a2d5cbb31791143e34c8908892b31c427d8936891f2dac5b6869d0d46257a234c639131511362878952836306c43f341f392861cfc2c081f2887f222424740cb87da2604065443b828220da036c06d034110e60a188c8875312c425087868747251c1e1803b0c5d053e1af850e828f0a340a74135826a051a087c10f087610fc3c143358fe60cd44a3419390ba064a1c2c93f0e8616c436242ff89621ba216ac2390652145a122cb6d16d62eec5de82450dfa11a2147c94d053611320dbc1df087206dc11f424384c600ec06f412b829a10a2091c981129d032e32a894e814f24bc4a74063848a090a021c3df0a3500ce1c989450b8a18e44a3846d0b6214c41318647008600cc0cb81431299010e0ec81db07520e842678947128a171431c846d0b6214c4131864705aa089c00089b50086252c2d580850aba2642021c9471292029c147830700860bfc065806312920a3c17f813d033a073c0e6812b024622844a54063847a252c0318385111215f424a87f70745235e4a68291097d1be624c824b003e1bda2cdc79d07590b760bb82dd0df107862cd81e10905233614f830c8df720ec49f42438a121bec4a18003048608f245dc4b109421e1a295c52b0d1e0d2a25bc8cd096d210604588ba8e9715e442488408a2324fc29b888f0e9616042884897810a14f23d5c3d30f05012e199804b06091e7e4b1878288d711ac4a5475382e60e32350c94d053610cc46045d786be260224fc2eb0055126e1d986f68497126412544938962127c40a417185d605c213bc2770ded121e23c848712b9027604e84928647089c29188d6817b1e7c442849b017a219a079c0f3052f02bc3a740bd852e14d405e894c852f19144a2413385ae254205ec133128e126c3cf895105ae0f143bc888508ca237c4a387dd0fd202f419182968a1f24542a4449b8b6a2512151c5d7199d04ce0998944837f126c2a4416b8a6a112a099c5b50266143c2da87530f3e1de444287ab02d6237c3f4413382b204cc32e4095812a0a8c0df4611929615e442489190d42203a125c94d047a12f4308411584960452063c53711be0dea051c0a3018e102a004c8db0011156644585589043253423384988def0d244c6823c8013225c0044677928e0b5c33b42c384be0b0a0ddc13f0376066a207c94d0dfe26ac20744b98972253c491894a848f208414f82468b97118437b89428a3f147c39385ca89871284261895290df0d8418a839c8ebb024c4e2894a857f0afc5b580b1054e2d1c4d08b6c84cb10d4132467b8cf61d72303c3d106c2181c1ce40a7814e251a0bdc17b10dd25d64d689508aab15544a247e382c61f8a47bc8f7127d085610a894489832214260492f9352254247ec9b912a108a639082288f131c9c3c4425384a6254246ec92f1289103e207894c8faf1f5c4a244018802251228bc6450a2d10f621e894491970b5c4ba45638ac62522208c4111289154e2a989488deb237446542cb91fa254a144c2cb05110d36321834c8bcb09e42f2412591a20492228c6f508a120ee41d894480e7076c039404f85ce013a076c0ed198d25e64bc88228c6f251c1d886368a8b15144a948f592a6245447a49d98036005c0e8499b804200740e847af98ba1ebc62d48a1810a16aa3c6c2630e421c42325c26f0f1a192a1b7c41306de067215dc2bb0a851c6e38d8944857325340a1847305711f8623280428247048c4a4447b84b611ea3e9c21d056d1e1e45089528b0b0cf42c243d9853e0f62215c94d095a10aa2f1c945042910ae4a68293097d09b621b826c8517253c215899b084d09962198349051609942f1475d8e6e) (q (ReplayFast.packedGroup 6 0x1f9e16c84890fcd256e5d3895b12850b363878910806f251c1668321006d1bf648886fc82f705ec49f498d994a259a492c9250bad0a8639089050541262e2d3853e8b1302dc2c445eb92e617aa486cc651219256e488895a930f244423146d597321b52486c55f121925f61af85288a9725441f388fc811f24fc047810b082d008e01180af127d067e446854a8047008c014819f032a267c4a84029804e01140804023804600a40804785844e196c397450d8e861e1206bc0d301ae1432458c94d097a22c2475c9d30e862af430d8b4705e104f65ac867b080623aa036c13d00d925b64a18ba708c21fea399c74315a517ae4b387330bd51f3e23087ce92b72ebc48bc46110fd0a8e5c8882884c30a8c130489189721e5a41ec94f08fe20f215ac10b0569048e1f683df02451e9e2838cb719751bfe08087a70209046e37f8890822f045c08d893c915b1c7c4314041927e02b402041bb88ce06ea438c92f1722036a28acc650a291f2e12f814308ce18c60b987ca845b09e439e822d040117d631889488a7f21c40fb44f798ce13da1ebc91707ad0a8e2fa82a2811b24fc44485b10e7e14fa03ac08d00e91ff646f88ac832724fc29b81930f09116e22d8944867f0cfc3fe4937928e0b5c1d14337928e08f419b803691930bc44648b46806f0edc01b492d89422672491c94704be00ec239804a8cf72d6433d490d92ce17ac4628c78921324fc1e887b091f3251c18d8922880f101c4a444df88ce137a475c9110e62135a474c15b02ba1552255c3b3095522c64a683df118115164a684670286230420583ed07be12c42a2894e833b0fb40ce460b84f20b42178c2f11252239c30588a090df252c2c08752806f00dc182482988c621fc179882388c21c92318c3b30c611fa6494870e8fc7243438747c1895a20a234fc94f08fe0a2a22dc72708b51a5e42386970d3d1486290821c8f6f13d43b34769928a191418147539296223c2a84575910a15d2392cba51219120e4a1873d09051c5646f87790fd11bf64a18ba708c21b565d786ca805b00b44a440f981f224a4473860b12d519ee4bc8b6111ce23245a3896a8ceb135c4888525168d17462e888b08c5b13c427a85dd125e24da2f8c4f109ea17743b3893682f325e40bc45eb992623a22ebcc931259170e64985f08b7f1c942f5455f8e4a31fa28bc7150bd5145638a8c7e85f72f1c17d42f3978e0bca15fc2bf173913e615f8b9e80170afc00540b181622e7227ac0b1173d13c6058800a86230c4427c44d786222e6a178c2f109e112de178851481f303e4278449f8e8a19ea00ac0150b7d06960d28946829f053c4a9406f9286253c037812a87b7175c4a943818f2613d21b2c7b712890af644f82bc8657170c4a840438086254218bc6fd12a1090e390824285eb12dc4a740b982c21f8a03dc0b900f50bb616c831685bb252c444897c817702ec24f41bf87da06fa04ac09b01290a0e16c886e83bf1e5428b419383be064a0fcc0a712a613444a841f78f260d92097c98715a503ce1ed894a814f25440fb894501e618e421e893f015e0b5c4b6851501622f4430d873b0f42250c48485a50b460a0c49884d7119200c433a80a70702155400084d111de252403d812f129907de4a280f30c7225b428a80b117a22af446e873b11d624244e8898a81e703cc41180f905e22b4c4e98abc81e725445a382a701622f4417a8c5d11f20a0c49884d712b603cc4a280b7131a1cf4236803b05a219a42c5862d0daa02dc35480010cba1acc4a540f3931a251439e825f08da00ec4e9874712920bb42af80f3128a107c4a489070b6221b4434858b0daa1da2079c3b712ca1cb41d880f303ee07e407b82dd0f82229446d822701321032176c25f157a0bc45a382ed06562d643a981f712c926364a2873d168e24fc569872b06222af412f87d5139e10e44a648b18bba22c24c5c28309ae24c2053c3ed06be029a49bc931050522c6458828289af2e7c3b342f585ea2d1c15380b1126e135c5e882c4926f24245e882c489af0bd45a382a7016223e441180f915a60bc455e800b0bba2e7426b8b9085eb24dc058851501f20bc45698abd128a167c39387430c720bd249bc00b126e2e742ee8bd1058900e601c8143034125e607c851492c7252419c836a92b72e7c5cd84fc926f2f44162890917221cea2d5c943174e11842d5492f92862e9428485aa8cfb1604490884c87ff1c7c33e83ff122e1ef43cc889d0a91248e14c82c692132e9c4a1800b08c2177a47cc00b173e1772475c93f15a61cac0bc48db8a462532074c34901d120f64a783df055916164a587790b09128625884a10595204e131883a818f190c06347b78c860c0a063c743018d1ea6409894680f70d1403d479989a2254215ec62305791e261de895f11aa1f9a0e5c1cb0b0d078e0528412836306c40f1477f91be20f414a823e8de70a1c1b087b68db7277c2d481c10cba031a356c7a9082505be4a6813902de21cc4cc819a8c6f17241b745f58bb21dfa0d9c8df03650c8e32d83228ba7165c11c45c9814a1032020c93f047a0d2402081008b8f13444c24559928a197421e44698b6215620b2c16502c21cf431284688b87119c0b9851a8283050425987cc854732942ec82a28b7f1aa44dd41b183621f722bac7930d7505f60be85748b331b6c49240438902) (ReplayFast.packedGroup 6 0x237c1bd85d2845f0fcc15b41bb82f206ec2318731062105860b381611286252c48c857903ce27d41df4015929e1dd44a7835f129e237c00a41bb922e05e20dcc943129e189446f83c7073105e65d28baf128621fc0fa882882df12dc464416392a624642a1415589f21d9a0a7c953123215220a5c321115d014e6638cc9100e0dfc42781d100a503ce4a5891902c5018e157842680a7018c3fd404d8e9e09f43c74047808e014c0268951129a03cc268895081e70df423483ed130a05cc4a3894f08ca0b5c240845c80a7011c029898509a22542066c6dd0dbe1542029c951129a253c1ef8481127e013402380af019a09bc0aa805309a22542029c953118e241c25c85450f7e10d41a4839b00a50336023894b12861a2c268895080f3254c48782a480d324fc0578908808f25344a5804712a2048a023c0cd009a252c3bc804700d2245405e807909a2254203cc2dd029d01a64288950808f25340268949008e052c4a881730376119c066894b0ef2221449f80f3095e0ecc057851b135224dc0b8852d0fce126c3f9816f00d20ce437b80790b0903ce079895282970b6c3c983a281e713444a840cd929e253406683df12a103364a7895102e6253423384810a35011e0268519008d017e1da82ba808f0334026894b008e017c4a4894d095e251c14e83c3110a25440918465082a112416b86c50f4a01fc1b4858f0b09017e4a7895109022534023894708ca252c091851b12a205ca029c9290201011e066804700be03cc026871f0c9624fc02983d10eba03fa079c04d019a017c1ff894280bf2544023805f129a1c7c49f804d1296048c2448053129e18e432585890ae60ab40aa81b880bf1cec4a14047808e0e840264047809a252c0798179129e05544a88481045e0334026894b127e02bc4a681230736133402f824109721efc2118047029509064a58793110a09d42a189010481011e02389ac8483127c30d422f89a225420bcc73b1285052649887ac820f1c3c3fb40f3845e19e430d40dd8e1e05e2066c8c312a101e61bf87ba809b254447385c711ce25444a6894b10a2245402682e3033a152c2a4404d9296239c026894d1292254435b8936809b239c4a5807912a6245415280dd127e25444a6894901e605cc2338171099a01341a28969072a0332026c949009903ce4a483b31296239c03c8953122a24fc0578951129a05cc2338171099a03cc1a283390a4625a4126813910e60cac1d3839508f21e7c2a4880d01ca2274049877d0ab6122a079c949009b24fc05780dd12a2133c1d9894b09820eac4a684cd126e119c473807912a6245402680f3095e152404983ed11be0cac303810708f219c44e2834904821e7c4e081490ad5045e1ac835d137a0ce206ec9b312a101e62688950809b239c4a5895712a213444a1894b0d16133c26689b3129224fc02683d10e760332026c95109a2250c4a5868b129224fc65a8ad312f21cac0578ca517a226cc26684cf11ce350c66c8d19129a31c43bc804d0e76250a026cb47135224dc0b880f91a4e13ec27a862d0bde24bc2048931019a0d841ca83cf01ba25344a8846702e613444a1894b0d1625244d984cd053a00ec03c804d04a6121c252811706d903763d688df073a19c455e849b133e1f4406e849519520f5469a8445123610843cf825d0c2903364a8893f02e225342338173015e140c1f5813904a6066c1d384790f3e033203cc95307da0fac291854100f20b02439c35b06ae21ca4e1c60f0c1a0fbc69349b19a3626c2473c94d129e26a22fccc710bde107428b4213842608fa2efc94718b617e21eac5fd1976202c2ef860910220f8445b82731a760f5420247c596c2239a306c7c50c1926c63e28d2e9357330466945fd997e17f22efccbf19a513c627885de8bbb13c42ee400b801617721f0cd6d07c110166b6840492fb021429e45458f0e26c2047c573011d08b63a1822c87c70f8c2a2414180320502475c9ab12891b664be89528d2f210c34b43e791d62512091c3e702451436286893e87af1b644a2401587ae253a009c0130029214626889528623135c18842bd857a253a2f5c5eb11e5135e17884d688532144214408f903a023c1b089c2813f1cfc2cf809e87f30f3c243405f927e02bc4a4810b00fe203402f83f8820f24fc083880d0a72181a494c047103a12f20bcc179125125de20485fa90a312e44bb828a87f72d1c07c82f115a62af41fd85588d17254c48c82a48bf3319424a8ca882c715fc2a840ed82c603b2296c94b129e19c4345409f8a5a17e4428409d813e02724e2c94d0536110420a49bb86c20e724d5c65d06051eb662d894718e213ec3d648ab957a265a138c8cf04e1126e00f801d002e02bc24d447386a622ac11f42d385a611ca479cc7112e626aa239c03b08e60a444794853975e135c42989108b33319c63c8598840b2ef41028bba867f008400f833e82c705840b184ea82d3059c0b484ea9373005c00c833e9363253c2a186550972108a4d6c93f0202133c08749ab92ce107448649a992a212041ef832a81bb319406e8c5a934312e421445058a0a18ca429c99b10a50bf64a3803b07860a741d189b105f90b361668bae924324842bf85ec933f135c5a3871f0ff121864a9891510c115ae09f856a88c7118c48b46718cf219c43ea499989aa32a23f4cb610fd1))))) (q (q (q (ReplayFast.packedGroup 6 0xa26233858c8487253c23e894d07be08b449989a3139508b64a7894d07be24cc07282ff0ea108064a684ad132907e605783b301c507ae01d863b01dd065e55e840115a505a638e8944808f011c4a240f582de19ec55e8ad308ee0fea077c25f0076197a048c45d0912118a037c65b032d0166268895080af182c2b940558bd623144b3404b80de02444a28951128e252c02582cf01de253423288f90b8e0d7415288ef06f6253c4a184b907da11fc3cb83b7073e0cdc16983b500ae016402a822d0486151a077c04b1292253417e404b929602444a680ef12920d744a5894d01de25244a3803b12a211940378091128a250c1db82d7119a03d43a185370b8e0e7c15288ef13a6107c30d84b907da012c409864303f215da07ac951061a251c16b894d01de2524048893f015e171c15284b903d6080444140ef928e00ec33b8950812326dc037c06f128e0b5c4a8407187c20a22037c06f00e2250c4a5868b09a22542038c949128e0f0c01d862f129901be4a8836b00de13444c2406f929e02444a382d7076e01bc45c893f007611b41808071076e0b5c4a288b9127e1d0c4a7847f099e02dc45284cd0616195434f87e5129a04744aa406f80de252a038c94506060cfc4a6404b929e0f7c4a3846d009601c422b812a80df05a4268895306d6241c4a2894f0122251c16b88830a62150c0b185410caa1e8425c88cd06b611b401d8263076e251405786c7114a132c22b80f501de01bc1a4435b927e0c0c1b285370ed21f940fcc2d9041d05a604884d106d632d44a28953120e058c2838c711a52253c4a382d719b207e462e804716b22f441cb87430b3e186c55e8b4707ce22844a68d1902aa0e8c1f789311946145c44c898f02d20d6a1cbc94705ae11b44958953120e150c25c8163040225321adc80b0d7a182440883e1116e0a262878272840302dc4a983a303d617042f441eb928e24fc4a783b71322248c0f5822a815725140238b59168e2b444b5867b17a20d6a048c0910a8a0daa048c951012213444a9409186d6253c1cb847f128e0b3c4a28907096a195434c893f129a20f41448797067e184c1a4865b012202ac1008279076e25521cbc951072e13444a94397928e0b5c4a2836b09a2241c2a0894708da253c32a8397127e14dc436841f137e0b64107894a872f0dac1cb894d129e0b4c2c4c13700e61e121cbc94705ae187c3d08907128a1cec4a3871f072e02dc49f894f129a12d42c4894703d626422c4c3b70456248a2c1c0b70b4e03922a2c7990a890d6e5d3835a86d7251c1b5894c8a17109c28588fa877725242c183ba8853050c0ca43c1829a10a2095c94f086a04aa0f3c1e70781160e43a848e88e724fc11f8473000a14e43b845798ef2245446f81b08ad71b8c1dd455f8f1e0c122adc08b0329152e4a787070d3e05344c441e5853e0792293c94d08ce050c31b86e889531e5c4b0424b821a042c125444188820d221b8c16f16b2100c1b8435b8a9620021aac4a509520d541ad88e486e30dc439885268a97152c37185268a9b13ec4a043bb8e020eec0a943d787ae15322a8c8d30f4e26aa2a6c0bd06bd152e56880f910a624fa2a2c98312a514b628e854c8a4302943cf4519855e0b8209ac5230cb604d220ecc7112e61072280c32d0c1e0f8428082728a1f11742024501880a13f62318d190e09132643f84c905e5135e40884d5916e1172005c2bf001512ee27c800a893f11c427c42f3930e245c39282f2855b1af41ac8507055912565d3894308c213c20c9c93f111e064a20ecc710842108c20e871286c70d8c652442789ee26621eac3d50d0a109a245c48f10b6054a12ecc7104b912261f78d270e090be627389cd05290b761a7869b0d2d091625b80dd09ea1d9c5d382f906e21bf412286ca859b23ec20e8998855b329447d41f581ba0b320ddccb5084d057636581f5055905665c881ba82a3054416e401582b2057400a4107896e041c0b744718cf625e43f444639a7a25fa22ecd3b12fd1116633855e87c3350c1f044438e4617f2213c5c30bf9102620485fc88471c8c2f944218b8617ca1eac5c30bf50b9648884fc85bf13542eb41bd837a252a151c2e505bd06ee1ea81ba848f0f5415141418eca091a010c02102810c1e18384ba87ff1f8c23d43d79242252a169c2d3128d0f5606e8674879b0bdc2fc43bf926217442fc43b58cb620da0ebcb91100a1d6428740618efa01820e9cb6b16da074c0eb435d92a6241c0b14247848e160a09ec13d06b90e6634686910a41037606e816e86ff14e437942a385461c3a0a4c0db02910df62bb87730f2219ca136c26d11790dee19f8985129d0cfe23f878285bf0b7c18b822682d3259c486833f02d21e044ad437189ae2eba1b6c62511be1a221b4c9cf0fa90d765d7880086b314044d543218cba1a2218dc36107a206c212cc3610b09084e042856e837b250c48c8161042504260848942814b2534238840d08260294221823c822b06f412c81148537253423288b081db26e407642038466080a051c949129a028c14d837085f70bec4a84307928e1194167829906360c1a188c73d0fa90bee23f886a808b01140ca42dd82b60f3216dc29f07c50b0662d82bb929a12b43244179972205bc5cc8b59168e22840bc42ad8d96208c17d427d911a1bd213ac63907ad09762cc8ca88483) (ReplayFast.packedGroup 6 0x13341cd84cf00b6048c2da879b10ce179c0a180af00b6024c30c83a904f21ba40128763103a1482091c09501360e84039865b05a6000422c89cf099a0e6c26784d1015e016c04985c50246056c223894a824713bc11c8279038e00943b1881d024502564a184d107ce15243c5854309620fb437484cd099e0e4c057805b129615fc223894f012a24ca05ec381017a111a096c131025a09aa02cc05912920e940f483e70a92150c1f684b1034a083401a894b015e262c255420d92960f9c4a684670a8612c42a483ed076602bc1eb898b0df2253a0fec49904ee0f92065c0cb015e016c049810d0bee14c42d885b3004a01a408082790a7225342a384670cba15dc16c859a83d302bc12f89490766020c08c894303fa187c17e81e883fb250c12f8949010607f44a641e984be253404d842b01d608f20eec96b08062d1c23b8abc80b7016c1c24161849212c40a1872f10c6148c1e1412383d20d22075c65709b2008206fc947076e248a04ac73d0b4e262c358836904ce13fc4a3405b815e13444a983a51296016c4a181dd09d21cf423188150f16188430e894f129a0fb42588095067e19b4335859b02c208e43de857512fa14f4133894712de259204ac94d099a133c1c980af0622023202dc4d11296016c2a184b90a820fb43c3894f01be00d40178971041a251c26683a1099e0e4c0578073026e089c04a85a70a7d025617e894f015e253404d842b08ce24cc11e80eb1162152c04a405b81be00d40178971041a251c1cd839309a2252c05784b100b612c44a9894b0c3e032c483894d1292119c37c894f122a17b202dc123003a007c085807d05fa016c2c1896f0562136429e881d00021002091c4b109a2048c2d985b507b626544a741238a62253409184b109a2119c2ff81431292218c4348085112e15bc4ca809b1092253c11e83db04b6191428986b483d32534233813f03d212c4290841283d325342338787129e208431e829f0c4d037e1068947099a0e6c267839309a2252c057825f1072037c042894d0136119c0a1812303d204343a782b10052176c393819483d308f412184b11176130c0f48815129e12e411542b18b6218ac1b2843e84871ba44a6814308ce097c41c823d014a022c3cf81a1032a1d3c4e787d681bf097c06f831f0a7d08361c9820d015e00ec121810b0bb61d3a121c26310710836266839b0742133c1c984d1129601cc0c1c94d02860cdc04d825f007611b405785c5024608343eb858d061a03bc014818305361e1c4a7420d929a050c12f80af0e5a134c1a481f70752148437441f7929e043c121816d029a26820f3c1430f8107761f38482816b05dc05a871882f708343b1409d813a0a2a02fc05f12a505b64a684c31329023649986e8806700cc4a5404383ba1e1a019c03309a2254a019c94d006616d42d9817308ce13441ed8043129d00ce0b6893f015e0234019894307ce011c12f894d0286119c09184c30c62122c374825f131607dc2d083c512921bdc041807482db00cc4a183e70f6a19bc177408d8066250c1f3816d127e0234444873f03cd05b64a383b70076233412f8173015e20e43198739129900ce15881d903b607744a9894d0066253402381430f82252412f84670c62026c15881dd134a262c2d0838108d202dc2da893f07b6253c0b6839305fa08f2019c94700660b4c01d817a856313444a98391122a253415884c287230e4412f894f129a026c0a184670c6618c44764391808e1d244a642b1808e097c4a6809b0286119c318882e84872534086810b1396129c4ca409b929a119c4a2825f099a006c00f88cd091e253c1ef8137056210cc458899512920a7c04d828d0962129c43484690ea20a2c354893f1396090c1c880731296089c4c5880884872514466848f129a253c23382b11292006c00f88b1053e0f7c234893f099a10cc04d828b026e0a3435488690486262c4a5448f891e252c4a68122891f253445d848b929a119c0a185c90dd1072e4a5834f039608fa06ec93f15a61cac06e42ff85fe122c42c848e8307060c47841e5874e104c2b684b103c9132e26581fa89e31b84265c4b10a85122e17f848a870f11941c341e79286252c2c081e688fb1dcc437419f91c6247c0cf446392a60f9c2a443c380fa149a1dfc34900921bfa1afc94308c22e9c5c88979016216ac1e1420181b60efa0a7c46312a2053c1af893f08c602dc100814f12a20b8c1f6804f07a2140c39d84ca86bf0fb42d485ad06be11f2231c73d0402053c4a882e307da1aac278814f08c616044a5446392a213441f683e708c513c649f804f07a202bc28184cb82ea12264a68467027e066c04583a688fb20844a744638e7a162c2a188210d9e21344a7414f829e13444a8414f829e252a100c4630e7a11f432382d10f1616cc1af820088fb118c1f689510e7a00741f384d108fa080444e889f04be1ef433085268403254400e8019129e080223ec4b10a85118e4a883e709a21522200c65d0c150fee256894c87cf24644a543c381f21b521d1c5cb02a50e5e4a482930be9081610285cb05020d4c28e868f12750dee27885dd0a122e44058436b815e20e21adc81b16b1011612f8035008a1d3a19bc6390c8e0e32186c46d00760652185c9450e521fe217fc85510ae054a0cbc16f032e19ea17ec07d0216038a167c82b0535)) (q (ReplayFast.packedGroup 6 0x3d43bc835111be0bd4187831b09820d141a0865b0a36033c3cf80e506ae21cc2248503017202ec48d805284d734d41d38053027e02e2112c8730a05081e4a6877906a2237c4a2826b038e090c31183df04d902e602388df00961de405c86b706a2251439e8625036615fc1e380f30dd60d8437686ef08e5014e02584fb18e22f4456989790be217bc0238b5902aa24c45d3893f0e56329455e899706e22004479833d10161824088845d116e204435e82ad06b2242c1a38052823734644a6894f1a520fbc1124065929a12b404183df0766097c32b80e5028610ac233848b10421c4408d86bf00ca144410384d912850d1e6388ca512922e443a3804b18b6153219ecca5196a102219dc943174e1f3a097c8a1025e25aa197c6b903ed0c7e4a48341072d046608c8944863b15cc25441198f1a046437d41f797a221fa0f2c23703f5048e0f281f70a85038e256871101c61b840914269968e0a9a119c23304d1088e4058222844b182411242238c12088a112c4d50221088e26b811082d308941118168858f15ac4a440f5808e03d20e5c4d112a10446163811107c102b60e58948804b02b4012430f929615e44a942eb876a2542122c24506bd067e3a0819e848f091c0ac40b585d602d2156c2ad129507d60fa83708543012c1508952861b07a447a43018ac6012a0f8c04b0aa6254a0e2c91d009504ce285825c814f0c3c0254095814e254a021c37b092900f64a3803d0abd00262998779111e010c299888f0ef202544a686350566254409983510012150a04ac94711be0e72021c7430c8a237c1a581f10fbe07140214009929a251c23283b7039e14cc2d68351012a1de4004888f0c6a18fc320828511aa1f7c3ff830100750c1e23181510e1a07a40e042fd8c421fe432882b6857b2534233824b01c90596297816484e7252c2838cb5121a1af4408860d07c209cc15e845d136203c447d84270e2613cc638897516b10bbe29e881708d50b6e1a38099129620544a884b1097d05665ac840302b10b1e13982bd822210120bbc17712a504c60988952825b04b44a9412b8256254a021c04312a5053e0a7895285630f9c4a941bd837a254a084c10912a5005600a8952837306e44a940f381e6254a13bc6ff12a509d62c2895284d70af44a942678bd2254a0dfc1bf12a509663088952801300244a94243869a254a092c12512a509062cb8952847f164c4a94235901e254a118c75512a508b62748952845710944a942138796254a108c41b12a508361c1895283ef243c4a941e9913a254a0f2c8ff12a507564828952839f240c4a941cd9226254a0e3c89f12a506de25b87b70b5605bc0588047172103c6078894a806f00dc4a8894705ae119447c804b099a0edc12f82d30d4a00ec3a481ff117e0c1418384a707ee01dc1da865b063a073439c41a5806e251c16b846511f20edc025825f0d4a03bc03b81db117d060e32d873880e3176440f8551065e14044d88d2713860fbc03841779032096428141618a46122a098c76f11be0d841ce8537127e0cf419d412d8c721d0c29b865911be0754340885d0012031c4a381250566165c12081c10d4615c4327864d047e0d4c3b0876f0ad221d423784e48257006c00c893f015e0efa091c4ad0ed50446268895081e332d4283870281d31f1c07440d985fa1b0a026c3b7009903060ba80808137273c31c8438812b252c3bc845e8103097c293406d928a1cf4168405b928e0edc1834059838214ec11c4033905600ca021c379129500f64a38299066a0b1a019c94d1392103c1c3401d928a13444a9801d127e16c402d8033129e25343c3803d0e8619a412f889d0b1600e433088eb0dae05844a1403d9302252a019c03d006611fc00e893f074a253423389be807b0f7c4a64033803a24fc02d80330afa252a019c01d127e1d0c2d8803d008600f400e893f006614dc3a181f10c86197445a83ad1295010e021879d1369010e49f853711161f643ee8211036d00f600e893f074a0b6446f894f0e8616f43c1894c807315ec475401d803a13444a9402582ee00bc0788718803b25342688059015e016c04984670726133c1cd84cd012a009400e85c704be050c4a58915013601cc065803d047a00e412f80af04f21d0c39e812d0206044406081a100da073c040823112ba06fc06c40398246026c02181bf0071048e41788ba807b097c0578035007a068401385e48197050c12f81190966132a039c23700fa132a01ec25f006a043401f8275052d00e6258825f015e23c41b78243053e198430b803d0076217c4328566803b252c4a783df012a0e6c1c9846709a2016402d801d0096187c48388c7019621a425a8833106a00e4057810b0936084c0724039897a00e42a5825b027e04ac16c879303ca1aea01cc393012a007430f84d10736032c057825f05fa026c11e401d80b20e940578467072600944a7801d007221a404a84cd099e262c091809b069100e612f8947007620e401c401d8286025400e82350f820e84039825f07be13341cd84cf0726119c268805b092e124414f84b10262251c0c141318f72114c41984ca804b025426684cf08b2009404d8131021a042c1a481f6826301641d0809500e6196c1698869004a252c26684cf072602bc4c58123929e066416d822c804b01641d0809500e6196c169886908b2) (q (ReplayFast.packedGroup 6 0x251431c89450e7a0bf2029c5370e860d2a003c95109a225144a880071292252c2e3894f1272058c5d3854107da012c05d8087127e1cac56980a5019e02e403f8025157a2d1c2b288790faa099c05383330d0e253446089af086e233c02940cf97a2011c5ac80071292029449c894b02c6055449889510b8e012c00e8cd9194613ec63884bb012a17bc2838cb5131e23cc35e88110662046a05dc04b09f631c40238b59000e252405284bb012a17bc0438ad312a2328c5e889450c722d1c4c2804112d60a9415881551262252c65a85070172263c47986bd10220cc408d408792a2001c4a489450a6e134420f89b3130a253c4a680870c861e0c47782d9041e252a043c951128a1d0c02580071292134405d846d00760edc4d989390a6e104438d8813126a021c4a5888f054a01e40e68141077a20c414288d90fbd02ee0038ca3009613ec6388c5b008e2d644a480a5097625444a284d1012a17bc4c280bb0e2623ec68c846919b22f4415282b102aa24c43d688990aa20f544088325023502565e882c5012a316a05dc007014a25444a284d1008e2d643a1861b168e274c55e88a1129602e64a4893917a20a9403c816306020734015895a814b011c5ac810708e22af456989d2813b0d3c16e852f0fe214b2032c949008e2d6402580f5020e1d7c032407f97a2011c09e402b8dc600aa02cc81100b101960f88abc80b30cc408d402b9292012c1dd8877058d00964a28949008e2d64025896b11422b4c55e85d503e21d7c2ac401980b224fa009c9250559001e4a589510032253c4a280070c86253404e83b3004a274c43688dd00260192012c951003a001c0158b470e76251430d8279128625444a689b30032253c04e84670caa2084321824d0d42029449f807f103a097c215807b004a089a052c23d0106097c08c402b92a200644a78945000e253404e8cb515a625e4233815f01ea1954023864317a2012c27d8b5918e225ac01588a90faa250c2f882790d4217bc052895b16da07443c086670cca20743b689ba814b2f440238b59000e057c07a89450c8622a40aa893112a200644a78d190082012c27d8c7112e6017c405811b1022029415682c10e2500ae4a88019129e253404e893f1366133c233865500560f3c1328143074d029649287130576316a02fc4230886141c4c64007800e2532029c04b0fde23644704041803a3362003c9510032253c1ef84670932072c04e89450096010444189d30efa24fc35083b300021e441a480a506c213041a2865b0a360b6405d888d11020d840238b590396274c569867b0976254400c894f013a32d424f804b128a26cc1d9888308ce0f7c35085b909322f4427d8c710fd61fbc3c080b90c721c245a3812f05ca24c41e6800703aa0a8440a87af12b6226430f8cd91a3225140ea82a10a861ebc4168713199224940dd8052800f012c3f787eb08ce017c00386950d3a1f842db82570d85001e4a28007009502ee3728539020a04041438093128609e4106866b062102964a88019129e027402089d3127e2514441877d00021c841ef84670176012c4a281cb12a200644a7809d0082220c3be87730f220f743f687ef13a624fc1ef846709321c84350834900020bb4067804b128a072c441877d0ee60bb43c883dd0fe2274c49f89510032253c1ef846709321a841a4809d000218e438480a5072a04140808093041606f2067c71b0fea151c4a187450202017c1ca82a111a2029205dc51b0aee196c3fa807b1285014e35e80528173251439089d300961c6c3fa854700be250c13c82a1103a234411e8035005216da052c94512a2115c02589d3127e00644a783df095a02042c4825704160d4a029c80b00a502761ef8467128a012c05b83b3015e0e7c49f84c10a6e0274181404192a200744a88019129e251402087430c36004c032409d86fa23da029c8110235004e4a889b3099e0ecc1ef8467093600ac07b80fb079e0e5400980b504ca07f41d38035110e06340c385b6808325444d984cf099a0ecc66c8047157a05bc00c894f07be119c24c8d1907de34a449f8cb500560f3c13283a700821294249894300a60d9c072818f13961eac04e834880830e9c09c824b0df224f400988870526061c493402b876625441ef8467114a0d141a0865b0a3611d41aa86f9057a00ac112401992a225140e5804b12960d4418686b7054a03d449f894d1a32119c00e8cd90766133426789b3015e081c2f180b909361134257832907da09241e38019128a0f1c49f801d061a253423382070bc6126c05783b30932092c37c82bd003617dc29881c904220d8426080410449006669380f306c2130405d8019027e112405283a706ae1e7c07240bb92a2012c35b893f015e32d41d98cd9129a119c45283410cb6146c0678d2700961adc49f849b015e25444a684671a321de40e5835111be02ec020891b051e014c3128594819f140c09c8873074e0394067879e81e732d402586b70ef2072c1a886c901e6181402940b9839625444a5801d00961adc49f80af196a26cc26784cd19b20d444a684671a320c3407a82a50bc6113425780b900961adc49f80af076625444a6846707be09ac20c82650a360c5c1e781750a0509ae4a683df08ce050c1d340b987da349c1358d27039625441d9804b0d6e24fc24d80af196a33644a684671a32) (ReplayFast.packedGroup 6 0x2e605e80b880bb02f402e4073817a01ca109c0bd088d032e05e80ca829f02f40a74211817a0ac2107c0bd06b906f605e81bc841b02f42a44151817a0542105c0bd088d005605e801482c702f40b141b9817a06e203cc0bd00f1082605e8860840f02f413b41fd817a1b620fbc0bd04cd07c605e82a4837f02f40df41e9817a09620f2c0bd08c5078e05e830c83ab02f416541cf817a090a092c0bd0249073605e82a4839702f422341bb817a20520d8c0bd1309068605e8786832f02f411f4195817a15220c9c0bd0469064605e8230831f02f41bb418d817a14a20c4c0bd0459061e05e822a830702f426e417f817a084a0b7c0bd04fe254a0b4c0bd03d1059e05e823a82cb02f449c4155817a073a09fc0bd039904ce05e8548826302f42a1412b9292328c48680b481db32d4076411b87aa0cf2088cb9112862e9c230832e81fb265c1ad40ed855a03b435e40f3865a183c27e811081df03bc0b380f281df2af45698b5909e6075c19340d197221ae40fb82f317762ef44ec870108a1031e33d881a81830d6411140bf8f6212ca05ec4d112a102d608d894a815b05a4142407f974e01fa052c363194502764a68467137a04e40f1409991be24fc44787430a6e031c0e088f70325025e5a382a716b205bc3fb867b09b62af2047c35110c2128408240538e8618e42958951025a031c02986930ca2060c2ce80010381018631c8b5908e21ccc0cb40578efa116a014c239127e02bc3958ad312d6100c5a38abd10f21df42ae806108b6147c04982790226105a013c4b10f0d00660178027053e015c4a681430f822544233825f04821de446f8351020a03ec209848b011e01dc04086330d26022c31c801900a608f428d8041015e000c0348029083221e41b0813105ea02b2017c95106a20fb40d54027929a2544233814304be237c0138351129a130a013c10501f61034205807707da148c1ef823f016a00bc22780270341015e4a6895106a2025c4a8894d07d2119c0a1825f051a015c04c894d06a2130a04cc0fb06dd025e25f84c280af25344a883e90286119c12f83510a3601cc2618639129a0a3404c8291053e254417483e902861f043bc88df06a20414374808f010a1064319819105ea015a047c94d020a01dc4a884670286103412f86e90f82090405e8351011e25344a884670286103414f8077010a122c12f89cf02e605d432d862911ae026404b818b0045025e120877911be0d440ca8019015e015c12d82f909ce0a541a480a4811f068406980410132025c3bc88df06a2254428d81a10832034405f82f5114a0ff418a828302621b24385405784820064092827d00ae0ee41fe827510f20a5c089809c80af161c41f8849069e02743bf817f119e26ba020c94d12a2119c0a1840d053e0414042825f01f6122c37487c10ef2237c32d80810a36106417a8041011606443198841047a006414b800307721272020c1a1006a00bc26c81fe807b097c4a688d70e5a21040c1402391be0d44152894d12a22d1c12f814308ce0414374848b01f6103403b887b06de03bc5ac89cf0cb6251c62d803d17a2000404c8097003a008c68c895100820d441528b91054e02c412f894d028603ec0e887f701b624c43e08ca30a0e174428b812f130e245c083880b121a02dc2308539031214dc223893f15a6168c3958abd09e613dc0998071059208245d3806907a203f40ff40238db6008a01ec351054a2534082807712a2119c0a1840d01de316c12f80fb091607445a382a710f62d643fb8b9101620dbc5e885d101b624c428b8947003a13ec32d809701321f0465186e90082237c68c8507104a0cec083880b007a1e54223855712fa19a41818605012609e449f8023015e14e420b80c504e500f64a6895108ce0d441528143081a041403b825f01f6122c1b7865b012e0264077894710f61ba402b808f0f921f0c01e8668811f1fac4a8801d0ef2237c0118743034e138a02bc351054a2534082807712a2119c0a1840d01de251c46f889b00ae0d44152894d12a214d422383c70a920ea41f6808f139e18e40aa408f8a6a111c1a8854907da0f1c4a683a90a72226c49f80af0ef2237c4a88959011e1bcc08680c104b608f424540c1913614d422385570a5e24fc3bc88df06a20c6c30187db027d015e49f86070e2a1b94057812b127e253412f814308ce013c02b81050dd2122c20680c100ee08f4113808b0132065406884c0804724fc05786070756008c068855b0479057e1a882a5129a25444e786390cba1cbc1448249078e1e1c2918971028612c407d808082ab02040a5c07d0209050619b8142827f0d443ad877911be1ff437284470a721e1c07f809305dd00f646f877904f21d6c49f80af0e7a250c0478737129a0d4413e89510fba0f7429c86f3021a06c413a825b108e210c11e8335007a1e240e78786807b251c16b83b70079024668c894d1362270c0488110827b237c0b2411f88fa252a084c9430e7e042208dc5070551041e486897680bf252c65a805e820b050c12f88270f4503ee03e81e4803324fc3a18537018e223c159801881ef020c14e814b117d03d6204868512ed03ce5ac84f3074622ca070c9a91299033e1d7811f01c101ae178806b15790176023807d09e2132c02e880c817705cc04040a78f962532052c27906fd00f6232803c810f)))) (q (q (ReplayFast.packedGroup 6 0x15c4a78169038e178449f808d00662e4455e8011168e22845d28943042225140c1800f12a20fb4052880300ea328c02b894f038e05a42f0893f0e562b4c1ff8d1917a20a9c17884f510e224c402182f7013616fc12f8cd9003e201c41589c718b6109c486810706b2202c40880f1012102360468045112604341c58206811b250c108894503060044019895107da029440180751946015c4a781c702d21784693894d098625340198b91157a00445a388a1174a24fc3958ad307fe003c4a88075194634645e882a705e213d4438893100860bdc04d85bf19b2017c245808d06e6271c0e88c5b088a109c27b82c9121a0d6408d82611022202c0794075929a050c233825f0766020c25683a7008a039403a848b0dc208f2052c011006625340a1895108ce250c108894503060fb412f89cf0a36068c0598ca3014a020424d8375127e04244a540b38066254402b894f0022097c4a689cf128a250c108818307da050c1d4808106ea13b204dcb9100222d1c1788bd102f21c3c179406d8f5201c202bc011006625344a8846704be2e945a382a700862f4455e82f109ea21c449882f7128a003c66c80e107be05e42df80570aee026c23f894718b631c4479851509f61c4c05988fb06b2016420c83a90dd1015e4a6895107be00cc0a1846704be25144a188030182250c061894512860044070806d00ae16a420f81fd001e200c5e88b47054e2af417884f510e224c45d2804305ee00cc0bc85bf129a25441ef846719b223c40468c5b121a03d405a80588187058c4a540c192920ecc24c808301c502361db81ea80af25144a188030022038439e894d12a20f7c0a1846704be24fc043894700ae000c3bb8887006a011426f808512920f24046829f09c20adc30e834f1295015e4a28bd100222d1c1538abd05e213d44388931006603840bc8ba500ae111402182f70b7e01544a88943100624fc0438c5b09ee046c2138359128608444a2800f0066254439e894d0286097c66c8131096226541ba819100b1023637881631295021e4a6825f076e134c0f582ce80af2e4455e893f0e562b4c23d80ee806725440038945001e250c10882e3006625241d9814f00ae02bc1e8804f0d4e140c1a2813111b625342588467013a21cc4d340579286084449f8131129a252c003894505c6250c08489570d9e253c19f87f48067250c10881cc802300444a8811f12862f445d2873b037a2e4435c887f099225140198945129a029c140813d1352253a019cb590c720c444554011929a250c39d89451286254402b8211002225240d583ed0ff2047c49f80330e7a04c404383b908ce185c32983d911e1021e4a18211026212c402b80871286251408f893f12a218e418880af042206ac1f6873d05a2133c26681c902de0232043c087128608444a281310962254402b8639062206ac1f684cf023e24fc26680af00ba253c046405d82d206ca019c63912861cf40578211076e06ac18882d104be04c41f684b10066253c00a8189039205440d94057823e250c108893f12a2050c233825f0c62133405781130656015c00f807d022a093c24383cf00b9015e68c89430422003c08f893f002225244a8810f0186251c27d8ca3103631c462d871311f62e94569897900862f4416285ef044a26a4693814308ce097c3188b910162336448d813b038e015c438893111e6030209dc9510286119c087811311be00444a48943135208444a581e9032e128435640c181ea0302089c943042225441f681aa818705cc233814304be0edc16b803b0e720dac31982990612030c050840b0962153a087c9a9129d00c60788090802325444a1811f127e003c057894b0422253425684cd00220b5c232829d022600c409d850312c60f4c0c1816302ee0fb44a78415021e250c08f8011127e02bc1d98083098e1fe209dc13b1299044e4a68011053a250c39d84ad023e020c49f8945015e0ecc108873d0c72097c3ea882b09a60b3c4a784ed0c4a264c0f084c5000a1f4a008c94709f62e9408f8ad312f2010c5e88c5b058a250c39d8b91016206f443889310a2e25342568d190d72020c49f8945001e02bc1d9872b19b21cf431c87f904be1f541558abd0e2207e448d8113040a21fc28a8011128a18e44a1873d129a252c4d48651129e06e429a836c802311ec45984f70022349c1ef82bc837b251406e8abd0e4e1fe202bc94501ba015c55e411f92862514108895103561c342d685a912961ed40f7811f0471027e4a1873f0422252c44781f30b02027c0de405f929a050c3d9401d95a619ea009c94304be084404184ed07f60942008ccb500be004c111400f92a20072006c00d001e0044027878500a624fa0a6c47f05ce0c5a031c47f07be04d40a6843500c508ee05a80588037007c00d894d05320a6a09dc13b07d61c5a09ac4d904f601dc09a8226846b0b34222805506b104b64a287270c72167202bc73d00ad02ce492811a80a702f43a186390a56014c23b80b3076204b2047c0bd011d06de2d581b701622af44bc847715a5002605e894b06a200243a9857d088d009e05e8026803302f400c4023817a008a0afc0bd02bd042605e8108846302f43c3422d817a0c1a115c0bd06a1048e05e8122812b02f404a4225817a0902032c0bd00c901c605e8070804b02f40124177817a05da0e3c0bd038d) (ReplayFast.packedGroup 6 0x144a4833f107a0f440578069006e08f440e86e704f2212c0e2854680af2544022894d000a2524108825f039a00444a7847f00ae004449f80af00d2088410b831c80af084441e8069098620ba02ac44517a222ca002c00f002224fc4a886a706820004034894d095a0012022c00f00222544000893f00d201144a486a706820fec002c011129a097c075848b000901160008abd12a203f45e8893f0e562b4c022800f127e254402781170d4d01166518055048e01fc39e804480ab25344a5801100d20154115825f028625445e88001157a0374569897909ea2e4406d89310ba216fc68c807312360b8c47e80fd08c224fc057872b00be316c1d8805708ce0b8c23f88b105220baa02bcd27007e111445983ff174e1cf402b405f9a3208ac28a803f1a4e05b202ac165034100de00881cd03622242002c3b3127e02bc37b400192a2001413c82e3129a00044a5802d0faa0cfc4a78037011900b632187d480032534002827900aa000431c87d4800300440d280010c861f52000c01108ce25240a185bb0b4a168c3be802d000212c40b2810512f601dc069806e80b7023c008405580aa1c8429840558022010c49f894d000a09e4137812d1292050c4a58055000a09e44e782d080ab141c5698b59093e19ec5e88b9105120e3406d85d101a6316c49881050a2e12c40dd8111002a08c2025c5eb012100164a68004807f0154048403783c60852002c951002200140258037095a252443c893f08ce02bc2b9806903ee22c42e3894e806f004449f83d105c6013c002803700b6004449f83d105c6013c0028037015e15cc4a58011009621e40348995007e253c1f6820880b7252403d88830a46170401fc0110286097c49f83d1015e122c02f80bf0f9a02f42f48952806f0044007804b127e02bc0ed81d903da148c281894910f207dc02f4005802224fc02780af0ae601a4006800503b6136429183a90022003c171810500be035444a4005802224fc046894900d202bc2b9804f001a00fc01b805b0e8a0014124899d129612c411581d502d2071c16a405b8c721f5201fc011127e02bc2b9804f07a2069402d803f0022119c0a183eb02ea06d414480c902f6035a01fc089002201a449f80af0ae6013c006894b045600fc25082e102d2071c12482d4811326740b0403f802224fc5e88b9115a625e4058808d1292031c06d89310ba2328c03480af0ae6119c171814312360fa401f828d067616fc68c80a11162232c6938c5b121a024202dc011011a25240d28879127e097c1e880af00d202fc11e88bf105e035c25880330112022c1f1894a801b00444a7883d00c608f2002c011127e02bc2b983d104be02344a8881b001a119c03486390a46001431c82d3129623a40ef820a800b04d432d84d90646016c11e851b02ae049443c800505b2026429c8683043a0e642b0856e8133004449f80af020203fc06282188123010c07a80b5044500c6021803080eb010c21384eb0b22207c048403980ea071c0b483ed129a01144a4894512a208440468007029e00e43128341068a0e7c4a585e30926068404d808d129625441a083450cb6011c233851b05b2001c17182fb076604e4439809d074e03943ab83490131026e170893f038219f4367858a8073003c4a28951129a119c03a81c702d20fb402289490766084417189d7127e0704246866911d600e428d8249109a0e5c04d8139044e1cd43548312813700443e086cd0d66252a046c1e7002101d6108819480bb003c171834313ad01164a68945008a015e008894b12a2189446f8389033e08440c6813102a2078c1d4805d02aa057c011857f056e0fd434b846a808b25144a88211129a0ea40d583ed008a08b433084cf136602dc008893f04de011c4a684cd04a6029c245825f02861ba423c81ff01f61e7c10f8633020608cc09483f8808b00444a68047029602ea021c00f19b100fe16d8146802b32d4651812b131e0162009c94b0a0e32d427b82df084208ea008c94d002625144a1873d12a2005417180430026250c4a280110e7a064401f89cf0fa900fe01f89508087253c1b482fa807f2534108825f0286079409883a907da1b441ba8080802b0054009809f128900560088b47054e001c5c880b1002a250c4a8894d001e33645e88ba515a603e44b5887104021ae40ae80d1007e0f7c021894d0026250c4a8803f07be2514008814304be119c1088045128a250c39e83690025011621c851b128e10640ef86e911820e9c258829f129221e420381670941010e02182b91292328c47980f50475010e638897319b2251c62d84fb0e26249408d894b01da016201fc9450026250c39e8369128a00444a6825f002610e44a381df0372252a009c013007e00565ac8011128625144a88173129a038423381430c6a253c00a819b128e06240e181a9035a024c02180ff06c2252c0b581b88087237c4a186250e7a14dc0bf8320807f004c5ac894312a20b8c108819d030500ce12f84670851004e4a880110066097c4a289430422010c4a48ca50766020c32b894d00ae119c0a184ad129e07ec01f8143128a004a01fc07504be011401f89cf100501d64a580751292253425683b3015e0e7c49f80a304aa042203ac07507da148c1a180668087250c108894503060fb44a880110066097c4a684670286029440180751946)) (q (ReplayFast.packedGroup 6 0x2d1c3a18b5900120f7c4478bd1042207a421680730986054c0108037010100fe19d806b0f8a04bc2c5403785e604bc3344017800e251401280170e8614dc5e880610c720cec32c800d061602b2019c00901c10036447800c804300cc4a24009801e2b4c4a78779128a00040048024801f001c008802500022514002803519462f4468c894d12f202c42ee825f028601144a68211004225140088005004a08444a6814304be2f44283888f127e1cac0078945006e253c39e8038804300844a7803f008e2ba457388050986049c4ca4047928a00440028025042225340a1825f17a2141c007404580260cec49883cd0cf605cc0538047129e349c3bc822b00e6246c0048091127e1eb40b882d70e7201140d7874c808f19ec4d4894c807f26a44a6400f82b21cf455e8073001e1f5201bc9a9129900d6002894d011900863bc80208067018404b402f84560832012c005129202344a640218022033401c4017827e16ba00ac9450c7223a416a4013800e16ac0db82690161003e0028003008625140008007129a05044a384fb0c722d1c15380b10bba316c16285ef011a328c233873d129632d4007898f007215dc02c894f090202d404b8148801f0f7c4a780bd005d00362c08192800f2e44002c001000d000e6388001929a2544171800d129e251419f80010e861f540088003129212b404183b3063e0034171894f128a0cfc12f8137011a195c07586a90232089c19c806680070044021800f03b2076c0028b59129625140018ad108e212ec24f82e3001a253c19f80010e862f4428384cd08fe0f7c41e883b0faa086c1818263157a004c0ee84cf029a0a8c11382af051610c421a811d009a066462d83af058a074c17289310a2e005405c8246801f003c12f40138022253c57486c10b9e173421a83c0801f00440028b59129625140018ad1093e11c4006894f00022f441ef83ef1a52003c12d899b004210d43cb8ca30d3e12e43bd81f108be2e4421d884501b6174425883f1126206ec0ee833b12da16fc2228d19007d003e008800516b2252c4a2800315a211c425d82e3001a253c19f80010e862f4441e83ef0d82005c007843d0822025430d820f03e224d441d8abd168e02ac5d3813f048a16fc00984a316d60bfc0c084ab0389004e0218d191a521114009803f18b61d1c651400f802225140018ad1000a2d64000800d107a1b040ee849f08e20b8c4a7833f17a20fbc6948b91001e036c2e881d112620bcc2df8025062225b416184451946346401f402580222f440028b59128a000c568847117220004006883d0d82077400781d105e6005c22a84cf05c6253c19f8025002225140028bd116b2000c5688471093e2e4406d89310ba216fc006883d05c6253c1f78d29088a00cc62d80f71946346401f40338086004a012c011001e08f40e88b9117a2251426683df12da08444018143006a130c0678413040610ba00bc00d05c6253c17d400f8022005c03e88be801b25144a8800d001e02344a48025129600aa012c3a900220004006800f083e050c12f874312a203ec01280010b52072c4a540258cd20202007c0010e86252c0f1800f0cba16a435981a10da6162a007c94b00021d0c16885ad0b52059c05e844c801b00344a48001000a014a006c0010e86003c00884ad010600040068025038222b40a281ce804b000431c87430a8d003e31c82d0801b252c0f1400592a2206a001c951129a000c007808c80072544023894f01c22d640008743129a0b8c19f8025000a00440218025172225444a48047129e03845ac82bf00021d0c4a683df05c60cfc23f883d1296141c057804f08ce097c0a1886b00c62f4403084770316061406f834901b6174401b872d056a039c47689310772316c04280030a2e15bc41f801510920d3c3e9861d067500160088951129a253c1ef847f107a252c17180af009e097c0a180630692015425c8211001a005c07d8005055e061c3ea817d071e0662006c01100862e4400582bf0b5625445e8893105ee2d1c153894f026e013c4a6806304be11fc41e894b1292141c17183d1001a074402480350fee00cc19d80510b7e005418c8c5b055e14641db807701d10156008894f026e050c12f804f08fe20f417183d1015e01cc0068049006a00cc0288319055e14642c48077071e032a023c949129a254400080471036014a023c94b000200944a48951008e05a40e3815f03820c0a023c011129a08ac02780450942008a022c3ed037e24b4291402b87d60fa41f6878500ee016a012c94912a2171c021804716b2252c4a4806509760254000874309f205941808bd10a0e25344a882e3015e253c19f843d0c36083c0e68079168e021c2d5813f0056009462d893112b6145c00a400f801e00043a1894d015e0ecc35383450682133c4e9861b099a013c233865b05c2148c24488730272039422083a6806f02bc1a4874f04be0362000c94d129600dc4a8800107be253c1f6893f0456082402e8948806f00444a8800107be253c1f583e907da24fc02782e109b226744a5822b09410016008804f028604d426c88a6800300444a88ad312f2000455e80dd09ea177449f872b08c201144a78d29000a252465180fd129a34641f78057174e1edc0fa86cb05ee00dc5c8811107fe16fc02a803e806f00444a88045129a252c4a782e3127e) (q (ReplayFast.packedGroup 5 0x202c28383a902661f5408283ed115601dc374848b12da00f412e806c802b0044012894504fa08ac3bc816303ca18943a583a90246078c0aa83ed1102008c0af822e8017000c0218001004a25140038035194600240078b59057e003401080db1a322f4410089310bd603d440587790456004c4a686050032002c01c85350a72141c193801700860094193803910fa00541ac88110061005e4a385df044a084c038815b0f5200a44b640158002001c0018945004a2b4c5e8825d11f625b4389896b115631745a3802d044a0052005c003008600940008945000e00140088539127e02bc5e889310bd6002c68c894d04f21cf433286f316da005c05a8d27102200c42ef825d076e006c4b680cb018a22aa00cc001000e010c0018025129a003468c803519462f440078b59057e0084100800901b624c42f580f51016006400e8001128a004401289eb0e6e09f446f844b1102007c0088025128a1cdc13e88df0456198c1c48027128a00943bc821d024a21143b087eb0909009e01184c2803f19fc3418353046200bc1d4812302aa0fb4451802304e2257a00ec94718ba21f438988fb06b2204401840198006001c0218001128a0044012800f04fa346401a8ca317a22d6415f800d0042080400480db126217ac07a880b129a006422582251102057c1a58231005e0ea4091815507da0fcc01140198086000c012894718ba21f438988fb06b2204401840138002009446f822b0ef200344a6888f0a6e08a435b81a70fbe251c30083b7060a00ea006c007000a010c0008003128a00940078b59057e002401a8ca317a2141c68c894d04ae00340858121127e2b44288888f0cf62e9c009850d040224c42cf85eb157a03d40eb880b1216097411a881100e201643d488df0d6e050462e885d00e900360038003008600940008035194600245e8800f0032212c00689310bd602d44088d19196a141c5ac800b079a1074405894d003a1de4115845f000200940028011127e02bc115807d003e00c42ef83b7019500760008007000600940218035194600245e8800f0032212c00689310bd602d465a850716b2002c1e6841d00b100360038b59057e16ac06d800d003900660088007046e003c5ac800b057e002401a8ca317a234644a680a90dce024c49f8ad1111e19ec0c780db129e34a41f780178002000c0128931079a012a007c00f129e25344d4400f80220014115894d04be050c2338173001e009c0088945004a00140b98018801f251c1db82d70e7200ec03985048013001c4a28bd1001e2b4c0198b590e86005c5a382a7007e00940088005000e25144a6800f15a600cc00b814304be) (ReplayFast.packedGroup 3 0x252c4a88003000e010c0128001006a328c5e8800f16b20afc00680210402002406d89310bd603d400280b500b1001602180070002000c4a28005004a0044007800b0e7a27ac39b8013127e02bc13e822b1a3200d46518bd116b20afc00680210402002406d89310bd603d44058507129a0ea40d0812303c604cc0aa83ed038e1abc01185550a4a22ac4b6825d00e21ea42c888d70762010462e400b928a0044012894d00160ea401580228017000c4a28011000a001c00080250086003c31c8525129a002c00a8013127e02bc1158d19006a328c5e88b59057e003401082010012036c49885eb01ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041000048000000480000000000008000000084000000420200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041000048000000480000000000008000000084000000420200020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041000048000000480000000000008000000084000000420200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 58, 86, 91, 123, 175, 178, 207, 210, 228, 234, 250] 0x400041000048000000480000000000008000000084000000420200020000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
