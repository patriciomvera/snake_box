import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x15229444829))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a27446885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1201c02803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf6de625a)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1f21e434859) (leaf 0x13683c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbd5732e4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1b22644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23d45a875)) (.fork (leaf 0x14e23c43883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd65a5246)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x101dfc260)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1c234450861)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb8569236)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x1b2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x128649490))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd159b244)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c22844e899) (leaf 0x151872))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x43)) (.fork (leaf 0x1762744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x110189) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b124a)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc608bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x2b9))) (.fork (.fork (leaf 0x10316d) (leaf 0x107607262)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 2 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1c237c68861)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb55632c4)) (leaf 0x15a2ac5182b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1a224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe3dc024e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3c4778e7)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a0940a805)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xf8dea3d2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xc057923a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x42004)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xefdd8256)) (leaf 0x1181cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x19226444885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15a29446885)) (.fork (leaf 0x15a2a452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x105603262)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 1 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 4 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(filled h 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1d638c51863)) (.fork (leaf 0xf21dc3a859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xbad6e238)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2644b887) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xe95cb252)) (leaf 0x1a232444849)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x14a22442805) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x15229c14827)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfddf425e)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23c474869)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc6d8630a)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7e07c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xf4de2258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23dc74879)) (.fork (leaf 0x15a23445885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xdedb624c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc7c8f7)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1e43b867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb3d60234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xe1dbc24e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x9211404805)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf7de83ce)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbe57523a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x2023e4788e1)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xee5d5254)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15226444887) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c32863)) (.fork (leaf 0x16a29451885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260)) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 14 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x1d639471863)) (.fork (leaf 0x106a0b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb9d6c2d6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x13225c49817) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe7dc838e)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1e23bc748d1)) (.fork (leaf 0x12621441803) (leaf 0x12964b494))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844c891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10317b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212423845) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x78070)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf3de0258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x15623c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xdd5b3364)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x108609264)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 2 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023846e861)) (.fork (leaf 0xfe1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11b806)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe55c3250)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x122814)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xba1340e80d)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfa5ed25c)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11e88c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x5a034)) (.fork (leaf 0x13a26c4981b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf0dda3b2)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1922a44c889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c236450899)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106605262)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ea394718c5)) (.fork (leaf 0x1f21e43b859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xbbd702de)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2644b817) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd4da2246)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc216428849)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xffdf825e)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x120810)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf5de4258)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023e47a879)) (.fork (leaf 0x15a2744888d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdfdb824c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10a60d418)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfa1d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11a804)) (leaf 0x1d22a444829))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f23a46c879)) (.fork (leaf 0x15a2344280d) (leaf 0x140850))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12781e)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10a20c02803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xf75e73cc)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1d239c718c7)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x11d80a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc788c1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xed5d3254)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x18e25c47887) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a29451885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x102dfe260)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x101177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0xb8d6a2d2)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225c49887) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe75c738c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x14622c42883) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd1d9c336)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1a624c29813)) (.fork (leaf 0x1c23045089d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfbdf03de)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc3d802fe)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x64048)) (.fork (leaf 0x17626c4981b) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12c8a8)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1181f7)) (.fork (leaf 0x15623c4688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdcdb224a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c2364688c9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x10a16d) (leaf 0x132834)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 2 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1c23746c8d1)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb65652c8)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x340580a012223044010) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x128820)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e23bc738af)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x126645274))) (.fork (.fork (leaf 0xda13425845) (leaf 0xced96242)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xd212414809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12e82c)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc157b2f4)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4988b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf05d93b0)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15226448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12589a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b23244c889)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x105e04262)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 1 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 18 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc34859) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xbb56f2dc)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13225c43817) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xea5cd252)) (leaf 0x1d232444849)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3105209411821441004) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd45a1246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xa213424845)) (.fork (leaf 0x1c62ac538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfedf625e)) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e23a464869)) (.fork (leaf 0xfa1d43685d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xc7d8830e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x13a26c4681d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xf55e3258)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2744688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdf5b724c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x119882)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x109e0c416)) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 3 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfe1e43b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb45612c0)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1422444788d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xe2dbe24e)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xccd92242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x3a05406805)) (.fork (leaf 0x17e27c4d88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xf85e93d0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1de39c718a7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422805) (leaf 0xbf57723a)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e4708c1)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12b826)) (leaf 0x1b632c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13224444885) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2a452885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1318b2)) (leaf 0x1f23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 1 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 8 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1d639c71863)) (.fork (leaf 0x10c177) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x11c808)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1298a2)) (leaf 0x1d2364688c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x14a23444885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1822844c821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12f82e)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x10817b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd214424845) (leaf 0xc5d84306)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xf3)) (.fork (leaf 0x11719b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf45e1258)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19626c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12689c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023e4788e9)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x108e0a412)) (leaf 0x3b83f0700dd1b43506605c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 6 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(forced h 56 1 (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 25 3 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x1c2364688a1)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb7567236)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x110a1f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe5dc4386)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x127e48276))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd0599244)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744c891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfadee3da)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae12423807) (leaf 0xc257d23c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf15db3b4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdbdb024a)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x2b5))) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x106e06262)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 9 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 5 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1f21e43a869) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbc5712e0)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12a8a4)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14e23c44887) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd55a3344)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x19a32c2684b)) (.fork (leaf 0x1c62cc51883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1308b0)) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xc958b240)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12d82a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23d474879)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe05b924c)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb1d5c2b6)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 7 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfa1d432835) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1d22a452829))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023e46c879)) (.fork (leaf 0x19a2b446885) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba372)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2a04c02803)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf75e725a)) (leaf 0x1e234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x11662526c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x2023fc788e1)) (.fork (leaf 0x1b22844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xecdd23a2)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14e25c47887) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd65a5348)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1025fd260)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x20238450861)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x11161b268))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb85692d0)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c7250)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x14621c42883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c244)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3a06c0a813)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfbdf025c)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc3d8023c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc3)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xf25dd3b8)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13623c4688b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdc5b1360)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x10616d) (leaf 0x10760740c)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 2 3 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 5 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1c237c50861)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb5d642c6)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1a22844888f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c124e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xce595242)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e21c07807)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf95eb3d4)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x105145) (leaf 0xc0d7a2f2)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x4c018)) (.fork (leaf 0x17627c4e89b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf05d9256)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13222442809) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19a31446885)) (.fork (leaf 0x16a2a452885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x105603404)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 1 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1f21e43b875) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xbb56f238)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ae2644b887) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe9dcc252)) (leaf 0x1d236464849)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3105209411822042804) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd3da0246)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1c62cc528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1e23a4648a9)) (.fork (leaf 0xfa1ec3685d) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc758730c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7f07e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc216428821) (leaf 0xf4de23c2)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x15a2744688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdedb636a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x119802)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x108a0f) (leaf 0x109e0c264)) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 3 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c237c6e861)) (.fork (leaf 0xfe1e43b857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb4561234)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe25bd24e)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec3783f) (leaf 0x124641274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11221404805)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf85e925a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1de39c718c7)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xbed7623a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x2023e4788c1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xeedd63aa)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x19226444887) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xd85a9248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x131832)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 4 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x1ca38c51863)) (.fork (leaf 0x108177) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xba56d2d8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x129822)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x14621441803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd2d9e244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc21741081d)) (.fork (leaf 0x1c230450899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x104a07) (leaf 0x11e635468))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x73)) (.fork (leaf 0x10f19b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf3de03be)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15626c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12681c)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023c4708d1)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x108e0a264)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 2 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 56 0 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10f617268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11b886)) (leaf 0x1d62b45582b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1a626c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda14426845) (leaf 0x122894)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12223c0880f)) (.fork (leaf 0x1c22844f899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfadee25c)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc1d7c23c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15226444809) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xdb5af35c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16a2b452825) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x106605408)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 12 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ea394718a5)) (.fork (leaf 0xf21d434859) (leaf 0x114e22442))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbc571238)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1ae2644b817) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x12a824)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x12e23c44887) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd4da2342)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf21a42c849)) (.fork (leaf 0x1c62ac51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1005f925e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744681d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf5de43c6)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19a2744888d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdfdb836e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb155b2b4)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x10ae0e264)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 3 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x116a2b)) (.fork (leaf 0x1ea1f43a835) (leaf 0x10c611420))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x11a884)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12789e)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcbd90240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5209404805)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf7de825a)) (leaf 0x1e238468891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1d239c718a7)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x11d88a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x2023fc708c1)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xeddd4254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1161f5)) (.fork (leaf 0x13222443885) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd75a7248)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a29451825) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1035ff260)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ce39471863)) (.fork (leaf 0x105177) (leaf 0x13583a))) (.fork (.fork (leaf 0x10613f) (leaf 0xb956b2d4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1a232462849)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114a27)) (.fork (leaf 0x14624c42883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd259d244)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x16e25c1b817)) (.fork (leaf 0x1822844c891) (leaf 0x152874))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x102a03) (leaf 0x11de34466))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc458123c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf35df258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e47b8f5)) (.fork (leaf 0x19623c4688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16e2a453887) (leaf 0x2bf))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1328b4)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 2 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1c237468861)) (.fork (leaf 0x1ee1e43b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb6d662ca)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a626c4b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1288a0)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23bc7386f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x126e46274))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xcf597242)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11e22c0780b)) (.fork (leaf 0x14227c4e899) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12e8ac)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e80c)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf0dda256)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x19226448889) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdadae24a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b452885) (leaf 0x158880))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x105e04406)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1d2394718a5)) (.fork (leaf 0x1f21e43b869) (leaf 0x114621440))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xbbd70238)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeadce252)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3105209411021441004) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd45a1340)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x19231c24847)) (.fork (leaf 0x1c62cc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xff5f725e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1e23a454869)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc8589310)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xf55e33c4)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdf5b736c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0559232)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10a60d264)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 3 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 0 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1c237c688a1)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4d622c2)) (leaf 0x15a2ac5188b))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a22444788d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe35bf24e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x9a11406805)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xf8dea25a)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xbfd7823a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x2023c4708c1)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12b8a6)) (leaf 0x3943a86d0ce19832c6108a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3e47b877)) (.fork (leaf 0x15226444885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x104151) (leaf 0xd95ab248)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x19231444885)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x104e02262)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 1 3 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 4 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc3a869) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11c888)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x13e2644b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe8dca252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x18a23444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c628c31823)) (.fork (leaf 0x1c629c528a3) (leaf 0x153876))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12f8ae)) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x19214424809) (leaf 0xc6585308)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x7c078)) (.fork (leaf 0x1422744d88d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217428821) (leaf 0xf45e13c0)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023e47b879)) (.fork (leaf 0x1962ac4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde5b524c)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023fc788ef)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x10960b264)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(filled h 59 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 13 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1c236468861)) (.fork (leaf 0xee19c2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb7d68236)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe65c5250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23bc6786f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x128649276))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822844e899) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xfb5ef25c)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x60040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3103205409011221842008) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdbdb035e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x15a29442825) (leaf 0x2b7))) (.fork (.fork (leaf 0x10216d) (leaf 0x106e0640a)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 24 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f21e43a859) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22844c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xec5d1254)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x18e23c44887) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd5da4346)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc21742884d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1015fb260)) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x12d8aa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f23d46c879)) (.fork (leaf 0x15a27446885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe05b9370)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb255d2b8)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ea1e43a855) (leaf 0x133836)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 58 [60, 42, 122] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36652b80d994b2036606c83878ade2552012c2f7004b009458942f7960a0bde17b8b06804b00941c3c371070f00fc1c3cb01070f2c0c1c3caeb070f2bb41c3ca9b070f2a8c1c3cabf070f0de41c3cae5070b2b4c1c2c9a915a90de65628ace807f0dc401fc03f15510dc61b8837986e62a4a1b8c37106f30dbc541437186d20dc61b88a72804b0d94012436986ca0da61b48a6086cb0d941bcc2f314990d961b2837985e20de61b18379946e0de651c8379945a0de65178379943e0de65058379940a0de64c58a06804b00941bcc36906f30dc41bcc03f06f30dcc1bcc36f06f32ba41bccac506f32b3c1bcca6106f329cc1bcca8306f32a4c1bccaa906f32afc1bcca9b154500fe01f837986e62a5201fc03f06f30dbc542403f86e200fe01f8a7486e30da41b8c37914c90da61b4837185e6293a1b4c36506d30dc451e436585e20d961b48a2085e32864178c2f1143500960128365958a2b42012c02506cb0de41b2c03f06cb0dcc1b2c36f06cb0bcc1b2cac106cb2b0c1b2cab106cb0d941c2ca4f070b29941c2ca75070b2a141c2ca95070b2a6c553436586e20d961b4836594760d9651e8365945e0d96510836582f2286a012c365004b0dcc012c36f004b00fc012c379004b0bcc012c371004b0da4012c363004b2aac012caad004b2a64012ca95004b2a14012ca75004b298c012ca65004b295c012ca4f004b28ec012ca3d004b28b4012ca23004b00941c2ca0514150de6179837986f22942179ca4505e70bcc523436586e60d961b28a9686e72a241b9c00315150d961b7836586ca2a1a1b7ca7906df0bd453d4365807e0d961b28a76807f0e1c01fc379007f299c01fca69007f295c01fca51007f291401fc03f148d0d961b2836f870e29aa1b2c36f06cb0d9452a436f86e60dbe1b78a4286e70e141b9c37314550e161c48385870a285a1c4cde707133794501438786ca0e1e1bc8a5286cb0dbc1b2c36514810dbe1b9836f86de28a21b9c38506e70dcc50a43859bca0e166f18a0086f30d941bcc371147d0d961b7836586ca289a1b7c37306df0dbc50943739bc60dce6f089fe86e30d941b8c36914490d961b7836586ca28421b7cde106df377c4fe436986ca0da61b18a0e86cb377c1b2cddd13f50d8e6ee83639bb627e218fc31f1b490d866d1831f92d63682005c00b19090c760058c828637002c6404319801631fa18bc00b18f90c5663d800b92c231e2004c00900172734005431380120c4e4e5800a800f0024003c9c9001500160028007938e001a188c00506232714003430f800a0c3e4e1800685f7002417dc9af0015000e0028003934a001a000c0010007268400142f980020be64cf800285ef000417bc99d00050bd600082f59336000a179c00105e7265c00142f180020bc64c9800285df25b4177c96312fd0bb64b582ed92c225f2175c96305d725b44bd42e992c20ba64b5897885cb221400542e39106002a170c88100150b7e43f800a85bb21ec00542db90a6002a16cc85100150b5e427800a85ab213400542d39096002a168c84900150b2e423800a8583211400542bd9086002a15dc84100150ae641e800a856f20ec00542b5906e002a159c83300150ac600582b1905e0022157c00b055f20b400442ad80160ab64138008854b1f74003429b8fb2001a14cc7d5000d0a5e3e88006852b1eb400342938f56001a148c7a9000d0a2e3d38006850b1e8c00342818f3e001a13dc79d000d09e63cc800684ef1e5c0034273800e09ce3ca800484d7001c135c793000909a600382698f220012133c00704cf1e3c0024265800e09963c6800484c7001c131c78b000909863b7800284bf1db4001425d8ed2000a12dc767000509663b2800284af1d8c00142558c7a000a129c63b0005094631c8002848718dc001423b8c6a000a114c5b9001507ce2da800a83d716cc00541e98b62002a0e3c5930005070e2c88002837b163400141bb8a3a001a0d6c519000d06a628b8006834b144400141a38a1a000a0d0c4ed0005067e2758002833b139400141998986000a0cbc4bd000505e625d800282ef0f54004417587a600220b9c3d1001105c61e6800882d30f2c0044163879200220aac3c7001105461e28008829b0ebc00441498756002209fc3a1001104f61cf8008825b0e64004410d872e0022085c395001104261c98008820f0024083c38f0015041618f800482070c7400240f586360012079c319000903c618b800481df0c5400240ed86260012075c2fb0009036e17b800481af0bd400240b985e6001205bc2f1000902be1778004815b0bb400240a785d20012052c2e10009028e16f800481270014049c2db000d0246002809185b2001a047c005011f0b5c003408d800a023616a800681170014045c2d3000d0226002808985a2001a043c2b500010216158800081070abc0004081855a000203fc173000101f6086800880f7041400440798206002203bc0f5000101d6078800080e703b4000406b81260012032c0910009018e047800480c30234002405f8116001202ec0890009014e043800480a3020c002404f81020012026c07f0001012603e8000808f0004023c07900050116000804580ee000a021c065000101060318000807f0184000403d80ba000201dc047000100de0228000804f01040004023807a0002008c03b0001) (ReplayFast.packedGroup 6 0x884307c95f0c071b044ad45fb8f6217ee3dc82ea8be7257c2f9c0f90465178e19185e386960e0a2f0c0cf0bc3035417445d58d8e175635f85d592b6175609385d5831e076a20bc4170bab237c4ad41d992b607660c981d885470a8c4b34587916a161e4f388b087430e844ac413b82760bb226fc58712a9118e1fa8463848e137a22ec45d08c7118c4b9445d923211764b8845d88ba257220bc41712dd153e4a8854f80a2153e031803081cf039c4aa42c58a9e254a076c78501db0b144b240a5814a03b607685d580a20ba22e9c95b0ba7075c2e9c64d0ba7064c4ae45c98b3617262bb848a8b8f1dfc4b341d783ae256a2dec6bf0b7b1adc2dec95b0b7b25742dec19303ad1116222896e8b77256c2ddc0530b77013c0eb45b98b96189a2dbc6410b6f191c2dac1fd12b9130e26189708b670ce423b43fb87f625ba2d8c9670b630b0c2d8c23f054516be06f89548b53256c2d4c6410b531b3c346427184e225922d1c9550b47160c2d1c9d70b0d166e448859b91120bba2cac3f90b2b0fec33041d583aa256a2c9c8a30b27229417745918aa616462ad89768973178c25c458f89e6163e27c897688f725c423dc3f908f516364af858d929e1bb2259c6fd0965162e4b8858b88a6161623e8585938211ea2c0c20b046915de44b8577911e0bba2b5c62712ad1576326855d8c82076a0e9c1d312b500ce4a88033931e00ca23fc47f12e100ce01989508a83150469345218a4235d22aac5411a5115462a08d2a8a8714846bb45419a4615061888d248a4335c4290c3131ae5147e4ad851f8426074a28ec9710a3b116c23d44c58c2a1312289c95b0a27084c289451b8696146e192838089c3138469d451989c234f228bc4e11a7d0d666a5835986b23532289c40d03a514460d589588a1f15f44aa450d88a211e2285c9710a170c94285c45108fd14262ac850981aa142626d850986220ba21cec0070739141608282e88a031aa44ae41db83b6256a1a3c7eb068f25c41a3c34712cd13ee18784fb87ee0b9a27ac62712ad13c64ac84f187f206aa06ac56101ab03544ae44ef92be13be2cf86ec89db11dc4b844eb88a611e2274c62712ad09d613a8964814f25cc053c0a709d302b424d44e788f625c2272c62b12ad138e4ab84e38c2e18aa270cd3709c3001469c44df87760e720b8c49702e305c424d41a7893a069e0d3866089b71f8c26dc7e905d5133608984cd824e0582263c93712e5131630682ee80cf01b4033c06712e9130e1fb84768293052417644c1915e25a207dc0fb0983168c4aa44bf870212fe4df837c897b0a4c17544bb8fe60baa25cc5e905dd12de10284b7843e0eb225ac45308f512c64b484b190ea12c63c088ac895f0dec256c339095b0cd4256c9550957141c4b344a98bb212a62e182ee894f173c253c5bf05dd129644e896889470cdc1bf445588aa128e48c8972893b176c4ab449392a6124e293854a891712744b9447386260bb2238c30508e30bfc17444658362256202dc95300b7016c2a24461893625ca22bc3c3088903f607c80fd81fa1106376895e887f37646f4438b8716340a21ec38b1a0110e61c58cfe886f0e2c67e437986f22eea219c379177110b61bc8bb688570de45da442386f22eca210c379176100960128b4a81b3036459b441f81b22cd220ec0d91665106e06c8b308833036459742f785ee2c42208c2f7161d101e17b8b0c88030bdc58543f185ee2c2201fc03f15fd0fbe01f8afc86e30dc457143ed86e22b821b4c36915750f961b48ab887c72a6c54f43d795362a721b9c373151d0f561b98a8c86df0dbc53f43d386de29f21b2c36514dd0e1e1c38a5c87a30e1c52d42f385e6292a1e7c2f314910bc61788a1e879b0bc450e436386c628321e5c36314150f266ed89f6878f25b446243c592c61d3a1dcc96d0ca50ece4b58464876325ac21041b5836a25621d7c5ad12a50eb6379895e807300e44a843ab8c820eae1d383a9881a256a1d3c641074f19341d2c1d912b50e8e4ac83a18b9619821cfc959073f084c1cfc20b073f256c1cfc95d073f1904333439b92a60e6e26c8544873308140ec43978ee60e5e44c88b6872b026c1cac545072b13444a84393846a257a1c8c37b0723029c1bf438f92ca0e3e11f838f858609c21c6c965071b1dec1c6c789071b259c1c6c23f04e10e2e67c838b800233ea1bccbad06f30be45d7403f86e200fe573803f807e0de21b8c36906e30dc41c5403f86e200fe01f8abe86d32a6c1b4c36915410dc61b4837186e22a921c5cabd07172b14566436986d20e2e1b98a9086d30da41c5c36f15010da61b2836986d229c21b2c38706cb0d9452f438794ae0e1e52c807180e20e1e4aa83878a12255a038c071070f25441c3c50512ad009606c8025804a2ce206ccb2b01b30bec5964025807e00961b88025958a009601280d9959e036655f80d995362a8a012c2f7004b009406cc36501b30da406cc36f01b30dc406cc37301b32c9c06ccac501b32ca406ccb1101b30e2406ccafd01b32b9406cc0d9070f297c1c3ca71070f0e1c1c5ca8107172a445524389962e0e2658a838995d60e264d68aec870f0d941c3c369070f0dbc1c3c373070f2b941c3cae7070f2b341c3cabd070f03641c3ca5f070f29c41c3ca81070f2a441c3ca9b1541036656a80d995a6036658b80d9962a)) (q (ReplayFast.packedGroup 6 0x111a0f9c2d503e50fae1f5877e8f5715f43d5c4df0f5709dc3d5c2990f5520b632085d285e30bc4519482b977a2efa414cbbd1781209e5de8bc2904b306460e48219832307a40fcc19183520766208c44902f310462348159882310a106c20d18a9204e1068c5690170834629478f8f1e347219ec33d1a891e363c68d6c8f171e2c6be47898f1236123a0c7411b551d763ae8db28f0f1e1c6e147f7977a2f123f9cbbd178d1fbe60c8c208fd7306461147df983230923eecc4118911f6e6208c4a8fb3310462647d7841a31623eac20d18b51f4e3c78d1e8fa31e3c69047cf867a351a3e6c33d1a911f2e3c68d6e8f931e2c6bf47c78f12361a3e1cbbd17911f061068c5c8f7b1e1c6e2403f807e2d223ddc7411b59186e3ae8db4804b00945b146118c36184630882ee881f0444207c11905d90fae207896e87cf0f9c1f5c3eb05d91c16382883e8c4f189c4ab41fd8c7607f2223c44712dd1ed63e589528f6722b44b447af813e0ba23d6c9570f5b0e243d6c62b0f5b07a43d2467d92aa19f6038867d8a0619f226ac4d50f5b13244bb43998732256a3d5c1bb05d51ea6102823683e707cc17747a788b20bb2335c9590cd7191433547a585be0bba332c6430cc91e8e4b9879f88a625723cec9590f3b1914333479b890e1e6e4b9879b842a1b823ccc1a90f3306b428045cd92ae17362e6879989fe0e223cbc07107111e5604b82e88f2719043354417890e105e4b98417882e1e4e10a89368f23155c3c8c55f05d51cf6320866c8db701c436dc4ff0db7141c36dc5b112a1085610a86db8db6256a2e8c96f0ba30f0422142878ba20a1e2e5851084ff09fc143c28712e91c0e327849b88a2126a36ac96f0dab110c36ac4470dab0f0c36ac40d0dab22b436ac8b30dab27bc4b945498cd625621f7c95107df00bc1f7c98300690f2e25889648713189c4ab438792ae0e1e306862e86c7254c1b1c96506c713441b1c73d06c715241b1c70306c706a417542f781920ba2179c4b90d1903665628aca804b009401fc0d9007f00fc179c36905e70f8c179c37305e70dbc179c36505e70e1c179c2f305ef0bc417bca3305ef28bc17bc2f706c725441b1c05714590bde01f82f786d20bde1f182f786e60bde1b782f786ca0bde1c382f785e60bde17882f794660bde51782f792a60bde2698a2c807f00fc17bc37105ef2b14565403f807e0bde59282f788220bde59182f787122be2178c2f105ef0d8c17bc3c905ef27d417bc9f305ef0f2c17bca0505ef2614503403f85ee00fe01f83ef87da0fbe56a83ef95a60fbe1f786d595d61b564d48aec841b1b54106c95d041b1e4c106c95f041b3144106c20d189d1b563c886d592e61b5662886d58daa313a3c9cc510f27087c627479198a21e4610d8c4e8f1f34643c7c30f1a350cf63c7833d92aa0cf66a1833d867a35023c7cd430f1f0d1c6a0478d9ad21e360038d6a8f1735ec3c5c3c31af11e266c087898012360a3c3c7870f1325743c4c9710f1337043c4c4551b7d1e1e6e0878788ba36fa3a0c74112e11d766d7875d9b621d763ae877f882e25ca3aec75d12dd1dd60bf81b088ef0fec23b40df92aa037e07180df81be1dd64d180a386f6028e1bf80a38722028e051877581e60ba22fac5f512ed1dbe09b876f825e25d238ecc870e3b1bfc64446af99321abe64d86af8e3a1abe38a8976811b024c046c091011b0234357476d8c6a056a3b5c95b0ed7035c3b5c0b903a11a2e345895a8acb25742b2c5650ed7192c28047698b72255a3b3c2e90ecf02e4226474392ba1d0e35887428ecb001417547638c8e1d8e0c9895a8ebb36bc3aec40f1b611d6e2e5866a8eab19ac4ac474f9ba2374a3a5c40d08911d1e16f874792d21d1e0da86808e6b030439ac0c908e11cce4a987338e6a1cce39985488e87190428047419b4e1d061fd8da88c6f190431b41ff83fe2572094c54912a504960948125824a25d2386c70d12dd171e09585c782720bb20dac2c90b8d06ae4ac81ab835606d60da8741880a1cc60c182e88e1b0fe4221470b955e1c2e29c8ab085cf028417345eb969a17ae2f58b4e8bcf179c4bb46f387861b2a377c98d01c51bb619a89708dd7259c375c75d0dd7278c3ad4333864e0cce19982e88dc325cc370c4170d8d1b66184896e87870f0c4b746cf85e60e1a365c8b512d11b1e49c89728d830c241bd46b9990e1ae63878c888b0f161c4b446af92aa1abe31d86af85d21abe04b80e485fb0bf41be430386fe0c0e1bd83038606193a354c0af03ad1a864aa86a18b5e1a8607186a1813e18ea34fc5270d3f14dc175469780de1a5e04d85ae8d0b24ec4b94681916225a233fc93512e519f62d7867d81362542301c9550c07025c301c0c101c9151e2a38952843f087c301467992e219e619284768ceb167c4aa42ab827a0bb2153c967054f0a9c155c98f055519c635b86718d7e19c64ae867182fe256a329c0a10ca70264327c34b0c9f0d3c174463d8d1a256a0d9c1b312b10ebe1d7863d8672039231dc0bf0c77031417446398ef622c231bc95b0c6f1ac43464635826618d609382ec8c5b18ac316c6270c5b0b7c254447988f225c2314c17f0c53064c335461992b218660bf81b2843f087c30cc6b912b9016e2a2805b80b6186626e89648c1f257c307c59f0de108862cf8221867216ba10dc21b0443) (q (ReplayFast.packedGroup 6 0xbc410646e385e21e3a367c2f10f191956178878a87a30bc41e8462385e21b3a30dc2f10c35155617885548aa30bc42a8441b85e2106a200c2f108011486178852086d30bc41b4446b85e2215a234c6e30ea1119e40387f08853229c31143f3923a19520b7c3f302dd109e2148426884b11ac23443e188d60f821b8c4670849036606c837090bb036456e485781b221721f2c3e510ad14862908ad886cb0d9456c485d8a422b7a42bc36515bd0da61b283688f7b1ef46e648558f7a372a18fcd95063d20766cb881c904b365440e45178a2e363240bc8171b1910ce2198824902b2054412485388663552428c8151aa90e2e671838a9027338c409484f99c2204a415ccb1199120a66578cc88fbf32c4665400b8016325a3e7c7df192d10ae3e7842a8faf1f3c3eb47cd8f9a1f5a413cbe117f5150e5f08bfc86f32e4c1bc4025804a2dea208c02516f10fb61f6841086e30dc42a145218a422b221b2c3651591207e6e78dd28793281c1e44519940e1462270c4e11b1510b6216881e904b10b46ab4821885a354219ec33d1a9d207e19e8d5286cb0d9455a40d986ca0362290c3650a411ef66de87bc8f0f36ec3c3431f9b3e0c7a40ecd9d063d0d866cd83608a2f358c28b48179ac2145a219cd11086520566878432871733dc1c5481399ea0e2a21eccf30879202e678843c887333bc21c47f799da10e221bcceb086d1fce67484368fdf1fbc65d47eb8fd632823f7c7eb19390c5618a8c8e8fd70c54645400b98ee002a3efcc7500150c76639831c8fbb31c418e431b98de0c6a3edcc6d06350c6663583188fb331a418c43178fb20c5a1b7cc65062d0c561b783148fb30dbc633442b987e10aa3ebcc3d0855108e61d84228fab30e42114421986e10823e9cc350841106661984188fa330c420c420d8fa208321f8cc2d04190dbe1b783f08fa30dbc61747cf982e1f7a3e6cc150fbd1f2e60987ea8f9330443f547c7981e1fba3e1cc0d0fdd1f0660588208f773024410478f8f1e20921f1cc0510490dbe1b783e28f1f301c1b7c36f17d11e365f6836f86de2f3a3c5c36f17a50de65d5837887af2ea41eb4789974e0f5a1eacba507a91d765d183d487a72e841e94741973e0f4a1e8c74107a10f3e5cd83d086df0dbc1e74741973a0dbe1b78b808d9f2e141b7c36f16cd186e5b5836f86de2d422aacb5506df0dbc59f455186de2d0a20fcb21083d107658f841c8837154420d43cd9636106a1b7c36f079915461b78b1c88232bec208454395f21042203caf7080d150657a840688031504200437395e210021b7c36f06e51506579836f86de2b5a1b4c36f15b503661b480d887cb0f9406c436f958e0dbe1b78ab28a430dbc55b42f185e21b3a21fcdd7087d0f264f983c88a3327d41e4431f863e186a1b0c3610eb90c7e18f87ba86c30d843a045178a2e1f1a270c4e10f11145e28b87c889c313843c545178a2e150a270c4e10a41145e6b387ca89c335943c6443389c21f32216c4330f9d0cf6216833c89c3150428b443388661462216c42d09c115062a08d34886710cc699442d885a34c22a0c78f0aa110ce2198554885b10b42a0478f9a2e1f42219cd150fa510b6689878e862b318c18a442b8fb21f02211c7db0fa910863ee87d68833205c409420d903a08321f8c80b07e330ac40a43e39806207a1bcc3790f850f5e21987f287ab10b43fb43d38856209a1e8c42310510f3e41583cf973210821e6cb1908310dce57783f086cb0d941f1436f86de0f5a1b2c36506e50dbe1e683d486cb0d941b743cd87a60f3653683cd87a20f3651883ce87930f341e4c3c914110c2e185884d8f6a2592425c3fb12e11c166ea87059bae10fa316c5dd0e09028e02880a2844316b411043af875e255202dc05b12a50e6e3168956820304041cd42e7861e0b9a33ec5070cf9118e00384628b6716cc4b846398c7225a22dec21f0b790e5e1cb896888af115c4b7438d8f020e32221c44312dd06c60d88958909322dc4b446f18b02257a019c033007105c60b88972864300141904201840225720fdc1fb12b9043e17d810e83ef07dc4ae41d183a2256a24bc49712e51ab6356895c8c7f1bc44af42f985f218fa317c62f12ad18ae3158956908f22dc4b446f58dea257a352c6a512b91a9e353895c908b110c4b74843926625ca420c93112e5160e2c18954806b00d44a8403180622542343c68712b51aae355895c8d1f1a3c4ad468d8d1a256a344c68912b519a633489588ccf199c4ac457f8afe25521d8c3eb076120fe0048886907b0c4c42a473b8e76259224cc49912e507e60fc895c893f127c4b9475f8ebe259a3b0c76112cd1cfe39f89649077001c41f41af835e256211bc23712bd112e225896e889311244b742338466257a11ac23512bd11f623e89708c6318c44ab457d8afa2552071c0e312a920e62a289528a9b15344a946638cc6256241bc66112b10396072895485530aa44b340e181c225522a5c54b12a500be01789508a2b22cc4b442f585ea145239cc73912c91cde39b896483e70b7c0f942c992d20b261648837858620de456883790ca2592328c1850ca319444ad483589a6254a419c2511067224c4bb47598eb2259a22ec7811171115622e845588aa25723d0c30f0f4120c644c8831913625da417c969105f1e04417c87311591dfe4b7877f881a) (ReplayFast.packedGroup 6 0x140416bc74705af0d8c16bc2d705dd088601e82218b3e08862d582218b5a08864b782218ece08864ac822187f20886288822192aa088619c8221836208862c9822185fe08863cb82208ecf16ac3b3c9690ecf16b43b3c59f0ecf25543b3c3390ecf25bc3b3c03d0ecf25643b3c3f90ecf06c43b3c6910ecf06d43b3c11b0ecf0e243b3c76710ff01c443fc2ff044121f604b887d813e1f022c9c3810b2703c42c946ef86121bbe0e886ef87821bbe07886ee908f1714423c5dd0b3512f60d484bc825f04bc1d948018c6a074a3b7c2db0e7114164ab85058c2a18aa110c03d04432564110c59f04432554110c339044316b4110c2210a0b038c282c0970a0b027c282476b92ca1dae268876b8dfa1cda348c37b0d230dfc348c0f108e106c64ac81b192aa06c604b81b181ca06c603281b08c4f06040d9403d807a189e313869180e215aa313c5ab0c4f25a4313c6270d2306d4348c6910ed725bc3b5c46f0ed7167c3b5c9550ed70ce43b5c5ad0ed708843b5c0e30ed701443b5c1050ed711c43b3c3810ecf21143b3c3c30ecf1ecc3b3c4470ecf25143b3c48512e51bbe04f87668c4f00f4313c5ab0c4f167c313c9550c4f0ce4313c5ad0c4f037c313c0710c4d1b862cd88468d2325bc348c03d0d23167c348c9550d230ce4348c59509d9164e04f8593888e164e05c82e88967104c222449d9a9612761228d4c88973644225c5931b1d1096089810e87230e444a843af85de0ebe32483af8c1a1aaa1c8c4d109650916400876a81d703ac0ed41ed9b2207b644e8d8e813b1b044b2406785d2019e238806786a20e0201ec5ab007b167c01ec955007b0ce401ec5ad007b115401ec03d00cf001c033c96f00cf0fd4033c3bd00cf25a4033c95700cf175c033c5c300cf2544033c067013b041404ec4ed013b043404ec09d03db25740f6c24503db25cc0f6c9450721027619c809d817e02760f6809d88e2027604e84fa8723166c1c8c6b707231b842244245848a0e4639a83918e860e463a5895a848b0e04122c485089508961ed8225849a0e720f6c0bf03db18ec0f6c47103db0e040f6c0b9089507461c081d193720dfa036c77912cd019e2cf806792aa019e19c80678b5a019e37783ae807b167c01ec955007b0ce401ec5ad007b07b401ec0e5007b16bc01ec96f007b25a401ec957007b01c401ec59f007b255401ec5d7007b254401ec06f007b259c01ec4e5007b176401ec5c3007b16ac01ec105007b127401ec339007b169c01ec5ad007b166401ec455007b019c01ec1b5007b02ec01ec973007b113c01ec453007b257401ec87b007b138c01ec4a9007b0c4c01ec2ed007b00f4036c1d100db01b4112c471044b0194112c063021d01b64ad806d881a01b6082806d870201b6246806d869e01b6036822585d208961fb86d483a3114c0e8c95d03a316ac0e8c10503a3167c0e8c95503a30ce40e8c5ad03a311540e8c86d03a31d0c0e8c64103a315940e8c73503a3159c0e8c0c103a31f040e8c30f03a313ec0e8c69f03a30bac0e8c24503a323840e8c96503a31a440e8c859026f07cc28a403d807a04de31a8137810604de4ad8137870204de39a87428177251405dc59b0d01019e27280678672019e360806786f6019e1c8806792ca019e1858067860a019e3bc80678c76019e4ae806790f6019e30980678952019e42c80678a2a019e16980679066019e2658738807b00f4033c067017718d405dc0bb026f1d0c4ad412f884a0892092c125025f1dbc176406d80ca01b602e81d080cf01b4033c12500cf0bb4033c13700cf04bc033487b8c2a139243cc61505dd217e4ae885f88aa217e436885e8ed71fec17541ed8b3e07b64aa81ed92ae07b62eb81ed92a207b62d581ed867207b62d681ed931a07b607181ed820a07b63f881ed813a07b604a81ed8bb207b62e181ed88aa07b64b781ed88e207b63e081ed870207b64b981ed86a207b64b481ed928a07b62cd81ed8cfe07b643581ed90da07b635b81ed92b607b64ae81ed8c6a07b625b81ed83da1dae3b58879870221e60568879815e0742292c0f105d10d6e29282ea86ab0d541adc35b12e91d1666787458e8a333243accad10eb32a443ac84f10e921de29a897690eb331443accc110eb337443accd910eb202c438c7f710e33434438cd0b10e3214c438c82110e3357440b486f882a1112436c6b110db1afc3d1486b889e21ae22c886992e621a635b895c90c71b0c431c6b30f45217e32086aa90bb18d40af485788a6215e4b988578b361b1a41ac05512a1201e22887c080af015c403c83512a11fc604a87f1813a0ba23f7c0910fdf023c3f7c96f0fdf11c43f5c415088d1f0632787c188e20e023d4c30d12dd186e30d8cd68f1f32e466b478b997233421f8cc8d193d0dbe6468ca486330fc418c420d841a0dba3a8c3f106dd1b8e5f587c087c72fac1f143cf879e2f42367cb69170515462a88b888cab2da45c4462396822d4a200cb4116b10f3620083cc86e70dcc1e6461b8f160c563a88315862a0c5e18b820d841a0f4637183d18d9e0f4632a83d187a2155631185518c36106e2aa841b8aa2106e200841a8c5b219431643af8b3e0eba200c36908010d963d4895e85e30bc41b243e585e20f9206cc2f101b11e36178885c8f170bc43f7475185e21faa18ac2f106290c5e1788316841b)))) (q (q (ReplayFast.packedGroup 6 0x941bc42f18dde0bc21f2c6ef07c91486377852086d31bbc1b4446b8dde11aa20fc6ef083f047c2a84401823e10021e6c6ef0799036606c841e8f1b1bbc3c6461b823e186e377861a902b187c40a44338c3e10ca28bcd890a2d188e08f8622902f362440b44e19b121382428c61f10a1208630f8820867b187c19e420d8dde083608f820c9227047c5a24911823e2d1a01fc03f16c123ae4758958921f06a4487c29905d5243610a890d82ae08e2186c30d109912de10d84b792e612de35f84b78d6e12de4ad84b7896e2572485c3fb12171154273490992aa24263c8858291ff23fc4b8412f80ee04be078812f825e088a46bc61311af18244bb417380e205ce281817391ae16ba0a4c1730291241e4ac890787f206ca481c90312a524164ae89058d4e24164ed86a49207133c41c46ff8e0220ea124c2490dff1bfc4b24749999e1d263a48ccc91e325cc478c49711e31264478c13f11e3113c176454592a6151626785448f1725943c5c0390f1700c43c5c0570f171bfc39b46518df21e82208c7f3082310dc1f6c8af0f1503b607683ed8f020fb607c8690870b25bc1c2c5d1070b0c1c478418b83160e16328895c804b00fc012c411004b2d94012c025070b2d341c2c9b1169d036637780d981b20e16576838595d60e161c283ec915f3394457c8b519cd187e696861f861634ba01fc03f023f187c08fc951023f2cf408fc11f1675187e4ab861f967a187e2ef8b3a804b2d7c01243ed8f1a0fb2201c61f080722bc4b2411988060462480c4d9107123fe1fc84ec91fb057c47ec99502c123ee35b86f691f326ec22448f7955e23de05a8ab091eb25c447ac45508f923ce08a81b691e30c0417441fd990e07f61248c88816307f44ae40a9815202c605882e891df25c4477c34509d90efe0b3895c847b1ac437b4119823208f61df823c91db1b3c1e748eb81361442235cac508d523a602e81d691cf2544473c23f005d23964b888e5867213b2363c8910d8d238e34f812891bf257446fc4c50d55235e1a28966842b086c10a48d584822592469c4130749234627f88d18bae0e22467c14d081d22ae1de88aa919b2554466c4ff0af9232e13c88cb85161e42259c3b50965203640688cb9086232e1f58444894b3644252c4a51b1d214e6568853998a214e66e88539016214e40988539a1a214e42988cb90ea232e40b88cb9922232e6ae88cb8fb2232e41088cb8fa2232e68588cb8f76232e3fb88cb97de232e66c88cb97aa232e66088cb8e82232e65388cb970e232e64d88cb9932232e38d876c910b16a444248c9993623264db8c98918b321c462c24f191123064af88bf842608d245ec205046917062e087548ac32b542b0c56115a522063e88881970e220644087ba91772f545f7488191022fba45cc40b05d10d7e1e1884486bb352c1aecd4d06bb0d7c1aec35d05d122de37d8758916b333c45ac9bd199922ce30a88b38c1a22ce42c88b390ca0bba458c9591163045c28846fd92ce1bf628186fc915f321c457c707191122b666788ad999a22b614788ad850625d2455c3b705d90ebe1d7895c915310540eb485b90b622a643382ee914f228428042d185a216a2452cca31979227e31d889e91471be43ac461188e61842450c5af114326a4074489f81ce227e4cc80e48eef0ed4176432b86561dde1a082e88ac71de444f428d999e0a361468ccc87cf0bec1f345598ac6156237ec9670dfb1ddc37e489f866e259a438c36f10e3330c438ccdf10e3202c438c3f110e332fc438ccdb10e12276447889d80de22762eb89508ab317842acc5590bef0c44175411b823617de08b85f78bee0e22316c0070c591fe66a587f98ff235320b1c1630551223e03883888bef13fc4a84215842a25ca2f6c5f70bd90a2666782898512333225ecb4f097b171c5a6429b853612f2443cd4b110f3534443c34d110f0d4417445ed8bda0bba37ec6fd0eb106160c2888782fe1402442c20b12b9220e2b188838ab20baa440c74117a921fe41288548c3f321c30fc2411911179e10d8234873b17942f341d9874e07660ec895c847b08f41ce461d8c3e187630e82ee90f3255443cc4ff0af916264b385898fc6162628385898b1221e615286ea900f2594403c4ff100f141c403c951100f259c3fac055071d1e8e4b987a38436125a2dec5d30b7b16f43cbc21b12e51db65bf876d8c222df2059c073016702cc4ba4767930e1d9e08e876c8e8f08c422046ef945a1bbe02b8a2e8a5b2f2c296c7631799148e291852d8a5a0baa33fcd910cff15dc6c745938d6a164e36287a2826b2d3c09ac135169912ee268883886c71fd425d42d78a9602d605a82d781560ba2148c1b50f6508863178221870e21e2063cad5018f031c569403d8b3e00f62d5803d8b5a00f64aa803d867200f601e822192b208864b4822192de08861108291928a0a463b3829192e60a46278829188a221f2110c5ab044325a4110c5ad0443167c110c95504430ce4110c96f044300f4110c95904430fe4110c1b104431a44110c1b50443255c110c45504431d9c110c511044306cc110c09b0443027c110c6ef04432544110c807044325cc110c67104430884148c5c505231774148c847052319fc148c6c705230a4416bc06705af001416bc45b05af03c416bc95d05af0e0416bc65105af0c2c16bc6ab05af) (q (ReplayFast.packedGroup 6 0x48c246c5db12b10d261a4897081f716b407dc0fb12bd04be246812e82e705cc4aa42218442255a05dc0bb12d11eae3d5895493731e4c4ac49a5934a25522c0c58112bd06be0d7895891a323444ab487b90f6255a08cc3db023126de3b181fe936b1054174456392b6158e2cd85639062158e32185638a56158a4d9c95d1367082c4d9c45303fd26c620982ec935f14544d7c9ef0f65266665e8999997e26664cc8cb4935b25bc4d6c3c1108926a614d8840893f126424fc9b3093d269e1e089a78612211238ec4030e3b1c744b349a58b3e15f24d1c955134716842be463f92be18fe358863e93430cf46af499f92a6267e268899e87cf0f9c2bb499f92a6267e2d08838933b0c244b2499b9796266e0c58bcc913f227c4aa48019002256a4ccccb3133323241f8499786a625d23b2c765132f0ccc4cbc37b132f0dfc4cbc34b08e1265639d899593c61ce2474c06511d1264e0388388931f22ac22642f781820bda4c5c43d131724e44c5cd0b130b1fdc4c2c439130b22bc66a41af830606ba239c16708e5260e1a88983869a260e122898380060ba2330c5d70cc11a5e34b8954930325444c0c117130301bc4c0c055130308fc4c0c09b005d1fd63fa8964861b25bc186c30d108925fe4aa897f8b3e21e24bec05d05d125ee2a5897b82f220e24bcc61f12d125b64b8896d865a14724b5c84512d702b4224496387d6258e0e286888867213c219ccdd0867202c219cd0d08673364219c7f70867342c219c43312c733544b1c7f312c734244b1c31512c7145c1fecd5f07fb0d6419e432f8f1a0cbe1f2832f929623da173c3fd05cf0c14173c32f05cf092c173496195aa258656989618ac225862f0895c929b102422444738eda11ce499847291db1f44476c41911db30a4476c3e311db2504476494b95aa252e06a8ad29293356c489c4e11b2500664a880198792006600c8518883b107448945758aea1a9a0b6c61702d9093e127895092832dfc4a0c61716f924fe660893f8d5e329a49ccd0d127310cc49cc82112711c6e38d8c9a809f013c49fc05f00651c6e38d8c9886470c8c49fc34b06fd23ae4ac88eb822e23aa49ec635127b06041d248c592b223162eb883688072314201c40312a124ee04c82e89273357440b4937969e24de2f68b4c926b256449ac5d70cc514b65e5852d979a14b629689358c9a2572499cb7f12672df4498c617126305ac4ae492f835215322b1c95b0ac71a3c2b1c9dd0d1103b62b180ec915302d4454492d88261122495c78112d1037e12980df92a6037e26c80df92e2037e19c80df9256037e07c80df86f6037e3da80df925a037e07c80de925b172c4ab492b8f0225a206fc38901bf223c06f492980c20e9238bcc9b0e2f1c5c64c492792b6249e320868e921b096c42044f789ee25da3b4c3090ba108ee11d862e8af719cc4ad40df81be15ee2bd88388297094c0a5c9530297052c3b4c0fb0ed316ac3b4c59f0ed325543b4c9710ed30ce43b4c03d0ed3037c3b4c0710ed325bc3b4c47b0ed31da44ac46c38a521b0a3b2c2ff0ecb0d3c1be43fb92de0fee17f83fb881611120a5c957029725c40a5c14b07f7254c1fdc25307f713641fdc2c507f720e41fdc28b07f71ed41fdc9e507f71ee41fdc33b07f703e41fdc91907f712b41fdc38307f724341fdc3a307f70fec3b2c4e70ecb1d94223490d92de24364b8890d87f2243623d890d888e1d96242876592e61d964a28968895f25144b9433b84a60cee1bd833b895e0cee19c833b867615f233ec4ad0cf908be2ab822f8abe17ea0a5c9570297254c0a5c14b045f08bc3b2c9590ecb1bdc3b2c9710ecb13643b2c8390ecb172c3b2c7b50ecb25bc3b2c5950ec908be11786f68ecb2434422472d8d621cb635b89288d8714ec361c76501691aee4ad86bb8d622572129c1b512d108be4b7822f829608be117825387f225c2117c953045f25bc117c4d9045f20e4117c30d045f2434422414b92a6052e26c814b845e052e4b7814b84a6052e396814b861a052e07c814b8f72052e3d8814b92aa052e4ab814b8dee052e493814b908a052e4b4814b8ee6052e35d814b92b6052e3bf814b92e6052e361814b8ce2052e362814b858a052e48c814b8b1e052e29a814b8296076a35dc6bb12571af4495c9551257254c495c2c512572464495c5310b1d24a64b989298efe256a493c253124f25bc493c3f912e124964ae891d8d62247635b891b92b6246e20689728e5b254c396c4d91071094e4a9825389b2094e4ab82538dee094e41c825392b2094e2e5825392a6094e26c82538e5a094e07c82538f72094e3d882538c0e094e4aa825384a6246e162891b9232246e0e1891b8332246e2c7891b8ee625a21ffc96f07ff178c1ffc34f07ff0ba41ffc3ff0efd24662be8919921e137a43ac1c310eb0e2443ac62f10eb06744bb414980f2052237cc9670df31de437cc6eb0df31d6437cc2a50df31be4175487192e621c64b88871889e21c6245887182a211f2429c97110a7113c429c3d908fd1e163c288538f020dea377c34b070112ee25d89528c3f06d430fc77b06f515566c485558c3e21c22a8cd890aa3187c43a442d8c3e10b66c48852862b187c216411f823e0c563778314862f047c18bc6ef062d0f4608f83d18dde0f4220dc6ef0837047c2aa4379823e0de6377841a804b) (ReplayFast.packedGroup 6 0x12de08888aa867718d419dc5c70d19029605289568287136c2be40a5814a050e19d81438e5e050e07681438cbe050e425814392d2050e3da814392e2050e4a28143814e050e4b9814392ce050e17f8143860a050e34b81438976050e02d814392a2050e08b814283370ef431a414392a2050e4b8814389ce050e228814385d2050e04c8143836e050e0358032814b0cec052c72f014b1ed4052c0ed014b197c052c84b014b1bdc052c4b7014b050c052c969014b255c052c0a5033711240cdc91d033725740cdc0a70337259c0cdc58b033725cc0cdc6c503370e240cdc587033713e40cdc4f3033720c40cdc9530337132c41c40a792ae029e283856a814b0ef4052c3b7014b10d4052c147014b053c052c19b014b0bb4052c0a5014f061c053c1810d7502964b880a5836e02961d280a58d7e029635880a590da029627380a5814e029605285b4828725c40a1c05b02871cdc0a1c3bd02870edc0a1c4350287050c3d7c1610f5f066c3d7c6350f5f0bb43d7c95b0f5f01e43d7c07b0f5f1ac43d7c86d03fd066e4b8819b90d6066e438819b88fa066e35b819b8ce2066e0b481fe8287066c0a1c1430f5f103c3d7c3a50f5f1afc438473782b21cde08d89568e5f0cec397c30912c91a860cf84de868309544bb433b92ae0cee425833b908a0cee4b4833b877a0cee223833b81da0cee19d8341928a0d064b9834192e20d06206834192b60d0634b834186821a8637a86a190da139a1a0c0ed0683253c1a0c97106831a5c1a0c95b068325141a0c97306830fac1a0c65d0683212c1a0c6e906831a2c1a0c68d0683046c1a04697868e15962568565867215f21a0c9710683139c1a0c90b0683114c1a0c4850683113c1a0c95d06831d0c1a0c3810683171c1a0c8cb068308c41a0c05b02c10cee425833b908a0cee1e0833b92ca0cee4b4833b87860cee076833b8cbe0cee37b833b8e5a0cee4ae833b86760d061a3834192e20d0627383418de60d063d9834188a60d06435834190c60d0612e83418f060d064a98341868215964b985659156159643a85658a6a17521a0c54b06831cbc162433b90960cee076833b908a0cee1e0833b92ca0cee37b833b88820cee396833b89620cee25b833b888e0cee32f833b92ba0cee1e0833b92ca0cee4b4833b87860cee4b8833b8f660cee3bc833b836a0cee19d834192ce0d0607c834193b60d0619a8341919a0d062c1834187b20d06317834187060d064a8834191560d06173834182ce0d0605c8341830e0d062f0820082ef08040bbc1770b690cde65a8337919232ca195c87312c908ee3d9823b85761a020d1c69f0347256c0d1c6c3034718d40ed40ed8cbe03b64c980ed81f603b64df80ed92ce03b60d180ed868203b64af80ed909603b6076823b92d608ee195823b92aa08ee4e5823b8cba08ee4b8823b93a608ee477823b938208ee280823b8b5e08ee071823b8c0608ee06487ae81db068c076c95501db0d04076c95f01db03ec076c96f01db272c076c39301db25a4076c23b01db26fc076c96701db197c076c65d01db212c076c3c101db2594076c99301db254c076c33701db1a5c076c5af01db038c076c95101db025c076c09f01db1344076c9d301db139c076c0ed0acb07942b2c1050acb25742b2c5010acb1594350c2e90d43159c350c5fb0d430c44350c7370d430a04175434190960d064888952847708ec1a0c84b068324444a9432b92aa0cae350832b86560d061a0889f812e227a11dc3c30477212c11dc96f0477112411dc3eb0477211411dc96b04770acc11dc1a3047726fc11dc967047703ec11dc65f0477197411dc95f04770e4c11dc9cb0477255c11dc23b135b1a344d6c205135b26b44e3c9d311bd26b642c89ad8612259211dc95504770b2c11dc88f0477088411dc95d04771a8411dc34512e1068e4e681a3937e068e4b381a38cbe068e32e81a39096068e4a981a392ae068e08d81a391a2068e4a881a392de068e07d81a38b3e068e11a81a3834608ee1f5823b93ba111a0d1c0fb034725bc0d1c59f034725a40d1c581034725cc0d1c95f034708d40d1c2050347272c0d1c5970347255c0d1c11b03470e240d1c4f30347068c11dc68d04771a2c11dc23b135b06644d6c58f135b20c44d6c9dd135b21144d6c9ad138f0f0c4e3c9c712c927764b889dd866a277627389dd8a3a27760ef89dd88e2277604c81b6939b27344eec95f13bb167c4a949db93b625c24e6c9bf139b259c4e6c65f139b19744e6c84b139b274c4e649db866a13b24e9c97113a7242c4e9c9c111e927364e589cd8a0227362b78388939703ec4e5c6e71393085411a48338c2620ce46b88339066271e3b985148fd725bc3f5c2ff0fd5271619986a089a71344269c4d3138b25944e1c3c102b11c3e3878950937f197c4dfc971137f03ec4dd49bd836e24ee050893a9377255c4ddc67d071103ee07d895290d31144434c45b10d124464b889118b3e24464aa89118672244601e84e6903b257440ec4c5103b1e4440ec6ad103b277c352417389fe05ca40dc9711037242c40dc4e71037114c46f480d92e2203601e880d92e220362cf880d92aa177e19c84e68bb725542edc347121110b638e842c8b5b206c40644e189c2207201fc03f16ed123601f8b7481b303644884193832612360bf86628247177c091c9510247))) (q (ReplayFast.packedGroup 6 0x266e1b7899b866e266e661899a94c31d045264a5f85e20dca239cb7f08e711cc5be4a5d955e297629d8ab094b710342224a598fb2292a52bc4d705e9151e02a854780ae151e4b285478bf6151a52ac0e714ab26ac0704a538ace2b4a528c6cf079d26264c48950949f1b0c4004a0587861eca3b4c76912dd23864b788e18612109a46cc95b11b31a7c46cc8e10d151b1e4b986c791be1b1e46c86c693330dbc4ccccc3133322ec4ccccd9133326144ccccd5133328f44ccc7f3133320844ccca49133335744ccc33d1333356c27048ed8972181a46ec05502b113866cc84e091030e24440c87b09511ae617586b98d3e1ae22dcc5b912ad1ae646e868a83fb07f435c44038806220245dc1fd1331107645d841c886728142194851880623b22aac1fd0aab28142aa442d880610b6502842c823f100c08fc8bb023f07f408f431788060c5e45d831687a3100c1e8c8bb07a1106e45d841a86f322ec1bc441f9176107a1e6c8bb07990dce45d8372801707f4005461b83fa186e201861b9176186a1f8c1fd07e12056502881486df07f41b74827940a2142106c403041b22ec10647cf83fa1f3a1e7c403079d009601288278806209a2a1c4030a8700942a14a4d88062f52525c1fd192129265028d08807f00fc5c740d981b22d72523c03f172129162018bd89487100c5ee4a4183fa324a51fc1fd192928f65028d0a947728146864a3981b22d6a334c84b0cd30fe43344a379b32089a51ac05502b91c7e64d871f8e3e3262519ccc11467328c4cdccdf133524a64ad892987ea24a61fb8929900224a631a892992520ba2518c113146304741764a2f91ae18ba47cc71711490f8647c8446859f0f84167456795aa159e0638566878f212c1e34137859604da515c681145728ac3d94a2d90b22592509c973142702fc5094a2b85760e6a3e2c7bf0f8b1f14515c5d112c927de27389f7821611e249cc1231273045c33145dd92e6177636685dd91ba131a2e2c5dd0b8b17141774551940a1546656855199521546663855199ba154640585518716154649c85518aa227de68589f7866e27da514c40d0749289e31a80eb81d60e92512cca3133732f4181ca050605262e2d2898b929e1bda208c78f08210cce3b689568607336c4c542fd85fa0c0e199830285fb0d3c17e471d8e161c7647b895a85e70bcc4ad47198d961c660f4859a891b1314246c71911ad009601f8025972a009201fc0d9007f00fc246cb5b091b123438ec13512b5123606c848d807e12365ad848d891a14b62f58b64880714b4201c99b12b107f638e81fd92ca07f620181fd83fa259a511c1591447133445547b58f6a111a510c6c303a50cae161832b86560a42163c4eb12e10afe15f82c7858e25d206cc0d911772c5c45dc0fb16291ae650286b992b21ae629686b997ca1ae65c386b987aa1ae65ec86b997e61ae63e186b98fa61ae63ed86b999261ae62a886b999221ae63ec86b98fa21ae636786b98f761ae61e988ba83fb1ae40fec1fd12a1287e4ac8a1f8c82199a50ec577092d286e172875e94330ce407448e384c6238e13488e2942f257450bc641142f1e44280401b8792006e00d85188e9b1c5c3a6c6af0e9b1d3417545678ace2572464ccad11933314464ccc7119332cc464c8c9194d238e4a988e38bf6238a50ac5fb142b277417549499042252619e89499aba2522509c0c51427193c509c2e91423102c23045df8bbe25c2507c88b107d2836256897c8f2b149c2fd4707813e1e52036c96900db0f64036c06d0f65093e383824e9417255c505c3d914170e24504c50312cd281e2ee838883d30e240f4c1e90c5528166838a0584a634120b5c86b02d705ac0ff493d877a24f64ad893d927a22aa41ec95f107b247437a425984b220f2501c3eb088927fe1e089fe87970f041e54a0187b20bb24ffc96913ff1e044b249fd87d627f61e1844882c7058c15149fb93f627f64e8822093f718ac4fdc38913f70adc26241238246255a4dfc955137f15f44dfc9bf0b4527e62be89f984f624623c2c7790f0b1e144fcc33512cd137626e895293ef328c4fbc7f713ef330c66c49f5878621124f9c6b70ded14262d185098afa14260678508917b22f44af488584262212440c95d1103309c440c941110121fe4aa887f8fce21fa4f8c95d13e325cc4f8c9b313e3114c4f8c149091526b619a89ac93db245435348e788aa239e2298500906b20d447349e9865211e24f2c45908f1278e16f89e385ba1aaa4efc3f912dd277626d8650939b01742da49c784261bd2171c2e30d5926fe3f48790931300e44c4c989006125f61a3897d8672269206bc0f301af035c4be474781f61d1a4d6c2c306f5198633089588d771aec273499580aa270a0dac1b5132b1dec4cac779013917b62f685c6932725c44c9c45113270c942734797845a1e5e22087978dea1e5e4f08796922326544b2489f80aa259243fc5070af9109e4b7842787821112113c973044f207c113c1ed10fd088e184822392ca088e26c895280ef124403bc07704470ec4111c223044f109c11344c792e6131e263889f93de21021a4c59512e10d1e1a3834986922552419c8591065149605c85248e5f1cbc4b848758a72256a3d7c9530f5f1a7c2a547378a621cde295858e8bdb00242f6472f90961cbe276872f81da1a5a35dc4870891) (q (ReplayFast.packedGroup 6 0x210c566c80f0d012b2e07d8acb8b561602564c11b12ad03d607a82a8958f356c563c3ed06792b0e4ab8ac382e60e222e2c5c512ad292e08284788a1b0cb42864a4988f229260a8848a91771314299471386de22ea2e2c3890b8b18ac2e2c2b50989123624685c58e261312169c95705a72594169c2d30b8b18b42e242d392ca0b4e42c82d2948f134441c4a4587c229162248a4589622592521c78d14870f94521cad514872b4c521c0c911ed29061f08964947f2e1c51fc655147f24cc51fc4bd151d28f602b815c909b0f0c42246a992b61aa64b786a9882a1aa63548444886f10e421bc817086f357421bc31507db249c1f6c3ed086d1ea63d4884c915302344544a3b85d228ee1ae8a9e9473212c51cc3c30891268641089a1924e20564d088268a2f205428b4827904e145a40bc815102d1d764138816886f10dc52443d7948e0f5a01fc03f0eb928be523875c81b303645b9478981b22dc2200ca3916e10f361e6840086e70dcc2004623879a188a18cc319149510f621e8a3a887310e451e431d863a28fa18dc31b14810f5e1eb8a428ebb1e2452143d587aa291220ec75d1489101e203841c93f71e0c517481b9096206a38cc71912d1262637b82348f1726243c549c593f6255a284c50912a922a64e289548113022445448d984d223624eec26313b901de05c807693e725144f94ac18f26256255bc947156d2a06540896e94b7296c4b747b590961ed2471c26b11c519463dc865086930d244ac4abf917e257a269c4cf09a5069e42581a68fdb0d1c3f642cd84a60b32539ca7312e1295652a895487c30f844b7449f893e25ca4fac84b13e9274e42589d288ef0d1c23b4abd9a962af64c18d4c8beb254c2fac5f5157b20e455ec7b70d3d2aee551871c949b3314526c8c919690f4e1e98a4c9153023c454c21f11531afc454c671115322a44ad47f38fe62aee1b087869543112c550c2ef15432a84412480b901628ea3eec7dd147d2ae66548ab999462ae66558ab9998e2ae66608a6f997a29ba511c28d0aa113362668a2394462ae6455876693b3045c4ca45f5825217d64ec82c48be32d3c2f8cb4d0be317c42fa4ab78b56189a4c2caab154d234e4ad88d38c6a234e46982ec92930e344a842b385661eca208c985082310444a44ab58a760baa559c30f01692a8e1878a9d955e2a765588a9d94ba2a7629482ea802b2e1c00aca9d0029189e35f86f68347068c2a641118222189a290cac50a4121de5578877956221de2978876915f002431a4813954628fa1c5c81307170e2c457c8af19b92a7e4b38a9f99ce2a7a47cc49d11f103be2a880ef81de3332556c95b155b07fc556c0b1155b05a45134aab92d22aae3c08aab90ca1eca554cb8714c12a9e4b48aa78b36161a3f9c36f0fe722ec3f9ccc30fe7336c3f9ccd50fe726143f9c7f3129328f44a4ca4912912a960918aa582e60e22260c96909831e04260453392ae14ce315853393a218ba1adc53306b517162e2822085a70b4c4b24a218d3e288200ac95d002b309c00ac61d002b1f4400a4aa38faa1f7254eca9d0f752a863a4855094ef261453bc41114ef1e1c53bca3d14ef292453bc94906c11f663e887d987c61f663ec8a778ea229da549c3731525273e4ca89648e73259c39ccce70e7322b42a84541969e15062f68b4c851f333c147cccd051f0a34147c28f0a830a0c09244c190b2130222ec54108390b4e3c082d388ba0b4e16987398e7e1ce64e78738953f0a242a84a95952a29c21f4c3e905d9297e52f8622953b29845f74a95952a1d421f4c3e912e923e618188f991f20baa54dc16705d92a2603582e890bb25bc42ec40d10bb2a2442e4a99864e1bba54bc12502bd2a561e783e29527188c549ca5107c52a4620e8a918a822a462038a9195da2a462b082f08fef1fdc51e4a8f86e6188a1c6c055071928be3b98a2e89f7092c27d49b7936e2572341cc010d071a0c5ff4a1192e628462298a10951b27fc5024a8b870e166a51bca3712d12a261fa844891f716ac47d4a8788421f6a542caaf150b1b0c5584a838c9e0e0a3a0c0250e831e343a0c5410e8310743a0c0d90e832dc43a0ca470e831e243a0ca430e832fdc3a0c7d70e831f3c3a0ccad0e831f7c3a0c2f10e830dcc3a0c4010e832db43a0c6230e8319543a0c74115072934541cbef15071eec541c7d115071f64541ca4b150732a4541c5511507331c541cccf15073334541ca7115070a0c541c7511507003c541c3e31507106c1e740158d9e00563ec8015879e0056525801587c6005665480158ea2005247dc94711f52a0620a8a81860211120cfc19f09c929fe6e4870494fb0c2c2224a7b9952155253cc63514f31d9c0af4a77949629de6548a7094eb293453acb950e8129ce19c82c68a33245446f44e3821e138e03884e2802b331c538400f92a2003e28c800f8792003e0078015802a25d2538c36f14e3330c538c8bb14df337c537401b80362542537c38b060517de4f086f48acf2b4c2b3ca250acf159c2fb4a6d869e29b61a589288d731ae44ad4a6b80960572534c07914d301ec0ff49278fe6292216cc68b05b30b644934a678ea20fc2532c7d314cb1f6c2164a638fa61f6e3ed8a408c3b2dfc30ec61d16f9266e4b2899b9966266e357899a944b2b54512c2f715a5266e6608a24932f0d5c4cb45558aaa) (ReplayFast.packedGroup 6 0x1b7612987b285770aec4a94637952a0d566a5835586aa35322efc21f0bbf082c1d644af80e20e22252c2290f490fce0e183f392ba0fce3b183f38cde0fce0d683f38dba0fce1dc83f387e61b7a20fc63712b50aee2a582bb93aa0b120d8c76312b9026e3208666812f256404bc1b1012f25bc04bc4af012f257c04bc0f9012f107c04bc4a5012f027c04bc0970137026c15dc9510577255c15dc9710577177c15dc33905771a4415dc253057725a415dc9ab05770c2415dc4710577264c15dc96d057725cc15dc95d05770aec423c9d1108f211c55cc5151573259455cc8590b890aee15d8ab989fe0e224d5c447135714941c044a5894a26ae4ac89ab895e26ae4af89ab883e26ae23289ab831626ae28889ab824626ae07c89ab872626ae10a89ab92e226ae2ef89ab88aa26ae0ef89ab871226ae03889ab91421402252c33912e1107e4b7841f92b2107e1fc897086df1e341b7c45d06df2d5c1b7cb6d06df107c1b7ca6106df2fbc1b7c41b06df0f3c1b7c6e306df1f441b7ca5906df0f8c1b7c75106df1c4c1b7c78906df2e341b7c41d06df2fcc1b7c7c306df1f4c1b7c7db06df32a41b7c36f094b330c252ccdb094b0f5c252cbf7094b1f24252c7d5094b1f74252c025094b1f34252c7cf094b32b4252c7df094b3314252c38b094b11cc252463f8d621bd2257c96f095f2564257cab9095f26ac257c971095f0ce4257c8ff095f0554257c4b7095f18fc257cab9095f2564257c96f095f25c4257c4af159b254c566c03d159b0fe4566c09b159b2544566c9a7159b25a4566c965159b2514566c4d1159b25cc566cacd159f2b3c223463f957218fe4ac863f92de18fe0d8863f92e218fe19c863f91fe18fe0aa863f895e18fe4a9863f807a18fe1fc863f935618fe04b863f940a18fe455863f836618fe129863f830e18fe0c0863f8d2218fe4ae863f92b618fe07c863e959f2564567c96f159f25c4567c3f9159f264c567c40b0e0d26ae55c89ab92b226ae4b789ab92e226ae25789ab92a626ae01e89ab87f226ae4d389ab861a26ae1ca896491d703e41c044af957212be4b784af92b212be47584af935612be47f84af82aa12be2578acf896e2b3e4ac8acf92de2b3e4b88acf87f21442257cab9095f2564257c96f095f23ac257c9ab095f23fc257c971095f03e4257c0fb095f2b3c257c4af12d12b5e0c48470895f0554257c959095f25bc257c3f9095f103c257c449095f1104257c409095d2b3e4ac8acf92de2b3e4b88acf87f2144233dc9730cf719ec1d44aa5908a2a9609f844691d72b3c475c97111d723ac552c951154b2a944ab4acf92de2b3e4ac8acf87f225c2566c30b10712b2e17286aa958f25bc563c2ff158f1114563c0b907012ae64b78ab992b22ae64b88ab987f2177a4d3c9a712dd28de4398a37933a2132519c37b14670e04519c2531467193c519c0bb12e514fe29f87a09413296455c44a5894a282608f8a09886e2092167c47108990b361ee82cd859e0b324dac8550e9d10fe51b843e844f089c21f474f8e9e10fa40fc81f087d25363c7894d88722536410894d9aba253656384e08dfb2e2c1eb450d96ae0362278ccab09e31f4c278c7d109e33314278c7db09e32964278c38b09e3329c51941b1836213c6278850d92e614364a1896889e325c4278c9b509e313c4286c50d0dfb06c437ec9690dfb253c2f9450d92b21436475850d92a2143628686fd95961bf61c286fd92ae1bf604b86fd8a221bf609186fd929a1bf61c486fd87b22822278c4f10dfb25a437ec1b10dfb253c37ec95f0dfb03e411944f192de13c628684f192e213c64b284f192b213c64da84f191d613c64a884f192ae13c637e84f1959613c64a684f189e22b3604f8acd812e2b361748acd88162b362388446929b25bc4a6c14f129b25342074acb865a291622884e68dfb0f6437ec1550dfb1bf4522c34709cd26d64ac89b592e226d61fc896e91df2544477c11702b114360d8850d8a1a23be4b988ef928625a2286c8ef0a1b2594286c9710a1b26d4286c9590a1b11f4286c44f0a1b1434522c96f148b0f04522c385148b1124522c097148b1024522c40f0a2123be4da88ef89da23be4778a45868e29164da8a4591d629164ab8a458dfa25424dac959136b25c44dac3f912dd10de3c7843692672dfc499cb7d126724cc54d46bb830626d20d8c959036325c40d8c96f03630fe40d8c8eb036325440d8ca8d036306c435dc30d0d77254c35dc8390d77134435dc76912c90aee08282bb95ae038a0d8c957036325640d8c971036325bc0d8c3f9036323ac0d8c9510363254c0d8c969036306c415dc9670577140c15dcacf057718e415dc2bb0d7725cc35dc84707110aee15d86bb95961aee2e2895c836325c40d8c34503631aec0d8c959036325c40d8c96f03630fe40d8c8eb036325440d8c957036303ec0d8c953036316ac0d8c9690363257c0d8c9cb036329140d8c3eb03630e4c0d8c49503632b340d8c84703630f2c0d8c96b036316840d8c1b115b30e2456ccac315b301c456cc09f15b3038c56cc2e915b3041427346bb92de1aee4ac86bb92e21aee1fc86bb92a61aee2d586bb81f61aee1e586bb868a1aee1c986bb8d7625ca56bc07107111dd63ba895895a3255c568c5070b8922fe45f895e959f25a4567c77b0f652a965528510959b))))) (q (q (q (ReplayFast.packedGroup 6 0x2324048ccb30123150c048c7cd01231f3c048c82b01230d64048c33901233564048cac5012323dc048c7c101230244474c01911d32894474c31711d329c4474cd991049177e4b785df92b6177e20685df91c2177e4b285df92a6177e01e85df889e177e22885df8d82177e15d85df8b2a177e1fa85df87ee177e05a88008b2b25bc2cac95b0b2b10342ca43ad92ae0eb604b83ad8bae0eb64a883ad92a60eb64b7806f92e601be04b806f92e201be19c806f80de0eb655c83ad89ce0eb642583ad93be0eb61fb83ad916a0eb633383ad92ba0eb62ef8a1280df025c037c0fd00df25cc037c97100df0ce4037c95b00df1034037c3ad00df26c4037c45100df271c037c5bb00df23a4037ca1900df01c4037c06f148728ac521c1b512cd271e4b889c78672271e3b289c78f82271e23889c787ee271e36e844c936325cc4d8c95b136310344d8c971136311e44d8c4e71363122c4d8c4611363054453643ad843e0eb610983ac91d725c4475c33911d7025c475ca7311d713b4475c8b512b9065e4ad819792a6065e2988197858a065e0cb868e916b212c45ac9df013522964b888a587ea13b23abc0570589175640085d58baa26c2360c21f138d169e4ef86668b332b142ccc9530b331eec2ccc6e30b3330042ccc3cf0b331c2c2ccca5f0d9d159e187888689c70b0c360432386560c8e4b78323928a0c8e4b98323881a0c8e470832392ca0c8e3bc832392ae0c8e45a832399660c8e613832397ca0c8e0128323972a0c8e4ae832392820c8e01f832397ee0c8e3eb83238f9e0c8e5b28323826a0c8e200832397160c8e20e832397e60c8e3e583238faa0c8e3ee832390560c8e41e83239b8e0c8e6dc83238e9e0c8e42a832386b20c8e6ac8323812e0c8e4a98323958a0c8e4b8832381f60c8e2cf83238b4e0c8e2cc832395da0c8e22e832396ae0c8e5b68323970e0c8e530832397de0c8e3e383238fa60c8e3ed832391920c8e1c5832399ba0c8e19184e39096138e1fb84e38cce138e32084e38c96138e60084e38806138e52c84e39952138e66084e39b32138e41284e394e2138e18184e38ea2138e65e84e387c6138e65184e3879e138e64d84e38d9e138e24684e3951e138e27284e38eae138e32884e3950a138e2b382f0864725c4191c3390647214c191c4e3064711fc191c2a1064520f6562883d92a620f63c6883d948620f61f2883d94a62a8a3c5c44b0f1720943c5c8c90f1732a43c5ccc10f17337c3c5c38b0f172a843c5c8a50605138e4b784e392a2138e3f784e3881a138e3a584e38fe2138e22384e38786138e45584e38616138e23884e3824e138e00b84e3832a138e271878a8dcb2514372c9730dcb1144372c44f0dcb25bc372c21f0dcb1b9441ec86d107b247441ec95b0b2b1d2c2cac4470b2b0ef42cac30b0b2b0c142cac2d710010cae4b4832b92de0cae4b8832b86720cae4a9832b865616564a2859592e616564ab8595956616562738595807a16562298595908e16564ae85958b2a20f607c883d870220f624284468b2b20f4223432b95b20cae4b8832b91d60cae19c832b812e0cae4a9832b81fa0cae2ca832b89ce0cae01e832b86562b6e423837a95b3025c56cc5cb12ad2b3e01f8acf8a862b3e3e68acf8f9e2b3e5fb8acf8f922b3e3ea8acf8fba2b3e4158acf8f1a2b3e22e8acf8a1a2b3e5c58acf883a2b3e5f98acf8f862b3e3e98acf8fb62b3e6568acf998a2b3e1c58acf96ae2b3e6728acf92ce2b3e5628acf92a62b3e6538acf99822b3e66f8acf90162b3e1818acf8eba2b3e65e8acf9aba2b3e6518acf90422b3e52c8acf8fee2b3e3e88acf99b22b3e3dd8acf8e8a2b3e5f78acf953a2b3e5308acf85e22b3e5c38acf951e2dba475c8eb12d12ace4258ab393be0e82475c96f11d7259c475c97111d70ce4475c09711d7254c475c95711d7172c475c59511d728dc475cab311d72514475c97311d7139c475c03d11d7114c475c84711d72574475c44711d71214475c8eb10792b3610f8acd84161bd2313c9450c4d284e04b8a13942616da55cc03d157321b437b4ab386722ace07e8ab3836a1eca54dc95d153725cc54dc21d1537118454dca131537193c54dc1910b692a564988a9a914b1c6c452490192a624063df8900931b2474245432781ca0c9e4c683269527114c42f4a55812e2956320866693a310044e8c6fd13a32fdc4e8c7c913a32e2c4e8c41d13a32fcc4e8c7c313a3108c4e8c7dd13a3309c4e8c7d313a31f6c4e8c8c913a3339c4e8c96713a300944e8c42b13a3002c4e8c82b13a311744e8cb5713a32db44e8c40313a329944e8ca5913a30a244e8cca913a329c44e8ca3b13a31c744e8c019062d25b601f896d97ee25b63e4896d8faa25b63c4896d971625b620e896d97e625b63e1896d8fa625b618e896d804a25b63e6896d801625b63ed896d995a25b63ef896d86e625b65b6896d970e25b6530896d97de25b63dd896d8fa225b652c896d995225b62a8896d998e25b6538896d8e9225b63a8896d926e2a4a064cac50193254c064c52101930da4064cad501932b4c064caaf01932ac4064ca9d01930324559432781c60c9e52a8327864e1fc21c8c9510723175c1c8c5030721170632485c0908f0c2c423c2231071130644884c08f4b36641b045f98bf21a2236fc9730dbf10342e446dd8786) (ReplayFast.packedGroup 6 0x2fe05f817387b605ce4b381738ef605ce31c8173945605ce44c817389fa13da05fc21f017f00f405fc953017f16ac05fc95b017f175405fc30505ad01be01e806f813e01be4a9806f956e01be4b8806f80de02fe559895680df25bc037c03d00df254c037c5ab00df2404037c96500df01bc05fc3e1017f027c05fc947017f25c405fc8fb017f257405fc459017f116c05fc8e5017f02fc0b9ca8d088502fe4ad80bf92ba02fe10280bf882602fe01e80bf812e02fe4a980bf8b5602fe48080bf92ca02fe3d480bf88e202fe18380bf907202fe2a280bf817e05ce0c8817385ae05ce4a88173840205ce0ed817380b205ce03c817385da05ce0968173848e05ce4ab817387de05ce2e584ae813f027c4b440b1831a23ca04fc96f013f00f404fc94f013f2a3404fc06f013f25cc04fc097013f25c404fc953013f027c058c03d016316ac058c94f016305cc058c229016322d4058c95d0163082c058c96f01630fdc058c9df0163212c058c6f70163199c058c66f0163191c058c54b016302c4191c40b14f905ce01e8173929e05ce04f817392a605ce55c8970813f25cc04fc96f013f256c04fc40d013f01bc04fc213013f254c04fc03d013f16ac04fc097013f25c404fc09f02e705cc191c48b06470544191c2290647212c191c9df06470fd4191c63506470764333422992e208a619c84e682e7113c0b9c45102e711bc2ca409f80de027e4b7809f92b6027e4b9809f8426027e04b809f92e2027e472809f810a027e19c8478810b0fd4042c9df010b212c042c44f010b114c042c635010b2574042c3ab0ccd01be4a9806f807a01be2d5806f8b1a25a201ec173007b25c401ec339007b021401ec2f5007b139c01ec03d00df114c037c97300df25144b4403d92de00f64b8803d867200f604b803d92a600f6042803d85ea00f6037803d89ce00f622a803d807a027e195809f92ba027e3a1809f8f26027e320809f8cda027e052809f8c7e027e257809f81f2027e071809f8b5e027e301809f8e6a027e04f89aa82e725c40b9c95302e702140b9c2f502e701bc0b9c33902e72ae4273403d92e200f601e84e681fb03b4336406f810a01be4b8806f867201be17a806f80de03f64b480fd928a03f64b980fd8bbe139a037c06f12dd022616b81da80df025c037c97100df254c037c08500df255c037c2f500df0cac037c33900df139c037c4ed00df00f4037c15500df25a4037c6f700df03f4037c4af00df0e24037c62f00df218c037c19d00df01bc044c95d0113114c044c973011302240b9c965134d02264ad808992ba02263148089843e022615d808982e602263aa80898cda02260528089811222a20b9c96902e7161c0b9c88902e725740b9c1ad02e708a40b9c3b902e72a9c0b9c65702e7001c0b9c42902e7234c0b9c1670c4101be4b8806f85ea01be19c806f89ce01be01e806f8dee01be434806f8c5e01be1c4806f81fa01be349806f8d6e01be3aa806f92e601be037817390fa05ce0b9895085eb212c17ac9df106d02160428968843b259c10ec589142902462fb8440810b25bc042c957010b025c042c08501232514048c0fd0123170c048c5d9012325c4048c339011f02ec047caa7011f094c04e4085972a021604b808592ae02162e180858bb2021633f8085865602165b2808592e2021619c80859ab202164a98085958a02166e3808592e602163a7808586b202164b780859b72021642a8085810a023e385808f87ca023e047809193ee024627380918a820246425809193be02461fb8091916a0246200809197ca0246333809192ba02466148091945e0246012809197ee0246063809188e6024650980918fae024617880919716024610f8091843a02461058091880e024620e809197fe024662f80918dea02465ab809197e602463e480918f9e02462cf809196da02463e180918faa02465768091970e02463e980918fba0246547809194c202463ed80918d9e02465f78091995a02461e780918f7602463ef809187c602464288091863202463a8809199520246663809194e202466cc8824811f254c047c973011f0214047c8eb011f255c047c097011f1764047c971011f00f4047c453011f2a4c047c46f011f2574047c625011f1314047c9a7011f2594047c2bb011f14ac047c531011f20cc047c4d7011f1e0c17a40859b8e02163a78085875a02166dc808590aa02164b7808592e602161ac8085972a021604b808592ae02162e180858bb2021633f80858bae02160918085865602165b2808592e2021619c80859ab202164a98085958a02164ad80859802021609a8085907a0216206808591c202164b28085996602162ef808588f202164fb808589ce02164d8808593be02161fb8085843a021610980858d8202165f280859536021662f808581f602162cf8085928202165768085812202160478085812602161a580859532021651280858eca021624f8085887602166cc8085810a0c8e0a8832390ba0c8e4128323809a0c8e4e8832386460b32048cc27012304d4048c401012325bc048c97301231034048ca9b01232504048cb8b01231074048cbf301231f0c048c7d3012320f4048caed01231174048cb5701232db4048c40301230c6c048ca59012332a4048ca2f01232fdc048c7c901231f54048c7dd01232384048c9650123)) (q (ReplayFast.packedGroup 6 0x1a9a0b8c08f02e325740b8c5df02e3254c0b8c03d02e325540b8c59f02e316ac0b8c6f702e308f40b8c21f02e324740b8c6b702e3180c0b8c97302e3256c0b8c77f02e318a40b8c30502e324f40b8c171035f194c0d7c1af0c9d180e047860392ba180e2e186038bb2180e2d5860392a6180e01e860392aa180e2cf86038bbe180e4b486038dee180e35b860392e6180e11e860392b6180e48e8603843e180e301862792ce189e17386278c66189e2bb8627892e189e32986278c9e189e0c181b68c0700f4301c9550c07254c301c59f0c071bdc301c5070c07168c301c6950c55023e301808f8b86023e2eb808f8bb2023e4a8808f8c4e023e4a9808f807a023e4aa808f8b3e023e017808f8b56023e4b4808f8cf6023e4b9808f8b36023e553808f8c66023e4b2808f92ce023e4ec808f8a0e023e43f808f92e2023e3a3808f92fa023a33dc28712a918ce2c386338de618ce4b2863386121fd2313c9530c4f00f4313c9550c4f167c313c5ab0c4f1884313c28712e518864a289688c07177c301c5ab0c071444301c1b30c07014c301c187099f254c267c03d099f2554267c59f099f16ac267c971099f1a5c267c4e7099f1164267c45b099f22ac267c47110890a1e4b8828788a60a1e34b84e6805f255c017c603005f2544017c02f050f172c143c5df050f254c143c03d050f2554143c59f050f16ac143c971050f241c143c287099f014c267c847099f0284267c4cf0c4325cc310c9930c430ba4310c40b088d133e2ef84cf92ae133e01784cf8b96133e4b884cf92a6133e01e84cf92aa133e2cf84cf8d2e133e267862192ba18864f98968899f16ac267c971099f139c267c953099f00f4267c955099f167c267c453099f1864267c973099f256c267c62712d1027e2ac8ad2805f254c017c621005f1364017c965005f027c017c4c9005f133c017c223005f177c017c03d005f2554017c59f005f16ac017c971005f255c017c697005f139c017c4af005f25a4017c02f0c6728dc319c6f70c671b2c319c7b30c67218c319c5930c670974319c58f0c671354136c6a10c6500be2d5802f89ce00be4a8802f928a00be4a7802f92e600be223802f908a00be4c9802f881600be242802f927600be1c1802f84da00ba32bc3c30caf1bcc32bc25d0f6518a620684488c4300f4310c9550c431884314c0a712cd18864b486218c4218a61e186298c0e18a61e0862992ca18a64a98629807a18a64aa86298b3e18a62d58629908e18a61628629907218a614586298f7218a622386298c52195e0a58657940a195e36a8657928a195e374865792b6195e4b9865792e2195e33986578b16195e19a865792ba195e27386578f22239a314c0910c5319ec37a462192a6188601e862192aa18862cf86218b56188642388448c2f251430bc9730c231bb442945f7858a17de2fb88388c07254c301c03d0c072554301c59f0c0725fc301c4ff0c07133c301c9030c07137c301c2c50bef09dc2fb45df822e177e4a885df807a177e4aa85df8246177a2fbc28b121d177e2ef89568bc71fdc2f1c78f0bc710dc2f1c9270bc735642f1c3150bc71fe440a45df89fe0e22285cabd0f15127e660849f99be127e1c5849f92ae127e4a0849f8ac2127e5ca849f94e2127e181849f8ea2127e65e849f87c6127e651849f879e127e38d849f8d9e127e547849f8a42127e00d849f89fe127e2b688ba88bf094c22fc7810bc501b622f806d92e201b6285806d80da127e0a8849f928a127a2eac7830bab13e452b44fd92ca13f639d84fd8e7e13f626584fc8b570fe44b8458d99b216363fb858d887a163666a858d910e26822b6ca0712ad090612082708ad3149c2b4c5371429151649b8545826a256a27ec7730b2113de27f84de89af296c4ad4469843e2632214c9310c210efe01b8c988773185c1df43ad995a29321b1ca2912b50cae192851c864711a4191c56d0ad10a6e4ad829b85f60a6e324829b92ba0a6e3b1829b88b20a6e10288d2852700f44af4247848a091e1b1838084530a14114c2930a9506363c8818d85360636142854a82e725a40b9c78102e7170c0b9c5d902e715dc34040bf890a111a04fc4cf013f01644a8406f909601be4ef8666807b25a401ec03d00df027c037c94700df254c037c5ab00df01bc05fc6bf0ded01be4b7806f92e201be03780bf813e02fe11480bf87ee02fe1fa80bf93be02fe42580bf867202fe23c80bf807a02fe4a380bf92a602fe2d580bf812e02fe37b80bf93e602fe33380bf843e02fe4ae80bf8ec62ab2037c96900df00f4037c09f00df251c037c95300df16ac037c06f017f1afc37b406f92de01be03780bf807a02fe04f80bf928e02fe4a980bf8b5602fe04b80bf92e202fe4ad80bf817e05ce425817393be05ce1fa817382e606363df818d92ca06361e0818d92ae063637b818d834e0636330818d90d606364a8818d8c6a28d20b9c96f02e725c40b9c0bf02e70fdc0b9c3f502e7256c0b9c03d02e7027c0b9c94702e7254c0b9c5ab02e71bdc0b9c9f302e7087c0b9c86b02e721a40b9c95d02e70b5c2ea40bf92de02fe01e80bf813e02fe4a380bf92a602fe2d580bf812e02fe4b880bf8f8a02fe47280bf907202fe2a580bf82aa02fe0bc80bf92ae02fe37b80bf951a02fe4f980bf8b2602fe43180bf90d202fe42280bf92ba) (q (ReplayFast.packedGroup 6 0xb4416ac4a912ad0b4616a82d08be70ce42f9c0f90be717cc3ccc3930f330e043ccc2150f3301fc03b452d8f1214b6296850c8f171c5c3c5c71b10391346268878b89ba23ba3c1c0df012d1dde44e895683d720dc0f5c1eb0ccd1dbe529876f8e062552259c4b312dd0a5614a89f88ecb257c3b2c213046d02ce55780b381662ac2171c2e30a011d8e03089cc8cc3212c330c5ab0cc11d6646889548e9725c43a5c4ed0e9706dc3a5c33f1511181602b8605878618163028158841b1d44106c20d0e971584614414392aa050e28381428ceb254c33ac03d0ce91d1e2548754813f027c56a474392d21d0e4a286dc8e7f00f44af473d89fe255a30ec9670c3b339c5114015984e00564ae80158c3a005601f801597ee00563e480158faa00563ee8015804a00563e680158f9e005665680158fbe00565b28015826a00565b68015951e0052396c4c513d91c164ef8be48e072b54381c88315a51bb641286e999561ba665186e9998a29ba1e2c713078b336c2f143239a960c8e6a68323910e0c8e4018323900a0c8e067832386460f1218fcdb9063f0c7c374c8550dd31c14374cdc90dd31e943c346e599861b9666086e5866e328a36ac3590dab2af44b946bf922e1402350c96f0d4322ac350c92d05d919ee1a3867b88aa139a32bc551087d194e0d782008c5329144b8462787b62802310cd5d0a2d01b64ad806d80da10a2301c5070eb114160c182ce89371dbc30340ab8696126a036c95b00db01b4055c955015700f4055c95f0157084c055c0f9046901b64ab806d80da02ae05585048bbf06541b140ab828e02aa282c0930a0b14142efc95b0bbf177c11b450592b614162ef850592de14164b48505881a14164a2850592a614164b885058b3e141650685058b2a141622785048bbf084c2efc95f0bbf254c2efc59f0d8101b6055806d828e01b64ad806d92de01b61de806d8c6a01b603685df92be177e10982368a0b122c282c15108fd01b64b7806d881a01b6223806d878201b64b2806d92d201b61e1806d860a01b6238806d8c9e01b2055c95b015725bc055c40d0157111c055c3c101572594055c96901571414055c95f01572514055c953015725c4055c59f01570c14055c6c101570aec055c1d3015702ac2efc703016914164b7850592b614162068505888e141610985058a2614161b1850580c214160578505860a14164c982e8899f256c267c181099f03ac4de44b592aa12d617584b58fc22422000c001001d10a63a5896e8777062c0d943b98a0a0ee64ab83b9894e13a215cc4b512e106be1dc8428833b2ae44a9417187761dda047c957005f254c017c03d005f2554017c59f005f16ac017c5df005f023c017c171005f06bc017c2bb005f00bc0cec95b033b1bdc0cec969033b070c0cec5d5033b161c0cec255033b067415cc65705730ae4267c839099f132c136c58f04db09b44bb42b983860ae64a982b9807a0ae64aa82b98b3e0ae618582b985160ae63dc82b98e5a0ae63f582b992320ae64ae82b989fe0ae62c782b982fe0ae64a882b986b60ae60db82b9800a24ea0cec953033b00f40cec955033b167c0cec5ab033b023c0cec171033b06bc0cec969033b17540cec6f7033b0aec0cec02f033b256c0cec62f033b0e240cec19d05730ae4267c4cb099f20e418642b98b0e0ae60e182b992d20ae62d582b990620ae64b98628835f00f40d7c955035f25940d7c309035f0f040d7c807071100be0b8802f807a00be4aa802f811e00be01781af8b5606be0d782b9814a0ae633682b98572133e4b289a68573254c15cc03d0573255415cc59f05730aec15cc66f0ded06be2ef81af8b5606be28881af836606be02981af835e0ae64ae82b9830e133a0d7c171035f254c0d7c03d035f25540d7c59f047905c60b881af92a606be01e81af92aa06be2cf81af811e06be01781af8bbe06be2d581af8dd206be0d782b98c420ae64b982b992e20ae614382b9934e0ae634b82b992ba0ae64b282b993260ae627382b985760ae629b82b98572180e48386038a22180e0c5860380a6180e473860388e2180e3c88603888e180e18788b88573029439e417192a605c601e817192aa05c62cf8171888205c64b4817192a605c601e817192aa05c62cf817182e20ae64f082b992e60ae62d582b9850e0ae64ae82b98d620ae20b8c95302e300f40b8c95502e3167c37a408f92a6023e01e808f92aa023e2cf808f8b56023e047817192a205c627f817190f205c626f81718bee05c6268817192ca269a047c171011f023c0d742b992e60ae648e82b9843e0ae64ad82b992a60ae601e82b992aa0ae62cf82b98b560ae64b882b98c520ae634b82b98dca0ae649e82b988fe0ae60a88468835f256c0d7c953035f00f40d7c955035f167c0d7c5ab035f18840d7c973035f10340d7c6c1035f11240d7c8711279023e2ef808f811e06be4ae81af92a606be01e81af92aa06be2cf81af8b5606be35881af92d206be4b881af934e06be34b81af92ca06be27381af857606be2ea81af88aa06be29581af8a6206be29b81af835e0ae612f82b990be0ae635582b98316241a12fc96504bf25a412fc83304bf189412fc8d704bf171412fc4c504bf1dcc12fc2b904bf145412fc25f0e7d06be3cc81af92ba06be4aa81af8bf606be3dc81af8abe06be48c81af8c4a) (ReplayFast.packedGroup 6 0x4964aa812592d204964b88125861204964c981258d2e0496143812592ca0496273812592ba04962ea8125824a05c603681718a5605c612f885e824b19d4092c19d0b2903360478958817f02fc066c08f12b102fe33a80bf861602fe41c80bf886a02fe21880bf92d202fe4ab80bf824602fe2e580bf8bae02fe2ec80bf8b8602fe4a880bf80ae02fe0ae80bf817e03364b980cd928a033655380cd8612259205fc675017f152c05fc3eb017f00f405fc953017f25c405fc40d017f256c05fc493017f14dc05fc143017f259c05fc58b017f257405fc41f017f08942f6404d92a601364b4804d92e201364ab804d845a0136118804d82e2013611e804d811e01364ac804d8bb201362e1804d941a013605d804d870201364b9804d817e0136118804d845a01364ab804d92d201360b8804d847a01364b8804d8be60136047804d92b201362ec804d8b86013605d804d92e601364a9804d941a01361c0804d86a601361ab804d8b9601360bd804d8bae01364a8804d809a033609180cd909603361fb80cd87ea033603780cd9466033615a80cd885e033620680cd890a03364ad80cd88f2033650f80cd8b6e03364ae80cd936e0336066812582d204964cb8125824a29aa15ac0bb056b25cc15ac969056b08b415ac457056b111415ac515056b051c15ac5c9056b0eac3cf423d807a08f64aa823d92d208f64b8823d92ae08f6091823d929e08f64c5823d8f6608f6340823d847608f61e1823d856a08f612a823d8f5a08f6283823d92ce08f62fc823d8b9608f62e1823d895208f605d823d8aee08f6004823d92e608f6251823d847a19c60378671888a19c64b986718cea19c62048671923a19c62428671895619c61f986718eae057211ec23d089917e64b885f992b217e648385f98b5617e633885f9889a17e64b9823d923a08f62c5895c82e300f40b8c95502e319d40b8c97102e3048c0b8c25302e31e140b8c96502e317cc0b8c9eb02e30e340b8c77b02e3262c0b8c95902e3241c0b8c96702e319c40b8c5ab02e325cc0b8c58b02e325740b8c23d02e324740b8c95b02e311340b8c87102e306040b845f392a617ce506837a895725c4255c95d095729a4255c58b09570fd417644a392e6128e24c84a38f46128e2298924868309741a04395919620e21a2c01905d10b8610982e1841604ba070c07101c306dc070c06b01c30194070c03901c313fc070412f825e0b8607c867c81cf01c4073c0e901cf039c170c345095504be4b7812f92e204be09782e1812e0b864ad82e192ba0b8632082e18cfa0b8633482e18bf20b864b282e189460b861c482e192a60b8633682e195820b8607e82e1807a0b861708395872a17ce18585f3861a17ce3da85f38f7e17ce1db85f285c301c4170c33905c117e64ae85f992b617e609785f992e217e64b785f9812e17e632085f98cd2269a09bc13705dd0b8648588a685ab0b8456540fd81fa1d5215ec5f9058904be39f812f8f5204be09782bd812e0af64ad82bd92ba0af632082bd92e20af625182bd807a0af64ab82bd846a0af62ec82bd8bae0af603782bd92a20af616a82bd88aa0af627382bd868a0af61a182bd865a0af64b382bd85a20af628a82bd87860af615e87c195a21f064b587c1898a1f062e287c185d21f063f887c18d5a1f0603887c18182039a168c95b05a32574168c64105a3278c168c2d109510b562ec82d592b60b564ae82d58c820b5635582d591be0b5616a87c1857a145205fc0bf09cd1ea607c867c82572d34095c12b169d18061568601855e15122d9cca90dc9128e35889c8859718044e1412f852604be4b8812f81f204be19c812f92d204be09782cb92ce0b2e0da896e825f25a4097c95b025f2574097c2cb025f27ac097c03d025f08d4097c215025f025c097c233025f05ec097c253025f128c097c641025f01bc097c5b3025f139c097c3d9025f115409742cb85961ea64ae87a992b61ea604b87a98c821ea64ab87a992a61ea603787a98f521f0611a87c1901a08f23d4c2150f5317643d4c95d0f53256c3d4c6410f531b2c3d4c2d10f5312a43d4c2dd11bd0e362eb838d92a20e361e0838c854b0a944ae47a593f6255a260c4c112d11e4e04d895886471e4c4ac42fd84ca0bf20b6c95702db05b44ae42a5854a0c8a35bc83312d10a6e321829a8b5b0c2c2d64327864e25522eac59d0ba902ae055897288d31adc23444c1928613022e0c5c112b118fe31f895e8f33098c46c477784ce2772332c66512b117de2b885f6812302444af40df81be025a3b7c777012d19f601e895e87270f9454842fd84d21dba165c03d0597257c165c0f905970b2c17ec03d05fb25a417ec39305fb025c17ec95f05fb279c17ec96505fb0ad417ec25305fb256c17ec95d05fb190417ec66705fb08d417ec2bd05fb085417ec95705fb271417ec4a905fb237c17ec95105fb245417ec9d305fb025417ec97305fb259c17ec77b05f90e4e4ae839392be0e4e4ad8393812e0e4e3208393846a0e4e15e8393842a0e4e4ab83938b8a0e4e254839380e20e4e171839391420e4e19c8970859725a4165c9e705972594165c03d0597257c165c0f90597025c165c95d05970e4c165c2bd0597025c165c95d0597255c165c5c50597175c165c9810597259c165c67d12e10af616582bd857a16a216ac2df05ab)))) (q (q (ReplayFast.packedGroup 6 0x2964000c40300032db4000cb570003101c000c39300031484000c00110ed17e64a189848be7255c2f9c0970be701c42f9c76f0be712bc2f9c1e90be713942f9c9670be717642f9c59b0be713142f9c1b50be714542f9c859133917ae04b85eb92a2130e4ab84c38bae130e44784c391a2038a1a1c34309850cb61968a4a848309043d040ef910e03be07782e88b8f25642e3c2f50b8f172c4ab45bf8c7616fe3f880e88b7b14c434344e3866a138a2d4c75b12b10e561ca82c483ef06bc0fb45a787b212020e7c1cf02b916963208666813b03e404ec253013b1e0c04e4595972a10722c9ca3102b9161637089688ad714a455a456592b2159630c856593221dd227bc4f712a9135e4af84d7841608da1eac41d07ab0f5426bcb9709af25045c342b19b320ac64b482b18562135e38d84d78cfe1bb2252c965094b0c24252c3c1100d0cae1958970894725c4251c1890947077c251c47b09470cc4251c32505d1118e12989ae883f257420fc641083f1b3428043ab96da0eae5b783ab96ca0eae2f58a8e870b1c241c2c8c30f410d5e28a835790ca088209ec231027b25c409ec973027b102409ec453027b118409ec36702790d4e0ae835380ae20e209ec973027b102409ec971027b114c09ec48b027b04f4222433b932611c2191c957064716fc1c343079b720c1e470830790aa0c1e4b2830799660c1e41283078e361ba2170c35905c335644a642b382460ace15d82b3858a0ace159896485af234416bc63312a10b2e206896e841b0da4106ca8f041b1b3c106c3cf041b0f8c106421782f6085e10b8236856b20e415ac7950589086610c82b581ee08c211cc641077508c611882388567015c165421f807a087e4aa821f8236255a048c95f012300f4048c9550123254c048c675012325bc048c3c1012313bc048c6f50123024410fc21f056721ac159c86d056721a4159c9730567256c159c06d05671034159ca81125108f64af823d847a0ace4a282b392e60ace31f84d6847b257c11ec96f047b183c11ec91d0889080e42585a682b70b8411a40c587d620b203dc0fb107101e61ec807982b601e61f5807987f201e64e0807987b601e60a08079829a01e62e380798c6a01e6176807980f201ee03d80c5836e0316062820392aa080e468820392a2080e49d82038c6a080e4ad8203840608f6320823d867608f6366823d8c5225ca101c51d12b9031609780c58e0e0316062820388b6080e101823d8b5207e20adc15902b7233c0ad4231809a08d2116c3470ac9038604c80e0809b01344ab41b18c9a06c20d6c45510ad02fe49d80bf85d202fe05882ec81771af405dc6c5123502261858844809b0134044c22d011308c4044c9710113022405dc1ad017702fc05dc96701770e2405dc971017725bc05dc4e30177259405dc23d017713cc05dc4f90177254c05dc6750177023c05dc8370177256405dc84b017713b405dc4e701771d5405dc15501770f6c05dc29b01770ad405dc30b017720e405dc4cb017702ec159c973056718a416b40bb92d202ee4a280bb931202ee2c380bb81760ace2c98340817725a405dc94501770acc05d42d788a60b5e2ca82d78646257215ac84b056b0dec15ac381056b111c15ac845056b121415ac74312e508f601e8954817f029c05f41ad895a15aa0b8c95902e324ec45841258c5e0496340812584761292044c089024b25c4092c12502e305c40d6c03d12a905c64b78171809a05c60b881ad8b560d220b8c96902e308b40b8c94f02e308c40b8c67502e326240b8c86d02e3256c0b8c59302e3254c0b8c7c502e325bc0b8c96902e3253c0b8c04d02e30e240b8c3cb02e31a040b8c4f302e313e40b8c42902e325cc0b8c54b02e320e40b8c179106104960268125824a05c64b8817189ce05c6256856a824b25bc092c04d024b16ac1a441198ec60ba2044c969011325c4044c04d011308b4044c77b01131e04044c96701132594044c96f011327fc044c11901130494044c08902e30bd40664125929e049633a86f6811325bc044c6e7011321b4044c869011321ac044c95b01130bd4044c84501130f84044c03d0113104c044c75901132544044c30b011328c4044c089024b0f6c231408992b6022631a808992de02264228089870a02263508089860e02260ca8088823325bc08cc9710233256408cc09702330464092c5ab024b2554092c845024b0334092c3e1024b0c34092c5a5024b262c092c307024b21b4092c869024b21ac092c95b024b0b5c092c635024b1aec0ed40cd8b0a25c2026c04d12dd02fe01e8954809b25c4026c957009b048c026c22d009b25a4026c953009b00f4026c675009b2554026c04d017f0c2c05fc0bf019b0334092c5cb024b152c092c839024b015c092c12502e30fdc0b8c3f502e301bc0b8c43b02e305740b8c171035b1bdc0d6c945035b0bfc0d6c697035b02ac0d6c19d035b24a40d6c8b5035b191c4f8419d92e606764b8819d889e29220b8c1ad02e325c40b8c66f02e316f40b8c95b02e30b5c0b8c53b02e318d40b8c86902e3050c0b8c96702e30f644f441258b8604962ec812592d204960b88125824a06764b9819d928a0676553819d861225920b8c5c302e317640b8c96902e321c40b8c94502e32a9c52041258cea0496185812592a604962a58125907204960bc8125807a) (q (ReplayFast.packedGroup 6 0x17401cc0630073075401cc1450073050401c408d8002023601e808d82b602364b9808d84620236119808d80fe0236276808d89ce02360aa808d88aa02360f2808d820a02361d9808d88da02360b7808d89da02364ae808d8be60236097808d89ce0236082808d82aa023604b808d85fe0236182808d85d20236032808d80a2023605e808d80c602362d7808d82da0236468808d92a2023604680c9821a0326096854e811b18d4046c4250d41000601e8001972a00065b2800182b60006118800198c20006562800192a6000656980018f1a0006000808d92ba0236614808d840a02364ad808d97fe0236385808d85e20236203808d8f120236064808d88b602360f1808d83be02365be808d9716023620e808d82d20236184808d92ca0236659808d85fe0236182808d812e0236261808d92a202365ca808d95a602363c6808d85e20236203808d8f120236517808d97f202363e4808d8faa02363ee808d8a8602363e6808d8f9e0236415808d92ae02364b9808d9b8e0236174808d8fe202362df808d8006023604680e58032039607280e781ce142e3b7850b895e142e5f2850b879a142e0f4850b89ca142e4b3850b99ca142e2ec850b97e6142e5b6850b8bf2142e0da850b8f86142e6ac850b935e142e6dc850b90b2142e21f850b85de142e3a4850b85ca142e532850b8dd6142e3f4849c885b07f421f408d811a10b6383842d823606da1a4c2f106932a3c1a4c62306932bb41a4c8d1003105a6000816992ba05a61188169819205a60f1816996fa05a622c816988b605a6102816997fe05a64ad8169807a05a65b28169861605a60ad8169812e05a61fa816987ee05a61fc81698e0a05a621d816980de05a625e8169853605a618480e99b8e03a66dc80e9903e03a642a80e992a603a638580e992e603a665980e992ca03a601e80e998c203a661480e9972a03a656980e98f1a03a656280e985e203a620380e996ae03a65b680e9970e03a653080e997de03a63dd80e98fa203a652c80e98f1203a651780e9971603a620e80e997f203a63e480e98faa03a63ee80e98a8603a63e680e98f9e03a65f980e98f8603a63e980e98fb603a665680e98fbe03a642580e992ba03a66cc80e992ae03a604b80e98bf203a66ac80e9958e03a61a480e9898603a62ec80e992a203a619380e98b7e03a63b780e992ce03a667280e98eee142a064c03d01933184064c23101930004064c95d01930814064cbff019330a4064cb9501932d94064cad301931e34064cac50193254c064c95b01931c2c064c2f10193101c064c789019328bc064c54301931f34064c7cf0193025c064c15b019325cc064cdc70193139c064c47b019311e4064c9f701931c14064c43b019301bc064cbf7019336e4064c1b10193190c064c7c9019310fc064c1f901931f54064c16901931f74064c4bd01932d5c064cb6d01932e34064c59501932fcc064c7c301931f4c064c7db019332b4064c7df01930c24064c965019332cc064c5f901933564064cac7012b1c1404ac3f7012b2e5404ac957012b025c04ac349012b130c04ac5d9012b254404ac1af012b0c9c04ac4e5012b01c404ac0e7012b141c04ac5bf012b0254064c9670193339c064c2890193221c53240018462000604b8001800203264ad80c9825e032632080c983ce032603784e6800300f4000c15b000325cc000c23100030854000c205000317ac000c00101930324074c30912c9032622a80c9885a032644780c9870e032607480c981c603262fc80c9812a032606485758d2215d64328462885b255c216c097085b170c216c5f9085b255c216c097085b1764216c455085b0bfc216c32701930074064c9af0193094c064c77901931a44064c96701930254064c76f01d100764ab801d90b20076262801d8aea1712000c03d0003056c000c23100032d94000c205000317ac000cc610003309c000cb950003255c000c941000300fc000c543000304d4000c40100032e2c000c41d00032fe4000c7d700031f3c000cad300031e34000c9730003371c000c0970003139c000c47b000311e4000c9f70003212c000c3f700031c14000c431000310ec000c5a50003130c000cbf3000336e4000cc0100031f2c000c7c3000310fc000c7d500031f4c000c7dd00031f6c000ccad00031f7c000c5f3000303a4000c0e300030254000c30900032594000ccb30003000400ec123003b170c00ec5d9003b17e400ecd59003b11c400ec887003b0074064c1b50193141c064c9af019321642e2401d800a007609a801d96ca007601e801d98c200764b3801d99ce00761ec801d8512007631a801d885a00760ae801d96da007600e80c996ae03261e480c98192101a000c03d0003255c000c95300031754000c09500033184000c23100030814000cc2700032e54000c941000300fc000cb65000304d4000c40100032e2c000c41d00032fe4000cbf300031f2c000c7d500031f74000c54300031f5c000c7cf0003025c000c5a500033004000c7c300031f4c000c7db000332b4000c7df00030844000c78d000308cc000c17d0003056c000c973000301fc000cac50003198c000c38700030e24000c62f000306c4000c507000313cc000c6090003259c000c3d9000318d4000c1d5000302bc000c7f1000317e4000cd590003221c000ca9f0003) (ReplayFast.packedGroup 6 0xa4028c03900a3014402ec9af00bb094c02ec37b00bb250c02ec38d00bb2a2c3654051846201460008051804201460148051825e01461e0805192ae014604b805185ea014609180518bae01464a8805180aa01460ae80518392115a01cc0970073255c01cc5d905e900b64d7802d907600b6129802d8e2200b64a4837a805300042e84021804200a6276802991fe171a010c001004300f4010c15b004325cc010c02900432594010c021005b11bc2e8402981be00a643989ae80030004014c03d0053056c014c973005300a4016c09d005b0c24016c965005b21cc4d74029800200a601e802982b600a64b98029928600a6417802986122592010c4e7004311ec2e34001807a00060ad800192e600061188001812e00060008021811a00861fb8021887600860108029840a00a631d802992b600a61808029958e00a6037802992ca00a632185f88043371c010c03d0043056c010c08d004336e4010c43f00431c14010c43b004310c4010c3f900430fdc010c84b00430004010c233004305f4010cb65004325cc010c231004301fc010c21500433184010cac50043025c010c95d00431694010c02100530cb4014c47900531154014cc2700533004014cb950053255c014c95d00532504014c12f005304d4014c8f700530e4c014cb5700532db4014c40300532964014c029005b11c4016c95d005b255c016c0c1005b1a9c016c60d005b17e4016c30912c900a66008029972a00a609a8029880200a65c58029883a00a65f980298f8600a63e980298fb600a6654802991ee00a601f802997ee00a63e480298faa00a63ee8029804a00a63e680298f9e00a665680298fbe00a61d68029812e00a66ac8029958e00a62388029944a00a6032802980ba00a605e8029869200a60ea80298d9e00a609886368043025c010c08d0043212c010c95d00430fe4010c03d0043255c010c5a5004310c4010c0010043056c010c973004308cc010c23100430854010c5f300430084014c9ef0053250c014c73500530c24014c965005300a4016c663005b06c4016c02b005b094c016c37f005b028c016c0f3005b2b0c016c03908e100ae4d7802b90b20d5a014c30900532594014c95d0053175c014c5c300531764014c029005700e4015c471005703cc015c37f0057094c015c9af00572164015c72d05dd00a6184802992ca00a60d8802980ca00a6171802988e200a6254802981e600a642c802988c60dfa010c03d0043255c010c12f00430234010c43b00430fe4010c84b0043056c010c973004308c4010c09700430084014c1b1005306e4014c6630053048c014c5d70053170c014c5d900530574014c95100532a9c44f4021807a00866308021984e008604680218e0a00865ca802192ae00864ae80219282008601f802197ee008604b8021909600861fc80218b4a008660080218f9200863ea80218fba008601280218f9a00863e7802196ca00860978021826a008620080219716008620e802197e600863e180218fa600863ed8021995a00863ef8021907a00866e3802182b600866dc8021887e0086218802187ee00861fa8021800200861858021804200a64a880298bae00a650580298a6600a64688029871200a656180298c6a00a630a802995da00a6281802980a200a60ea802988ba00a6057802981ae00a65ab802985d200a66a5802996da00a6201802994b200a654f80299ab200a618482d28043255c010c12f00430234010c43b00430fd4010c09700430084014c5d70053282c014cac3005318d4014c02d005300ac0ae4021807a0086119802182b600864b9802192ba00862f98021812e00860468021909600861fc802192ae00862d28021980200860978021826a008641e80219b8e00866dc8021887e008621880218e0a00861fb8021800200865ca802196ca00866308021807200860148021824600860a08021927200861c380218c5e00860ea80218d320086057802181ae008656a802185d200866a580218206008601080638b5e018e031807592ce01d61ec8075946201d61898075844201d603a80c392ca030e0e880c3847e030e1ba82a880eb219403ac5f901910086613802192ba00864a08021807e00865fb80218f9200863ea80218fba008601280218f9a00863e78021880200865c58021883a00865f980218f8600863e980218fb6008665680218fbe00861d6802181ba0086010807595da01d61e4807588ba01d6290807596ae01d6547807596da01d63678075880601d61e7807594b201d61f18075995201d63a8807594e201d66ac8075861201d62fc8964805300f4014c23300530004014c08d005310c4014c0970053212c014c95d00530fe4014c95700531694014c15b005325cc014c5f3005300e4014c12f005310ec014c3f700530fd4014c231005301d4014c07f00530394014c029018706d4061c7b3018708ec061c68101872224061c4a901870884061c86501870c244b2402992ce00a61ec80298c6a00a60ea802982ba00a605780298052030e02580c385d2030e08180c38186039e15f82a881cb255c072c09701cb16bc072c06301cb259c072c3d901cb20d4072c63501cb2594072c1d501cb161c072c0d701cb2244072c88901cb12a4072c22101cb2aac072c86501930a441bf406392ae018e0da80638a0e28aa01cc0510073))) (q (ReplayFast.packedGroup 6 0x28e30280a382f2028e3d980a38d96028e0d280a384ba028e2c880a38b1e137a04ec0a3013b02744b940a380ba028e4ab80a392d2028e04680a38b3e028e05180bd811202f637980bd805e02f644480bd91221d1a051c9570147172c051c02f0ea9027602e809d92ae02762cf828681130564044c05b0111025e1858446812b134c04ac057012b13344a8408d80ba023602684ee81072564041c1b3010711f4041c8f50107062c041c1df0d5501fe198807f880a13b203ac30b00eb212c03ac3eb088d019e4b8806788a611f2032c6fb1075018e0008aea80bb2554000c293000100f6200803d945e00f65c5803d883a00f65fc803d97ea00f63e5803d8faa00f63ee803d8a8600f63eb803d8f9e00f6414803d97de00f63e3803d8b3213c2000c971000325a4000c00112dd00e605a8874805b0814118402991be00a632c8220800303e4000402192ae00862e18386803b12a400ec8af02b9000619c8001807a00060ad800192e600061188001842a00066308001958a00064a98001812e0006000801d804200765b2801d805200761a1801d89da007623c801d91fe0076425801d87ea007600e802d80de00b652a802d853600b64ae802d985200b6102802d88b200b60f2802d83c600b65ff802d897a00b65be802d805a00e63c28039807201761e189ae80731e1401cc9570073254c01cc0970073212c01cca550073257401cc45b007301bc01cc6450073115401cc705007325cc01cca030073131c01cc2470073099401cc7b9007303a401cc5f9007326bc01cc4e300732b1c01cc7330073259c01cc56900730c9c1c8402d812e00b6037802d8c8a00b6385802d88aa00b64b9802d92ca00b665a802d878200b6501802d898e00b6123802d9b8e00b64b9802d909600b66dc802d887e00b61e0802d87ea00b622c802d897a00b64ab802d812e00b601c802d80a200b6448802d911200b62cd802d895200b201cc4550073131c01cc70500732e5401cc03f00732fdc01cc7c900731f5401cc7dd0073100401ccb8b0073107401ccbf300731f0c01cc7d300731f6c01cc3ad00730f9401cc0c700730bc401cc40700732d5c01ccb6d00732e1c01cca6100732fbc01cc7bb00731f4401cca59007316cc01cccdf0073009401cc7cd00731f3c01cccad00731f7c01cc38b0073116c01cc9730073025c01cc03900bb06b402ec94300bb356402ec4e300bb019c02ec96700bb339402ec34900bb202c02ec6cf00bb0f3c02ec3e300bb1d4402ec71300bb336c02ec43700bb1fdc02ec3f100bb205c02ecc9b00bb357402ec2c100bb0c5402ec2ef00bb249c02ec74919a900e64ab8039812e00e62ec82f4803b00a400ec479003b115400ec4ed003b00f400ec021003b255c00ec001003b08c400ec215003b056c00ec097003b256c00ec205003b007401cc96500730f0401cc03900bb0bd402ec12300bb175c02ec95100bb015402ec15d00bb072422b403992ae00e64b98039812e00e601c805d80a20176448805d91120eba00ec479003b115400ec343003b25cc00ec785003b26bc00ec957003b257400ec3c3003b216400ec865003b111400ec4c5003b105400ec4e5003b1a9c00ec01d00bb01c40324029807a00a60108029972a00a64ab8029846600a60be802996ca00a6000802982b600a64b98029846200a610a802998c200a6562802992a600a66e38029812e00a6014805d92ca0176659805d8f0a01764d7805d878601764fa805d90b20176432805d9b720176422805d888a01763b6805d887e01761fa805d87ee01761fc805d8e0a017601f805d80ba018e012806397ee018e17780638bf2018e00480639ab2018e1bd80638702018e5638063897a018e04180638802018e16680639716018e14f8063883a018e5f980638f96018e21580638f9e018e031807592b601d6102807592ba01d62628075922a01d63538075803a019617b80e280c70fdc031ca2500c71e34031c46f00c70fe4031c3f500c7025c031c1cb00c71c2c031c06f00c72954031cbff00c704bc031c2f100c706c4031cc2900c71f0c031c63b00c7101c031c7d500c707e4031cb5700c71f74031cb6d00c720ac04a4029807a00a6010802992ae00a6000802982b600a64b98029846200a604b802992a600a61e080298052018e3c28063935e018e4fa806390b2018e43280638ba2018e213806387ea018e1fc806380ba018e17780638bf2018e004806386f6018e2718063958e018e137806392ce018e1ee80638722018e1ef806386e2018e0318065876201960a68065834e0572031c42700c712cc031c1c90b2501764ab805d8b860176332805d92b60176102805d84422572014c00100531744014c00100530f04014c03d0053056c014c231005300a402ec20500bb256c02eca0300bb025c02ec95700bb085402ec84b00bb0fd402ec3f700bb0fe402ec46f00bb01bc02eca5500bb06c402ec64300bb191402ec05d00c7176417a405d878201764b9805d8b36017602e80639286018e31c80638d02018e421806392ce018e12980638b5a018e1238063901e018e404806380b6090202ec3c100bb255c02ecac700bb18ec02ec1f900bb06bc02ec4e500bb01c402ec4a501c501464d780518d960146129805192860dea014c03d0053255c014c0010053056c014c9730053025c014c95d0053) (q (ReplayFast.packedGroup 6 0x42622c810992a204262238109954a04264228109821209be4e0826f92d209be176826f928609be4f7826f830e09be08a826f836e09be04c826f8a4a09be1c1826f84a61452063c95d018f25bc063c0ed018f197c063c84b018f106c063c973018f255c063c0c704df103c137c84504df2a94137c9f504df25a4137c9ef04df08b4137c8ff04df139c137c05104df18bc137c38904df0954137c10904df1164137c22b04df2a54137c15b04df2544137c2ed04df259c137c2e704df061c137c26f0401103e185840f92ae103e4b7840f81da103e32f840f9096103e195840f845a103e184840f88e2103e4b2840f80b6103e25d840f8712103e08d840f81c22542063c96f018f03b4063c84b018f031c207c30b081f211c207c309081f103c212c953084b20e4212c965084b0edc268440f8616103e195840f85fe103e116840f8612103e238840f89ce103e4b2840f8312103e22c840f8976103e2078425937a2542063c973018f03b4063c65d018f212c063c447018f0fac063c22d018f242c063c969018f2514063c9ef018f0d94063c237018f0854063c9a9018d106e4ae841b850e255a12cc89304b3096428a420d92b208360d9820d88ca08364c8820d83c62542031c12f12a100f6031803c80bb018c02ec20d00b90e561ca805c800300042be426d800209b6136805c8757018c1d54407894a01720a1c0010285101600084f685af0b5c02e423d847a01721f9c73d00b90f7e3c5805c813f027c02e401580c600521eec00102850f4e441805c87a315a402e43c98baa0172143c28700b90eee143805c8767018c1d9c49f00b90ec627e805c872717dc02e4391800212d20c6c18d00b90e36381805c843b087402e438780c616621bfc06312d90de60318ace86df018c1b74375959201721b9c063147d0dc6568805c8693018c547434380c60dca1a0c06308b90ce60318740865f285c02e432d942a0172193c00110fd0c5e00089f8861b00044df43018002142217bc00113450b8e00089a485a71cdc02e42cd903a0172160c0010bb50afe4cf805c856b1cbc02e40a5814a0172159c94b00b90a7e197805c852b258402e429380022422148c0010af90a2e2b0805c8237046c02e426f8ab2017212ac8d100b9090e2c4805c8483000443c423b900e017208fc063023d08be0318316843f018c1e8420380c6106a0fcc06306f107ae031861a83cb00043d541e38b9a01720efc6db00b907563c8805c83a3178402e41cb8002168a0e1c59100b906f62c7805c81ab035402e41b98002143a0d6c4f900b90696279805c833f1fa402e41778002160a0b7c4db00b905b6000857e82d71f8c02e416993ae01720adc50700b9052e3f2805c82831f8402e41318fce0172097c4ff00b904b62ce805c824b165c02e411d8b420172089c57900b904362cf805c820b156c02e41038aa6017207cc56f00b903ce2b9805c81d315c402e40e78abe0172072c55700b9038e00084de81bf00042be40dd8776256206bc95301af136415a40c9861a20e2063c54b018f01d434540c380022332060c22f00b902ee02e80bb8c06259a053c05d014f255c053c5070711028e53080a387a6028e5cb80a392821b3a042c08501472564051c08f12dd0276000809d852a152a042c971010b02144b7408d82120bb2042c085011b048c046c08d013b087c3aa408d80ba0236042808d82460236053808d92ce02360d3808d89de02362cf808d8dee023610a808d83620236468808d8c5e02364a8808d8d26023608e808d82260236046809d91a6027643680cc811b05ac4ae408580ba02164ab808589de02162cf80858dee021610a8085811a021604e808585ea021633080859566021615980858bb202164a88085932a02164b2808584060216337808592b602162d58085909602160f5808592d202162c38085954e021612a80858aee02164b9808587e602160428468813b017404ec001013b255c04ec4ef013b167c04ec6f7013b023404ec09d01472344051c9510147030c051c0a3017702ec060c5a30183160c060c4df018303044b340c392ae030e4b480c3940a030e3d980c38112030e2e580c390ce049205dc0010177017405dc59f0177255c05dc6f7017702ec061c0bd0187028c061c5a30187137c061c967018713e4061c341018502ee02e80bb8b3e02ee0e180bb8176031e04b854a81830174060c347018306c4060c2150183167c060c0c901830b14060c66f018314d4060c95b0183076c060c4a50183049c060c14b018313b4060c08901830f6445540a380ba028e2cf80a392ae028e05e80a391a2028e4a880a38146030637b80c189de030604680c1837a030606080c789f2031e28380c792ce031e06180c78682031e06380c98992032626589ce818f0174063c1b1018f0854063c59f018f20e4063c2c5018f0a2c063c66f018f14d4063c95b018f076c063c4a5018f049c063c14b018f1ee4063c089018f220c063c1771155030e16b805c81830004060c05d01830854060c957018315f4060c38901831394060c1e9018317dc060c2b301831764060c24301830fcc060c6050e3102f602e80bd800202f64ab80bd89e602f60cf84de813b255c04ec0a3013b02744ae40a380ba028e00080a38b3e028e37b80a3811a028e35a80a38d66028e48e80a3812e028e41c80a38a96) (ReplayFast.packedGroup 6 0x29633d80a592ce02960ad80de80eb257403ac0e70d7d00be076802f80ea00be4ab802f888200be01780a5842a02964a980a5817e029605280ad87d602b632e80ad8cbe02b64b880ad845a02b648580ad88f602b631780ad92d202b620b80ad890e02b63cd80ad845202b613080ad92e602b612880ad85be02b644880ad80f202b610280ad92ba02b61d780ad8a0202b646181d480f3256c03cc2d30d1500be4ab802f817e00be097802f92a200be0ad802f92ce00be052802f81da00be0178079861601e60568079908e01e61848079886a01e641c8079856a01e64b2807989ba01e608b807982ba01e603c8970805f255c017c02f01c302fc070c15b01c3259c070c12f01c32544070c2e701c30294070c0ed01c301d4070c84b01c327d4070c97101c3276c070c22d01c30f6c070c3d901c311ec070c23701c31ecc070c25301c32114070c12f01c32544070c13f01c30bb4070c11501c304bc070c95101c32a34070c15301c30e0c070c0e10a4902fe32f8388814b197c052c389014b212c052c0a5017f0bfc22340a592e202964ab80a582b602964b380a59096029607680a580ea02964ed80a592d202964e980a5845a029623d80a587b202961ed80a5825e02964a880a580e2029651c80a58cba029632f80a5814a02fe4b280bf8f6a02fe31780bf8f6602fe36580bf8ee602fe12880bf82b602fe4b380bf825e02fe4a880bf85ce02fe4b880bf845a02fe0d680bf817e031e09780c792a2031e41c80c789ba031e08d80e0817f0ba405fc953017f20e405fc993017f0cac05fc4cb017f25cc05fc95d017f235c05fc1c3017f1b4c28040a592ce029617380a58612029616180a5847e029622680a5814a02fe1da80be814b259c052c32901e9027633d897080eb255c03ac075013b257c04ec02f12dd01d64b8807592ae01d615a8075813a01d60ad807592ce01d64e98075909601d60668075825e01d64a88075821201d60528075818e01d607680758cba01d632f8075938201d61ed807587b201d64b48075928601d64f7807580ea04860bb81218a02048620f812184f6048610a81218da604864ad81218fd604860908179861605e6552817993ea05e617681798a2a05e60c08179822a05e61298179836e05e61c1817981e224ea090c95b024325bc090c15b0243259c090c12f02432544090c2e70243254c090c24d0243152c090c41302431b0c090c2ed02430604090c12703b501d60848075813a01d64b4807593de01d60ad807592ce01d64e98075909601d60668075835a01d60528075818e01d607680758cba01d632f8075820601d609080758d5601d603a817984de05e61268179891205e60bc8840831b27d40284179820605e64b4817992de05e607681798a9605e641c8179831a05e60bc825b9186096e46b825b898a096e12d82798d6e09e64d7827992ca09e618489f4849b25a4126c84b049b0f84126ca39049909be4b4826f909609be1f5826f93fa09be1f0824d8a96093641c824d8a2a09364b2824d82f21e9203ac84b00eb0c2c03ac27900eb01d4126c447049b0754126c489049b0a1442041218d2a18ba04ec0c7013b03b404ec65f013b038c04ec09d02431a54317409d813a04861f581219096048607681218212048606f812184f60486063812181c604860738121868e048627381218242093633d824d831a09362638968813b212c04ec0ed013b25bc04ec109013b037c04ec27b013b11dc04ec0c7013b038c04ec0e7013b0d1c04ec4e7013b048404ec155013b19ec04ec447013b112404ec30b013b093404ec215013b03b404ec0e3013b037c04ec27b013b0274137c18d04df131c4b4424d861609363d7893c82431224090c44702430c2c090c7af00d904264b781098cbe0426425810992e604264ab8109821204862048121881604861c4803180e200c60ad8031825e00c64b3803192a200c60668031889e00c62288031927600c6018812185da0486058812185ce0ba2018c951006324ec018c12100630f6c018c24d00631d2c018410992ae04264b9810992de042607681098cbe04264258109888e04261f081098616042615a8109821209be4a8826f80b609be08b826f871209be0ad826f92ce09be4e0826f81c20cea084c96502130c2c084c0ed097502964ab80a5881e0296052810992de04264258109908a04260768109818e0426116810989ce04260f38109811e04260ab8236814b25bc052c9f5014b212c052c845014b03b4052c287014b25cc052c0c7014b197c052c0a502131744084c96902132594084c32b021308b4084c4e70213079c084c459021308dc084c8ab021312dc084c62f021326bc084c38902130954084c1470213254c084c2bb02131824084c77302132544084c2d3099d031e4b780c781da031e42580c792ba031e08480c7818e09be0bb826f839609be071826f868e09be23b826f92ce09be273826f857209be1f9826f87b209be1ed826f92e609be4b4826f92a209be4a1826f85ce09be137841b954a106e4fa841b888e106e176841b830e106e08a841b836e106e04c841b8a4a106e1c1841b84a626ba137c40f12b904264ae8109881e04264ae810992ae04264fa810990960426076810984f60426187810984c604261338109850e04260a18109818604264b9810992ce0426066810993b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fe4b8813f827e05ce4af8173842605ce2068173815605ce2388173888a05ce22b81738efe05ce0a3817387ee05ce1d381738c9e05ce3318173892e05ce2e181738aee05ce0b9831990920c661298a82849f25c4127c335049f2194127c5d9049f20ec127c2c9049f223c127421b8bae086e2e1821b8032086e33f821b823e086e412821a833722ac0cdc19b0633177c23842e38fbe0b8e41582e3866e32aa156c2ad0561008e1e080239966008e673802392ce008e2d980238aa2008e30e80238dd2008e39c8023851e008e25b80239932008e011816085bf018c07142dd852a0b761d682dd953e0b761a2815e856f256415bc255056f254415bc2d7056f0b7415bc0bf056f25a415bc837056f03ec15bc4a9056f0ad415bc891056f225c15bc95b056f126415bc69f056f0d9c15bc2bb00810ad625482b58b860ad644886de854710441b040918f8602463e3809197fe02465f88091826a024213cca9d12a5093e151824f849e23520b1c35b02c7148c0de404192ca01061e087f4804f058c013c2a9004f021c013c951004f00d4013c041004f25d4013c00d004f009c13cc8ab02b90926124870e84df255c137c15b07710986021895e84bb1f4c12ec42104bb30a412ec7bb04bb05ac5f740d395aa034e56980d38516034e069895c84b719d4423413b969e04ee5a6813b825604ea11ec3c3047b218411ec965047b25bc11ec30910890466425811987f20e8a075c0eb023108be320822f805e19b210dca770f79023e21c808f87da023a0fbcd4d03ef0d346a541ab86b206ae24e897282f324ec0d5416b8caa028a0b2c71302f104861f181218a42024204ac2f10691023e18a825a8087010c047c969011f253c047c08512a5010e021808f9096023e4a9808f8cea023e042808f92d2023e4a2808f92e6023e047809585c60256071809584f6025614c80958726025603680958f5e02564ea8095934e2592047c953011f0214047c969011f371c047cdb9011f2514047c74f011f2154047c973011f0d64047c08f012b255c04ac971012b283404ac96f012b366404ac675012b2b1404acd59012b010c04ac84b012b097404acbe5012b009404ac255012b2e5404ac15b012b259c04acce7012b185c04ac06d012b101c04ac70b012b0aec04ac3e5012b0d0404ac52d012b28bc04acbf7012b059404acb65012b048404ac123012b0adc04ac5c3012b196404ac625012b19fc04acb7f012b2a4c04ac825012b2e2c04ac47f012b107404ac3db012b2fcc04ac4bd012b1f2c04acb57012b10ac04acb6d012b2e1c04aca61012b2fbc04ac7c7012b108c04ac00b012b05ac04ac28b012b1ac404ac63f012b0e1c04ac04d012b1da404ac58b012b108404ac089012b32cc04acc27012b1ab404ac31d012b22ac04ac82b012b1f4404ac395012b006c04ac31b012b02540fbc21f03ef0eb40fbcbff03ef0c640fbc38b03ef08bc53d416b92a605ae042816b92d205ae4a2816b92e605ae021816b909605ae4ab816b82b605ae4b3816b8b162572090c9710243023c090c25d0243255c090c62f02431d54090cac1024319bc090c1210de905962e581658b52059626c816590e604f6339860682432574090c9730243114c090cacd024304f4090c1210b15010e021896e82bf07e40afcb9502bf255c0afc65502bf29840afcbef02bf1eec0afc7d102bf29640afcca902bf29c40afc75102bf0f8c0afc3cf02bf1b3c0afc20302bf18043b64043808625c2048c34914a1010e09f804392d2010e4a280438122010e12e804392ae010e047804384aa010e4a880438cce010e1d0804382d6010e4b380438362010e4b98043827e010e4a980438cea010e15d80438086057e4ad815f80da057e206815f8d82057e1fb815f8ba6057e055803880870cd4021c8370087048c021c97300871e4c021c66f00872574021c6f50087114c021cacd00870134021c2c7008704f4021c58b00870f64021c3db008708c4021c1ff008716d4021c4ab00870bb4021c0ff0087010c0afc16102bf057c0b2c16503ef012c0fbc42f03ef265c230416b92ae05ae047816b84ba05ae048816b92d205ae333816b82b605ae0fb816b827e05ae4a2816b92e605ae4a9816b8cea05ae15d816b85c605ae0cf816b82d6086e2b5821b8d3e086e1d485d283ef04fc0fbc94503ef25cc0fbc21b03ef0e7c0fbc6750de902464b2809192de02461e0809192ae0246047809184aa02464a8809180aa024612e809192a6024633a8091906e02461d1809192d202463338091824602462ec809182b202464b880918362024602680918f2e024604881f7861207de20381f7934e07de1c781f7847a07de31581f787ee07de1fa81f792ce07de4ae81f7860207da047c959011f023c4b7425d811e25ba12dc3fd0a2d09464ab825189ce09462568880849b0974486422985e208a61a482298d9e08a61e7822987c608a61c582298ea208a6389822994e208a666d8229886e08a644382298032047a0bcccd502f3249c0bcc31502f335740bcc51702f320940bcc85502f3207c0bcca7f02f30d643f9413f810a254a090c95d02430fd4090c66902432a544db4109867e13ea07ac97301eb0d3c50840ed82b613a2070c9af12d102fe22a8970805300a44ae40ad96da02b6554803c805f00bc4b740a592e2029642580a593a6) (ReplayFast.packedGroup 6 0x5fc0ccc9710333276c0ccc32b03330f640ccc3db0333289c49d40c5804603164ad80c592de03164b980c5869a03164ae80c592ae031601580c581f603164a980c592d2031601780c592e2031611680c5873a03160cc80c586c2031612a80c592a2031602080c58792031608d80c5818a071e36881c7838e09b6317826d8cb609b6352826d818209b64ed826d80f609b602d826d87b209b61ed826d899609b631a826d838609b60ae826d8ee6083e1e180e0838f255c0e3c693038f02240e3c6250cd903164b780c586c203164ab80c592e603161a680c592d2031612a80c592a2031602080c592a6031601580c581f6031615d80c592ba031601780c592e2031611680c5873a031611580c58792031605e80c5871e031604480c58c4a031633680c5818a071e10781c78996071e29a81c780f6071e2ae81c78616071e0a38442818b071c062c52f018b0314263420f92ae083e304820f92d2083e136820f9062083e35b820f8ee60d5a044c95701131854044c953011325a4044c3c90113037c044c0e301130e24044c10301130e4c044c4a90113132c35b402392ae008e4b9802392b6008e4a9802392d2008e4b7802386c2008e1a6802384aa008e4a880238082008e1e480238056008e07d80238086008e11b802386ca008e10a802392ba008e0cc802392e2008e4ec8023845a008e1ce8023871e008e011808981c602261c4808982060226060808980f60226265825e804725bc011c0430047256c011c36500472574011c957004725cc011c34d004725a4011c23700470854011c02b004703ec011c953004725c4011c22d00470e74011c38f00471824011cc610047309c011cc0100472e54011c13500472b14011c36100470954011c95100470b9c011c29f00470d04011c50d00472504011cb8b00471074011cb5700470664011cb6500472db4011cb8700472984011cbf500471f0c011c7d300471f6c011ca2f0047150c011c7cd00471f3c011cbf900471f24011c7d500471f74011c2e300470104011c021004717e4011cd5900470a2c011c20f00470f24011c11b004702f4011c1ed00473664011c0ff004703dc011c81f0047056c011c395004703cc011c185004706dc011c08900470264011c3c300470ef4011c88700470384011c773004721dc011c2f100470d24011c6cf00470f3c011cbf100471eec011c7d100472964011c023074320941d0cdc7074321546dc439d817e139a1cac957072b05dc1cac02f072b010c1cac365072b25741cac38f072b18941cac6990cd90e3e317838f8cb61aaa1b0c97306b700ac1adc0fb06b7255c1adc96706b725a41adc15b06b7037c1adc1cb06b70e241adc4e506b70e4c1adc35b06c31de41b0c2c906c303841b0c4a906c31cac50d435b869a0d6e4b2876880570d34015c96f0057255c015c043005708c4015c8bd00570854015c95d005725c4015c02b06b7259c1adc15b06b726ec1adc87b06b712a41adc2c906b725943b442c992d20b263bc82c990b20382015c9570057010c015c96900570954015c951005722f4015c95d00570084015c11b005725c4015c9db00570cd4015c0cd00570104015c3d900570f6c015c0bf005717e4015c2c9005727bc015c6a100570604015c1b700570264015c6910057094c015c0e1005700ac1adc85906b721941adc65b11bd0b2602182c992d20b2645e82c992ba0b2601082c984aa0b264a882c980820b262fc82c992e20b2619a82c9954e0b26164835b8d220d6e35080b1813202c20ccc02f03310d364b7834d87f225c21a5c95b06970e741a5c5bd12ed0d165c5841c867f0fac223433781720df20dec973037b25a40dec943037b36e40decdc7037b356432b419992e206664ab81998b9606664ae819992d20666053819992ce0666111819993be06660cc81bd8c5e06f61c481bd864606f612a81bd8c1206f630a81bd92a206f642d81bd92de06f617381bd888e06f61f581bd845e06f633681bd92b606f634c81bd8d2606f634d81bd8efe06f64b981bd898e06f607081bd84a606f640881bd849a06f61bd81bd870606f607d81bd930606f640281bd82ee06f60de833784ee25ea12dc29901c5023e3c7808e844703f44b7419992ae066625685b8827b00bc33640fd861203f64b280fd81fa04f6439896881fb255c07ec25b01fb211c07ec0fd027b03ec11940fd84b603f64af80fd92a603f60ab80fd844603f62e580fd861603f609480fd8c0e03f60cc80fd908e03f607e813d92b604f6096813d824a04f64b8813d823204f609e833788520cde224833792ba0cde1f58337814e0cde4b3833792e60cde4e58337819a0cde317833781c20cde05f8337849a235a09ec309027b259409ec969027b21cc09ec25b027b257c09ec847027b03ec09ec30b027b088c09ec129027b00b409ec95b027b255c07ec5cb01fb04f407e432990460ca640c80de863b103418ec213063b0f0c18ec3c1063b259418ec34b063b0c6418ec967063b25a418ec31d0653117c194c43b13250c761e1831d84260c76206831d81c20c760558970863325a418cc9570633056c18cc77906330e2418cc1e90633038418cc5150633176450e404f80d6013e02781dc80d701ac18cc053006505ce4ac817387f205ce08b817382e205ce483817385fe05ce0c0898e80832594020c3090081)) (q (ReplayFast.packedGroup 6 0x2304018c23100631604018c95b00632574018c26d00631904018c22f00630b44018c5d9006300c4032c30b00cb0c2401cc03900cb097c032c4c500cb14c416c403989ca00e607c86ac806325a4018c043006303ec018c58100632574018c11d006300c401cc44d00730f0c01cc3c10073145401cc96500731e144b8403192ae00c61f58031892200c64428031897e00c61be803192ce00c6129803182b600c643d8031826e1392015c9690057255c015c02b006308b44b8402b804600ae4b7802b805600c6206803192b600c64ab8031807200c64ae8031845e00c63208031806201964b3806582b601960e58065861a019643d806589ca019634a80658f3212a2018c9570063008c018c96f006300ac018c40d0063256c018c03900632574018c22f0063175c018c9510063102c018c40900630104018c971006300c4032c08909c900e601180398776255a015c9570057008c015c3bb005700ac01cc25512a100ae4ab802b92de00ae04b802b92ba00ae011802b822e00ae015803992ce00e60ad8039839600e606f8039861a00e64b8803988f600e64c9803981ce00e60cf8039862200e622780398f5e00e649d803992b600e60db8039842600e60c18039927a0b3a015c0970057152c015c957005725bc015c04100570f24015c2e70057025c015c95d005700ac01cc0230073010c01cc02f007300e4032c26d00cb1904032c22f00cb20e4032c53700cb1764032c0b100cb019404ec609013b1b2404ec4e5013b1ab404ec2f9013b03cc04ec1d5013b17bc04ec7a1013b1c94063406592ae01964ae806587920196017806584da019611780658bb20196058806580ca02763b9809d813a05fe42c8514813b255c04ec95d013b0f2404ec02f013b09b404ec22f013b176404ec0b1013b14dc04ec4c5013b031c04ec177013b027448240c792ae031e2ec80c7898a031e01780c783aa031e27280c781e6031e28a80c78e561e82058c0b1018f0bbc063c88b018f223403240b1912602c644a80658a62019616980658386038a01cc95b00731d9401cc213007325c401cc0ab007300e4032c51300cb075c032c1470a0900ae011802b92de00ae4ab802b805e00ae4b4802b92e200ae4ef802b92a600ae058802b92b600ae206802b842600ae015806581f6019612a806592a20196063806592ba0196010806580da01961ad8065812e0196020806585ce01965538065800e019643280658a9601962ec806580ca05fe127817f907605fe1ec817f8e02293a063c957018f25c4063c9df018f008c063c0b1018f256c063c02b018f03ec1dd40b18162031e07d80c792ae031e4b880c793be031e01180c78776031e4ab80c792e2031e05880c781f6031e11680c793be031e4ae80c78d9a031e1ce80c7838e031e1c780c78112031e4b28768816325bc058c9710163277c058c0230163010c058c23101631604058c48f01631254058c95d0163111c058c30901632594058c0cd01630944058c2c912cd008e01180b192de02c64ab80b1805e02c64b880b193be02c605880c78616031e18480c792ca031e4a980c78332031e07d80c786da031e24980c78576031e52380c78a6e031e4a880c7843a031e08b80c7853e031e2ec80c789da031e1ed80c7818e05fe4b7817f92ae05fe071817f861205fe4b2817f85fe05fe182817f89ca05fe044817f835e05fe4ae817f82fe0d36195834d83a20d3656b8200818f255c063c973018f25bc063c971018f277c063c0b1018f0c24063c965018f008c063c199018f03ec063c36d018f0c2c063c0c7069b11c41a6c32b069b25741a6c6cd038d0a7e4b7829f81620a7e011829f86120a7e4b2829f86160a7e4a9829f83320a7e07d829f948e0a7e4a8829f822e0a7e17f829f805e0a7e4b8829f93be0a7e117829f8cda0a7e4ae829f83620a7e0db829f865624ea0ccc9570333008c0ccc96f033302c40ccc2ff033325c40ccc9df033308c40ccc215033309540ccc11b033325440ccc199053f12b414fc17f038d09b6321826d8b8619b20e3c95d038f19040e3c22f038f0e740e3c6250d5506664ab819992d206664b7819992e606664b8819993be066612a819992a2066608d81998462066610a8199805606660118199816206664a98199861206664b281998792066617f8199861606661c4819989ca066632d81998bb206660bf819992ba066626281998112066616c8199824a0666298825e82ff128c0bfc32b137902c64b980b192e202c64ef80b1816205fe0bf819992ca1da20bfc96902ff1e140bfc0e102ff0f0c38640b192e202c64ef80b181f602c6058817f857605fe4b287688163255c058c973016325a4058c971016325bc058c0fb016308b4058c9530163277c058c023016314dc058c52b016314c4058c52701630f74058c96701630954058c0bd01632544058c04101630b9c058c3c9016320c4058c6330163250c058c9db01630334058c70d0163111c058c3d901630f0c058c8ab01630384058c25301630e0c058c0b10a4903160ad80c592ce03164b980c592d2031620380c581c2031612980c58ee603161c180c585a6031606680c58ff6031636b80c5817e131a011c9730047256c011c02b00470d34011c95700470d84011c11b00470954011c9510047008c062c22b018b03140bfc17f033306dc0ccc95b0333) (q (ReplayFast.packedGroup 6 0x44e342811387d6115a059c0450167039c059c141016702cc4a941078b8613d2022c04512dd03ae12d80de80b3137402cc05912c902ce08e8176808b2574022c04501670754059c04312bd01160b7804592ce0116022804792e2011e19a804787b62292022c261008b2574022c971008b03ac022c459008b00b4022c023008b044c022c453008b371c022c973008b25a4022cdb9008b10fc022c943008b3564022c255008b2e54022c17b008b04d4022cbe5008b0134022c8bd008b03dc022c049008b03ec022cc61008b30a4022c17f008b1a84022c107008b006c022c933008b0aac022c2fd008b1e34022c341008b1434022ca2f008b2fdc022cb8b008b1074022cbf3008b1f2c022c7d5008b1f74022cb57008b1484022c13d008b2e1c022ca61008b2fbc022c7c7008b1f4c022c7db008b0eb4022c025008b1f5c022c7cf008b0b8c022cac5008b05bc022c273008b0994022c1ab008b0e1c022c7d1008b2964022cca9008b29c4022c739008b1d44022c045008f011c059c0b3043d05fe0b7817f92ce05fe4a8817f808205fe016817f804605fe5f2817f85fa05fe3c6817f868205fe09a817f8a1a05fe5ca817f945e05fe5fb817f96ae05fe562817f985205fe673817f84e605fe132817f835605fe002817f909605fe1fb817f823205fe47b817f96ca05fe178817f96da05fe1b9817f971a05fe2ca817f94c205fe5f9817f97de05fe3e5817f8f8e05fe3ea817f8fa605fe3ee817f8fb605fe19c817f980205fe0bf8666822700b4089c2610227008c089cbe502272574089c971022705bc089c967022703ac089c453022725cc089c9530227044c14dcb9505370bf414dc78d05370d0414dc4590537276c14dc3db053704ec14dc50d053728bc14dcbf705372d5c14dc2550537254414dc9690537013414dc8bd053703ec14dc0bd05372b1414dc0f70537012414dcdc70537318414dcc290537339c14dc2730537099414dc1ab053705ec14dc2d70537010414dc8910537222414dc8990537226c14dc39b05370f2414dc4a9053721dc14dc2f1053704f414dcb8d0537165414dcbf305371f2c14dc7d505371f7414dc24f0537300414dc29b053f1f0c14fc7d3053f1f6c14fc29f05572d94155c157055703f4221429b8536152214fc973053f261414fcd59053f36e414fc339087d093e4a9824f85a60aea089c0230227259c089c84b02270fd4089c46f02270b5c089c96902272244089c88902270e6c089c4a90227101c089c6630227093c089c29b0b3503ae13080eb92ba03ae02680eb917a03ae07d80eb805a03ae08980eb8bae03ae4a880eb92e203ae0b780eb92ce03ae4ae80eb819a03ae1fa80eb87ee03ae10280eb800a03ae19a80eb808203ae23c80eb87b203ae31a80eb82e603ae075829980de05fe33b82ba82e706440b9c18f02e70ba40b9c47102e722ac43740eb81d6076a089c971022705bc089c96702270334089c3f90227212c41b402d92e200b64b7802d92b200b6021802d92be00b60b7802d92ce00b6002802d87f200b6016811392ba044e07381138532044e48b811380c6044e0c28113842a044e4e58113855a044e4a8811385ce044e0c1811382e60ba2031c95700c7044c031417392de05ce20a817392b205ce016817392ba05ce021817392be05ce0b7817392ce05ce0028173846205ce07d8173855a05ce4a8817382fe05ce1ec8172853300b414cc95d053325bc14cc95905330fe414cc0430533001414cc9730533230414cc0fb05330ab414cc95105330a6414fc93b053f119414fc731053f256414fc02d053f257414fc96f053f010c14fc973053f230414fc0fb053f0ab414fc951053f05bc14fc2e712cd0a664ac829980860a664af829992e60a66109829992de0a662068299805a0a664ae829981ce0a661fc829982de0a664b38299853e0a6614c82ab90e20aae1ed82ab82260aae17f82ab869e0aae0c082ab889a0aae15588f0853f25cc14fc02d053f257414fc043053f230414fc0fb053f099414fc26905250a661a388fe82ff09940bfc26902ff0b0447f402d92de00b6021802d92be00b64ab802d82fe00b6016829992a20a6607d8299825e0a6614f82998532037a14fc959053f255c14fc043053f257c14fc96f053f0fe414fc619053f1dd414fc02d053f03ec14f41ff8f4e07fa031c95900c71194031c1b300c72644031c06302d9044e4ab811392b2044e23281138366044e0918113853e044e0898388855b255c156c0e708090a7e4c882de83ab010c0eac205046d05be021816f92be05be134816f84e605be0b781d592ae07560ad81d583aa0a7e4ae829f82860a7e07d802c83ab039c0b641c784ca071e13481c781f60a4a09bc0e7026d070e13281c384d20a4a0dbc96f036f0fe43f5417982f225620ccc235033303ec06f417f92b205fe1fc8564827b2dbc09ec135069104de0ad813784d204de139813782de05b2086c3f912dd031e2fc8968813b03ec04ec10d046502263208089827a26e2032c043046d00c65f38031805e2f92015c3ad0057010c015cc6100572e54015c95700572144015ca59005732a4015c5b300570ab4015ca7100571db402e402392de008e011802b87f225c2011c9530047008c015c96f0057255c015c043005700bc015c02b006303ec018c125006304b4018c9cb0063) (ReplayFast.packedGroup 6 0x32a4042ccdb010b3374042c43d133101364a9804d809a0216022808592e6021648b808592de02166dc80858016021607d808581ce0216016808581d602160ea8085883e021604280959b8e02566008095887e025620380958016025607d8095808a0256016809592e20256021809598c20256613809584d20256132809584e602561c88095804602565f28095804a02563e680958f9e025656280958526025614b8095999e02560758095835a02560d280959ab202564b78095928202560b7809599ce025617e80958f1a02561a080958356025609a80958a1a02565ab8095972a025637e8095971602565fb8095883a02563e4809597e602563ea80958f8602563ee80958fa6025617180958fb602564278095875a02562a8809599ba025652c80959016025620180958eba02565b68095827a02566ae809596ca025617880959042025608c8095955e025655880958fee02564d380958a5e025666c8095996624fa026c969009b066c026c141009b013404acc61012b002c04ac049012b011404ac973012b245c04acdb9012b03ec04ac0e7012b00b404ac16f012b339c04ac2fd012b09cc04ac265012b06ac04ac943012b27bc04acd59012b25c404acdc7012b03dc04ac1c7012b008c04ac297012b101404ac0eb012b05fc04ac135012b05ec04ac1a5012b10fc04ac1c3012b32cc04ac0b3012b2d9404a40b392de02ce0ab80b3823202ce1118442812b2f9404ac941012b1e3404ac341012b143404ac6fd012b2fdc04ac025012b2e5404acb8b012b107404acbf3012b1f2c04ac42b012b1f3c04acb57012b333c04ac953012b0f2404acac5012b2db404acb87012b298404acbef012b1f1c04ac387012b108c04ac421012b1f7404ac7db012b0b8c04ac3ad012b154404ac84f012b337404aca59012b202c04ac75d012b357404ac821012b1fdc04accd9012b330404acca7012b326c04acc99012b1c6c04ac715012b02cc04ac5d9012b18bc04acac1012b182404acc01012b21dc04ac09510a1070e03881c392a2070e4b381c3866a070e4b781c38586070e18481c38ed2070e02a81c383be070e11f81c38706070e25981c38232070e1ec81c39462009a0cdc96f0337002c0cdc0fb0337101c075414192de050600581418282066e07d819b880e03aa0a0c969028300b40a0c00b028303ec0a0c9730283008c0a0cbe5028300940a0c0450283071c0a0c2970283333c0a0cdc7028305040cdcd5903372b140cdc953033701340cdcc61033736e40cdc941033705bc0cdcce703370bf40cdc78d03370d040cdc273033709940cdc1ab0337066c0e1c5d9038721940e1c3c903872b040e1c0bd038718bc0e1c13503872e540e1cc01038718240e1c50d03872d5c0e1c43f03870e5c0e1c03f03872e2c0e1c87703872fdc0e1c41d03870bc40e1c7c903872fcc0e1c13d038710ac0e1c7c303872e1c0e1c7cf0387108c0e1ca6103871f740e1cbef03870b8c0e1c7bb038710840e1c7db038715440e1ca590387100c0e1c69d0ea9066e022819b92e6066e016819b954e05fe2e1817f8c1a18ba059c2ef0167131441f400b801602ce4b280b3816605fe0b7817f92ce05fe4b7817f89c625c2005c96f0017002c0bfccb302ff02cc0bfc16f02ff259c0bfc4e312e1002e005817f8086257a005c00b02ff084c11841138426044e4b7811382de044e4b38113800a044e3bf81138852044e308819a801725a4005c9730017254c005c00b02272514089cc61022700b4089c0b30227008c089cbe502270114089c94102270bf4089c78d02270d04089c13502271434089c6fd02272fdc089c025022725c4089c8bd0227309c089c7d702271f3c089c9170227039c089c41f02273004089c7c902271f54089c7dd02270b8c089cb9502272e2c089c41d02272fcc089c7c302271f4c089c7db022705bc089c96702270cd4089cb57022736e4089cd590227339c089c0e7022725cc089c91702270214089c41f02273004089cdc702272514089cc61022727bc089c3c9022710fc089c11302ff29640bfc40302ff2db40bfcb6502ff088c0bfc87300a1044e139811384ca044e0d581138b66044e0de81138dd2044e6678113999a044e14b81138e9a044e09281c2810b1824042c6d10d4d002e022800b92de002e6dc800b805a002e059800b8046002e5f2800b804a002e6ac800b9282002e17e800b8f1a002e1a0800b84e6002e132800b8356002e002800b810a002e630800b8226002e111800b860a002e5b2800b958a002e47b800b826a002e3c4800b85e2002e5ab800b972a002e37e800b9716002e09e800b8692002e5fb800b883a002e5c3800b8d9e002e051800b97e6002e1e7800b97de002e048800b8f96002e371800b8846002e215800b8842002e005817f8fba05fe3ed817f85c605fe1d6817f82fe09162ec8245958209166008245917a0916201824587c60916613824594b209163a882459952091653882459b8e10fa0bfc04502ff00b40bfc96902ff25cc0bfc26502ff09a40bfc8bd02ff05fc2c3411392e2044e139811384ca044e4b981138166044e0b7811392ce044e25f8113848a044e0428113808a044e48b8113805a044e1348113866a044e1bd811392d2044e12981138226096e45e825b82fe096e43280e082ff22440bfc59b02ff192416641139092)))) (q (q (ReplayFast.packedGroup 6 0x1f6c026c3ad009b1954026ca61009b2fbc026c7bb009b2144026ca59009b16cc026ccdf009b000c026cdb9009b0f24026ccb3009b3664026c359009b0c2c026c0fb009b0ddc026c0ff009b01ec026c2bb009b3564026c4cb009b14dc026c52b009b050c026c967009b339c026c80b009b0a1c026c0cd009b011c026c611009b2574026cc27009b02fc026c4bd009b2504026c04d015f0224057c085015f1904057c25f015f0ce4057c05d015f230c057c6ab015f1c4c057c6cd015f336c057c21b0e9d028e19d896e8137010c04dc95f013725bc04dc3f90137008c04dc11b013706cc04dc5110137014c19d409792ca025e65982b0809b03ec026c959009b2b04026c7af009b1904026c1c7009b03ac026c62500990256097856c810b026c4ac406b898a18aa02fc34700bf12b40cc404d81e6013633d86a4808b056c186403384a600ce3c080339ab200ce5418033815e28ea005c033001703ec005c957001708b4005cdb90017010c005cc6100170134005cc270017002c022cb65008b04d4022c401008b2e54022ca2f008b255c022c95d008b2504022cb8b008b1074022cbf9008b0a2c022c78d008b0d04022cb57008b2db4022cb87008b2984022cbf5008b1f2c022c7d5008b1f74022c04500bf00cc02fc0fb00bf254c02fcac500bf176402fc5c300bf001402fc05f00d72594035ccb300d701ac042c15b010b0c9c042c30d010b0d64042c023010b3564042cdc7010b098c042ca5d010b1c5c042cbe5010b00f4042c7af010b0bc4042ccab010b3004042c349010b0244042ccc5010b100c042c6cf010b0974042c31b010b2964042c3cf010b16cc042cca3010b0f8c042ccdf010b32f4042c751010b336c042c3f1010b10f4042c78f010b0b84042c3ed010b10e4042c855010b0c54042c33d010b1d3c042cd5d010b356c042c44b010b244c18f406b80d60216019808581f60216022805a80d7259c035c05f00d72594035c04d00d72574035c96f00d7255c035c5d700d71764035c5c300d7048c035c06b010b25a4042c40d010b084c042c957010b0194042c147010b0f2c042c587010b2a9c042c6dd010b013c042c577010b02ac042c023010b04fc042c497010b11c41ff406b801601ae091806b92de01ae4b4806b881a01ae109806b92ae01ae2ec806b889201ae0ae806b87ea01ae31a806b801201ae227806b856a161a02fc96f00bf1034470404d92de0136206804d842601364ab804d8bb201362e1804d88a601364b4804d8b9201362c3804d91c22592022c96f008b1034022c033008b084c022c957008b1764022c5c3008b025c022c9df008b0114026c453009b25a4026c5c9009b0c2c026c6f3088901164a98045881a011604b804590960116185804581f601162ec8045800a01164ae8045884e01164b28045818201162fd80458f7201160e5804581c60116325804592ce01163128045856e1a92019c043157d00b62dd802d80d600b6019802d80be075a005c5cb12ad00164ab8005800a002e021895e800b25a4002c04d000b25bc002cdb9000b0114002c00b000b03ec002c941000b00b4002c16f000b339c002c2fd000b1e34002c341000b0014042c265010b09a4042c273010b0e44042c971010b0a4c042c2c1010b3564042c043010b0a5c042c023010b3184042cdc7010b333c042cac5010b2f94042c025010b0254042c84b010b0464042c3f7010b287c042cb65010b23dc042cc01010b04d4042c789010b0bc4042c08501472d5c051c34901472e54051c6fd01472e2c051c13d014707b4051c65501471b3c051c0a301eb2fdc07ac41d01eb0f3c07acbf501eb2fbc07ac7c901eb1b8c07ac3e301eb024407ac42b01eb108407ac85101eb108c07ac7cf01eb1f6c07aca5901eb1f7407ac3ad01eb16cc07acca901eb0b8c07ac38b01eb337407accd901eb202c07ac7f701eb03d4089cc2702271d44089cd9902c903d64b780f587ee03d61fa80f5881a03d610980f582de03d64b380f5800a03d616380f587b203d649480f582e6289a042c00b010b03ec042c045010b00b4042c971010b25bc042c095010b09a4042c265010b008c042c84b010b287c042cdc7010b0b04042c04d010b1034042c213010b36e4042c005010b1d3c042c855010b021407ac0f50227067449440958016025607d809592a602564b78095809a02562068095842602560b7809592ce0256002809587c202563088095888e0256224809592ca02562388095877a025608980958c6a025645580958576025629c8095832a0772042cc27010b00b4042c269010b002c042c0fb010b0114042c265010b09cc042c391010b008c042cbe5010b0094042cac5010b0a4c042c297010b333c042c971010b010c042cc61010b3564042c96f010b0134042c40d010b2504042c16f010b339c042c2fd010b1e34042c341010b06ac042c005010b212c042c119010b0fdc042ca1f010b2d94042c8f7010b3004042c135010b2384042c789010b0bc4042c7cd010b2d5c042c349010b2e54042ccb3010b1bf4042cb8b010b04f4042c7cf010b1954042c6cf010b028c042c403010b2fdc042c41d010b0f3c042cbf5010b2fbc042ca59010b1f24042c6e3010b0f8c042c091010b1f54042c421010b1d44042c7dd010b1f6c042c713010b0b8c042c1fd010b0eb4042c5b3010b) (q (ReplayFast.packedGroup 6 0x250c36541a984ce06a61e381a9918e06a623381a992d206a613981a984ce06a607081a98bf206a63bc87ec808305dc020c1b90083056c020c967008306a4020c0c300832544020c96f00830aec020425b8b961d520ebc28703af03ec0eb424592ce091619a85b0843b050410ecc27043b04d410ec005043b250410ec28b043b2e5410ecca9043b0eb410ec969043b2d9410ec021043b17e410ec0ed043b356410ecce7043b29c410eca9f043b154410ec751043b2aec10ecccf043b07f410ec349043b1b3c10ec3cf043b0f8c10ecc01043b1b3410ec641043b022410ec2d50951086e09f821b831e0e620fecac505e1051609f8145828205165ca81459b7205166cc814592d205165b281458016051602784a8805b0644016c02d028b05141d241dd9ab206b20ebc0430de1071e52c81ad828206b667381ad812606b63c681ad868206b63c481ad971606b620e81ad97e606b63e181ad96ae06b65b681ad970e06b653081ad97de06b63dd81ad884206b63ed81ad875a06b62d981ad99be06b640581ad995206b601f81ad97ee06b601281ad8f9606b621581ad8f9e06b617181ad845206b655d819d83ee2a7a0cdc33503370b0c1c1410792ae041e083867e80570da4015c34900573664015cb65005700ac412401d824600764b4801d8786007642c801c832f28bc0cbcbf7032f1f240cbc7d5032f108c0cbcc29032f1f0c0cbc941032f0d145f941518faa05462118151985205464a0815082ff0fd40bfc3bd044904e65a78139969a04e609c817f825605fe25e817f915605fe518817f87ea0892076c95701db056c076c0ed02ff176403541738d9a1462049c13f01272f9c049c02317c9022e673808b92ce022e0458093812605ce144858c82df21940b7c5d90dfd04860a08121807e04865fb81218f9204863ea81218fba048620081219716048620e812197e604863e181218fa604863ed8121875a048601281218f9a04863e7812185c604862358121868204865ab812196da04865c3812194c204865f781218f7604863e8812194b204862d9812199520486374812194e2048638b81218ea204861c6812082a32e1c089414b92ba052e366832e82930d0c09e41418086318209fc04312bd046e002811b9576254a00acb65002b04d400ac401002b28bc00acbf7002b009400ac7c9002b10ac00ac7cf002b0b8c00ac5b3002b025c00a411992b20466333811982ee04661e985b681572564055c18b01570374055c0630157048c05540f5995203d62d980f599be03d640580f482271f1c089ca7517dd03d61ac80f58e2603d666a80f5924e03d637280f599b603d63fb80f5867a03d66ad80f59b3203d64b480f5904203d60b280f59aba03d60f680f58a2e03d627089b481ab1e740a140d184a603461a380d182b6034614e88b6815b1e34056c341015b1514056c2ef015b2d5c056c71b015902be4ac80af92ae02be09780af880a02be49a80af8bae02ae34c8630814b087c3a840a388461f7204dc14b0f41023e0b88950809f1804027c71b009f0d24027cca3009f1b3c027ccbd009f0f3c027ccdb009f0f8c027c43d009f1d44027c3f1009b023c026c825009b2154026c74f009b29fc026c943009b1e1c026cd59054500e64b78039813600e64ac803980720136425804d87ea013621d804d88620136026804f92b6013e037804f8362013e0d3804f8086013e50f804f92ba013e229804f92b2013e111804f8616013e4af804f8de2013e1cf804f9366013e07d804f86ce013e250804f82920d4a026c96f009b00e4026c309009b2594026c043009b2304026c04d009f03ec14c404d92de013601c804d8862013621d804d861201364b2804d813601364ac804d8446013617f804d861601364af804d9182013610b804d81f601361b3804d86da013607f804d8426013610c804d92a601364ac804d87ea0136425804d84aa01364a8804d809a013e31a804f9002013e494804f86c6013e0ec804f88a2013e055804f9272013e331804f8942013e0ae804f8016013e02c804f8096013e491804f923e013e2a6804f8a76013e294804f843a013e13f804f8642013e06a804f8a02013e0c7804f81a20fa2026c44f009b1284026c15108f100e64b78039861200e64b28039813600e64ac803980720136214804d87860136206804d86160136021804d92be0136460804d8426013618e804d81f601361b3804d84aa013611b804d86320136238804d80b601360a7804d828e013602789668073010c01cc09b0073256401cc96f0073254c01cc95b007325a401cc3090073259401cc3c900730c2c01cc95f0073318401cc2170073086401cc0a30073013401cc6f1007308c401cc5e70073257401cc39f0073022401cc6410073176401cc0a50073049401c40a592a602964ad80a592ba029604480a58bb2029632080a592d202961e480a5845a029615d80a5832e029605280af903602be29580af8d6e1aaa026cbff009b026c026cbe5009b25bc026c305009b0bfc026c295009b1e34026c341009b2564026c223009b2d94026c789009b256c026cac5009b254c026c70b009b0bc4026c343009b0eac026cb8d009b0f5c026cbf7009b1f24026c309009b2594026c969009b2e54026c41d009b2fcc026c7c3009b108c026c7dd009b0954026c019009b07e4026c25d009b) (ReplayFast.packedGroup 6 0x5263b681499716052620e814997e605263e58149885605263e7814985de0526004814992d2052605d814992a605266e3814992e2052601c8149887e0526562814986160526659814992ca052606c81499ab205262cd81499096052612a81498a2a0526076814992a205264b38149827205265ab814996da05265c3814994c205265f78149870e05263e381498842052621181498fb605263ee814985c605260148149865605260cb814988e2052638e81498462052600c814986ce052603d8149843e05266a581498e46052620c814999362822014c14100530884014c65900532454014c0310053309c014c029029305cc0a4c7d1029324840a4c95b029329640a4cd4d043902ee4b780bb844602ee18580bb92ca02ee4b480bb8b3602ee4b880bb93ce02ee42c80bb84aa02ee17780bb92a202ee05d814992ba05261ab81498b8a05262628149922a052607681498246052632c814992ce05260bf814982e60526352814992b6052607c814980b6007205dcdb90177010c05dc13f0177050405dc031017725bc05dc0150177088c05dcb9501772d9405dc2ff01770c1405dc29501771e3405dc34101771e2405dca2f01772fdc05dc025017725a405dc9650177216405dc76d01772e2c05dc41d01772fcc05dc7cb017710ac05dc7cf01770bbc05dc0090177095405dc9510177279c05dcdc7017725c405dc0390177207c05dc855017710fc05dcac50177254c05dccb30177356405dc59b0177366405dc0030177112c05dc84b01770cac05dc47101771c7405dc01901770f3405dc1f901772db405dc65501771b3c05dc1510177298405dc11301770f3c05dc7dd01772fbc05dc6e301770b8c05dc42101771f6c05dc3ad0177052405dc8bd017708c405dcbff01770f8c05dc8510177296405dc5b30177337c05dc197017730a405dc15f01771d4405dc1ab01771c4c05dc281017709ec05dccdb017702ec0d4c43d0353011c0d4c13906dd065e4b8819783ce09420a4c1410293088c0a4c96f02932b140a4c2ff02930c140a4c295029300c40a4cb9502932d940a4c78d02930d040a4c789029325a40a4c965029321640a4c76d02932e2c0a4c41d02932fcc0a4ca2f02932fdc0a4c7cb02930f340a4cb6d029305440a4c7dd02930eb40a4c025029310ac0a4c7cf02930b8c0a4c1f9029319540a4ca6102932fbc0a4c6cf02930f3c0a4c6e302930bbc0a4c009029309540a4c9510293279c0a4c30b029332cc0a4c0fb02930d9c0a4cd4b029302940a4cc2902930d5c0a4c0ed0293048c0a4c967029305fc0a4c05b029304e40a4c01d02932ffc01540a5828202965ca80a58f1a02961a080a5879a02965b680a583f2029632a80a594c202965f780a58d9e02961e780a58dc602963e880a582be029652c80a597fe029665480a594e2029609a80a481b325a406cc59b01b325bc06cc0d902930c240a4c965029325a40a4c59b0b0d036642580d98de6211200ac969002b166c00ac96f002b212c00ac943002b005406cc84901b31e0406cc76912c900564b48015928600564fa8015861200564c28964800725a4001c59b00070054001c0fb0007000c06cc26b01b3099c06cc96f01b3212c06cc97101b303640a4c18d029305240cbc325032f0cac0cbc1b5032f25740cbc0e1032f192c0cbc9f5032f0b340cbc309145906364b4818d928618e20a4c969029325bc0a4c84b029311c40a4c447029327d40a4c051029303840a4c3310293094c0a4c33705d103664b880d992d203662cd80d9802a036607d80d9800603664b780d9909603664b380d992a6036608e80d9866a036606c81498a3a0526238818c81b3050406cc03101b3099c06cc26b01b30e3406cc78d01b30d0406cc27301b309e406ccac501b30bc406cc34301b303640a4c96702932e540a4ca2f02932fdc0a4c969029325c40a4c96f0293138c0a4c965029332cc0a4c3350293000c0a4c025029300bc0a4c95d0293309c0a4c9410293192c0a4c7d702932e2c0a4c2cd0293096c0a4c3df02931f3c0a4c41d029318040a4c85902932d940a4c82902932fcc0a4c34902932db40a4c7cb029305ac0a4c7d502932fbc0a4c09102931f740a4c38702931f4c0a4c7d102931f6c0a4ca59029301040a4c47100a101066dc804192ce01064b88041866a01066ac80419b8e01060fb8041953e010621f804180721bba00ac041002b212c00ac015029327d40a4c5d1029306a44b240fd92a603f629382ba802b050400ac13f002b00c400ac267002b09ac00ac38d002b1e3400ac341002b03f400acb65002b1e2400ac96f002b2e5400ac273002b09e400ac003002b212c00ac30b002b06e400acd59002b1da400ac305002b11c400acac5002b1ebc00ac6d5002b0bc400ac95b002b300400ac343002b052400ac135002b065c00acb8d002b0d2400ac7dd002b107400ac655002b2fcc00aca61002b1f0c00acbef002b097400ac7bb002b1f6c00ac851002b296400ac01503770c7421440159b7200560a08015903e00560188015909600566e380158656005621f8015802a21520dcc9690373250c0dcc9850373212c0dcc76912c903f64b780fd81fa06e602081b992d206e62cd81b984e606e613381b9805e06e64fa81b9878e06e646381b988ce06e60dc81bb8fda06ee0e581bb8376096a0dcc9690373))) (q (ReplayFast.packedGroup 6 0x2b64a080ad851602b665980ad92ca02b66ac80ad806202b605d80ad815a04e618781aa821300a4084c659044100a66dc8029828200a60188029804a00a64b480298b3600a600a802992ca00a60238029803e00a66138029928200a64a98029972a00a601f802997ee00a63eb80298f9e00a60488029980200a63e480298faa00a63ee802985c600a614580298f1a00a61a0802992b600a609a80298a1a00a65c58029883a00a65f980298f8600a63e980298fb600a61d68029871600a65ab8029800600a600280299b8e00a6425802981b200a60368029887e00a665980299ab200a6017802984b600a65b2802996da00a65c38029880600a6530802994b200a65f780298b6600a61c3802999be00a647c8029861e00a605d802980520bba05dc28b0177259405dc2af01771c6c05d4091828202466dc809180620246012809192d202462cd8091802a02464b28091808e024600f8091984e02464a0809192de02464a98091972a024601f809197ee02463eb80918f9e02464258091908a02461de8091879202465628091851602463c680918682024619f809193ea024665980919ab202466e380918006024601780918d9a024629680918c8202462a080918e1602465c5809184b6024603a8091821202465ab809185e2024620e809196ca024615780918e3602465b68091869202465f98091905202460b580918f9602465f78091812204e63ea8139870e04e63e981398fba04e63e881398fb604e652c8139875a04e62d98139871604e666f8139827205263bf8149887e052605d8149861e23e209cc965027317ec09cc6cd027318f409cc6b902731a2c09cc5ef02730b6c09cc281027309ec09cc73b02730ec409cc53d02ed04260b982ee814b2594052c5fb0935009e3c28514803f010c00fc13f003f25a400fc84b003f25bc00fc971003f27d400fc447003f211400fcaa5003f0ef400fc255003f145400fc951003f094c00fc779003f1e1400fc967003f03dc00fc0ff003f0cd400fc9db003f033400fc383003f0f6400fc1e7003f07d400fc1f1003f28c400fc2ed003f08dc00fc17b003f055c00fc147003f054c00fc10f003f005c00fc525003f092c00fc109003f007c01340479b72011e0a08047827e011e659804792ca011e00a80479ab2011e4b7804792e2011e6e380478062011e01280479096011e1118047860a011e17f80478072011e5b2804792a6011e5628047852a011e21f80478f1a011e5ca80478682011e3c48047945e011e5fb8047814a011e15780478c02011e38d804796ae011e5b68047971a011e20e804797e6011e3e580478856011e3e780479052011e0238139928204e65c3813994c204e65f781398f8e04e61c38139884604e621081398fba04e63ed8139994e04e66608139817604e66138139865604e623881398e3a04e612a8139859204e600c813992ce04e610f8139819a04e620c813983ce04e652c8139846204e6374813986ce352a05dc141017700c405dc78d01770d0405dc789017728bc05dcbf701772d5c05dcb6d01772e3405dc41d01772fcc05dc7cb0177250405dcb870177298405dcbef01771f1c05dc42301771f7405dc3870177108405dc7db01770eb405dccb30177329c05dccc10177337c05dc025017710ac05dc7cf017720a405dc38b01772b1405dc9530177259405dcd59017700bc05dc0ad01771f4405dc1f70177221c05dca5901771c7405dcca301770bc405dccbd01770d2405dccdb01771b3c05dc43d017710dc05dc3cf01770fc405dc75101770f8c05dc21f0177300405dc0190177175c56040479b72011e0a080478086011e659804792ca011e05280478e36011e018804792de011e00a80478446011e5ca804796ca011e17f8047860a011e14a80478f1a011e1a080478f12011e517804797ee011e300804796ae011e5b68047971a011e20e804797e6011e3e580479852011e3ea80478fba011e6558047998a011e562804792a6011e4b880479096011e4ae80478656011e38e804785e2011e1a480478caa011e08980478fa6011e3ed8047994e011e660804799be011e2388047855e011e6e380478072011e40f804790aa011e21f80479ab2011e6cc804784aa011e16480478032011e4b3804799ce011e02380bb901602ee23980bb86de02ee05680bb97fe02ee6a580bb86ce22f2052cdb9014b010c052c141014b02ec052c031014b25bc052c015014b088c052cb95014b2d94052c2ff014b0c14052c295014b1e34052c341014b1e24052ca2f014b2fdc052cdc7014b25c4052c039014b10fc052cac5014b254c052ccb3014b2594052cd59014b25a4052c59b014b0094052c84b014b1db4052c2ef014b2e2c052c009014b1074052cbf3014b1f2c052c42b014b1f3c052c149014b2574052cc29014b0cac052c7d5014b11c4052c71d014b1f74052c2f1014b0b8c052c343014b2db4052cb87014b2984052c113014b2fbc052c7d3014b1f6c052c3ad014b0954052c515014b2544052c019014b1de4052c0a50273259c09ccd4b0273353409cc13902a30d9c0a8c7fb02a30e1c0a8c8bd02a31f440a8cbff038d05266dc8149827e05260a08149806205264b78149802a05261118149972a05265b2814985fe05261828149852a05263c68149868205263c48149945e05265fb8149804a) (q (ReplayFast.packedGroup 6 0x4bc1c4406792d2019e0c3806792b2019e08680678366019e10e80678312019e033820f8656083e03f820f92e6083e174820f841e25aa10ec959043b043410ec187043b269c10ec965043b1de410ec9db12cd061e4ac8187821a061e0d981878312061e0c3821d843a08863138221832e0886552822192d608860a4822186560ba210ec959043b043410ec1b3043b062410ec9a7043b259410ec967043b0cac10ec21d04430ae4110c973044325a4110c77904430384110c3c304432114110c96b043f0524174421d92b20876086821d92ce0876195821d836608760c4821d934e08764b2821d86620876174821d833208760dd821d92d608764b9821d878608764b4821d8ef203820ecc95b03b318d40ecc15d03b324e40ecca3103b306d40ec4113827e044e4ad81138c6a044e102811392a6044e0ec81138436044e089821d92720876176821d8a9a08760cb8a3c83ff250c25841d392b6074e0b981d394b6074e0a381d283f32a540ff41f5814a07d605881f585662aea0e3c47312ad06ee0d08446837313ac4b841b5882625ba0d4c41512dd0686205896e83330bfc4b74197876e25ba0bfc3bd12dd05ce206896e82d310bc4b7415f878225ba0a9c3f712dd05461fa896e829710ec4b74149860a25ba028c05112d104e60d082a482270014510406b80d6255a03fc07f12e1025604a8956821308bc5604101833e194206cc14101b310ac3e740c5828203163eb87ce8177050405dc7cd0f9d02c61f28340815b11ac1a040a58f1a0d02051c1410145025e0a0881281230504543405f8282298a018c96700631d84018c1690ebd00be4ab802f82b616e2014c1d712ad007e4ab801f8042007e4a9801f8792007e15d801f9582007e2ec80b0802b09a400ac265002b001400ac14b12b5000e42580038ed2000e6dc8003802a000e4b480038b36000e4b880039b8e000e001801f9096007e4b2801f9966007e023801f93ea007e19f801f803e00a64ae8029985200a61958029804e00a607d8029805200be3b6802f85de00be143802f887e00be09f802f93ea00be425802f804e00be07d802f92a600be116802f908a00be01780318062017e5b2805f8b96017e26c805f84b6017e0ab805f8c0e017e162805f83aa15ea018c141006304fc018c043006300c402fc02500bf25bc02fc96900bf2e5402fc03f00bf2fdc02fc7d700bf1f3c02fc84b00bf211402fc3bd00bf002402fc4bd00bf2a9402fc2ed00bf095402fc01b00bf11ac02fc34100bf143402fcb8b00bf107402fcbf300bf1f2c02fc7d500bf1f7402fc2e300bf2d5c02fc44700bf27d402fc51500bf094c02fc38300bf02e402fc77900bf339c02fc77300bf2b1402fcd5900bf2db402fcb8700bf298402fcbef00bf1f1c02fc7d300bf1f6c02fc3ad00bf0e2c02fc05f01230014048c2050123046c048c36901230d24048c6cf01230f3c048c6e301231f44048ca59012316cc048cca90123337c048c80b012323e4048c30f012309ec048c295012308a4048c19901233004048c24f01230aec048c60b01231b5c048c68305f1017e0a0805f9096017e4b7805f92a6017e12a805f972a017e562805f9ab2017e4ad805f97fe017e15d805f8f76017e29b805f862e017e3e8805f818a017e52c805f8d3e017e187805f852a06b2013c02712d100a66dc8029827e00a60218029828200a64b280298e3600a63008029855e00a64258029802a00a64b7802992e200a600f802992ba00a61958029985200a6023802993ea00a62238029908a00a65528029996600a66ac80299b8e00a60018029806200a6012802992a600a65628029877a00a60eb8029972a00a62398029903e00a621f8029807e00a642a802997ee00a63eb80298f9e00a641480298052017e5b2805f8802017e5c5805f883a017e5f9805f8f96017e3ea805f8fba017e655805f998a017e1c5805f8122017e002805f882a017e102805f8236017e02f809787ca025e12a80978592025e27680978682025e4b3809799ce025e1ec809796ae025e176809796da025e00d8097970e025e1b4809794c2025e08980978692025e5f780978fa6025e36780978fb6025e1e78097994e025e37180979982025e3e8809799be025e52c80979016025e651809791f2025e65e8097861e025e66d8097852a025e21b8097843e299a048c141012332cc048c96501231c6c048c03101232e54048c03f01232fdc048c60101231004048cb8b01231074048cbf301231f2c048c7d501231f74048ccab01233314048c02501231f5c048c7cf012320a4048cac50123254c048c95b01232ffc048c70b01231f0c048c3e501231f4c048c34101231f6c048cb570123329c048cb6d01233304048cb870123337c048ca6101232fbc048c7bb01231f44048ca590123025c048cca30123352c048c1ab012332f4048c0b901230c3c048ccdb01230a54048c43d012309541144029827e00a62e5802989b200a60ab802991da00a60ea895a803f36e400fc13f003f25c400fc047003f27d400fc965003f036400fc015003f25a400fc59b003f371c00fc003003f212c00fc01f0053309c014c95300532e54014c0910053256c014c06d00530014014c135005310fc014c5fb005300a4052c659014b0424052c0ad014b2d94052c4d9014b0404052c785014902b60a080ad855e) (ReplayFast.packedGroup 6 0x4e4a88013825e004e2eb8388801b04fc006c957001b019c006c023001b005c006c00d0027256c009c027002701ec009c013015b075c4b9407b8c8601ee2e18754804f17641c44013827e004e006801392b6004e4ab801392d2004e0af80139966004e4b2801382fe004e0cb80139266004e1e1801380ce004e01180138126004e00180138b36004e2a080138746004e462801396ca004e009802781f6009e013807b81c201ee0a4807b833201ee3bc807b865601ee174807b99ce01ee00c8028802704fc009c17f0027255c009c197002724cc009c95300270034009c95b00271504009c0670027008c009c00300270e8c009cb650027024c009c8c50027005c009c15f002732cc009c965002703ac009c2bb00270f44009c9670027339c009c9db0027189c009c01b00510036021800d827e00366dc800d802e003607e800d92ae00364b4800d82be0036659800d92ca00360bf800d832e0036499800d87860036033800d92a60036011800d81260036012800d958a0036002800d826a00360ea800d917a0036059800d810a00360fa800d82fa00360bd800d828e003607d800d84aa0036272800d83d200365b2800d92e6003640f800d8a1a00365ab800d972a00361c4800d81c6003654a800d96da00360f6800d818e0036070800d9716003637e800d883a00362ec800d8d4600365c3800d9ab200363bc800d97ee00365f9800d80060036614800d94c200364b3800d8f960036043800d9b8e0036195800d93b60036062800d812e00365f7800d9802003642a800d82360036313800d85c600363e3800d8f76003600d800d831e003602f800d821e0036015800d801a004e0098354802f010c00bc13f002f050400bcdb9002f255c00bc969002f057c00bccb3002f259400bcd99002f05fc00bc197002f24cc00bc067002f008c00bc093002f009400bcac5002f12b400bc12f002f056c00bc967002f339c00bc117002f0bb400bc4bd002f0bec00bc01b002f02b400bc50d002f2d5c00bcb8b002f1bf400bcbf7002f005c03dc5d900f7172c03dc67f00f72d9403dcb9500f72db403dc41d00f72e1c03dcbf300f7298403dc7cb00f72fbc03dc0d900f71f1c03dc0a300f70b8c03dc07b016f081405bc1d5016f22f405bc635016f063c05bc17d016f05ec05bc0fb016f03dc05bc085016f25cc05bc003016f031c05bcdc7016f0cac05bcd59016f10fc05bc11b016f0da405bc349016f1b3c05bc3cf016f1b8c05bc091016f0eb405bc38b016f021c05bcc01016f076c05bc05d016f214405bca59016f16cc05bcca9016f1c4c05bccdf016f336c05bc80b016f1fdc05bc5e3016f059405bc3f1016f0efc45640878576021e33b8666810b00e43bf407b827e01ee049807b82fe01ee4ab807b832e01ee499807b895a01ee0ad807b92ce01ee08b807b897a01ee097807b85da01ee00d807b802e01ee033807b8b9601ee5b2807b85f601ee2ec807b99ce01ee0af807b996601ee4b2807b804601ee014807b8b1625ca014cdb900530504014c0ad00531434014c6fd00532fdc014cb8b00532e54014c41d00532fcc014c7cb00532d5c014cb6d00532e1c014ca6100532fbc014c7c70053028c014cbff00531eec014c09100530eb4014cac50053254c014c95b00531c2c014c36900530d24014c85100532964014c5b30053337c014c80b00530174014c7130053336c014cca900530094014c0d900530b8c014c38b0053000c014c0c700530214014c79d0053371c014c02900f7356403dcc2900f710fc03dc43700f7155403dc3f100f7047c03dcd4b00f706ac03dcc9900f72b5403dcad300f702dc03dc30f03a1005e09f80179b72005e0a0801782fe005e4ab8017832e005e4998017895a005e0ad801792ce005e08b8017897a005e097801785da005e00d8017815a005e28680179716005e5ab801785f6005e0af80179966005e4b2801780ce005e4a980178046005e0498017958a005e0a7801788a6005e4b98017802e01ee4ad807b97fe01ee385807b821201ee41b807b8cd601ee1b4807b985201ee001807b875601ee461807b8b2a01ee5c3807b9b8e01ee0d5807b97e601ee21f807b972a01ee3e1807b94c201ee02f807b97de01ee3dd807b8fa201ee52c807b8b6601ee021807b812601ee056807b8a1a01ee37e807b97ee01ee012807b8f9201ee06c807b812e01ee171807b878601ee063807b81c201ee6ac807b824201ee374807b96ca01ee64d807b82ae01ee26c807b8e4201ee03d8232802f010c00bc13f002f053c00bc453002f25cc00bc45b002f065c00bc17f002f255c00bc4ad002f056c00bc967002f045c00bc2ed002f01c400bc0fd002f25a400bc15f002f259400bc3c3002f075400bc8bd002f1fbc00bc635002f063c00bc17d002f05ec00bc62f002f07fc00bc0f7002f038400bc167002f094c00bc10f002f003400bc017010f004c043c2e9010f25d4043c149010f092c043c383010f021c154414f92ae053e25684e6822f11642d340fd827e03f60af80fd92ca03f60cb80fd92ae03f603380fd92a603f601180fd824603f60a780fd83aa03f604e80fd92b603f607e81178576045e41b81178a6e045e18b811787ba045e097811792ce045e4a881179462045e22c80cc80cf255c033c95900cf019c08bc123022f045c0c3c951030f))))) (q (q (q (ReplayFast.packedGroup 6 0x13e3dc804f8bf6013e0f2804f9966013e0d5804f813e013e312804f8026013e178804f85f2013e105804f88a6013e48f804f809e01461698051823201462548051852e283a00bc13f002f010c00bc093002f054400bc067002f255c00bc84b002f254c00bc023002f20dc00bc5d9002f071c00bcac5002f1c2c00bc0b1002f14b400bcb8b002f107400bcbf3002f0e8c00bcb65002f150400bcb57002f2db400bcb87002f298400bcbef002f1f1c00bca1f002f30a400bc025002f1bf400bcbf7002f031400bc7cb002f025c00bc2e3002f25a400bc26d002f19fc00bc8c5002f254400bc1a7002f054c00bc335002f003400bc4d7002f027400bc159002f016c00bc055002f1efc00bccb3002f371c009cdb900270504009c13f00273564009c81f0027017c009c3ad0027024c009c1c700272d94009c0b100272d5c009cb6d00272e1c009ca6100272fbc009c7bb00271f44009ca59002716cc009ccdf0027202c009cca900273664009c43f00272154009c229002702dc009cad500272b4c009c0d300270a54009cccf00273334009c28d0027032c009c0cf00272b1c009c2830027221c009c0ff00272a5c009c02b002705ec007400d8086003609f800d92ae0036033800d92a60036011800d81260036562800d878600360bf800d832e00360af800d926600364b2800d9966003600680139096004e0a980138746004e5b280138026005e00b805192b601465ff80518e16014641b805184da014650f8051816201460d380518bb2014661480518a5a01462a080519716014637e805197ee01463e480518b2a014604b805197e601463e1805180a202b626b80ad846602b604e80ad81ee02b607f80ad857602b629b80ad81aa02b667380ad815a02f64b380bd82c202f614780bd972a02f66dc80bd903e02f64b980bd9b3202f64b480bd9b8e02f621f80bd90aa02f605b80bd9ab202f64a180bd8f02161205bc141016f017c05bc3ad016f337405bc80b016f024c05bc025016f02ec05bc2e3016f02c405bcb57016f2db405bca65016f352c05bcd4d016f221c05bc351016f006405bc29506dd02b602180ad827e02b60a080ad9b7202b600b80ad92b602b64a980ad801a02b642580ad80ce02b601180ad92ae02b602880ad813a02b60af80ad92ca02b615d80ad8a6e02b606a80ad99ce02b611b80ad840e02b611980ad81fe02b607b80ad89ae02b65ff80ad812602b601280ad943e02b661480ad817602b60bf80ad832e02b649980ad958a02b638580ad816202b629680ad8dfa02b65fb80ad8f9202b604b80ad85c602b61d180ad96ca02b641b80ad8bb202b62a080ad96ae02b65b680ad971602b63ce80ad802602b64a880ad82a602b665980ad80b602b602580ad8f7202b63df80ad8bf602b60d580ad813e02b66ac80ad848602b617880ad915a02b66e380ad869210b2028c04300a30034028c96900a3052c028c15f00a32594028c3c300a30144056c0fb015b1bc4056c785015b03844b94051827e01464ab805192a60146006805180ce014600b805192b60146037805182be01464b280518576014633980518a6201461168051909601460118051906e01462ec8051829601464b48051879201461e18051817a0146056805184160146115805192e601462b18050815b04fc056cdb9015b0504056c953015b019c056c957015b02f4056c00d015b212c056c023015b005c056c95b015b287c056cc29015b2ffc056c093015b05fc056c197015b24cc056cac5015b1c2c056c0b1015b14b4056c6fd015b2fdc056c7c9015b025c056cb8b015b0e8c056cb65015b20dc056c5d9015b1504056cb57015b2db4056c595015b2fcc056c7c3015b017c056c3ad015b2e1c056cb95015b2984056cbef015b1eec056c7d1015b2964056c5b3015b337c056c15f015b2594056c2bb015b14dc056c0d5015b339c056c80b015b01bc056c66f015b19cc056c52b015b14c4056cca9015b0094056c0bb015b0b8c056c38b015b25a4056c26d015b19fc056c79d015b004c056c153015b0f24056ccb3015b3664056c3c3015b02b405bc01b016f017405bc713016f336c05bc7f7016f02dc075c97301d7158c075c0c701d70384075cd5901d71dcc075cdc701d70594075c97701d710fc075cccf01d70be4075c30301d708a4075c2e501d704e456a40b7827e02de4ab80b792a602de00680b780ce02de00b80b792b602de03780b78cde02de33980b7909602de01180b7906e02de2ec80b7836202de50f80b784da02de0b480b782be02de4b280b792d202de1e180b788a602de4d980b78b9202de0b380b78a2a02de17c80b789ca02de3b982d2815b04fc056c017015b256c056c953015b0034056c84b015b019c056c023015b255c056c15f015b2594056c2bb015b14dc056c0d5015b259c056c22d015b065c056c17f015b0bb4056c627015b116423c40178086005e09f8017801a005e0b480179096005e0af801792ca005e4b48017832e005e0bf80178786005e4ab801780ce005e0118017840a005e0ea8017917a005e0a3801781f6005e1168017810e005e1cc80178436005e0c9801785da005e2ec80178b86005e22c80178b92005e28a80178ef2005e4b380178c4e11e2009c13f00270034009c84b0027255c009c0670027008c462400d92ae0036033800d801a) (ReplayFast.packedGroup 6 0x664008c011005b1164016c45b005b0764016c2e9005b261c01640119b7200460218011827e00460a0801192b6004645e8011801a0046222801186ee00466ac801186ce00466a5801183320046185801191c20046659801192a60046033801192ae0046425801182a20046011801187460046102801183aa00460be801182f6004607b80118096004602780119b8e004621f8011812600465628011800a00460fa8011826a00462868011945e00465fb8011804a004660080118f92004606c801196ca00465ab801196da00465c680118b2a00465f980118f860046051801185c6004607d801182a600464b48011866a004623c801187b2004631a8011900200460ec8011822600461cc80118022016e0b7805b8322016e532805b85d2016e614805b84fe016e0f7832080a3010c028c13f00a336e4028c14100a33004028c09300a3254c028cac500a3256c028c00500a307d4028c13500a31434028c95700a3019c028c02300a3212c028c3a300a32d94028cb5700a32db4028cb8d00a31654028cbf300a31f0c028c15100a306d4028c93300a32e1c028ca6100a32fbc028c7bb00a30244028c15300a306a4028c29500a30034028c20500a30754028c17d00a305ec028c8bd00a303dc028c95100a3012c028c96900a3013c028c97300a307b4028ca2f00a32fdc028c02500a31f24028c0d900a3028c028c2e300a33664028c33500a3371c028c43f00a3016c028c2fb00a3006c028c52100a30d24028c85100a32964028c05100d317e46ac405b8c4e016e4f282ec80a336e4028c14100a3339c028c5b300a33364028c7f700a332a4028c3ad00a33374028c80b00a30e2c028c09300a31544028c19d00a30594028c88700a3046c028c01900b9012e146804b915a012e02581d8809f00e452d40138086004e09f80139096004e006801392ae004e03380138046004e462801392a2004e01d80138026013e5ff804f917a013e07d8086802704fc009c043002736e4009c14100270034009c84b0027255c009c0670027008c009c8c500272544009c03b0027254c009ca1f002730a4009c09300270544009c83700271764009c1c700272b14009c70b002702c4009c52d00272e2c009c41d00272fcc009c3a300272d94009c54100272d5c009cb6d00272e1c009ca6100272fbc009c7c70027017c009c02500271bf4009cbf700270314009c7cb0027025c009c2e3002725a4009c26d002719fc009c1a700273664009c15300271eec009c7d100272964009c013009f25cc027c74f009f1bc4027c3fb009f0d64027c0fb009f371c027c051009f2154027c15d009f2094027c05b009f0b74027c7bf1ab100ee4b280178db21fd2009c043002704fc009c1410027255c009c9530027019c009c00d0027008c009c84b00270e8c009c8370027069c009c09300270544009c5d90027071c009cac500271c2c009c0b1002714b4009cb8b00271074009cbf300272d94009c54100272d5c009cb6d00272e1c009ca6100272fbc009c7c70027287c009cc2900270094009c6fd00272fdc009c0c500271f2c009c09700270b8c009c969002709b4009c67f00272314009cce70027054c009c3350027005c009c17d002700ec009c0fb00270474009c6f1002708d4009cac700270824009c29500270bc4009c34900271b3c009c3cf00270f8c009c7510027371c009c141002736e4009c05f0027024c009c1c700272d94009c0b100272d5c009cb6d00272e1c009ca6100272fbc009c7bb00271f44009ca59002716cc009c7130027336c009c7f700273564009c3ad0027337c009c80b002732a4009c38b00272544009cd990027004c027c165009f32cc027c28f146900ee09f803b9b7200ee0a0803b99ce00ee00b803b82f600ee0be803b909600ee4a9803b80ce00ee011803b943e00ee614803b812600ee0a8803b92ae00ee41b803b8bb200ee0e3803b874600ee5b2803b958a00ee385803b816200ee2a0803b96ae00ee5b6803b970e00ee530803b97de00ee3dd803b8fa200ee52c803b801a00ee0d3803b8a5a00ee5c5803b883a00ee5f9803b8f8e00ee02f803b804a00ee37e803b97ee00ee062803b8f9600ee04b803b85c600ee4b4803b84da00ee33f803b918a00ee4a8803b82a600ee19a803b818e00ee6ac803b9b8e00ee027803b82ba00ee028803b887e00ee009803b996600ee36c803b91c200ee161803b833600ee11f803b817200ee13e803b85ba00ee077803b807601a61aa806980d20fba028c13f00a30cd4028c00d00a3255c028c20b00a300e4028c45300a306e4028ca6900a31114028c14d0c4d013e09f804f8282013e6dc804f80ce013e4ab804f9096013e4a9804f8046013e41b804f8bb2013e136804f801a013e1d1804f834e013e6e3804f92d2013e2cd804f8b0e013e063804f80de013e15d804f8cde013e339804f8a6e013e50f804f9852013e049804f82a2013e0e3804f958a013e385804f8162013e296804f8dfa013e5fb804f9716013e20e804f97e6013e3e5804f812e013e5b2804f8a82013e5ab804f96da013e5c3804f94c2013e5f7804f8f8e013e02f804f875a013e3dd804f8fa2013e52c804f8b66013e66f804f804a013e062804f85c6013e1c5804f8cfe013e462804f92a2013e3ce804f9b32013e0a9804f866a013e02d804f80aa)) (q (ReplayFast.packedGroup 6 0x6bc007c9b3001f207c007c025001f02ec007c2e3001f2314007c951001f1e74007c153001f01ec007c59b001f0634007cd59001f004c007c159001f0574007c17d001f05ec007c5ed001f009c007c263001f0404007c965001f1b64007c8e1001f0354007c043001f04fc007cdb9001f0504007c95b001f280c007ccb5001f067c007cd99001f1c2c007cbff001f03ec007c9cb001f08d4007c209001f1a1c007c53f001f0924007c275001f09c4007c081001f036c007cdc7001f003c014c29500530dbc42a4027827e009e0a080279b72009e033802792ae009e4a9802792b6009e008802780de009e0d880278046009e4258027943e009e0a8802785ea009e2ec8027800e009e4b380278746009e4b4802782b6009e2728027835e009e4d98027972a009e6cc8027838e009e614802796ca009e0a98027958a009e38580278162009e5ff802799ca009e04980278daa009e04f802785e2009e1bf80279b8e089a009c95300270154009c05700272594009c8e300270404009caa700270cb4009c6d500271d140de40119b7200460a08011827e00464ab801180ce0046011801192a600464ad801180f6004656280118e160046058801197fe0046003801192ce00460ad801199ca00460068011812600464d38011908a00464b5801192ca00460a48011807200461118011852a00464b9801196ca00461788011804e00460018011943e004608080119852004636a8011818e004616480119ab2004619980119b8e004621f8011972a0dfa003c13f000f36e4003c00d000f255c003c067000f254c003c023000f024c003c025000f2b14003c335000f25a4003c011000f269c003c845000f25ac003c117000f2594003ccb3000f0524003c039000f088c003c295000f25cc003c81f000f2d94003c0a5000f07b4003c789000f004c003c95b000f2ffc003c70b000f0bc4003c07b000f0d0c003c3ab000f2e34003c595000f2fcc003c7c3000f001c014c8c5005320dc014ca1f00532e54014c9510053048c014c5d9005330a4014ca2f00530894014c1c700531504014c05f005302ec014cbf70053031c014c3730053371c014c32b00531f24014cd5900532984014c85500530ba4014c0a300532fbc014c01900530b8c014c7bb005300a4015c02b005b339c016c1010da9001e6dc80078282001e09f80078126001e111800796ca001e14a8007814a001e3c48007958a001e4a980078e16001e17880078686001e1d58007971a001e2ca800797e6001e3e180078046001e03d800792e6001e4b28007804a001e0238007800e00b62ec802d918600b6013802d897a00b61b9802d821200b66e3802d865600b636a802d825e00b6614802d887e00b6174802d972a00b653a802d80be00b605d802d803200b6517802d97de00b6101802d97ee00b63dd802d879e00b63e4802d8fa200b61f1802d814600b652c802d8ea200b6171802d875a00b6654802d94e200b66ac802d92862aaa009c13f0027010c009c06700270034009c01100272114009c2230027255c009c039002725cc009c9530027269c009c14900270c2c009c3350027045c009c44900270014009c205002722f4009c1b5002703ec009c25500272544009ca3100270894009c6a1002718d4009c013005b0bec016c18f005b0574016c047005b015c016c8c30345004e09f80138046004e4d3801392ca004e0438013840a004e42280138446004e0a480138616004e35080138c6a004e0ec8013831e004e0ed801380ae004e2a68013865602d2008c043002304fc008c00d0023255c008c0670023054c008c15100232e54008c0110027056c009c013005b0814016c8bd005b03ec016c4e5005b0e24016c1cb005b0c04016c5d9005b1a8c016c1af005b0804016c1fb005b0644016c45b005b0ba4016c199005b06a42224013827e004e6dc80138282004e4ab80139096004e5ca80138022004e0ad801392d2004e4a9801380ce004e01180138746004e5b2801382a2004e0a98013801a004e0498013804a004e562801392b6004e5ff80138e16004e0378013918a004e41b8013943e004e3ce80138162004e0d8801392a2004e2ec80139852004e29680138076004e0e380138a82004e05d8013945e004e5c5801389ca004e08080138ef2004e5ab801397ee004e20e8013835e004e0d58013813e004e515801396da004e3e4801397e6004e4d9801385e2004e1948013970e004e04b80138f86004e1a480139ab2004e530801385c6004e02f80138d9e004e5f78013875a004e6e38013879e004e3dd80138fb210fa008c043002304fc008c1510023054c008c84b00230034008c9570023019c008c0230023004c008c95b00230814008c8bd002303ec008c011005b2594016c03b005b1b64016ca81005b2544016c23b005b175c016c0af005b0254016c405005b18c4016c193005b07443294011827e0046021801192ae00460068011802600464ad8011917a004607d801192d20046102801180ce00460118011909600460a8801182a60046008802d825e00b62eb802d8c5a00b6057802d880a00b6318802d832600b60d7802d8d5200b60e88200802304fc008c95b00230754008c2050023339c008c9570023019c008c0230023212c008c3a300230544008c15300230034008c95100230144008c4450023) (q (ReplayFast.packedGroup 6 0x2d601d80b592ae02d61bd80b592a202d607d80c280670434019c9590067371c019c70500670094019c46f0067042c019c4750067212c019c00700672574019cc2700670a2c019ca1f00670294019c95b00673004019c0bb006702d4019c96700670f64019c95700672e54019c13b00670e8c019c941006700fc019c50d00672d5c019cb6500672fdc019cb8b006718d4019cb6d00671f24019c41d0067100c019c09700672fcc019c06f00670b8c019c7c30067017c019c09b00670954019c02100672544019c0330173057c05cc05503b100ce4ad803392d200ce6cc8033861e00ce4b2803382de00ce33f8033816e00ce4b980338e9e00ce1658033808e00ce1d28033805600ce2e48033904a00ce03080338066145205bccb3016f259405bc95b016f300405bc30f016f099405bc0e1016f031c05bc253016f356405bcac5016f06b405bc069016f0b2c05bc039016f0e9405bc02b016f0184541409b943e026e4ad809b92ae026e1d1809b8c6a026e5b2809b9282026e09d809b92d2026e5ca809b9802026e4ac809b8516026e187809b84ca026e008809b92e6026e034809b813602de07d80b7802602de05780b792a202de05b80b992ca02e665980b9958a02e60d680b99ab202e63c080e0816f057c05bc76711f9026e034809b92e6026e4ab809b9282026e5ca809b8516026e187809b84ca026e070809b84aa026e010809b84a6026e05b809b813602e66ac80b986f602e636c80b9996602e205bc069016f25cc05bc951016f259c05bc30f016f099405bc0b7017b259405eccb3017b031c05ecd5901732b140d640b78e4e005e0af8016816b043405ac84b016b001c05ac95d016b287c05ac95b016b256405ac265016b098c05ac267016b11bc05ac10b016b11d405ac19f016b0cb405ac385016b1e8405ac965016b02d405bc011016f25cc05bc0b70173038405cc6d912f102de13380b784c602de07d80b78286255a05ac00d016b03ec05ac969016b0a4405ac753016b038405ac515016b25cc05ac3e7016b0b2c24540b39b8e01a2058c13105ed02b61f1802c80bb02c402ecb5700bb2db402ecb8700bb298402ecbef00bb1eec02ec7d100bb01bc02ec29500bb0ba402ec01900bb012c02ec05d0789028e6dc80f48017002c09f404d9b72013204fc1d5027d008e011813e812b0504114403d828200f202ec14100b9010e09f80438086085a048c219027d021e0a083b2810305041bc407b808622fa037c14114b101a66dc843e80cf36e4113405b80862afa02bc9cb027d014610a813e8097050408f40479b722152018c14103d500b60a087508057147c09f402982fa04fa013c17b027d0076108813e802708ac09f4011842604fa007c043046d00360218234800f010c003c13f000f36e4003c141000f254c003cac5000f024c003c025000f255c003c067000f0034003c007001f259c007cce5001f056c007c00f00230014008c13500230754008c8bd002302cc008c04f002307d4008cb5700231434008c0fb00232d94008c97300232db4008cb95002325a4008c3270023072c008c0df00232e34008c595002328bc008cd590023371c008c19f00232fcc008cbf700231394008c255002307a4008c389002310fc008c7cb00231a8c008c9510023048c008c5d900230364008cc290023000c008c09700230b8c008c01100273004009c7c30027004c00ec055003b015c00ec965003b32cc00ec2c9003b1de400ec4a9003b038400ec749003b0b9400eca65003b00c400ec1ab003b1ca449740139b72004e0218013827e004e049801392a6004e5628013801e004e002801383ea004e09a80138a1a004e0ea801380ce004e4ab80138166004e5b2801396ae004e5b68013971a004e2ca801397e6004e0068013917a004e07d8013800e004e4b3801382b6004e06f8013833e004e102801384aa004e4a880138712004e091801383d2004e027801392e6004e2ec80138006004e00880139802004e3e18013972a004e517801397ee004e01280138f96004e06c80138396004e27280138d46004e6148013812e004e17180139b8e004e21f8013864e004e6ac801399ca004e0ae8013824e004e0998013802600764d3801d91c200760a8801d838207e2009c14100271764009c9690027024c009c965002732cc009c2c900271de4009c4a900270384009c74900270074009ca6500270544009cd4b00270d9c4224011827e00460028011804600464a98011810e004634f80118f3a00464b280118a8e00460e788e0801f04fc007c957001f001c007c967001f056c007c067001f008c007c95b001f0044007c84b001f0544007c06f001f0bd4007ca1f001f06c4007c5d9001f1394007c1af001f26cc007c973001f0504007c13f001f001c007cce5001f256c007c953001f019c007c023001f0044007c84b001f287c007cc29001f2ffc007c093001f2b14007c70b001f02c4007c52d001f0544007c957001f0bd4007c5d9001f071c007c6fd001f2fdc007c7c9001f025c007cb8b001f0e8c007cb65001f1504007cb57001f2db4007c595001f2fcc007c7c3001f017c007c3ad001f2e1c007c00d001f259c007c15b001f2e54007ca61001f2fbc007c7bb001f1f44007ca59001f16cc007ccdf001f202c007c06f001f06c4007c969001f069c007c4e5001f) (ReplayFast.packedGroup 6 0x15c022403782b600de08e803782620002018c331070100760da83e08033001c4ae401392ae004e0098019909600661d1810c8027004c00ccdc7003311bc00cc10b00331c1400cc84b0033007400cc96700330f6400cc1530033043400cc0410033254400cc9570033001c00ccb9500332d9400cc95d00330a2c00cc0a5003312f400ccb5700332db400cca1f0033300400cc403003301bc00cc95b003318d400cca850033256400cc9410033339c00cc9670033309c00cc6d5003300dc00cc34900331b3c00cc3cf00330f8c00cc02d00331c4c00cc0190063198c018c5c30063002c018cd590063005c018c0c7006325cc018c0110063016c018c17300630dac2304017802e259200cc6d50033339c00ccb6500330a2c00cc0a500331e2400cca2f00332fdc00cc94100332e2c00cc41d00332fcc00cc7cb0033025c00cc7c30033017c00cc3ad003316cc00cccdf0033202c00cccdb00331fdc00cc8210033009400cc0c500330b8c00cc38b0033001400cc9590033192c00cc03300330bac00cc973003301a400cc3110033022c00cc82700330ba400ccac50033357c00cc01900630174018c33d006332d4018c92700631c5c018404192ae0106086804192b201061f980418bae0e2201bc007006f257401bc28b03f900ce008803382e60e9a005c0070017309c005c02500172d94005c95d00170a2c005c0a500171e24005ca2f00172fdc005c0c500172504005cb8b00171074005cbf300171f2c005c09700170b8c005cc0100171f0c005c05f00170eb4005c38b001712f4005cb5700172db4005c403001701bc005cca9001716cc005c95b001725a4005c5d90017170c005c1fd001719fc005c34900171b3c005c3cf00170f8c005c02d001729c4005c00b006701a4019cc990067010c019c0110067016c019c17300670244019c0a30067003c019c04900672004019c037115900765b2801d800e00764ae801d85160076052801d8f120076425801d984e00766cc801d92d20076009801d9b8e0076382801d804a00764ab801d928200760ad801d8dfa00765c5801d82a60076086801d97ee00764ac801d943e0076062801d816200764ad801d980200766ac801d826a00763e4801d8daa00765ab801d812e00765b6801d85c600761ea801d97e600763e1801d80be00761d6801d87160076053801d89ca007612a801d972a0076076801d824600762ec801d8c260076304801d92a20076201801d820e0076037801d8b660076654801d99be007600e803381f600ce0928033825a00ce006803380b600ce40f803380d200ce1838033933600ce0b48033839228d200ec007003b309c00ec95d003b212c00ec957003b043400eca1f003b300400ec705003b2d9400ec28b003b029400ec789003b250400ecb8b003b256c00ec135003b2d5c00ecb6d003b0f5400ecbf3003b1f0c00ec05f003b2e5400ec403003b01bc00ecca9003b16cc00ec959003b25a400ec15b003b029c00ec5d9003b041c00ec0ed003b1bf400ecbf7003b1f2400ec097003b0eb400ec025003b031400ec2e3003b054c00ec013003b02c400ec6d5003b356400ec137003b09e400ecdc7003b011400ec71f003b002c00ec02d003b0f8c00ec3cf003b1b3c00ec1fd0691002e66f800b8716002e6cc800b92d2002e389800b94e2002e1f8800b99b6002e034800b887a002e005801d809e0076026801d82be32ca009c2630027004c00ec007003b257400ec09d003b0074019c967006701144ab401d8026007600e8033909600ce003803392ba00ce04e8033806601061e18041821601061ec8041821a010650f8041815e01064ad804194f2254200ec84b003b255c00ec3a30219004e4258013821a004e009801d8746255a009c03300270434009c95900270f0c009c30f00270994009c2630027099c009cdc70027042c009c7050027212c009cb650027001c009c95d0027309c009c95700272e54009c28b0027287c009c02100272504009c0a50027256c009cc0100270954009c03f002704d4009c95100272fdc009cb5700271f24009cb6d0027025c009c403002701bc009c0b50027259c009c3d90027004c00ec1d9003b015400ecac5003b259400eccb3003b013c00ec973003b01a400ec0c703b9004e0148013804e004e6e3801380260076008801d803a01064b9804180d201060038041984e01065ca804192ba01064ab80419282010601f804197ee01063e48041812e01065b280418516010605280418f1201065c58041883a01065f980418f86010602f8041875a010609a804196ae01065b680418806010603780418b66010666f804199ce0106405804192ce01066548041804a010605d804185c6010612a804192a20106010804192d201061e18041861e01061328041807601060b7804190b20106063804180d601066ac8041808202f60e180bd957602f665980bd958a025205ac957016b0cb405ac045016b029c05ac965016b03ec05ac123016b015405ac00d016b057405ac1c911c100ce01980b58f6e02d63dc80b592ca02d613b80b5861602d608680b584c602d613380b588ea02d642580b5800e02d60af80b592ba02d650f80b592b602d652d80b592e602d605a80bd92ce02f605c80bd8286255a05cc969017303ec05cc61f01c102d64b280b582be02d623a80b58586)))) (q (q (ReplayFast.packedGroup 6 0x2562000c0010033256400cc019003b170400ec013003b25a400ec223003b0074017c973005f00bc01ac95b006b001401ac035006f1d5401bc837006f192c01bc84d006f111c01bc0e1006f0fac01bc957006f16e401bc62f006f000c01bc1a5006f182401bc693006f1a6c01bc8c3006f131c01bc24d006f0bac01bc163006f1ffc01bc4d5006f0a140944035800200d64ac80358b96255a017c001005f2564017c019005f0224017c5cb12ad0076000801d92b2007600c801d803a00be4ad802f811200be2e58956803b000400ec959003b088c00ec0130efd000600980018032000600e800192b60006000802f805e00d64ab803582b600d64b3803587b600d61ec8035804600d6106803583021a82017c0430c55000600c800192ae00060f1800192a200061918001803a00064ad800180260006000802f8c5600be1c4802f8c2a00be091802f8b9600be253802f836600be189802f830200be313802f92d200be4b3802f90b600be01b802f836e00be042802f82f200be4b9802f864a00be070802f859200be273802f84a600be4b2802f81e200be36c838280030004017c019005f255c017c1e3005f2544017c01d005f256c017cc01005f2e54017c941005f00fc017c543005f0a2c017c0a5005f004c017c15b005f259c017c3d9005f0f6c017c13b005f1434017cb8b005f1074017cbf9005f1f24017c0d9005f008c017cbe7005f1594017cbf3005f309c017c7c3005f025c017c05f005f0b8c017c969005f00bc01acd59006b254401ac565006b2f9c01ac967006b0f6c01ac3d9006b06dc01ac085006b371c01ac069006b00d4026c403009b01bc026c19d009b05e4026c93b009b0454026c465009b189c026c183009b087c5524035814a00d609d803596ae00d609e80358a4200d600d86a0805f250c017c08512e5000600e800192b600060098001800200be33d802f805e00d60798035830a00d60118062805f0d1c017c019005f255c017c1e3005f2544017c01d005f256c017c013005f18ac017c389005f1854017c123005f172c017c5cf005f129c017c1b3005f0374017c565005f0c4c017c181005f0614017c627005f03a4017c969005f259c017c045005f0c44017c6c7005f18a40bc4001803200064ab8001803a00064ad80018026000601780018c5600061c48001800200d630a80358b9e00d6253803581f600d603d8035847a00d638c8972805f255c017c15b005f259c017c023005f0dd4017c3db005f0f64017c01d005f256c017c013005f06cc017c1810d410076017801d8026007600c801d803a00d608480358c5e00d601a804d8316013634c8062805f0064017c02f009b259c026c01d009b0424026c1e3009b2704026c013009b0144026c057009b1b34026c065009b25cc026c375009b1444026c04d00b3259402cc4d900b3055c064404d92a201361f0804d83420136314893a806b0dd401ac02f006b259c01ac9c1006b004c01ac39d006b006401ac02f006b259c01ac1e3006b004c01ac01d006b042401ac511006b06cc01ac389006b12bc01ac3db006b0f6401ac049006b013401ac0e7006b035c01ac965006b033401ac3e1006b254401ac23f006b028401ac099006b149401ac6d9006b2a9401ac19b006b0bb401ac5f5006b01f401ac05900690136280804d83e20332024c0fb009303e4024c0410019007600e804992ae012600c80498026012609180498b96012606e804980f20126024804d8bca0136364868c8093004c024c957009300bc024c967009301e4024c5cf00930074024c01900930124026c2af009b1854026c04d00bb0174035407987d601e61f08079889201e6223807992ca01e6185807989b201e641c807982ae027202ec5cb00bb048c02ec0dd00bb25a402ec05d00f3283c03cc88b00f3095c03cc51500f317f403cc5ff00f3213403cc68d00f30c2c03cc05710710176169805d80f2017602b82bc809b02fc066404992ae01262e5804980260126091804981ba01262e78049803a012600c804992d20126191804990b60126253804989720126024804d809a0176344805d84b20b4a026c3eb009b236c026c447009b00e44b9404992ae01262e78049897201262e580498246012606e804992d2012631580498086012617980498d1e01261f580498a620126295804987c20126223804992ca012618580498792097a021c05700871a54071404180a201060318041831601060f08500803b0dd400ec02f003b259c00ec019003b010400ec013003b042400ec005003b06cc00ec1bf003b060400ec00d003b189c00ec0fb003b035c00ec96500390106002804192ae0106017804192ce01060098041824601062e58041836601060df80418302010600680418c4e010607d804181ae01064b2801c805f25a4017c019005f255c017c013005f029c017c02f0083048c020c041008704dc021c1b3008706fc021c1c500870034021c0fb0087035c5204041803201064ab804184de01062f4804182b6010631580418c2a0106306804190b6010630480418c260106020804392e6010e366804381c2010e46d80438d0e010e3be80438ee2010e295834a8083004c020c95700830064020c0a7008300bc020c26f008300e4020c5e90083048c020c239008306cc020c44700830fac020c963008318f4020c5370083) (q (ReplayFast.packedGroup 6 0x39401ac60d006b1abc01ac0c7006b356401acdc7006b01a401ac03d006b159c47c402192ba008630480218da21aaa00ac035002b339c00ac001002b001c00acc27002b024c00acb65002b257400ac28b002b029400ac789002b250400ac6fd002b2fdc00acb8b002b00c400acb95002b107400acbf3002b1f2c00ac097002b0f6400ac3db002b12f400acb57002b2db400acb87002b298400acbef002b1f1c00ac05f002b0eb400ac387002b1f4400ac06f002b16cc00accdf002b202c00acac5002b004c00ac9c1002b007c00ac973002b0e7400ac769002b259400accb3002b008c00ac021002b095400ac015006f000c01bc95b006f300401bc02f006f006c01bc521006f0d2401bc6cf006f0f3c01bc3e3006f00b401bc713006f336c01bc037007f25cc01fc0c7007f356401fc003007f300401fc025007f2d9401fc28b007f029401fc789007f250401fc6fd007f2fdc01fc0c5007f2e2c01fc41d007f2fcc01fc7cb007f025c01fc2e3007f2d5c01fcb6d007f2e1c01fca61007f2fbc01fc7c7007f017c01fc3ad007f0e2c01fc1f7007f2aec01fc04b007f10dc01fcdc700d100de4b9803792ca00de4ae8037804200de06380379ab200de0118037800600de6008037984e00de049803796ca00de1458037814a00de3c48037928200de5c58037972a00de20e803797e600de5ab803796da00de5c3803794c200de5f780378f8e00de02f8037870e00de3e8803780de00de65480378dfa00de5fb80378f9600de04b8037875a00de0128037818a00de1718037996600de04380379b8e01a200fc031003f270400fc013003f00e400fc447003f007c01bc0fb006f047401bc00d006f12441c0401f8002007e003801f984e007e049801f96ca007e4ae801f8516007e052801f8f12007e4a0801f9716007e018801f972a007e20e801f97e6007e1ec801f87b6007e25e801f96ae007e5b6801f970e007e530801f97de007e3e3801f80be007e009801f810a007e5ff801f8806007e037801f9952007e01c801f908a007e1e1801f954a007e313801f92b6007e0dd801f888e007e1ac801f8dfa007e5fb801f8f96007e04b801f875a007e012801f818a007e171801f9382007e3b4801f9966007e4b2801f9b32007e4b4801f9b8e007e066801f8c52007e244801f8906007e3a7801f9b1e007e023801f904a007e043801f9ab2007e3e2801f9256007e15f801f8a2a007e4a8801f82e2007e011801e806b00c401ac9c1006b001c01ac95d006b004c01ac769006b259401ac969006b056c01ac779006b0a8401ac035006f00e401bc845006f111c01bc3c3006f1ecc01bc329006f0e0c01bc485019900d64b2803592d200d63bc803592e600d6070803590b20dc2018c0010063001c018cc270063024c018cb6500632574018c28b00630294018c9410063004c018c76900632594018c969006332cc018c9670063056c018c13700631de4018c035006309e4018c03f006300c401bc12b006f2d5c01bcb6d006f010c01bc327006f011401bcd59006f1c5c01bcdc7006f00dc026c069009b2b14026c2f1009b0d24026c16b009b2e5401e4037802600de3b4803792ca00de003803792ba00de4b38037808600de02280378f6200de1888037845a00de4b480378ef200de0ad8037806a00de09b8037807200de04280378c5200de422803792b600de1e180378d3e00de3b58037806e023a021c01300871da4021c965008725a4021c96700871de4021c15b008700d4021c00700872574021c137008703ec021c11d0087015c021c00d008718ac021c8b300870384021c7b300871454021c973008701b4021c03900870214021c69f0087111c021c03700870fac021c491008702ac021c63d00870e04021c37d008703440f9403f802600fe3b4803f92ca00fe4b4803f92ce00fe3bc803f82b600fe01a803f800e00fe4ae803f86b200fe0d5803f8daa00fe4b9803f84d600fe198803f829200fe022803f86be02e2018c01300631da4018c965006325a4018c96700631de4018c15b0063001c018c95d006300c401fc085007f25cc01fc62b007f22cc0704031800e00c64ae803192ce00c609b8031802600c63b4803192ca00c64b480318ef200c60ad8031806a00c64ad80318d3e00c601b8031972a00c601f803181f600c608e8031813a00c602b8031871200c60068031804e00c609180318c5600c62888031836600c6459803180a600c6070803192e600c601c8031954a00c62238031837600c628d803180ee00c601882e8807f001c01fc95d007f259c01fc137007f004c01fc769007f259401fc969007f1de401fc15b007f00d401fc95b007f1a7c01fc037007f256401fcbff007f0f2401fc941007f32cc01fc093007f0a2c01fcc27007f08b401fc327007f011401fc1cb007f0a4401fcd59007f1c5c01fcdc7007f139c01fc103007f041401fc67b007f055401fc03f008700e4021c973008701a4021c5dd00870204021c7fd0be100fe386803f954a023201bc95b006f001c01bc95d006f004c01bc769006f259401bc023006f190401bc003006f25cc01bc039006f111c01bc3eb006f1a2c01bc057057500d64b38035833e228a017c3d9005f0f6c350400392b2000e5608003943e000e2e180038bb2000a00ec6cf003b10cc00ec3cf003b02b438940198222) (ReplayFast.packedGroup 6 0x2594008c01500230434008c95900231854008c28b00232e54008c94100230004008c96700230cd4008c837001f006c254400592ae001642580058016001600180058d320016086800592b2001632580058c1a00160038005984e001600a800598020016382800596ca00161458005814a00164ad8005826a00165ab800596da00163c48005971a00161ea800597e600163e1800580be00164a080058dfa00165fb80058f92001604b8005875a00165ca80058806001603780058b66001666f8005804a001605d800585c600161c58005801200164b98005800a003e0a8800f92d2003e000800f815e003e071800f82ee003e0e5800f92a2003e038800f868e003e007801192ca004665980118bf600464598011818e004607080119ab200461298011854e00466e3801188f20046034801182ea004647c80118c6a004604d80b6801f0004122400b9096002e4ab800b87460432004c011001305cc004c10d00132564004c0150013054c004c84b00130a2c004c0010013255c004cb9500132504004c05b0013003c004c003001303ec004c61500132384004c0390013013c004c22d00132594004c4570013074c004c147001300cc004c3a50013198c004c061001312a4004c64f00130c6400d40038c5e000e001800980320026315800996fe002600f8009805200260138009895a00265ca80098516002605280098b9600265b280098f1200265c58009883a002637e800997f200260038009984e00262a18009818a00264b38009802e0026673800992d200262e180098bb2002633f80099b3200266e3800980020026276800988f20026382800982a600260a88009802a00265f9800992b6002660080098f9600260028009826a00263e18009812e00265ab800980be0026171800996da00261d680098806002603780098b66002600d800989520026004800b8c6a002e0058013818e004e4b980138e9e004e02d801388a2004e0b980138056004e02380139576004e562801380e6004e0548013904a004e1788013915a004e1a4801c801712a4005c0090017172c005c00700172e54005cc0100172d94005c28b0017256c005c13500170014005cce70017259c005c5d700170004005cd590017077c005ccb30017002c009c06700272b14009400b9ab2002e4ad800b800a002e2e5800b88a2002e1ac800b9576002a00dc4ed0037054400dc15300371c1400dc2af0037339c00dc5cb0037001c00dcc270037029400dcb6500371e2400dc6fd00372e2c00dc41d00372fe400dc60100372d5c00dcb6d00372e1c00dca6100372fd400dc7cb0037025c00dcbef00371f1c00dc05f00370eb400dcc010037100c00dc06f003716cc00dccdf0037202c00dc5430037031400dc2e300370e2c00dc71b0037328c00dc95b003725a400dc3130037259c00dc5d70037254400dc5c30037176400dc67f0037366400dc1230037371c00dc4790037008400dccb3003732f400dccdb00371fdc00dc023003718d400dc2ed0037006c016c521005b0d24016c6cf005b0f3c016c3e3005b00b4017c3f1005f00bc018c01100630514018c35d006305cc018c195074900be4b9802f8bc6019a011cd99004725a4011c28d0047113c011ccd5004725cc011c0670047249c011c4c100470c54011cd590c4100864b3802180aa00860af802182ba008631a802182ea008616182a6802f175c00bc01712a1007e0ad862a8033006400fc00d003f03ec00fc959003f043400fc001003f08b4276401980a200664ac8019821a0066000801981060066091862e80070004001c00f00070274001c0510007255c001c0030033256400cc10d0033006400fc021003f007c011c24100472544011c99100471194011c8f50047062c355402192b20086000802183c200860f3802188ca00862408021932200861a380218482254200cc0030033256400cc10d0033003c00cc051003300040414003801e000e02880038002000e001801992b6006600a801991ea0062001c957000700bc001cb7f00072e54001c62b000718bc001c15b0007259c001c00f00070044001c9730007027c001c00500072544001c28b00070004001c1230007172c001c5c300070084001cb6500072594001ccb3000704d4001c0c70007371c001cd59000701a4001c0930007008c001c9db00072b14001c0030063054c018cc01002500be097802f8bae18c2010c15f11b9007e1a384ec8033190400cc0070d5500564258015821a287a009cc2700270294009c78900271bf4009cbf700271f24009c09700272d5c009cb6d0027100c009c06f035900064ab80018002004e003801392ba004e0098015806200564e08015803e00564b98015873a00561ec801587b6005625e80158ed200565b28015802a00664ac801986ea006628880198366006606e801980a6006601080198d9a00664ad8019803200ba010c9730043008401acc27006b024c01ac95d006b0a2c01ac0a5006b1e2401ac941006b1bf401acbf7006b2e2c01acb95006b107401acbf3006b1f2c01ac097006b2d5c01acb6d006b2e1c01aca61006b2fbc01ac7c7006b017c01ac3ad006b0e1c01ac7d1006b01bc01ac5b3006b337c01ac025006b031401ac2e3006b0e2c01ac965006b25a401ac3c9006b32cc01ac501006b1aac01ac075006b040c01ac105006b))) (q (ReplayFast.packedGroup 4 0x165ab800596da00163c48005971a00161ea800597e600163e1800580be00164ab8005972a0016201800580de001665480058b6600164a080058dfa00165fb80058f92001604b8005875a0016004800592e60016086800592b200160a980059096001600180058c2a0016002800f926a003e331800f8246003e254800f8c4a003e00780118162004616480119ab200464b28011996a00464a8801199be00465b28011814a004609a801196ae00465b68011800e0046201801180de00466138011804a004605d80118f12004637e801197ee00463e48011812e0046171801182be004602a801182ba00464708011807600460e6801199ca00465578011901600465628011812a02ca007c957001f212c007c003001f0434007c959001f0014007c663001f1854007cb95001f0a2c007c941001f0054007c001001f259c007c335001f003c00b400592ae00160018005802a00164ad8005801200164b98005821a00164ac800592d2001632580058d32001634980058d360016002801181f6004608e80118022004e36c801391c2004e1f58013898e004e0098019935a259a009c15b002705b4009c3470027067c1234011802a00464ad8011801200464b98011821a00464ac801192ca00460088013859203b2008c9570023212c008c0030023) (q (ReplayFast.packedGroup 3 0x2c001c769000725a4001c9650007255c001c003001b1854006c8b3001b003c006c389001b1764006c4a9001b1234006c6b7001b132c006c4ed001b0d1c006c335001b05b4006c00d12cd003e25684ec801b0304488400b8012002e002800b8002002e276800b868e002e4ac800b80fe002e33c800b93b6002e47a800b92b2002e07d800b801a002e3b4800b86ea002e4b4800b92ca002e288800b8366002e020800b8092002e029800b81ca002e174800b86221be2004c957001308b4004c005001300042764005801600160038005984e001600a800598020016382800596ca00161458005814a00164ad8005826a) (ReplayFast.packedGroup 1 0x4a9800192e200060008003800e2572000c009000304b4000c12500030014000c0010007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1100100000000000110100000010000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1100100000000000110100000010000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1100100000000000110100000010000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 148, 176, 184, 188, 236, 248, 252] 0x1100100000000000110100000010000100010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
