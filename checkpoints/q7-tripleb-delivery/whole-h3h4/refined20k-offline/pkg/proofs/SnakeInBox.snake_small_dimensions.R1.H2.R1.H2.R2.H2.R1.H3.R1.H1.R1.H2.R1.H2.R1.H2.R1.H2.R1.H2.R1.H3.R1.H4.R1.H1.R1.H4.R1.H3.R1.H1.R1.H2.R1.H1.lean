import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xff5f725e)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x176ee62a2)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13365f4bc)) (leaf 0x1a233448851)) (.fork (leaf 0xfa1b43582d) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x114e22442)) (leaf 0x1722dc4c839)) (.fork (leaf 0xce19431843) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x149e8c516)) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10ae0e264)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2bd)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13de74282)) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x13a844)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x15e6b5568)) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b22644a889) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 22 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 56 6 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 28 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 43 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(start h 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x131832)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x184f022aa)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13866927e)) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x11be3026e)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x153ea028e)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x110619268)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x144e82286)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13c8c8)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2582b) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x168eca29a)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 60 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 38 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 30 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 27 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 42 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1025fd260)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17def42a6)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13f8ce)) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc35867) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x117e2826c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2dc578a7))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x14685c)) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10d613424)) (leaf 0x16e2d459893)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14167b4f4)) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13b846)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a433849) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1626bd578)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744d81d) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 23 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 41 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 50 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1328b4)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18bf102ae)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13ae6e4da)) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11fe38270)) (leaf 0x1b234464889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1498e2)) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13583a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x144858)) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12f65727a)) (leaf 0x1a233c66891)) (.fork (leaf 0xe21b435865) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x14f8ee)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 39 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 31 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 36 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1005f93f0)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a6ed2a4)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1346614c0)) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1368bc)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431823) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x14ce9228a)) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x10c611266)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b61742d84b) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13f677282)) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x125643484)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1616bb296)) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62744d893) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 22 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 57 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 44 6 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 33 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x105e04406)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1887092ac)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x139e6c280)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439835) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11de34270)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x156ea6290)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x11161b268)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2684b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x145e84286)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x12d653278)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14e8ec)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 24 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 39 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 31 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 27 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 42 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(inc h 35 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1035ff260)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1816fb2a8)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13766727e)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c43786d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1378be)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x150e9a28c)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x10e615428)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x14267d4f8)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12964b276)) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21a432829) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1656c3584)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4b81f) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 59 6 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 38 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 45 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 41 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 51 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x109e0c264)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2b5)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13be704de)) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x121e3c272)) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x14a864)) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13225c4a889) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x113e2043e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x148e8a512)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13165b27a)) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1508f0)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 25 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(start h 2 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 28 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 43 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xffdf825e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x152874)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x133e604be)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x115623444)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14c69128a)) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x133836)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x63e)) (leaf 0xbe15c0f817))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e675282)) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x124e42274)) (leaf 0x1a23346288d)) (.fork (leaf 0xf21a433865) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x15eeb656a)) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e2744d893) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 57 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 28 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 44 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(finish h)⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 33 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 49 7 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x105603262)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x15687c)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x140850)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x138840)) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x148860)) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x110e1a268)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d857) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x145683286)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12c651278)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1696cb594)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 24 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 61 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 27 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 35 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 52 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x102dfe260)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x154878)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x136e6627e)) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3384f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x118e2a26c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14fe9828c)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10de14426)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x141e7c4f6)) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x128649276)) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x14c8e8)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2544681d) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 29 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 45 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 41 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 34 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10960b264)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x18ff1862e)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13b66f4dc)) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d432835) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1398c2)) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x15aeae292)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11361f26a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x148689288)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13065927a)) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1706d929e)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xfcdf23e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 25 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 39 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 28 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 43 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1308b0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x153876)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x134e624c2)) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11762726c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31843) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x14d69328a)) (leaf 0x116a2b)) (.fork (leaf 0x11318f) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x10ce12422)) (leaf 0x1622b448831)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x140e7a284)) (leaf 0x1f23646a859)) (.fork (leaf 0x20220438841) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x126645274)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433849) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x161ebc576)) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 44 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 41 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 33 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 50 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x106e06262)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x15787e)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13a66d4d8)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32835) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11ee36270)) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x157ea8290)) (leaf 0x1e23bc678af)) (.fork (leaf 0x16e27c4c897) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x111e1c268)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x146685286)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13d84a)) (leaf 0x1c2344678cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x16ced229c)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 24 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 31 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 47 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 27 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 42 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x103e00260)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15587a)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x137e6827e)) (leaf 0x1b235462895)) (.fork (leaf 0x1e61d439853) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11ae2e26e)) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432825) (leaf 0x1a233c668cb))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1478de)) (leaf 0x1d239464869)) (.fork (leaf 0x16a2644a893) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1348b8)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x142e7e4fa)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12a64d276)) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x165ec4586)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4781f) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 23 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 38 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 30 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 41 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 34 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x10a60d264)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2b9)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1418d2)) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33857) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x122e3e272)) (leaf 0x1b6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x15deb4294)) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22644b889) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x114621440)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x14968b514)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x132e5e27c)) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b435865) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x173ee02a0)) (leaf 0x2023fc78881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(start h 4 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 49 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 28 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 43 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 55 7 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xff5f73ec)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1776e72a2)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x133e6027c)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x11562326a)) (leaf 0x1f22e45b839)) (.fork (leaf 0xce19431823) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1458da)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x10ae0e41a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2bf)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13de744e6)) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13a8c4)) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21a433865) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x15eeb6294)) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22e44c889) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 22 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 28 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(start h 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 49 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1318b2)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1857032aa)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1386694d0)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11c63126e)) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1546a128e)) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x110619430)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x144e82502)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1922a444809) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12be50278)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1696cb29a)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 60 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 38 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 30 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 27 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 42 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 35 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 52 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1025fd3f8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e6f52a6)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13666527e)) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x11862926c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1468dc)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10de14266)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x141e7c284)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x13b8c6)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433829) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x14c868)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4681d) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 23 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 29 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 41 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x108e0a264)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x18c7112ae)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13b66f280)) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x139842)) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x15a6ad292)) (leaf 0x114a27)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1358ba)) (leaf 0x1722dc5a839)) (.fork (leaf 0x10aa13) (leaf 0xbe16c2b853))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1448d8)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12fe5827a)) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43584d) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x16fed829e)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 25 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 39 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 54 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x130830)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17aeee2a4)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x134e6227c)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x116e2626c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14ce92522)) (leaf 0x1141df)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10ce12266)) (leaf 0x1622b454831)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x142854)) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x125e44274)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21a433865) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x161ebc296)) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 44 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 33 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 50 6 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x106605262)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x188f0a2ac)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a66d280)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11e635270)) (leaf 0x19231c62889)) (.fork (leaf 0x1ca19422825) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x1576a7290)) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2644b893) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11161b434)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x145e84506)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12de54278)) (leaf 0x1a233c668c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x16c6d129c)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 24 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 39 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 31 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 27 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 42 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1035ff3fc)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x181efc2a8)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1376674cc)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x11a62d26e)) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1a432845) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14785e)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x134838)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x142e7e284)) (leaf 0x1f636c6585b)) (.fork (leaf 0x13224444809) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x129e4c276)) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x165ec4298)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b81f) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 23 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 59 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 38 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 41 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x109e0c416)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2b7)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x141852)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12263d272)) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x14a8e4)) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722644b889) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11462126a)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x14968b288)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11518d) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13e84c)) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1736df2a0)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(start h 3 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 28 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 43 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 55 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xffdf83ee)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1528f4)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13466127c)) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3584f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13683c)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431843) (leaf 0x1de33c5788f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x14c691520)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1338b6)) (leaf 0x1822c457831)) (.fork (leaf 0x1b61742d853) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13ee76282)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x125643274)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd219c32849) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x14b8e6)) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 57 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 44 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 33 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x105e04262)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1568fc)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1408d0)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1388c0)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1488e0)) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x110e1a432)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x145683504)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623445883) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x12ce52278)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14e86c)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c62cc51883) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 24 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 27 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 42 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 35 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x102dfe3fa)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1548f8)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x136e664ca)) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x13783e)) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15069928c)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10e615266)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21742d81d) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x14267d284)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x128e4a276)) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1656c3298)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4d81f) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 45 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 41 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 34 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 51 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10960b414)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2b3)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13be70280)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ea1d432835) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12163b272)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15b6af292)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x113e2026a)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x148e8a288)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44680d) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x130e5a27a)) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x150870)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 25 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(start h 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 39 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 48 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 28 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 43 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x101dfc260)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1538f6)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13f84e)) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11762744c)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14d693524)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a224447889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10d613266)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x14167b284)) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x126e46274)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21a433829) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1626bd296)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 23 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 33 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 50 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x107607262)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1578fe)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13ae6e280)) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439865) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11f637270)) (leaf 0x1b232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x149862)) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x111e1c436)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0xde1ac2784b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x146685508)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13d8ca)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x14f86e)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 39 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 31 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 42 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x103e003fe)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1558fa)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x137e684ce)) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x11b62f26e)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15369f28e)) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2644a893) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10fe18268)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1438d6)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19224444809) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13c848)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x14d8ea)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 23 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 38 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 30 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 27 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x10a60d418)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2bb)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13d673282)) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x12363f272)) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x15e6b5294)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1722644a889) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x114e2226a)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c32863) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x149e8c288)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13365f27c)) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x151872)) (leaf 0x2023fc60881)) (.fork (leaf 0x1161a5) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(start h 5 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 49 6 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 28 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 43 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fae21e84410c492fa64e982cb13a92f9e2d882e297cb13a434384e697c7132434e84c6964f28545938a1697c3116c22c8b0a97bf19cc1264bdd8c1e11b434a846497b710bc349843097b313b4277862497af182c212869308452ee62d58bb90cf20b925eacafb161d2f4e57f8b0e97a3184c270869d09bd2ee62d185ab1772185a5e7c56f0c292f3625185e10b292f2e0c1861097472e8c30a4bc982fe18425e3c51708b60f241cd4bc5857a199c15f4bc3841a184a5e0cb27068d2efe06b83fb0c2d2ef625a8bbb893213225dcc27d05d12ede0f481e316112e7e0f98b9e976b183c2f9846297672c5422a83ed07d12ec6308818f027e06125d7c5f50bbe16a42fc4bad8c32175c35185d2975713c42758b0e97530dcc27884cc974f09fc1934ba58ae615ec3124ba18a762e825d1cb950a522e8629f8b0e973f07b45844b9d815202ac5864b9b86462e66113822516112e5e2728612972b18542928afb0a512e4e51a8a44965b2cb445f4b91965a22f25c7cb2d11752e3659688b897172cb445b4acf959e1f4a5c4cacf0fa12e1e56787ce970b2b3c3e64b83959e1f2a59ccb390f892e0659c87c296ff2ce43e04b7d96721efa5bdcb390f792cf659e87a696f32cf43d24b77967a1e8a5bacb3d0f412dce59e879e96e32d2c3cb4b3b96761d2a5b7cb3b0e912db659d874696d72cec3a24b47968e1caa5a0cb410e352da65a0871896872d0c3864b3796861c2a599c6fd16662cdc3774b6796661baa5b2c60507f92d8e304838a96c318141bc4b5f8c0e039a5aec60300752d6e2f383a708bd2d66285851304ce092a5abc60d08721a1c21b4b5584422c225a9c613061a2d460e78204969f10ec1f9842a94ff29fc5844b2d91662c5c45a4b2f89f613f43124a738c2601041068a73013d29a604e8a6901412cf63cd8b150f392ce63dc87bb166b2cd420380e50c1d2cd6071860c96631ea432687aa967f1f543eb8b458216044c30584190c192b3e3e38b1d0f912d363c487870c921d825a5c74f16962d2459d8783169a1cec3a5875b16962cec5a38783169a1e143b6876f0ec21d5c3a48acf0e712d363ba87310c8e1cca5a5cb4b169a2cec3a68b490e7e2d143978b410e422cfc5988b3516722cf45978b2d148629043584b2d965a1afa597cb2f0d992cf659e86d696732ce43724b35966a1bd2598cb310e092cfe59f8712969b1d3c3af4b4b96762d245a387710ee61d843a7875b0e961cf4567c72b0e46190c3924b3396661b6458886da96672ccc36e4b3b8e822c6c3a14b49968e2d143964b47968e2d2459d8b3716661bfc38086f90dda1bbc37486dd159e1b6a5a4cb430e1d2d1e5a0871c968b2d145a18b3f0e212d165a0871e96871c1c58c870896831c545898716967f2cc459d870296632cd459886f2966b2ce459a86e296732cf459c86d4967b2cf459f8a41147e1aba59fcb2d0d792cf659786ca96772cc459b86f096632cd459886e0966b2ce459a86d296732ce459d8a3f147a1ab259dcb2d0d752ce659786c8966f2cc459986de96632cd459886d0966b2cd459b8a3d14761aaa59bcb2d0d712cd659786c696672cc43678b33166a28e451b86a6966b2cb435a4b33965e1b0a598cb31166628ec51c86a896672cb435b4b318d8a2cbe30386c0965b180c3594b2b80121a040054b29801219fc0054b27801219f40054b25801219ec0054b23801219d40054b218012198c0054b1f800a18d40034b1d800a18cc0034b1b800a18c40034b19800a18bc0034b17800218b40014b15800218ac0014b13800218a40014b118002189c0014b0f8c1218143104b0d8c0e180c30f4b0b8c0a182430e4b098c06181c30d4b07801618040044b05801617fc0044b03801617f40044b018b6a002a57fc4b3000d2bf6258800695f712bc0034af9895a001a57bc4ab000d2bd624b800295e710440034af1881e001a577c40d000d2bb6205800695d710240034ae987ce000a573c3c3000d2b961e0800695c70efc0034ae1877a001a56fc3bb000d2b761dc800695b70e640014ad9872e000a56bc393000d2b561c8800695a70e3c0034ad186ce000a567c36500052b36003836300092b2e003836100092b26003835f00092b1e003835d00092b16003835b00092b0e001835900012b06001835700012afe001835500012af6001835300012aee001835100012ae6001834f00012ade004834d00152ad618c8008956709e40044ab184ee0022557c27500112ab60f080049557077c0024aa983ba0012553c1db00092a960ec80049547075c0024aa183aa001254fc1d300092a760da8000953706cc0004a998362000254bc1ad00112a560d58008952703f40024a9181f60012547c0f900092a3607b8004951703d40024a8981e60012543c0f100092a160778004950703b40024a8181d6001253fc0c3000129f6060800094f701f40024a7980f6001253bc079000929d602c800094e7015c0024a7180aa0012537c053000929b6028800494d7013c0024a69809a0012533c04b00092996015800094c700a40004a61804e000252fc025000129760028023000d296e0028021000d2966002801f000d295e002801d000d2956002801b000d294e0028019000d294600080170005293e00080150005293600080130005292e000801100052926000800f0005291e000800d0005) (ReplayFast.packedGroup 6 0x27ea5b4cb69168e268a5b4cbff1359317e62f8b471341317e5ff89aa96eb2dd462f8c5d11b9317e63288ea96eb318c47c4b7d96fa2dd462e88da96eb31944744b7d98c623da5bfcb7f16fa317446c4b7d98ca239a5bfcc6311e92e1e5c38b7f18ba235a5bfcc6511c92e1e63188f2965b2cb45c38c8511452e1e63388b097232e445c38c8511412e1e63388ae971f2e3c5c38c85113d2e1e63388ac971b2e345c38c8511392e1e63388aa970b2e145c38b770f622dfa5c2cb3f0fb9316662c8b8516fa2dd43d74c59967e1f6a5b5cb6b18b2317c5b48b3716ce31a263fc9ef062227c25cdc619067e2e6a627c97112e6313c63f4d2f8c2204245a54d2d8c2a17846494d2b96260e7c1cd4d299626018402d4d27867e31ea692cb1300de016a691cb1300e6016a61fcb13187d348658b81bb050206da5f9cb15021e037c0624b2b96562fca5f6cb1317d92f1e5898bc6969f2d3c3054d1f846a199c11b4d1d86262cac134834a9a3708e432282329a33184460686550309345e2498b2b0b5e161c2fd4be597ca184a68ac4330c19344e21c860c9a230c8c30c4d0f88d6183a686c4670c1d342e234860e9a132c8424a4d07886a1832682c4370c19340e216860a9a03165c30b4cff89be184a67ecb29069133ee295861499f3149c30a4b5f966a2d7a67bcb17036d33d6294861499e72c641ca4cf189d2184a677c4e30c2533b6156861699d72c540624b23964609ea674cb1d0825339e589805a99cb2c440164ce3856a185a670c2b10c2d337e157861699bb0acc30b4cdb8246182a66cc11d0c15335e08f860a99ab04843054cd3962a0fa2668cb21035d333e1038612999b166430b4ccb8852182a664c59b0c2d331e1078612998b08143094cc38ba61862660c5cf0c3132fe2c98616997b176430c4cbb8baa186265cc5d10c3132de0c28610996b2c4c1cd4c6d859a0b443114b418c1e11bc5ee4cb380720ddc3054b7796ee32cc3c8878901621e1a659ccb316821d3c63687670ea22dac62c8c5f16d22cdc6348b670dce18ec3744cb396821d843b2874f18d932c609b8caf8342061a656c11b0c1532ae0fb81ff161132a612e8565049d329e405844310192f365e68616994b184c2c084b709cd328e1448b0899432cac1a54c9f962212e41c28368993b150c2a5862498d331a437d4c25984a282a64dcc2514112d065a0877e98bf317c3934c5998b21cd264cc105021a2d5264bc615094615c42924c9588621832649c61504ba3246251852c991f24941098926991b216c239885c991725c42a089729913216c23c885c990f11240998b0f163e2c32642c8991666225a641c86910d6216c42e884f0cc2211a640c92509e6249a63fc5450c4931f6231860e98f7073c1604c55975631545874c7984a219a41254c7785d619ac1714c758a7a14e43124c73811a18e40444c718c1e0edc5da4c6f86da1322599c1a90c212d2e308819318192dc60a6814b16112fc65f8861896df04246064b3b8416184a59ecb1106d12efe06a8bbf0c152ce6286850916152b3e04f864501492cc6492821b124d31ae6358b31159e2ce45bc87b7167a2cec3a78b6f0eae2dc45a6876896772dc45a68b3b0eda1e045a5879896632cfc3f04c6b8fea1fcc63587e316621f92635cb790f662e045c48b43967e1f7a5bccb7916862d043c08c6b16761dba5a1c79516821df43ba87930f12192c3c34b4198d61dac3a78c6d96da1d4a635cb6d16de1d625b6cb6d18d631b45a08b4318d22cca636cc5f0e5131ae62c873698d31bdc61486f898cf229459088a698cb237c58f88e098c723b463188ed03fa23ba631c613097623ba5a3c99d04e2266a625cc4b0c2e27a42d289e69897279c17e89e8984b30945038c4b14093096612861898c328945948a26969328b45958a2e96772dbc3ae8b3b18b22d2439d4b6f96de318462f8b4698c3316439c4c5f8e4601943924b3f967e184262ec8d303a2234262dc85b02f6217262cc73100ee1cca62bc3750ad62f8a62ac49d09a12bde26584d106e62bdc5874c538c2a0e942a7861518a21a842954c518a461852627c97112e6153430a4c4d8c32173c35085d696ab08745aa4c4b865e310e6218616954708c455182349893109c3054c478c2609b4622c04504092d165a28610988717941988618988318440a38115034205fa61fc13900b530a661480470c1930f616382c9161930ee14c8297161130e627c8501161d30de30a84a30aca142c2f08c32986b2a1454982bc9867149430a4c318b2a185a617c5490a9e2c3a616c15f0c82058a615c5750afe1892614c0490712184a613c4bd161530965028a070bd2185260cc30d1831308e21b86850869308623f8624983f08243094bf38b062fca60ec811104d306e42d816d10b930660e78210982f12745874c1585160c341714c138a5a1852608c30f05c5303e2028462981b06043084bf389262fca605c2e30cee0b9a5f7c30d17dd2c964fb8b2513f1302632f8180980f2c3c24e852c980b1234248809e980717b42f88bd8980325244ad4bff934a2c8c4d34bf594222fd25fec4a30c2d2fee10f824a97f30a2c1914bf788da183a593cb2714352fd65938a1897e717dc2fd4bf1864a19741914bc98c22060c32d8bc897df09f41714bd595ca2f545874bed878a0e6a5eacbd515fa131a5eacae517a9)) (q (ReplayFast.packedGroup 6 0x329c3f24e4d839e392e18682b89c93182c01882fb01a632b2723c1071c7139162cf859d161d390e12f8254967b0f3c1c18b3c9c831e2405887869c7f073c13182389c7b0f341e78b0a9baf375c30a4e3b808a38e60188ce49c6f17cc1a282389c6b1a246094bed87662fb2719c611022206945e44e2b8b4a38b25ebc60b0b460fe45eb4e2d85fa185a57cc4cb15f2132264ac1cb19ed2f6e5ed860c95d72bac64a4e1b8c22386c7168e2b022a36140388d289c6330f45e24e2f80d23712716c6111c36063c6064e2b84ce092a714c611032604245e54e2782120bec1724e2583f2388e131824a9c37184470d82010406379a710c60d0876100c6894a9195222c3270fc60d0876100c5ab4dd59756375270ecbab161e127c2684e1b84ce092a6e9cdd309a138662788de49c2f08545864d038c1610ec1f98b4f0d06340a70ac2f10c45384e21d8b0e9c2310f468a4c59901604b44064b4d90b611f442e4b7996f22d3462c4b6b99660dd40424b49969232cc5b54e0f92062462706c80b089620325adc3f3090e2d6a705c9d30b3e2752704c80b02522032703c971048625ca702c9bd1391380e405844910193806418883896832d043074dff865a0c9a551c26701462a8c5ce4dfd834a2f2a6fdc85b09022172617c971185e25ca6fccae115ba33d26fbcae715c633d26fac0d319b937ce6858aeb18f937c66098ae518652d062018b409bdf0c5c3064ded867a0b1415d4deb83f607d45844de9828e05245844de7827604f45844b978c2633bc34d8b969bcb0dcc2d58db09bc7202c222880c9bc3271c5f48d671396275c6dc4ddf9322361c4c94ddd918212944614ddb95ce342a6dbc2c51b6d37661f58cd29baf12742688afd182537565878c55093a374e34184ce9ba3183421d8d13192a2d145f34dcf87462c2a6e6c7890f0e02e405f8b0c9b97334c5854dc9961e2e8425385369b8f25a44bd4dc580ba339a6e1c97b1311370618682ec9b7f184c5d58b0f094e33c26dec5a3175131263478c489b7709ac1254db9968e2cdc5938c9b17122fd45bb4db78586188a6dac415082e2c2a6d9c839109d2bde2788ac5158e2f941c08cef0b622f9c17681090c1616ac57b4db189961a5c2664da7861e369a6d7cc3115de33226d6c60f080611bc6874c0789462b5e2648ad709a12e8e30a8ba317420e946034dab8c2a128c2f58c329b530dd42d184c89b4f04441714c43866e310a6d2c615074a36426d1c6150bd6325a608c1011821368608a811716a935fe5d5847b1afd367e0a281431b0936761b58b3c9b3704145844d9984ce09526cbc19f030d36561b68b3c987f088461f4d938c2a0e8c2f58d918c2a128c6be4d8f827a04ec6c24ca3850e328a6c6c1cd19ed362e14a8293161136261338254987f01cc0308c3e9b0f15c430a4d858402080c5844d838aca18526c0c58f0b222c2a6bfcbd908ea2eaa6bec6150aca30ca6bdc17902b52ebe162833d05812ca62b48b2909122eba6bcc34301c20ae269ccd3912cd35de4a789669aeb253c4b04d73925625026b8cc63122935be47f891498cb23fc48d4c6798ce3192634c86110ed34de430887c971b2d9c4254b8b906a212a5c3c83510a12dce5b988269a6b1fa44014b3f967e1ff269dc7e90ff934f669c8d3d12c534e669c8d3b12a134e66428d391285321662e8c85125931766318c5d122d318e6318d35170e2e2c4644c6398c6240269acd35171a34dc4474d359a6634d443c4d339a6234cc4314d3196ce34c44264b6796ce31a441b4b6796e62d9c4144b7396f62dcc4094b7b967e2dec3ff4b3f97062cfc3f54bb79492291c5888045176e00b2612c2710b11321e222812f190d31862c6837a989716cc1c64b6d84e600f25bccb7916d931665bc877918b2312c3c74b8396f22e0c630877a964b2c946124b47968e30926b6c9d113b935ae4e789dc9ad327444ed4d67939e276a6b2c9b71389358e4db89c29ac326345b44d5f92da26026aec96f12fd356e4b6897e9ab325244ae4d57924224da6aac923126d354e49089389aa3248c49c4d4f96ea242a596c883165935364428b2c9a9721644364d4990ae21b26a3c85910dd3516417884098d731ac40f4d4398d620725b6c77917052de65bc8b6d0ea92de63a887669727287c5c94b77943a2e4a5c0ca1f14452e2650e8a229a8335044034b439a822012635cd4118d620225c2cb850fd935066a08b4317122e045bb8b790f6935065c287f09a7f2e143f74b9394422e4a593ca13164d30965018c249937280464d4b2593ca2c925a3c9e316492cde4f08b3696d326645b44c5f932e317a5ffc99517fe2d1c4cf4bff97fe26a269ec94d1a7724fc69cc929190b244c62ecc6311f92dd64678b7496fb23345be4b7f91962dfa632c8c7170d318e5c58c6318ca231462e88d498cb31944714c6398c623c2596c89516592e464498b90971f22445c74c67911a2e325c5cd371716319c4458c851135319e63388a89a6f21d469ac85f1a672124698c83318d320945b3c80f16e71fec5bdcb3f0fcd2e0e3c68c58967f312c59f8b8316f61eb43c58b72967f2cfc3ec4c4b8eee31863a8876296d71ba45b54b498dce2daa5c9cb93169231845154b49969228ca5c9cb93189631845144c4b969228c2592cb2513ea312c4f64b25964a27f259bcb3713e6312c4f54b37964a) (ReplayFast.packedGroup 6 0x35045c74c679a82319a5c8cd41172135366a08d4c965b35045964c5d9a8231726b8cd411ae132166a08c849e9b073c5f24f4b8c2a179c6194ec7878e3b1a6dccdb916193d2605880a09e8f070467b4ec380ea3b0a53bc23914ee08c27a2c3750c153d0e0a2822700e234a27a0c61701a20b2466e4e019916257a641c869190632347004e9d9796302474e4db19c0e30bc58c8c3c98ab2eac62a83731b613cfe572851d0a322b5a79ec32d067e087c09f83269e770b5416b8b0c9db718341c08eda9e730c0c08482e49e6f202c226880c9e6b249427b89269e67306c4324f31937226f2752c2d71d493cbe28f851d197d2cc649289271662385a6e0cdc10ca63052796caf71ba934166898d0518520c446624f2b870210fc68a4f29963e2c3a752c2d51d493c9e031808e9c97392c1868a87950e0b02792c43b1995372e55d8abf082a0fbc2028dca9e4705ac0b386229677184c663863f16753c8622a845716153c7e4928c39124d3c761f9846f087633a278dcb33176135064448199110d396e72d8d411e3220026a0cd4110313c66405880d0ff219643fb4f17927a088c49d4dcb9b02372a78ac18d021232c2789c60b1966065466d4d839b061342788c25504b6095c3114f0f838633da6e0c28b1b8138ee0868e3a999b185c680869919993c361d08cb49e1709c41254f098222061a534c26714d13c1e3088193181318446048bca9e0b18440c68de7181929ee53d8f0392ee25e4645895f1ae93c06308818f18193bfe308818f1819351e2858d469dfb216c0ba885c9df7185c6a3c5e11979352e6a58d4710b6217442988470cc2211277cc6170bc630c25bac5650a1615825bfc18f027e061a65ec61919721a5465e4bf3819a2fca745c92509fe249a57bcaf70c25377e6ef8e8a96d32da47454d6396d2358a5c7cb8f16fd2d0e5a188189cb7350440d4e8b9d16396a6eece8b13812ffe5ff8975130d2df65be8ddd16ea243277bcb7d12113a365be890697ff2ffc7464c5f9316317a6f7c3150c2616c46f74d8f831e363c0ae4ef58c22063c6f38cb69b2f063c0888d969ca3105c7284ef38b6209f41764ee183ee3b82769c0431da5327e1b68c9e99eb33d430a4d23829208846914d359cb234d25e3c3a1076a2f1a778c06b01413bbe2f38cba9ddb0a341478b089dd70a3c148828d04fa0a2c58486170c322c442f08be119853ba62f086189dcf36046614ee5973e3b8e17c82e49dc30a3464a4edf9312317a76ec1910312188a76dc43f1a0d37662008dd89db309ac12a4da9894636a276bc0a10c7a028a76acddf1ac53b4e07f8e3896f72dec5b98c1d1c121fda768c97714f73a344c28bfe94f329e453d81609c2710fc7094ecf8f1202cc3c34dc39b86317a766cc810c253b2e4928671124d3b2610b82190c45309e25f8c2699df184c2c0838719dd3b1e2c085670ac13b1668586911a193b0e0d080a09d8307f425d86129d7f36dc05b80bd18793af63078845191a213c4324d3f8ec234fa75dc61707ea30c275cc60f076a116c5da4eb78a2a0ed465a4eb5822e291c0f980331d5d3ace05680af18da2e7270ac2f71c29320e4358c83108a213a758c28d1b193abe6728b08969b2d346fd8b0e993f105c64f4cd98c16064c66c4bc184822f02756c07119cd3aae74589be9d5301946be4ea785f633b2656c60b060632b2752ce4516322c32751cb19047e2c32656c03719593a8602080a29d3f03340ae4acf832a0572533ca67159d3a765998d0e9d3702b46684afd8c2632044974ad789a22b5c57e8b0e9d3302a403680a09d2f202c406812f02662c32545c15d1516058274acb3505753a4e05680af0c453a460638e8f81b233aa631caad161934fe7208b829b732c745874e718c2616b42778b969c6b185471a8cf898ff31fc4e68d6d1ce236e26f0cc7f1bc1358663f8db89bbf377c6b04bff9bbe2ffa72cce591a7d319e6ee8c66969339646ee8b4918c6246a5bfcddd16fd34ce72c8b491a6621f25becddd16f9353e6ee8d4e968739645a14b859cb22e126a0ce591a81317672c8ddd169231726b8cb491cb237746b84b8d9cb22d245c64d319cb22d246984d3d9692377472c8d3c990b2d2472c8ddd190a250259fcb491cb22cfa6b2cb491cb234cc43b4b739cb22d245b94b7b9cb22d245bd4b839cb22d245c14b799cb22d245bc4b679cb22d245b388509a8b350c6a24d399cb237745a48d38968f31fc5a34b2598fe2c9259bcc7f166d396e72d8d649ac7396c6b14c5f9bbe317a5b4cddf131e2da2746ce5b13653a2e72d89b49d13129430a4e87815600d40464e8596122d540e6823094df32b45378cd49d07045408b8b089d03306c4344e7f8c16064c0848cac9cfb022c31b808899eb33e434b8cf49cf7143c2888b0a9cf3096401980849cef216c0bc885c9ceb07ac0f88b089a3318440c78d189ce71e241f287869ce327644e389c89cdf18440d08cb69cdb0c0c0848e6b85ca19e41734e698af21582733c0651865399604386410115398e031816902c93986647891911f6240a635c4b509722c2a72bc1ef04b22f7e5ef824e9cbf185c2f0849b1861350e72c8d431cbe1fdc72e8e5718d5397e5a18c6a9cbb38243f14e5b935e0a444d84e598f522efc3d54ddd9bba185272bcb851a8139561e683b31969394e0838e3a9ca30f3c1c18d949c9f))) (q (q (ReplayFast.packedGroup 6 0x2c9c5c94d7d893235f280fc06d0145390e12b8e429fd334dc7f48d3296ef0194047808d0ae22dda80ec3d517f93e6e1d28f9aa037403c30550199be22b5c6094af195e2343a80bcead1b0940564bb8c5ea02718440848f06a0233bdc48e4b9792f2317a5bbc3d516ed4036307840308de40326dfc613175636fc1c08b96a01f18440848b7c9737023473e8cb304922dde5fe82e4969304145a44aef8806343a618ce2b06060bec6648c3115de2b5a5c4cb8916ed30ce1d08c3297330cfc5cc8b9aa01b2fdc3468daca0170dac585500996f234ea803c91d200b24cc7c24d11843e34427b5c91d12663e046ad8f6a9a230cfc6884f6b92323e147e589691ed5400e6bb8a7a9fc301c40514b87906220e45c38fe0a00325ac4bd4fff901604c44064ffd906234c47b08f771ac93d6e2b28f5b0d1633ea7b9c85b10ba316c7b94c87990e202a6acc9d31d4a27527c6c80b1f1a20325bec611027e3bfa6e5cac308b2372a5f9c28302762fca75aca4b14923ad26a6cd4d16f92cb65968b7c9a9f35346a74b81965a353a593cb2717012e265938b889f033e046ac4ebd9f0225627c2cf8112ad2d0e5a18f849cb7396c7c24b9191022e427c1c8171f053f7e25b8fde9a0b2d5c6824fef9fde18527f8cff10c293e3e7c786149f533ea43054fab9f56185279ec27f1e792ff61818e2b05f62ff45f14d479a8e18626cbc1371b2d3f0e2868fc29efb3df430a4d9d897e36726ecc4151bb12d8e6148b6296cb2efc5b24fdb9fb63af2799cf331d7939a62b28e689ff73a4c0504c6780c20572692c0611a4933de0df8cf69acb35946334fad9f5a274a7f3c21f1fcd3fe64328d369b8725ac6e14fdb9fb63cca5c7cbbf02b934ce6998b8e9fef0f241e58b0a9ac330745c34d6d9ada358266bccd50c6e335a7c3c9311f0d3f6e7f4886495672acc7ed4ff5838e346a7f9cbab19dd3fc624e85491eb53fbe1d2854f19e93fb61c08cf29fd7127427584ce9fd332344234c6998d2319a53aca7501093f9e13382509bbb37744e54afd8316061a634cb8b18d135864eb8d609d973e1c7658afc9fcb24647e54fe38c2e0ccc1628cde9fc33af460d88649f83099c7e04fdf8b0238f45ba4fdd92e225cc11e8fdb8482188a5f8c619067e2fc27ecc0bb1d7d3f5e58e8b0c9ed725ec4a98edf12ca2da47688f6a9fab21fc5c84d8d8276379c5aa8d8c9e77274c79d89d49b73090c6dc4fd3902a3e0a7e8ce0316993f3e6f38b489f9b0ca41934c87990e20327e1c3a31f853f2e4978f8699b300dc66c4fc9875634aa7e3cd3b18393f16659803709913f0e2288e549f8301c41184fad9f5a27527dfcc1d10752e2e60e8b8a9f7b25c44b98e071b7131e61338c789f77241448c4db98a9e36e27dccb8b1ec13ede4b28fb5925e3e1c4a94f8f8bc23e3a7bacf8b163e2d3275ec83b108a3af44278f749f6721ec5c74fb1983a20ec4274c63847229dc6314faf839233da7d6c2db05ba2c327d5c4a30bc237c2722c9d31c8a27527d4c43b07ea332a795cf2b0c193e9e57f8c129daf01b476b4bb780662eda7d2c03319c93e8e0c78cb09f43323c47d4c85990a185a67ec25b19f93e7e12d86229e2f35bc78b4f9d889e11445854f9b8a7e33d27aac25f1ea93e663488d149f2f087c12c8d9899a710146694ce399c6185a727c7f71c9e18327cacce1181a06343084e4f967e393a7bec3a71ef93e4e7038b0d1ecb25c411f89729c9f30747278f649f2337c45d54ea392e225cc7038ea3185d2fb61d08bec9f1f128c6194f8d888a11245874f8b90b63d9c42e4f898afa15825a4c0cb19d52fc610f8bf095d72c6c5874af195e22baa6b9cb5504953dee0178f7a9ae335c478b4b7b92e208f44b94f0b8af23c2a798c1d119ed2fd60ce86229937326c5fa4de1988617846764c7f84ce093a7b5cf6b1bba31fc6f08f309ecb3d943a78b7a9ac33dac6b04f179e2e35ca6a0cf650e9e35045a44d338e9e3d946994d599e2e3562600cf17180135c63a78f651ae12e363a78f65171934c63a78f651a6134f678b8f650e9e350469e4b3f8e9e2cfa6b2c74f1eca35925b9c74f1eca2dca5bcc74f16f130767b28c1c96cf3d943a78b669a8b3d946a24d439eca350c41788429a733c5c7b2874f1a8234e2593cf6b164d2fd67b58bf49f0f3c5c4a24f859eca20b27c1cf6510553e0678b89469eff01a402f8ce69efb15bc6d54f7b807e33927bcc26b04953216069832d19d92fee1338bfa98bb3d9478b874f18ba35cc7b68c8494e329c45368b229eef306c4224e459e762c6c7224b998c322fc40a18b989eeb219c4188b8a9df30fc477c4f7382e2188a7b8ccab17dd34de69b8b8e9edf128c7ad4eef8c32142c7774f6d921e3b2c4884f6b941a0d145074f69975630e4309830d03f2073c1318cc69ecf05e40ba8b0c9ecb208467088229d03183c42388531d0133860a0861099c7338c3278ce09ec73aac4e54d9b821a366a7b0cc6918cd3d7e71582e69a7f39ec30a4b838e9e2e0c69f4f339076213c7994e739d1a24726fac61705f637d25c1cb8316f239cc3ba4f5d8c2a093c12585710446304a7adc6150aca304a728c4bf1ca13d6665580cd19b93d5e0328cf89eab095c1274b6f8c220634308813f16dd36e611f85491b713d4e61480a29b3b0f2c6ce4f51971e219443d4f4f9cca02342b68e66971f) (ReplayFast.packedGroup 6 0x32825b8c28b0402080c5b88d10a073186428590389c6b15946c64f4d83a23d32718c27d1c6133e667c8e3500ca0212839cce1063e3302838cb9305d532167448c84a0df0a3c171506d8b022dd25f8c61905162fc25e9c39d075232d26bcc1cf1af13f667ec8bd29c9f2e0c7274e63826e063c7315027983637ec3074b6798d6309c7128612983b30a41c381a101392d0e5a1880b1cb62e143f287e30cae20325b0ccb316c1411612c90449faf3f5c30a5031a062185a60fcc1f0c25412661390489fd33fa460e4b7396e62d9a827cb73209d2e665cc8618979b0bec5e64b05960a409a81dd03b0c2539a62818e689f373e6c30a4d119a2218627b7cf6f0c293b16762860e9a43078c6904e558a2e3952692c1391a4938ee0ff8e3aa0d7295c5298e9699ab32cc0424c3f8c22080c1008de9187e063c6574c3f8402184461f8e829eb73d6c30a4a6f99ba29bc66a4a7f838e0aea532c1c701ba2e7254eca9d14ca29fa535ccc714d63312834c07514d13f1e171865305d9317e17c82ec9e073c0c62f4e4f9c9e3f1a833c3111a0d419674182e2a0c70b0432882bc952313c46794a6f94de2a427ecc1f90c253afe75f8fd9016a30f2830cb871089417e22c8b33034a06845da84050c193de60fc8f789e13063c784505d8b46182c6cd905699b3182c1818cd8a0b739e458450599b021862690c1cb1a412f4e309826316a53aee75d8bd3199138b62d38e2ca0af38ac1725055968a0b927f9c613096e3fca7e3c7f70c1a182c3f18ca71f8d2a1e54382b8a0a70c141858e929cab116c72a50518c260c340e58cc4a07b40f45864e4b839e392a827cb671f65413630a85650c2e17842d18f6f1f5640c2825ce771d2d307e59d8c1f0082011458681bf161137160338dc4a03f02a480f4ce780e2339a5bac4b716e9320e25b8c549d0320e47408855190541265858e3d1b2929de13181cf14ed3f6e03190238666408a5b3cb831cb220047e9883b16ce3f6c60e4bcd9c562f32823cadd15c233d2822c5712031410e1338b55049530461468c109fd334c47f44ed781523b5a6b2c8471ac941062c283af0a6d335e66b860a959f01845674b3f8eea390459f4d378c2e09f461e8df497e709f45f98d851b4d409e23b8d7e98b323ec6f74bc38c26333c3378bc29b2718542868d929d2f202c4068e970c16329c3068c59204d3dde6708d189c93182c0ca8e489a6705640a88c0c970f18440c781371cdd3ff63b087751c823ff260ecb831cb220047e98d3b183a2e1c4188d311a663ddc69b4fa39d063e8a81fc5a31b1940f661e81c5058140ee1368b52a07318642f090389cd312dc7344cfd85ee065c67e4acf81a62b3a81ccd811971385e10d8e16a06f12646e94f898a063e2281ac0d102ea056a550cc1f154233126bdc0631af53ebe10e8faea06730046ad4fd79fae4062665c43f19952e8e2f38ba2a063128c2f08d8d15ae0db46c08eba9b5315bc6d4502f9c560bb2816c5a307f22f32815c56f06ea2f8a6b6c6190bc235b2814c6170b460fbc2c88bcca04f04ac5864c6f897e31ba546ca8d02b5408e811815aa04b38ac176502382ee05cc5864b23815e2c8a59bc9df166d2d766598b5ca043018c0464dbb83f236ea7ebc69f0a1a2ce46138c6e9e6b098c12a4b7f822206945bf4e238a16088c7114ef181523bc26a9c90f0c26355c6a98925124e3cd448e84f51d1a2d34787c8651721401e746900697370a844dd4a7994f22c32805c25704be0942784cde71e112e4e1878b929f8b24cc7c04e479ec232347fe4b8d9ffa2e346468f60990b128c6424cd999b2182a6c6c4a309913ebe0fa8fae9e7312dc26a84d09bdf184c4878c811e2d3e5e0f78f9695672cc458d8f1e9b6f095c6db501780c2405a73fc60b05f6034c73f4b938c162dbc5c986190c1618440848b590402080c7b54c8f8c2624446478fe49727182c5c9861705f619e430881091c4e2ddc1018f0497270c345c9901b0cf22acc6f7860b1e720b7c32986190bc218445a58d8d1c8e30a45ef8c930a5e3f1279ccf390c153f162988bd09e7318446978109027a04ec6c282e495672e4c305901b061a19e430881091566183c30c86110212184c7ca85f30bc23ce425b8cc3197616442c78551094606345e48c0d027a04ec6c282e51c562ff47e28bc720153f167548fc51736021474380a90126091c75790191e1e3f5a559c61705f6389c5bb82031e092a563058611032604247248f0496ef080414382e49e03379c7804b938c16184433c8f3917253dae308818d1bce30325c9c8fb13be2e4c30582fb0c2e128c80d86190bc20b7c1808e2b0c22064c084830d0c260c2c18286791c523dac2b284b7186e3dbc5fe8fc500ca0f540428b77048a091c54a8ab30122347a7b5d01b0c1e182c17d86170c3218440848e290bc226e416f83010326252c1868613190221cc487830b060a19e44ff895f0fca2e143fb88010c1a211472d8d4313062f7c2b88c93192e2ff465983d516ee1d8454a8ab3170625c469d8f83107e214c6a58c8317023f546ab8f6a9727182c30881090cf20b943058611021208041018f049ed73a347b54d6d9b0232f2799cb4d16323e2a79cc1ef1e713dae48e89331f0a25a460089c71ab63b547b589031f663ccc4bd8c1d1dbe202c4068e031d5604cc4e58e451ad933f619a8cfc964f)) (q (ReplayFast.packedGroup 6 0x433a871cc011ab9438612e825920f93ca647d8f28a1bf360477c50dd9d8212dc1264fe592063f944a950db9c560baa7bec6150a163df284ec20121393b1e2858ec699430d0465050d985f238ac641500791f6184c4878c81200d318e58681c718c5320e2b28c82967f1d8459f50d78b4230aa575caeb1ec13ca64818fe49e6f1d845c64e0d9c1a3cdc79450cf921e184c80890cea1ab087c1118cbc991f241448c8c8e9ae332046b850a190ba428442d50d394ba296c5984f1f958a2b1c78f4acb95962b3478f50d194a6295459850cf99024012794cf291d2d43366c3824ca1970e8c2838cf4a1930eac58550c79f0e254a7c2cfcb1d792e8e30a8505174535868088e60995b240c6564fbf9f7e3582656cd0b195935e65c58d789b37182c5848d9b1c912aae30b8c3d155531a63078847183631a2730d0051cc23e126dfcc1b1ea13bce7798dbea18b3a245e08cfaa187045c308502181524082860cc8b12be25925d1cba30c2942fe1878e30a17b31cc0468d6519663632622c613061a311285dcd9f10623a02596c903165941fe83f86169e330bec0868e6a9dbb09741274c65920a319268ecb8d18b12a3619c83291add2a4e5498a8c9bfb37f4308508d8ade3e3a766c1f9061a0bb2598cb311d992abe5c18d1b0fc9331604c8cc49bd3329c8048b8a9aa31fdc6a84aeb95d62e2a656d0051f0a3db448c4d799ff2383a619c6150a2230ca5ddc3751ca2309c5dd8b0a962b0d0c0e7830d04fa2c546bc8cad175e18440fc826305da2fbc17b829b1b42045c7d78de9161201cc79a823b155e423468e8edd196d317e13e830d03ce317a7c1cda121093f4e6c28e269557185c13e8ce2955b2ab45554b8397063f4c7c18f191a7542e67b08e97171542de60d90aea16b15dc2b18560995b0c348314cd999b22a246564b23990637546698f2a988b073c1368c44993b32747094aab98da2aac5914c458c2632ac6228b0897af121c5eb50b39a762e2a858c4a30aca13426dfc6130af236fa786c3c91e1942be4228b8a9d970dd42b584ca9c1333743328cde96f32de47e98f831e3240226a8ce4710023e0c68d87e520112a9e6a28aa69f0b24d47c24ebd926a3af27c0c9351f013bde77b8d509a173bdc48f4e8d9d1a3542596ce8d123d2e464338b909f67219c7d94b43968620f27f4cb43107d350e5a18d429cb7396c41e4d359cb6350a5c1cb831a6939665c18e5896f32de469a4cd39c560c441764f359b423cd269fcab91a7d3e767ce8cd297532ea430a4b7396e63fa27a2c2f91e892ece20a8bb29e573cac3064ed983ca3b62747c289022a3a3a5e9c3cd17a534460d38d109afb08847564bed8a222fb2839c29120e52ce630a8e51167235f45854aa79a962a9a6bfc1931afd2a9e5538b2c9c8f2de472c4ba7843a36626cfc60f108a32348434ae396de2b8a5fdc0771d892b8e571860b0a162fec8148d9f065a2e9a7e6c33b1f992b8e57186109a6334c47234ae38a1639ec2888ae30c2631ac72b860b06da3f9c81f8f3d0c2d2b8e2858cd69acb361c0444e479c8e359266bc21f1c493c4e7898bfd19ad2b7656e8ae31a153d1671582fb1e8a2f8a554cbab1ba5307e70b8c1e9fcf15c42b28fe694df29bc5548cec9a1312146844bf795da2bcc5fb4ba7843e2e9a67fce2b05f21342569cad319fd36fe30984b71b7d41ae4e989d50b3a0b54405880d20d62bac722860b089238243064c8f991e3b2c7e54a679b5e4062536ca6d14cd334e58583ed19a535be14583269f0f3f2c7c38f6d1add3b6612c8ed8a15b41ac79b8f74a157045c60a50a98c1e12342028c7097db116c5f64edb9dda3932795cf2b0d223b6a853c199196d42960f78e6ca147099c0504bb3880a2eca850c47d02da183a5a8c61304c62d42694cde71a51427e1be8cf29e130694784509d84ce0874125509b97260bba793c0a91e4d308630981c9184135fe0848c08984307dc6624d1b8c1a1fdc6539094954f3a047ea50418a7e410257ec19d15f93556182830b0c452f4e28b8bd298c7318c1604ef99df2185a6a8cd511aaa3db448e4f4783823d1c5538d1a9a772e0c69d4b0589de13b45828c211afd4266054806d014d425e6c2824aa12b20047e95093878e1d82848c3111c3933e630a8c130ae233e2847c065186d42360cd81a30c4536de12d8db6a11704d4221860aa1132ca45ec4ec384ce3b0a843c85310d13ee65358c629e3b100c78e4e4f9c9e3ee27f2c613121e32047f24b6185220b92575cf3715d52fe65fc861898c30ffc6308b60967b12fc59e4cf1994e182a569cad319e1421618681f905c52eee2b78bba9d1f03247474cf7837233da841c1b91e8d42060e89062a0ff168c65f4eb39d660b3c1698e929c3b2d141714c539c2e2f0a669cdb519a53a161a18e84962b0c141619062975337c46098547161d349e186828b1a4d2e9e19f8ba697f30cfc5fc4adf9a1e2b7c63e4f799bce3bfa63cc6110a0a142c28782230a22099c63c8f79049609443098ec10406080412e85a309462ea481f836d1cf636047908b15161201c468f8c531c3a3764306818f022237f283ec36d207d2f5e305837517ad41ee1d8853f0a6d41e665582e295d738345758e969a7f019469f8cb4a0ef2ccc5e550759c560c441754f7b84063dea534c07114d13b4e1018ed296e32dc430c4d1184de) (q (ReplayFast.packedGroup 6 0x40c40f7820104063e747bc8da11c3540c6305861707f218643098dc90c1a185463c90311cd638ac72f8aa90c32182c30b90311f3a09645d3818f179630347bc815517a52aa672b8c7f21be2aa41d18da297a73ad40198093011d397e30b858f1cbd40c630b8dc31b4209647ce8e5720622f7a779c61321b23bca7dbce0f1f6e2c9286fcd870c2a128c2f38da320320e8c25c90df18d540c66c386150bce185c81485a318f2368c6498fab07462d9c8184aa995522f4a76cced9220e2d5279ac1f91e69310603a82671882045c6e18e850292348c0418e6e965718343098b2b096e0e1c738857904fa182c59485650a16179c57b8ba308760fcc681848518ea432c67a8f5b08ba12648248401184633a466982cb1e4a13146774dc39b423622645c2f3060a0bb2665cccb158e3522860cb8710892cae2f785af1655335603283d519a9444e8508e0b1ea2383c593c94b200a2c9c30a4a7b929618546bb90e91dbe377c53d9112964f35747da8b272182322c6e1512f8c1a384c5878aed16ad43c64878e73129618548678e0f21e144b676f8f3b21812aa62c78aa8a20f011475a4de98c161f8c6f44d4992be252c30a8dc71a92441c7de4ca5970e183a6cfcfe9170e367a840c76121653c9630583f31e4933be3098cef070e0c448408ca494cb30f413e8e3114ca418a5dac53317693c7e59a8e30a1e343c478f8b269997252c6568e0f21df252c30a8dc71a9243bc6174c498c160dcc21f8c4919952ce67ce86169beb40246df4a6f8c2e0bec0698a6f1be9332e665860a97af18343058ca70eea39045eb4f3799c234ba5c9ca9b17252f5e422860f0fee18343f18bd71e6d3c862d186150bd615942518fd697a7168c5e98f209553168c6c08bd39b6a0db47d44f219e422c2a63dc30d18f541e618690789f3b364c8264ccb86e6332a59dc30d039e2cea5d9c60d091a387a878cd5d12be2c9c86090d121e13f0e7288fc3096e15945d98f9d17a612645544bd38bce0e945e98b38a257159425e8499203144a656b8f5a964f257c7c28fc521823b7c6a4894b1f6d2cde3078dad1e3a0d1416582c09d3b11bc0c78e9c9ad735443fb860d0c161f8c65390091f6143d60c78de718192bae76f90c19daa3aaa592cd491649413630a850b2052309c8265001a00243048744dc9834a04445e44acba1062e72592d0151ac63aae7b18eab1649434e8698acb1b922baa768cedf1f6a3b42592cb5d164a43d26eecddd1ad62d1c59b8b269da32594768912796d2444a702cb5d1935444e6ee8d6b168e2e2459bcc9b16ba2cdc8898e04a15b3d448568dbea24b3b7c891cf6316b9439e5a190e6a15f3fa48734dbf9f7e36fc8578fb29b93434c8688f8aa0f7141483d8dc8a13f0dbc84f4d799b8e35244b889731c0e25942a78c871af23ed260dc8470c1e306c69a51218c2632046ad4c23984618327c0cc65218d35766ae8e011f01323e4878c8e9a0f32047c24ebd99023ed26afcfbf216d350675d8c129a632dcc69889051a813dfe110813d1efd3f3e52881031f9d397672c8e5d155d2cde4ec8b36964b275c5924b5d93ae2cda5b6cb6d16b9342e4828d0a968f277c5a34fc59f8a357a7c0cf811abd30066008d5e9ab73f146ad4d5d9f0235727c3cf871d7937667c389549f973f2c4aa51059666049c8824c2b89b630aa727caa71ad13b3e4188ecf1cee393a5adc45308de2d6a790cf211bb13e667cc8d06993b10f42208c9ca23f296452a80db217d2d2614780df02762d2288ec6190bc636045d651178c32445c660511b861a09f47e351199dda369a88bc6a51975324630a85e1192129ae0e78a6a9ae7098c6b94a77a1aa29da5eec40517b9443e1b8910ea22b0c1c17882ec97af2f5c305511397d226e2706ce771c1944464188e33216533ae066813b19d5443e1f18a9186fe2a42886cec1096e092a854d0a90c1d442e30b82f9155544266fd8f509c1b409c706510792ca43447da4b2f90b621746448b4d09062cba84fc3e3087e427a878d0f11dbd44166148d12a207384c68a4e11968a2f22615c60d185613742458e109833010460c50a988b242a2730d0051cc2434c8688f8b1ea142ce3fb90b30c1937ee6fd8614a17320c47038f65217237ee8508efd1d4541ae418906b17163fe46fd8e771ab142de78790b717212bbe5828aeea167182c3f18ca72165323e64789529943099465051019aaa0bb2837c11520dd43fe3088117179143f64b889731c0e153c6ac5069834241a287dc4a30b4640aa87cc6111cda04240f981ed1ed535c64878d710c252b9e5738ec49e5741547954ff39fe6100c5ed4aaf9cb22aba87bc94b200d43d664d8b889e5336dc5e24ec7a01234ec3ba8ec70ec138be6f38b0916aa38ba647cc8f1e5143ce2018e9c9cbb39745c14e7584b239d412a50f19f7a371a798ce891e61397672e9094a1df259478f8fb4a1db2fa475550eb937a43aa6b4c90f0c2632046ab4fe591f63f925ffc97717fd3aae7558d68a1d73aac4e650e992d625f26afc9691abd35264b4897c9a6b34d46a44d439a8635226a2cd451a91352e69a8d4aa1cf350c6a54b4793fe2d1a592c9ff1649326e4ff8c9aa1cb019465a4d3f84ba15441284fcf94923f3a55fcabf1a7d32861858ca0a197432c30a508da11a1852786c50d1e193826704861697a7115c5e94d619ac2) (ReplayFast.packedGroup 6 0x35866b08f6d200937a63fb8de90c1938165a38e049c47371c6b38edf168e3d8c702ce051711332e707895f19953a6e0ce8e9a9f433eec7c08fa11f6932966f68ca50c4537265aa8d731f8237aa652c30905862f126c4c25903de362272fce5f03f232946e4860d061a388c2378263039e2fc42298dab194a372472f8bf108a6073c711830d03f218342468fc722362c5413e8b370c153f1e72f861517e2388c0fc830d20de185c7e38f9d07ee0a447358bcd205a182a6d5cdab22362c54605827d175e44543058f351e3a2cdc12d82cb166631ec650834517f63fea711ce5f03f20c348378ca51b92183413181cf0c2a2fc42298e230bce3b646548dab22362c54605827d17462d1408b8da1204a31246b98fef161e3fc46eb8e3f1c6e156c19f8eee9fdf18542f3845308e23fbc6fc8e371d8936ae72f82630c2a07e4186906f1db232a42f38e230c2e3f1c7ce84a31b563d7c148828d1df2299c1d18b6718d60884622502d8c2e40b430a4f9d8c2e397c0fc81091f393f1e30b8e5f03f20c3483790851f8e3e7608b8f350c1635cc12c8f9c9747397c13581f9061a3724306911b181609f45a2902518922e8c65486149cbf397c8078b38954730a41c38aa29673397c0848b3922520bec5bb8a94a253186472f8dc91afe34bc6708e29021218340c990770c2e44a4563900d168201dc6cf87750132025c04d90f50c2a179c61b8f7d0a1601947438f6f1cfa36e41238d1ea1eb427487a82031c71367e3098e5f214a32046978ce1194a04246e4860d032641dc6bf9129201a257c47d890f10e61fdc59c87e51bc6367c7ea8e73191a21146a18b811aae252c8038fc5170a425430b8e0b163a2b1c4e389b90c3240247d88f512226383c4c18d491f6a3df46b189650ec23aac5928b971eca35d46e68d1ca253397c08486170c3244a484e8dcf21be080c7b54dcfa13a04245ef82031ed5437e30b86151cbe429408486131cd62d6471590dea253397c8528615094604240c98613096e30dc2b2850b074a44a45d58e2b099e39ac1248cd49673186472f8d2f19c2429465281091b9218340c990770c2618542f38b3907e611bc70f841b082e107420a841f08be04f409d83a31b0a2c2c1338ca917792ce630a86191cbe04243098ca51b9218341338b391d8212e425a8e6b16b232a417d8dcf0c2d2ce672f810916720bec7358b7704063daa59cc6190c2a179c72f90a50212185c59c85a3094631e484e904517be080c7b550319d8212dc5ef4ed19c1e184c6409033200e371c7684e5f97e2397c5be8e5f043e386c6e48b451cbe329430586132062387c5998bb0a063397c30a8ae3022a37243068b450516182c3098ca520622ce48238b2305c236145898fc319e540c67cb8e5e9b4b09640f78dc29cbf397c6d2909d2062080c7bc50318c1618648188e5f1b4a430430a85e7213a2c6c1d28cfd1dfe2f2409d813d029e055c7bc819d1b0a3dec6058f5516b233d461e8d55067a2f02860c27d1dc621cc6e487f70fc618346538d9f1faa252c803861504ce260c48788fb1ce6184c6408be9138e2e1484a90af1a9a35a46528c8d17ce415c5ac8ca9218218542f384530c1a12341c38bdb0806101462a8c6b07660e8c65a8b951e960f5c7098a90a1831dd48608e0f1aba2c9c7da89bb14f631645c38bd6a18321cc7a890c11ad52a4658784c11521369672f8da50402080c7bc4da59b92329430586192062397c13e8ee30c2a114c2f3850b04ce36945ad827d0c2618342c08ff3062216bc83a8be7190630fc6d64b5b8eea390443987f70fc618346538d9f1faa252c803890f11f639cc3098c81138e2e1484a90af1a9a35a46058e6b156a0c2c17b90d908062d6c0c78e9d0ec22f2c60485f3209e0674422895f1c1e3f745c691211b8e3ed462c89651aea40545ff91269b4b09f430a8565163637c47f78da5031e33f477f8d3317923a240ab81551fc606740d38cdf19da385475f8db7187a29c40474dad891a12dc229843b1e3a11bc5fb8dad166e0f642f68f4d1a1242227f9c6130c1a0e1c2468ff29cbf045c08a8da11cbe099c84e909700e234a26e7c6151b96373c6d54e5fa062397c08a81171b9218345a2827d194a186430586130c2a142c8238f2d05c209246c28c3f16263f0c6798b1d1e3a2d6c0c78e1f1a060b2c5998bc5214e29a45af8a7516da03a2796cdc90c1a32943098b452062397c79686150aca12dc30c860b1652114c6e58d930b4641f488e8f21169e42c42428c029e5b26ec30586190c2a142c8238e4110e61fdc3f18ca71b3e3f544a59007121e23ec7398c8117d209f44e38b85212a42bc6a68d69191a3cb430586150a163724652860d168a411c13386130342310403a8b2b1de630748348ec31de210ec201906714c93cb64228f2d0eea35ac7a88e0f1aba3ed45918b5b0ec22e3462c8d7721d2358c7818eaa99e701c41338565096e36845a28c831baa3da43418b19087e0e0467980b11e923f840be91051b8a3c7a7e1c6150aca184c25b860d091a0e1c5d985811f8637547b4843f17ca2d5c57a840520912c8e2b284b716453cb62b28613096e18345d985811e59411e13386150bce368465284531b92183423890471fde3e6c5c38d1f1d8a01c471b81cd1d05397e6d0825903de36226cfcb85212a367a771c1ef1dc540c630c860b0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x17142df860d194e1fdc4a5818f19ae17cc4af89c710e6302477f8bc91faa211409d813d200e36cc6c28c01181639ac5dc8305061638646eb8b4d1ea2383c6658fb512ca339c592901513762da46ee8dcb0b1e43ec5ff8fdf1aea3ff462c4ce7833a3f72658c5f31c3608744c186111cbe20c47b587e3170a396c3058e331a363a046a58e2505222dcc77188fb1a9e3204842818f0c1a329c3fb894b0c2a335c4af89c7196221146d98ce721f61d8469d90b3216e243c67e887317923de47d9819d034e080c7688fdd18162ad47354ce78c22397c4188f6b0fc62e1472d860b1c66346c7408d4b1c4a0a445b98ee311f6353c842890f1902355c5f48cd7138e17cc4dd88731faa2d725b9cb73213a18446d081171d06379c0308ce696e718446d286111b42045c2dc85c51c663dac30586150aca12dc5b984b70be618446d08115022e2d142dc85c5052218340c78345163a2ecc70f8b330916099c7568ef51d323d1c7588b0d173a3a245368dd31e9e300c2d48c5696e73e447448d691d06379c0308ce69ad308047584f919f22374a712c5b90b8a0a447b5860b0c2a18440c785f3068a185c1338e25022a36946d08ead21f64434654824b0b46128c8479019209a42f458e8b13173a3d1c7414e258c22397c4188f6b0c161f8c5c28e331a36183465387f71c4a1dd48048fbf1cb63a046a58d5f1a9a39044dc86170522252c30a818f19ae17cc4af89c7210a32c46b4884516e618440c78cb11c66183483b8f6b0c16185c6e585b90c2a1a547eb86111c66183430b858f1ed6182c6e585bf0522185466b869504b207bc63b8ba71cd60c2c17f8be720722c447bc4fd7a09a168c2518565186e12dc7eb8ad917ee0fd483f4b739306395c47d90fb200e32043b08c0116e641ac87e90f097cf18440f78259174e063c5f38ff71ef22f2475a80330126021a5f3c6111b120884306829103de2f9c12c8ba7031e41dc2e286951e1a2f6c6148eb51ef13c3612c818f068a2cd42308f0d21ca39e482d80891bce3a445ce8eb314fd389630b858f1c6618347b5860b1b9616fc14886111cbe20c43f18b851cb6346c7408ca70fee352c30a8cd70be6271c6408fdf1306395c47d90fb1a9e1d8469d8fbf216e21cc7058f839f063892705c8fb1d1a26e44a5895f200e300476a8e0b1cb9299e30b84a314cd40a630b85e11cae2f7c12e902909462f8c73d83731f5635027b5c6111ed63b4c3088f6b16923ab2769ced3182204247bc4f6b8c22042430a818f20ee3dac8968bdf1cd6097417d8bfd0c2e17842518c99155e1d845ac83d52119326664c9029083a0dcc210836d1cf641fc7d58c1315fe44ba64ccc990c2234bc09d85f31ed60d1471d4c998fca18440848e5f10621fdc5a18e811932397c0c788311b66211409b8cae99331844084912d1cd60bd47b58bdf04b63d541a28c9910b6217462d8f7302e235546884c998c22429447d8e5f10621fdc8738d4f1902243c6ab8615021244b473585f30c1a3dac5ef825d17fa32cc17d89b91306252c0c78cd712be271c78790071802326458c837115aa443c78a9021108a35e264cc611021244b473582fb13723dac4c1894b214a23ec72f88310fee439c6a78c81121e355c2f9895f1e1e401c6008ed50c2e2f7c12e861519ae271c64c8e44a25b080c308810904023de26bccd79225941ae803890f1da2371c8358aea9d5b080c1008de71b0a2d540308eac9ed718440c78109214a18542f98345096e3dac2b2850b05f638ac5fe86172162301c65984c50bc230dc8478c9120320f5466a8b1d011a3a1c1238b9d1b723fd27b5ce6b040608047b54d5f9062391c72d8d511d021fdc306860b0fc6329c8048d5e9cbb185c25185a31372391472e84f106e640c412e84c69df7335c148827d1df539764878c8121ce23ec5c08d571686185c4dc90fb09461d846de8e5d1f7a3a048198fd51daa401c722cfbd1c8a388a69acd351a9632344188e5a9c1726e430b8a5514a6252c30a890f12be2d747058d591d46409c7a88ed191f6355c7684c9984ce065430a84a30bc22d641258f8f1cce3264743901d1cd53d8e4228db316b9443e69d90090ec2443c3ba4b5d91f6243c4af894b200e300476a8d67168e2e2464d8b5d1ec63b7c6e391091995372660185a31b0538ee0e78e3b1b9137065998cb699af170c2de85c721aa335c7608dc10c2612dc133824a99af184466b86150946063c2de85c70b923cf46b78d911ede1594572901b1b5e41147b48cd509a535be1a2813f0b8616f42e390d51ade0cac1458fcd20163db42d1860b0212436c57e8d549edb395c79e85bd0b8e185425185c91fce299a66bcf3d0c2d406e2d1901a9b830c346e0866d068a073c66b8f6d1a4e370454385bd0b9229dc145860b190a00d40ca82490156023a53bccd71a4e182c53b85f30b7a171c1a2828b161a3db40ca81cf058240f463182d506420c746664c858c16423c75486150c2e0bec6424a878c16065454380cf19920c6c18f8c2d1b162a745478a6119b5333630b8ccd211e2e3a6e0cd271b82182a664c14500c22a1c18d8a8a9a4f18446938227044a3a0c0fc8c149a4f335c53b85bd0b8e17241318f3d0c2e168c0fc82550ada325c69686151f5614746938ea5199129de2e185bd0b8e17cc1a28a769b57397c308500597d22d727b6ce5f0c21) (ReplayFast.packedGroup 6 0xa1c7134f01948e293c780512b8c2a168c89550d39f6a434c7d04f139e26182a5fcc21f027e18545fc8ec11bfe185c62a85a3043e04fc0c784a3051617845718da916fe36ec659837306ea0db42618cf91be23e3c7338ebb17422c3c66a808d1b021524546825b20a62c4c133833f047207348324dbb96fe3e5c10f8da915c637fc30b85e109463b0462a85a321ba184c1358dbb195241346f884c7162630e43098c15061a42ac08a8cc71611437686e8d8717c52dfe6ff861718aa168c5bf860d16fa403c09f821f1bfe185c2f08c550b462a3425183f5197e2bcc576859f1b5e17342e38b1d1b522b8c145818f19660dd41b684c31b023e3c7338b1315b233540468d0d04b62e748298fa2a01f403c7d44da995c637fc30b85e11f2e0a2c2518ec118aa168c10f813f031e36a47548d8704ae096c870904514ce324c64b8d8d1cce37c458e83f50b8e17346c08f2f151e42f47528b1315b22bb457980ad173a2a346868d551f453aa625185a31d5209327d1cfa30386418a760cf971bfe185c62a85a316fe2df410f813f1d82080c0fc82010c2634943078f1b1c3e2dc47a18c3b067e0c9c30a8c4309462b8c7f390189a4b34947d14c55a01e182a5becb4516f92b266ea8ac918aa2c3c7158cd31e5537fe10f813f050a0cfc6ff4ea99d522dac71a4ae995d2303a556cc6d04c22ab26fac31105c52a3e65983d52041331e0e58cc69dcf045409d8efe9cf718642f08e7b1dcd2a067769078950b2a14540815a95132a245474e9f9bce3a7c5844b7996f218343fb8ca71be9335e7bc86109c97392c1a285f319ae184c0e78fc104c60c340fc8fd9188e3bb476d82c11f7229f41714e4b868a17cc66b8613039e3f041868e4b03f2311c7764fc184423f026b2c56b1ac929ce309826d14e63a645864a7d94fa298c5aa504b9cb63a04843904b2129352e2b282529ed723ec7408db31faa401c65682631bd63d4465490b694cf097453386149fdb069c6504a8f951e056a5d5d0a1204e3dd45d58373087e3fb285bd0a1204e3752706c8311e1e383485b4cd78c22397c4188cd70be6271c30a8f6b0c161f8c5c28e5b1a9638cc68d8e811c9e260c72b88fb1902353c71285bb0bc23bec30b89bb121e2fa46ab8f829c4b184472f88311ed61f8c5c28e5b0c1638cc68d8e811a9617cc7278e5711f6353c64089831c4a183465387f70c2a335c4e38cb90c2e43ec2d187611a763efc85b88731c1607e4186906f20522c446b94f839cbe20c45c28e5b1d0221cc7ea8b5d1b662e1c4224cb98c22389430a8cd70d2a32e43088e5f10623dac3f18b851cb6182c7198d1b1d02352c2f98e4f1cae23ec6a78c8104fa3e0c4878d5719fa2fa44c1894b0c2a063c66b895f138e170465e8e1b0ce62dcc182830b1812386c10e8611197a080c7bc4c099eaa2ee47358ca918123dcc48788310fc62e1472d860b1a363a046a588fb1a9e32043068ca70fee43ec25182a705421d845f18e671a7632cc0ad808d1f7e42dc7918a97108a3f748598ed0981326ec6044cb9997243546c4811516b23ab43084d898c22393c6c4820304023de2604c87318123f547b14ed19ff23b425b9ce1b043a184465e8c0b04063de270dce4f1c353626133824a997b32f430881151d5932f63088e4f1b42099c1254e4f9c4a38cc3068f6b0c1618543088cd70a16393c0fc830d1df632f46c4855f0bea15442ad8b73180609f470e902f1a55393e30a850b1c4a184472f88311ed61f8c5c28e5b0c1638cc68d8e810c1a329c3fb894b031e335c2f9895f138e17c448788731faa393c6c488fb200e32042b284b718022dcc5f48cfd04fa351c4dd8dd7188616dc2ee8c031d8e36fc7078ccb1f6a358c4b28eab164a2e5c4b889731aea146c2a78c5921722b5c4b9897104822dec71685a11e823a8c6278e1f16422d146aa82ea95af2b5c4228bdd1c3d375e30a8f6b0c1638cc7128d891a8e26ec2858565096e2dcc13e8be91296184472f88310fc62e1472d8d1b1d0221cc72785f312be3f548038c01190223ec487860d19ae271c65e85f50aae300c6eb8e2d0d063fac7088e1f1f223a2467182c71b623ccc59289651f6a383c7a890611b65375e7b5860b1c6618346c486150aca12dc712850b19ae32f42fa8c030aae157c6a389bb16e6252c3088e5f10621f8c5c28e5b1a363a044398e4f0be6257c7ea9007180232044e38dd71c2234aa77dc30d03f2397c0c78345188616dc2f08efb0c2e421463d82ed022e368414d829d1ad23a0c6f38c6697bb2d146044c038c22063c599848b20ee370487f8c031b42379c6e98e891ad134ae3068c9f0aca142c34a8e1f2256320c6fc8df71a562e1c5ee8b0a9c2309f472f8cfd17d2159447d8873121e18340c78831168a38446048eff108a04ec09e8db31b0a2bdc82a8e1d169a0bc41858f5119ce3eda6a3c50b0aca12dc5b9827d0c1a18440c78cd70be617c41a285e121f6351c2d184a3211e3dbc81f85f51bae3e446e490bd16d6327458e8403091609241238b571ba238440488aa296e7185c2f085a314cd36263088ee30c2e369477f8bc902760964308818f1b122d5475a80330126423c0474ee384fa36947714e258c2238941488b731dc632c425b86150aca397c4188f6b0fc62e1472d860b1c66346c7408d4b11f6353c842890f1902355c67e8be90b72)) (q (ReplayFast.packedGroup 6 0x1834307840315e13e5e1b98be294df182c0ca8a6e9f2b2e1c307861117f218647ca8ce11dfe3e5c5f8827d10e62e1c80987e3170a184472f88311cb6182c7ca8ce11a32346c85d8fd52126252c67887f707960f3c7fe8d0b1ac221143ba8de90c2a2b6c4dd8aa71dee18340c78cb71dfe2fe4307855d0aa6369447d90a51f0231946ae8b969f2f2f8458b8e8300c235f256dcb870c1e18445fc8f9519c23bfc56d85590aba157c2a990130c1618546b68da520f92fc65f890130c163e5456d8f970c22338477f81151b423ab46cc4f9784b241327cacf95170e183a7cacf951c962fc27cacf951f2e185c77186109f2f3e542ac855f1f2e445a7cacf950ab2157c88b8617194e18440888a81027a2fca653c55f0ab23e5488b89bb0c2e330465d861911f615742a990130fc62e14305860d0fee346c6538fe9215e430c309890f19023bbc4188e811a9e355c8498e0f0c2a252c2ee8ec71f6a3efc7068e73200e35748008d6310e63fac68b89c717d23aac7818def18d212341ed8b871d8a2ba458290371c793fae439890f0c26320447d860b0fc62e1468d87f7215e3fa44188e811a9e355c8498e0f0c323b1c3068ca71f7e38348038e731aba3ed43ba8b870c1e21146f48b979c8240046b186130c16329c47d87e3138e2fa47558b9707a60f447f58f031bde3d845a68b1917552e5e3ba88310c26320448788fb0ec23ff462c8d77202a2e5c6fd8d3c9e0735dc781509390e6424a777ceef0c29430e7ca86110ab2157c6608291210a430c0fc830d1c3a183488b86172026182c5c3860f1fda0f6c1ee83cd07be2ba48248b17214a3bd27f6c611170e09ac7ca85590abe33041489085218607e418691170c2e33f488a818f0c1a3fb4307826b061a07e405580410146301404f8077033a069c63e8b351e52370a7f6d0a51dea072c7f68da11d32420c5d78e291c622c347498c3515063342849c60b0c1a329c3f18b851a361fdc5bc8dbf0eea424c69d50a584d607e48429115033a069c71450d39c1e434a714c30d03f2073c6d08baf1e213e565fc86109d4302ac7504b63958e2d8c71050138c222fe430c90130a161852809c61102123bfc09d813d1b0a2fe430c90130c1e392c7ca8e29166642947358e2b05f6185c88b85510ab63c1c66b8b110c2a30dc6488fab0946178479f8c311be62b646c04a6b8c260c345354e39821a38e2633c18f05520aac0dd8de718ce2c227e2c0611af943de3098c81121e23ec4af8e7321ee3f125accd9b16b133c6678860d194e182c5a58c871efe37fc7738d849bff2fe430c8dff16b218526ffccf10c1a329c3058b4b190e37fc7bf861502123e345fc861910163ffc5df811901a6032c30b8d850bc22d845ef85711f4d3ffe678860d194e182c5a58c871bfe3dfc30a810900c62fe430c8fff101a202c845818f1cbe398c62185e11b1e056c30b81771c920bec6518f9f06160bba731cdff17f2186472f8cf10c1a329c3058b4b190e398c3078e4b1efe3e347368615093a3cdc0848de31c06330c1488fcf1b0a3f4c5ef90570c2e15c48228d2d192e164457f8bd516ca0f545688c609f9f33c43068ca70c1604240c78e5f1696321c731860f20ee2fe430c8e4b1e6e018c09d8fcf02ca2cd40bc8d0e969733c43068ca70c1604245a5813d0276361409b8cf10c1a329c3058f3702123a5c30b8d7f188618542518adc9d2f2c6c74b8cf10c1a329c30586150212392417d8acf026e04ec09e8de71b0a328c0dc909a959f33c43068ca70c1604245a54d7f963635fc30b8cf10c1a329c305818f1cbe04247248a6f050e328c6f38ace9aff18542518d7f19e21834653860b02123cdc7738f1519e21834653860b02123c046c24f159e2a2b7630a8dff17f218640c7860f1c9641dc56e8bdf0ae231445708dda9aff2fe430c85e10c2937fe6ff8bf90c3137fe30a8dff19e21834653860b02123c0472482fb19460b941758d7f17262a526ffcbf91cda1594678860d194e182c6ff81091e021a8c2fb85f51bc6380c30b85e109462eb4697813b20f2184c25b8ba9101a202c2238bd92162361482b4bad8c2e17841488cf10c1a329c3058d7f1e6e183c7258bac99e333c40c78dfc9cdb33c47368a4914a23de2736ccf11e022e7c7368fa5223139b63068ca71cda182a678c109022233c43064fa590163e940928bc895cf2b845734dff9bfe1834653860b1b2e042477f4d9b9dce3ab26cbcdff0c1a329c30a813f027604f430c8d971b0a2d626cbc13f0c3204dc3078e4b1b2e0a4409e813b19c2182c7608cbb0c2e034c17d8d9b1bc22a6c7134fa78c2e12847d38d009d8304fc30c8ce1026e3b0488b4aff95fe2bec65f4f9f97be3d547cf4d978c32338409b8c4d1d83392c3074dff8c2a37fc7608d97040608047844d979b2e183c5fc8f770522369a760cbf90c322d6484e82031e1137fe6ff8bf91d8137fe5fc86189d833b040888a80a1e7392c8794ec199c2142c09b860f1c96445c30b813d17e543ce5f08cba9eef18647258f769503063c0d281869eef3ddc6604b6f8b46320a5cccb451819434e41890d298773c1c30c8a4b149e30ec5288b989e0f18440848f070c1e18447258e270c2e18542f0819302121a8c2fb85f514a2292c5278b6f1c663cdc5d6860d05222a0473690570c2612dc2b284a32162406458290f29c4f) (q (ReplayFast.packedGroup 6 0x80c3088117148e2d643078e4b17723f645de8eeb210935763088117149629245888a470c2a35746cc8f710c22045c3078a4716b2392c5608eeb21093dc673d8f710c2d39ee5ac860f1c963ba473d8bf11985357671986131aba2ccc30881a7033a045c5258a49148e18545ac818f0c1e392c1338f7b0406366477f907320be183c5238a4b1b32080c13386111622045c5ac8e4b00ee0ed429983b70a6a028c6148abd15863bac6fa8bd0a0bf417c8388df315a62b047758cc10c222d640c7860f0aa23e54809855b178e3f2455f860b18e62b22660ce5718fe425c660825d04b608a411686171d2a128c82e8f8f155a2a3a569c60f148e292c6cc82030c22184c08b8b111c9639ec5858617095209f46fa8cc10af2156c569507396b2183c7259073040618441338d5d034e06745998e330c2a41ec308811716b2183c5238a4b1b32392c88b86171c92080c6fa8a491b6e39a484b822f045208b474a8c711ea62f6a83dce69049d2a3e5f18a8f16192b4e569907a998309f410182671492291c63f90971b6e08a41168e94957b39ec30b827d1bea2f42753ce670119357630881171791427e0c7813b022a30326cccce11b3135463068d51155e1dd484f876094a3328c5848cab19ed2fd687f8f8517e929365268a51027636627c2c1a7179130ce6708c0c96b318445ac8614979f2f3c30a8ee9094630ca808c90f2022184c4c188fb1902383c7c28d5d1dbe40044a58fe49a33252c68c8ea70c1e392c68c8cbb222e185c55e8cc10522099c744903b0c22310c5298a6f0c2e397c0c78d6501562a7c52e8f4101a20bdc17890231d26414c1a08d109acb18446218a5314de063c6b28c6f1c5a333c309830d03f20bb2753c60f1c96445c66082911976310c753860b16223a7c55ccf951f5e327c3094e9f8c22183c7258cbb1886445c30b8de71d3e01846cc4e9f8c22379c0c78d7d1d3d2af655e8ab9157618441c19049167a32cc73f4a9f8c22185c588818f199e2e7454f81b90126379c65b503b8c22310c5298a6f0c2e2aec55c8c271622018430a85651ba631bc7168ccf0c2640ec186804105da30f47ac4a5391f621cc42287751c8e34d45c086111cbe20c472d8e4112be2aec55c8c271376185c0c78cf114a6296458d8e071cee018c05490871aca3f54746903304ce3b5c74c901f0fee35445998c291b6636747a88761195a3b3c700860f1ba638847b44e019c023e0430587e50c2a358c69d8c5d17f13a9e30b80d31d4d333e7ca8c9e94df182c0848a6e9a33346430a503b8c2609b4776830d039e40ec6108ccf19563a0c6f38e911c2d35266a48ac721dd3c7e3078e4b16363c7c56f4a57a02a359a7e5cfcb12963c0a52dca5b14ae185c0de910a9d7b3af46858d61200135de7c28d5c97f32fe46bb4b5997f22d6273dcbf91cf543ce5fc90f29c972fe47254ec797f23b1c30c4b5d97f22d725dacbf9176a1862593cbf9164d2c965fc8b249d572fe4755504d97f2413430c507b97f241ea88bcbf9222d32465fc8c90a1532fe48544c3397f230ca5f6cbf917d9423e5fc908e957f2fe455f507397f241ca836cbf920d9417e5fc905f0c3139565fc8e5496eb2fe45ba4d6d97f235b27c7cbf91f1d3eae5fc8faa978f2fe45e34eb997f23ae282ccbf920b131c65fc8c709a5b2fe46964c3797f230dc30c4c4d97f231325f0cbf917c13ab65fc8eac972f2fe45cb50a597f242926d2cbf91b492a9e5fc8aa695b72fe456d4d1997f234625f8cbf917e13ba65fc8ee899872fe46614cc197f23302702cbf91c09400e5fc900299772fe465d507199c204dc63e4a9b953641c26aecd5d0c293efe73988311f7e36fc7308cca96772cec3095001a00218526d5cdab10622e0a840c8fb0c16383c63289111ec240ac8404a9f953e2a945e14b7996f2182a7e8c8450c1e1fdc30690bb210e3f4484a4aad955a095c63650eb9376185c87590ed200a326a869c8311b7e434a662c09b198942b665983752041377e3f19009108a20c47b08b8b19e21842700c95f1f26371a871ccad21c543be4af90ee9803300470090e29dbf3b7c6ef8d669a77404c4c14d679376185c4e38be91acd2e0e3f1860b170634ec8564a939ea23fe44388cf117152a165428a9317893b5648788fb21ee332c76a91249acf359c89151259ace4492891d123193542b66d990aca24b449464d4d29949e34a2780cf010c21326e64d8bf9168d3b762b28edca0f7392c83d4c679cbe319a74fce5f1d3d3c9e0c78f2699b3063c66c4ee385223b8a71cc2031c713a6e0c78e9a9ad308746b44e8f82763a3a7d0cfa1191d34d669a8c1a9713025c3ba4e699f2a39a25bcc7e316f1326e64d8b889dc70c441764d998c223a0c77f4c9b97f2326a5accb590c3143ce87986189c97392c30c507ba0f61862648cc910c3142a68548618986730cc30c4bed97da1862847d08f0c312afe55f8618a0e741cc30c506da0da186272ace550c312dd65ba86189f1f3e3c30c4fab9f5618625e3cbc70c313ae675c861898e331c430c4d2d9a5a18625f0cbe10c313ab62c78618972f176c30c50a58bba18626d2c5cb0c312a9e22c861895b7116c30c4d198a1618625f8c5910c3138162fb8618a00717d430c4d779aee400c800901521d643b45f48e0494f32a2c53c4ebb8b463aec7cbc5a31f2d2fe65fc861095e3) (ReplayFast.packedGroup 6 0x346c85d8d4f10e63f547468115129621146d98f9516ea24447398e61180209ac4dd8cf112be2d5472190eb0aaa07e47ca8cfd0c1a2d6485a858307c218945f58d151a262c841888b3516a2073c6528099194143ae3ba8de92012434c7df89651ac62d4c21f843b185e2acc80a90eb17fe35d478b8f6114d63dd25a9c60f0c2a292c54d8e4b16b232ec5cb90a519ae2d147ca8f0520da2dd40fc826b16a618543088e5f10621fdc87388fb1686292c54d8f050fc62e1468d90bb1a9e21cc7ea8e8d19ae2d14836894b108a36cc3078e4b16b232ec5cb90a51f2a2dd44888e731cc230044dd8cf120123efc6b1895f21a62594135831114ae30a46108e9e94af38847518a5696a734546148b529a33292c30686151536185c782860f1c962d6465d8b97214a31341488cd7168a41b40fc8c2b0aaa3e545ba894b04d615942208d191d1615543088e5f10621fdc87388fb16861f8c5c28d1b2176353c4398fd51d1a252c4228db30c1e392c5ac8cbb172e42947ca8b75122239cc7308c010aca26ec6788f890eea37a480490d32002358c7fe8f171e06359a68ccd19160e0f8468a8e2106222c047718a6b19fe379478f8c16960f257c7458b071606184472f88310fee439c47d8b430fc62e1468d90bb1a9e21cc7ea8e8d108a36cc4888e731cc230042b289bb19e2183c3ba8c251bd240245bc858b1ffa434c7df8e0f18963c5c4b28d631d96387c5b14ecb9f9635d47518bff21d53ff62d08b0310e6184472f8cf10c1e3d847fe83751d962be45974c2b84d6183c599848d1dea087467b8b9d180a0284020806d16192dd63068b751856136c26e84411f3141b63088e5f10621fdc87388fb16861f8c5c28d1b2176353c4398fd51d1a3e544228db31376184c48784b71cd232045ba906d1d8e428473990f70eea2a4c6ef8e0f1f0e31646a48fcb1ac6359a66bc6171496335c5bb86150c1a1fdc5258a9b1e0a1f8c42286111cbe20c45c28d1b1b66409c7c28b43217621cc7ea8f01149a36145e4819d21ce23ec6a78e8d1716244430b82f10c1e335c10e861304d63c4462d8f511c1e252c7398e61180229447158e4b189a0a4467e89bb1fba3ebc15190d11f6a3f6c8008d6322223c5c7818d66a22321cc3088e5f108a183c7b08ddf22221dd43b090a917da2eea7edc8fb10e621143088e5f10621f8c5c28d1b1b663d447078fb50fee439c5a190bb1a9e3f547468c011376257c6658d6312ca40546b350d19cbe063c8688fdb16612e2e30b82f11c5621cc7ca86111cbe33f44dd88fb1c8220c46788845096e39a46408b7520da3b1c4af90a10eea2e2c5498fdd1ec22cb44a58c65218e3af46ad8965202a358c8758bff1aea316462e84d71d961d82813d09d1496335a782ca4b0c22404c084909d1e092a6e308860b0212404c84e8f04987742b42634a958c22182c54a810905f630ec1438a9aa143183c42d885d2142409c6448483190616a486b4a4b9c66292c5ce8aa11496392404990fe9c9339245258b9d01522cc456086149543184c0ff804504d60c345504ac18c22397c41887f721ce2b0447d887317022c7c5a1811717922e247238fd11faa3a340c780970c1a183c83b8f85096e15947b280b1015a02ac05480af1c8233c442282032026339430587e316f232cc0408bab1ffa2cb481f876118ba34c468389bb1bb235dc8008d631bea2ee443987f71c82184472f883119e2211426c890f1a7240546b34bb99772132a6fac565096e40fc30b8bb904fa2f8c6fa8e8917b62aac59a8e15038e37b2724ca4b0c22045c1018e491496024c87f4e4999ca01fc63f4ac18c22045c75a8093179135b67748b590c1e35b456090f29497184408b8a4b1622291c30a8b59031e080c6cc82671c92185413391070c26080c3088b59031e2ef452f8f7b1dd23a9c308818f1cae0964847808e9d4f43ec76e84a31d4d3dee5de8a5f0c22045c7bd8d5d04b2296c7938b0c9abb2ef4021860d0c1e184408b818f20ee30a430a8d5d220e184c10182670c2e09f46fa8bdb080a291c5258d991c962bc452f8f7b1f262d6476e8bb92056080c3088117177223ec309861717d226ec72f88310fee2d0c873860f031e271c4a58a47149636647bd8b11108a3a2424e84991616396c58d8e772042320c5878f69210e2fb44c18d511e32353c3ba8db310e6354c6af8b5c9cb723ec30b8be91376184472f88310fee2d0c87389c70c26257c5ac860f15560bec3f18e5b170a1dd47e88d5f1a9e3a3487b9007164a371c4b28e531dbe3f947e49093130540ae8158be3011a40841b98065161a33ec58f8ae7161d39263058e49202600c430b824f1dd239ec251825d1cce2f3c0464bbd8c22045c0c78e330c1a41dc3088eb50c2a3574883861304ce080c76e811719ca32cc5dc8be30946185c5ac8a470c1e392c5de8eeb093a38e44a58f7b1f26292c6cc8b111bea440c63e8df3166a10145858c3d1cb6069484c90be987b2cd41338611013e028c80f819d034e2c3461e8e31038e3a541828ded04563c4272dc95f0fc62e143088e5f1062396c7e888451a3636cc47d860f1a6a353c6a990330c262fb43b090b31722401c6e38e53204e0e7c7fc8e552021394e64189831dbd440e308860f00ee028c05383b3075a0e1c0d28db52205441e13382030c22045c88380451ca633943058edd1966)))) (q (q (ReplayFast.packedGroup 6 0x2ac42638cb306ea39926f5c11718652a160c78e5f150939d672f818f027a39d274dc16f1d35441e308910720852c265ac8b091bd6087464a8d211d1240648228d4a9ceb01845454a4f9dd2128c80c4b5584ce2d547e28a4f1ce92a6e54d81ef04b218445258dc3174e379a6e1c6111b863bfa619cee916b218440c7860f1c9630cc6614ee58c2204440d28bc89e033c047724c0d82a6303254dce330c22292c30a818f0c1e392c3068a9b14e6184c5f090e719462ccc6e0848d091e293477a813d1b0a087478590cd1f2e0a1c841826720862e748868e692006428c7988b0517f5328e8738ca317c229cc30a8a4b17413cc66e98f3117c943362b290cc974318343098a9b1742185c13e86110c1e392c6be8b1704ce2a6c3088b590c1e392c58983b51d723f246f98b351d063b7456484b7221a410c6d08cea962f2c5c5268610962f410c7e28b1704022c2c6da84051c3e2b7c5914e83840236147418cea974318445ac818f0c1e392c77484a30b4639ec58983b51be62e846968f5716d640c471a8cd69743168c2518611174236f41b98ee721ba087458450e799462f8453986130c2a292c54d860d0c222d6430790e71cf635f47e48aef16b22f843078e4b0c2a439c7748cc30522445c539861314962a6c87d85a304ce1834308818f166641dc77a8da1040242748868d3f211e3e5c56590bc95df335c5ac860f1c96445c2d184a3096e2dbc702900315de360a66bcee72085439e4af8a730c263204487861514962a6c3088e5f10621fdc5a190e70c1a23ec30788450c2e26ec66b8bef0aca404c25b855710e629343f18b8116aa3f145c28d57149e2c5c10082872106346c8258af7173a36cc7ea894b1ed642dc87b8f511c1e332c7f28d6312ca3a8c24687751bd23d8462c8fcb1acd3a8e1338be114e6184c30a8a4b153618343078e4b1d462b342018e1f1ba237cc8488c2922053a8e75190151acd2fbe3088a4d208535f67ca8d7c994729cc3098a4b153618343088c9f1f2a35f6526904297c329cc3098a4b15361834308860f149a2f82539c61114e604f40308d7c94e718545258a9b0c1a09ac0fc8edd14e63e5c6518bef1c563b325f7c60d14e618545258a9b0c2209ac0fc8edd1f2e2fbc584821d221a2944651818f1f5e3a245f18dd3215a13cc60c4be1a0863f147ca8b17193e2f8260ccc1916192946584821d14a13e5e30a861116b2063c3078e4b0c2e3ba425185a31f2e43ec7338be319660db40468cf91ada3eac7c78b9d1d762c7c6d29059161e2b641fa8ec515e641fa539ca4b0c2a2d643078e4b14e6185c7749085153618443078adb149a4134821508599860a4430a8a4b153629cc30b85a30946184413581f91dba2d640c7860f1c96445c842830d022a3b842ad904d1b1a374c58990ad183d3b86821861094e709ac30a81f91dba292c13e8a7316b23ba42518e670c22063c72f8ecd054e0a94150815d1bce08747704a738c22292c0fc86151536185c66b8bef04d63b743068b590c1e2d548218fc51f2a156c1438faf14e63a246e98e5115b63f2484290511ed22d147104e518c2209ac30a81f91dba292c54d8fc5050e3ebc7448dd303922c5c306860f1c9639446da8aa7080a2b7c682843b1ed1394613590431f8a2c5c6da8f95162e0a1c0e48faf16163a247288d951ba630a480f4bef83f204545f74fc59bce3f145844cd78c2e18545258a9b0c1a18440c7860f19ae33845538adb173229341338b5516ce410c7e285651f2a36646518b1716162ae47288d95193e3a2454c8c290c26374c80fd01f18a5335e3088a4b19ae0454821861119ae04545a2860f1c961854626829116b232ec8528b971e0a185c5258a9b1f2a41b413581f916ea2d54804830d14d6073c6628c2b19ee3bd2615cb9d0c22292c30686170c1e392c30a8c4d05222a6c7828cd7168a41b40fc8b5919762e5c8528f9516ea30ac08a8b5514e6211472f88310fc62e1468d8db31222252c43988fb0fee2d0c85d8fd51ce639841358c43031e3e4c7c58b0d00c638bc03681c9046e29e47ed817d1566388405350098c22292c30686170c1e392c30a8c4d05222a6c7828cd7168a41b40fc8b5919762e5c8528f9516ea30ac08a8b5514e6257c72f88310fee439c47d8b430fc62e1468d90bb1a9e21cc7ea8e8d129621146d989111ce6398460089bb19e21dd48048b5321a63efc21f843b12ca358c61790151acd410e133909d16aa410c84b8de7202d38866148e2094e7183c599848d1dea33dc0e48a72985718545258a9b1e0a41b40fc826b0c1e392c62682910c2e18346158b33091a3bd410e8cf7173a3014050804100da2c32615cb590c2a15947ca8c2b0ac2183c5258a9b1c9632ec5cb90a519ae2d14782906d16ea18440fc811504d631341488c430c2e183472f818f16aa343c2b2861116b2063c3078b3508061014613830d167629ac7e48eb7204a30e471885211875343e63e8d0f18e201dc7508d29161229441868faf161a0bb41518d7a985718543088a4b15363c1466b906d03f204543078e4b16b232ec5cb90a5189a0a4430b860d185634648758ba5164207e467e8b551c862ed459a81cf1c9a0d0465250eb9a32292c308860d0c2a2a6c30b8f050c1e392c5ac8cbb172e4294626829119ae2d1483681f91856397c41887f721ce23ec5a187e3170a) (ReplayFast.packedGroup 5 0x2a6c58e8b590c1e18542b28d85186e324425185a322563cfc63790f29b0b18446c2818f196e3bfc526819d1cea185c19a8333022e09f46d08fc51ad2080414f8e43220143ce2ad90f29b0b184409d813d1b0a33c478090790c2612dc308860f1c962d6473a8c4319c232ec719860d19860a4454d8b1d1a7615442ab860b15ee18546ea8df91bee3b12678c615138e41e44878f0111f621cc3088e5f15363bf4422883119e2183c7258b591cea310c6708cbb1c661fdc80987e3170a42546d98f511c1e330c1488613096e155c306855115ee182c7ca8c9f1686421c7ea8e73190235145c08e8d14b2295458e8dd51f92416430b89bb1f5a2c9a83cc61102762d643078e4b1cea310c670813d19860a4483c811719763c04655830d204a2a6c58e861504d6156c2a88b09149e185a5cdcb9b13713c063088f01022e04545aa4f018c222a6c78086150c222a6c61982911d2218445e48e7516aa096475a809318193c0630b8e8f04fa3c02606c611031e00cc606808e9ceb184454d8e750c2a38c4148827d1dda37ac30b4e319c62185454d8b1d16b2184472f818f0c1e392c88f86171dca18348478a9b0c223364308909f21f22c445aa50f990e6184472f8a9b1dfa2114418911f0c2e3b9487c87e3170a346c6d98f511cea427c5cf8c8b1372271c73582ff16aa21cc3088e5f15363bf442288311dca1fdc5a190871faa35146a68ef70fc6295452c8f3b1c6218547208cf10c1e045c5db8eb518663e145e4890f013241640ce87751fba37a44a58f61219e3eec7d08c011d7a358c75590151e0625946b8895f178e1d82735c611153639d484f8b9f1cd6045c5aa508f8aca128c25b908f15162a246708ec11c0a400c7898b6f20fa374c73d8b0507563b12748c13b022a3a42789c60b019e04247894cd98c16042466c511f8c222a6c73a80d1223e0b24747860d1a6e40d417c8b9f056e319c08b8e6aa06b18547748e3115362c743088b591cbe063c3078e4b0aca12dc8478a8b206a33847608ec519862a547568bf116de41f48644d37908a184472f883115363bf46a287f71686421c4398fd51a9a0b240688e310c2a296452a8b1d1c822d64678860f1c9626ec69b8a6f1c12337c66e894b0fc623ec7448e2b21b215946408e8d1e8a2b143b08c2f1b5642cc84090e31ec23ed475e8d631ace3c0c80a8c5918ba259479c87752082257a718c611153639d430a8a5914aa184c18681cf1c62184454d8e750c2a2a141488deb1dd92a16309830d211e2a12718c6171a6e03447188c5f05923a3c13e860b15060b046558cdf19ba2ebc74d856506822cec88a8e891c560bdc70a8e931d92)) (q (ReplayFast.packedGroup 3 0x3ba479d8ee70946335c6cd8f5d148e2c4463f824b1dba366412d8c97220e399c73d8cc3121e271c1d08ad905222d846d3876105c6415c30687f71cb22abc1858be320ee3b148258db3196631f47b38d4f1e1e3abc0468d57200e414c04a8eb3067a2cfc5e08e9515262e6c1148ed49d1f18448098f010c2e3a3c1018c0b1eaa184430a82670c2e3a3c1018edd1cbe2a6c0688a5d14aa2d640c781730666408c16c806504fa0cf48628fe29eab0c2c30890131e023a3c1018f5519fa3e7c55b8bf49f3f18448098f011d1e080c60583051f3d3a3e308901315363a3c8214f01822a045c8215013a026182c7808e751886) (q (ReplayFast.packedGroup 1 0x404c72f86130c2a29248834e5f8c22404c4c188451cbe20c454d8efd1a8a297452c8a5516b2063c3078e4b213a099c72b8615129623ec6408f011d1e) (ReplayFast.packedGroup 0 0xb871cbe404c66b86109cbf))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000400000000000000040008800890000000200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000400000000000000040008800890000000200000a4000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000400000000000000040008800890000000200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 84, 87, 91, 103, 107, 122, 186, 205, 230, 234] 0x440000020000400000000000000040008800890000000200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
