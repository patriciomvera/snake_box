import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4c821) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742a81d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x1121b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11b806)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xca18c22825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xee1d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc05792f0)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xda1942682d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xea1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43a859) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466851)) (.fork (leaf 0xda19431845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16625449883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcd593242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa33462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x120890)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61d439833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e88c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1de2fc578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ec35863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1111a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c437851) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121812)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61742d84b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e470881)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x10817b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de3ac578ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc8589310)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122894)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1dc39837) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16629c51883) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xe619431843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2444688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6565234)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbf57723a)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c728e3)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b857)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434865) (leaf 0x133836))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x10716f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635469893)) (.fork (leaf 0xea1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a25449815) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc357f23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x112a23)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x15e2ac5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c437869) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f87d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac668cb)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcbd9031e)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0x124818))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69853)) (.fork (leaf 0xea19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61b43584b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1111a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x1a62cc49883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f85d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d439855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122814)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844f821) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xd619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b432863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0xee19c2b837) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x10616f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc2d7e23c)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0x12781e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5d03a)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121892)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc33837) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x120810)) (leaf 0x17a2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639471863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd0d9a244)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1c629c51883) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619431823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0xde19c2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb6d66234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbfd782ee)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b234464889)) (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d439855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcad8e240)) (leaf 0x1ea2f45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c4b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c441d834115490df64de8aae86e31bec5a186fc86db17d42f1436b8f861c4a1b4c3c9162a0f2a1b2c7a10f4a2af21accec90a1e3b2a1aacf0f0bfa3c421a5cf1f03663c821a4c585155d0d1e3e887cf02f90d0e4be89f486832a9c102826086671d244fb43238f262d3c3ca42379a6608dc69a426584ca2a9a130c261154d0c864188814863f233c0be431d95560c6c58c835086370d54555426b84d62a9a18cc5e315610c5e18082fb02f5020e04186c115590c1e26e84e500fe142c0c542d386160b4a17bc19f0f961c5c38942f595621f2c179ca5f148d0bc6396879285df067c38b874d0e250bb61358b0b04c90bae1fa83f103150ba624886110bbd0b5648482d485cf25344a38abc85cb0e4c1ca817a85ab24340c942d3860a05ea168c72d130e1c4a162c79d169a1e5a15ec6c1153e03ec15dc11f0242062a15bcaa50c26025411342b58c26177a159c8b3116e05f2158c5df055f0e3c1c6817a855b2a941188af9045905ae55688dd02d62382155ca9f088e01f407942a98e5a2a943088aae854f0e141c1817a854b0d6c1b0818a85473d047a841d983b23662150c1d91b2d0a7e0ec8d94853b07646c9429b83b23642083c10719550a660838ca8852f041c6534291820e3292147c107194506e60dc8c9c850b06e464d428383723262140c1b9192d09fe0dc8c94839b073463f4273839a31f212cc1cd18f509360e68c788497073463b4247842a3072122c2151835090e10a8c188453085460b4225820a2fea0f1c1e317d5088e0f18be8842308445ee421784222f6a0e9cbcd042e074c5df4221842e2eea0b1ca9b02c5087e36b881a843b0e2c0bd421b8e561e6a10cc007104e1fcc4204213833a1aec45e86b483c336b46d781df85ca2aaa0eccd8d0002363a0e8c989131605f2013caa9064e009c197409981322a920e6cc73033e31d20dccc91192605863978aa502c22aba0dbcc8115e6320a0c8ccad032232ba083cc9f03563282080cc470201002e0058c59188e06dc00581db042a31640838c0d183a30bc0058c5b186e31020dbcc2115d6308a083cc4718062b84602400b8432041c10a8c1f03b630441098c0103c62fc40e681b903a207640ef81b700163d3c7a68b808017002c5c741b7836e2e720efc1df174d07660ec8bb483a307445e241b983722f520e6c1e117c5041e10a81db020a078c1088c33186a308c60e8c0d181e30145fe8beb17ba086c0e981cd177a2efc5dc8bad020e2eaa10dcbcd17921b8a10ccc371889085e10b8ba9032e2eaa10bc1cd1759085660981a71829076e082821317fd041610a821703b6074c0e68bcf17a22f245de8bbf17722eb40828baa842f08445ef421583c62fb2109c213042207845f0421383c62fba108cbd700062f620f1cbe5033a2f9a0f0c1b903b62f4a0dcc1d103722f0a0e8c1d903a22eca0ecc1df03b22e920efc1df03c23d347a58b7e83c3002c5c641df836e2e6a0edc1b903a62f020dcc1d103722ec20e8c1d903a22e8a0ecc1d903b63d2c7a48b7c83b7002c5c541d9836e2e620e9c1b9039a2eba0dcc1d103722e820e8c1d103a63d247a38b7a83a7002c5c441d1836e2e5a0e6c1b9173e07340e88f451e862dda0e8c00b170907360db8b92837306e40e68f471e8a2de20e6c00b170d06e65ca81b795362e42005ca97170500260048b3f001506d60048b3d001506ce0048b3b001506c60048b39001506be0048b2f0015001e0048b0f001500160028acd000d06ae0028acb000d069e0028ac9000d000e0028ac7000d00060008ac50005067e0008ac3000506760008ac10005065e0008abf0005064e54e8a991571062e54d8a97156d05f654c8a9d156905ee54b8a9b156505e6547800a82ef2a340054175950e002a0b9ca2d001505c6439800682df21c4003416d90da001a0b5c86b000d05a6434800682cb219c003415790ca001a0a7c863000d050641e800a827f1cf4003413d8e72001a095c737000d04a6388800282371c3c00141198e1a000a08bc6c9000d0456359800282271abc00141118d52000a086c6a70005042e350800682131a7400341078d0e000a082c685000503fe0038683000903f60038681000903be003867f000903ae003867d000903a6003867b0009039e00186770001039600186750001038e001867300010386001867100010376001866f0001036e001866d0001034600486670015033e32f8008819b197400440c98c4e0022063c5ab001102de2d280088167168c00440af88ee0022056c475001102ae17a800481530bcc00240a785e20012052c2ef0009028e176800481430ba4002409f85ce001204ec29f0011026e14d8008811705f4002408582f2001203fc177000901d60ba800480e705cc002407182e20012036c16f000901ae0b6800480d305ac0024067827e0002032c0ad0009018e055800480c302a4002405f814e001202ec0a50009016e051800480b302840024057813e001202ac09d0009014e04d8004809701cc000404580e20002020c06d000900ae0358004805301a4002402780ce0012012c0610009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x24403b4595893a2a9a1b6cab106ee17d41b68b0b0bd1140e1b68ab0883300ec20c43b594422abc51383b50a05164e0ce809500ed0ae600082c109020ae22c5c19d00fa0de403b400980122a421d0c00907410e46558839105690b460cf82d085d30ba455845878f5a07d462f8c5d0e0212ac0988a9e8b071b6c3e282128b0324ec5a489428aff2ac42f38b290bc515de55885e91616178a1bfc98706fd15ce2f38ab08ad7177c55844f989f22aba1e2c3c51559158e00088448ac326e4557455993822aba2a8c9bb155d153e0d98a828a9b26dc557454b937e2aba0dac1b50cb503de07b8a9e8a8f205c553454390262a9a29dc8df1559058e0b081628a6f000415c453591c22ab223dc19f02850f0e1e18aac878f0f1c55643cd879a2ab20d7c1af08f514ce0ce807681e303c454f40f381e62a7a07ac0f5153d03e607c8a9e864f0c9c5544531832e00b2192c32515510be600282f889f713ec557452f8a062aba280c501155d13fe27f8aae8a5b06c42d6406f800601ba295c19f0e2508ae1158aa4845b08b4552422f845e2a921a7c34f15550cbe1978aa8865b0cb4554432986522aa2291c1b515110d5e1ab8aaa869b0d345554521949a2ac228fc009152114765228ab08a33206455345158fce2a8a288ca4f156114165258ab089fb291c55844f78bc22ac2133c267154d09a61348aa685db0bb455344f5833a1ad2279c815154d13464088aa684b3002433042118a22145455d40b984b202e46338c6918be317461b8a9f024e311c6268c3b0422090e61086d9184502e61218c4709a22a7c61b8c3b0422308405c8c22861f0c3c18a817a89e32abc30d8aaf02be0732277ccdf0f4e3382245c48b02f513b600486470cc113ae3cf821a89d30b1409587a3032500ae015818a88db11b45e54243848631421aac3551e29139e1aa8f1289a3090c629445788ae2fda22ac455180d133e50c89f2899b2aa401d804106510a565528097052a089a25cceef1de212e42c88aae899316342be8aba89733bbc5118ef086c738041b18e02895f394c4878e54895b2aa419380a3065112ae3da81fd032612a6002818a894f35cc1468d70894b350c68f8d268947246455e432b86562aa2250c94f15520bfc193449f9062204224ec6d71021125617185028927057c280448595520cbc568832a88f32a9411782270a02015c1ee44779216241c55e44758592142c27044738d8203ee54f80fb15a203da238caa5012e11be30d8226830b162c0c2855287ef1d343aa817c851b20d4553828d15490dbe55382710749098e553827104c60d4e107820d02f5091651082f0844b0d4c55542158ece1da40be41db89fa2aba0e6c58f07ed06e60cb868a836f1d843ac817c820f22f445c817c820b38041b78e02820324f45b2893881a7253c554831707a9002e0db846f020e06e40f18c8f039a0914112800b020a076c10a8c6f18ba31c46108c370202308462e8bf301a62a7a080cbfb181e04046118c5f180a1b82080cc1d1816306c6188c4102023152112c225185630dc61f4245986e09146208c57001631c2237c191197106de6658cc908de06dc65d446f83c6322c142829904e7064465b41e384e611bc1218c5703c60914621446f98da090c6288c4718d6317c5778c5c8487078c61b8c3e8423074c61341e383a6089461641d3848611bc23881e3042211b40e9447188ae2fe2237c455181111b65e48699178d119e6bf80071b0111966dd80051b79118e6e488851b95118674183811d09117677283bd1dcd0d561aa8f110bee3c3a1aac3551561116e79881b51e65091e79c80091e7509161128c31048e11540ed8c0c844b091422d84570449116e22a8c0a88af2fcc5518bf501062a7a0c8ccad03222a9c3b58cae844f089c552445598060264602445385ba0c3c15c44518e561e62226c00106060b0415c44459d921474765444182c20264113443f85e205f2213c8db155910963f28aa283ff07fc55d412b8f2604ac3cb4421954a08bc113808f031608e41198aba883f023c0c5441d9a6634d43fd8aa28837394c72a839b123e2ab220cc1fd037d08761c3821c846308c4552441593da2d544fa44138bca2ac2208caab054a062c023831c88172ac453c897d148902861f080a107cd0aa60b082a90e5a2abc1fbc2e309f102ae4b9897502f9009e554832f004e139426e80ab00fe062a1f9c5570ac22aea1f8c03d01e90fbe0ae822687bb142c286818a87b702ec05f817a87b32aac1c0835687af2ab44708b5d11c50f56152832887a7237455643d18bea121c2f543cf9d92272c76543cb85aa0f8c1e4c91d1242064a1e0c91d123224840c983bf8f5e2af21dec57315510eee286814b09c50ee60c082ec876f1dc40e28afd037d0ed61718aaa87672a7c0018037032603ec07a8adb02d50ec62818af709f90db61bb836c848334cc1208d34863f234418f402f805e2a7a1d7cf170c423c621aacf0f1e220d545308aac875b1e6c5a18798875726044bf817c86a30d4455543a192c20e821d4cce519f50e9e4728aac874b098c55343a38a462aea1d0c83915210e7e77c81b11df50e7658382628737394c1fb8e5487333b2476589d513ae064a1cbce251c750e4e74781af1d210e2e78d838a86970d2c792438b86963c8a1b4c36915590e062368aaa86ff1d0c39682f68683)) (q (ReplayFast.packedGroup 6 0x25403b4079811201e20b4c1690a9917ae2f685ea86cf0d9c0c54087810e01e233fcaa7050e19fa359c79f03251ac63d08796854721242b141d3986e074a10bc2a3007e085a357ce0b0d5b37846fa46ab955a02041fa836883df337c0f78ce08d53394c2038e548d4f062c31286a5806e0722341c1d10d051a8e55781db16321402350ceab1d791a7e66f87b519c11a7630e860f0a090f2672983c91ca9045e1d3811707a50c36189830d02f51a6e100820302f51a4e66f87ad19c11a466cd82cf1b3919ee284867a8d1f34cc3fb8d348d1b09d41378aba8d170aec07a4689810603ca343cc5f18ba04c409b818a8d0b14ac0be468382fa1c5429546819c96397a03cc0790a6519fe0cd82608c8b013c32240b381662aea33ec9fd140e2af233dc507157519e63a1874702f919de6888d268ceb1afc4734267954e098457e82668ce7157c0c246718d8e13d22bdc57b0aa519be553826f04fa099a336c2c102f517f653685fd155903062b58613154902f605e80c102f519ae030805d01f119a65548565007a0c9a333c22b15ea08b2332c17d0cba06e2331c2050ca9198641087451035197e54f8037026e03d2325c5f50c9507260e18af1039104ee2568625038504e609d8139157519763ad875702f9196e3a7874b02f9120e241848102f5126e4c68ab10936260c557465986522c4c196465790421d4440d46558186187a329c9c71392064a2cbc6c30b2d08c6552822f15c608c2325c5fd09f9122e244848a8c8b00c406081830a6118fe2a18205154918e6105820902f518ce55480350c4518c616185368c5f0a3414384d08c5b06040c384d08a8f09c413d85468c57056c23d46298932125c0bd4627837e2bec0e0462583ce07ac0c5462395520b342b883268c3f0a1c138818104d90ec61d88aae8c2f2ac452d897109f9185636784f48c0b25e44bd817c8bff220c49c44499552253c2248aac859f0b3c55445f79cbe39841cd8e471c5238ca2dccaaf0a12181429745b5955e186c0ae84f8853f3a7c73d829e8b5f395c73445ad9c5e39222d5ce2f1c8516a67038e1c8b4f07846f844ab9bba37c2233cddd1bed118e2338462894f34e46a7446d9a723552232cd0d1a450a3e1478cfa8323064466b445d997e335a14dc19119a10a0e65f8cd0845308a42538e08845307842328df283c3078411482830536368a0f0c1e11bbd08a622e82290b6a359a22ec45b0b5e354222dc45b0b5a34ea22dc45b0b56349222dc45b0b52343a22dc28f0b4e33f2147c27f051e339a13fc19104fe334a0c8c24b03223302016c00f001a065c0268317005901de0ce80bb00fa080c03b436b8f5a07d425542218eae25bc0cf872d0e360daa0b3c62302cd074e0e98c4d04421174632424b83a6092c22d8c4e86ab11b41aa439f873e16e22f9c46d0b7117be7628ed68bd33b1c76a45e79d8a3b522f2cea51d69178e7528eb28bc339cc22a45df9ca239922ecce4f1cc9175e7288e628ba7393c73145cf9c4e38f22e6cdfd1c25172e6ff8e128b9337fc70a45c7853a37a20eccd5b03b117166ae81d88b8334c46a345bf9a0a346214ccd071a35002e0058cf2850b002c67841d3850a074c6144285984a30f2123cf29048d09ce7948f2c817302e466d422381723362005c0b9001633720f1c223198502e62df827305320a1405c81e3191916fe1118cc68b7b088c66242479e56091a1a5cf1d06950d5678683548b733c2c1aa44e79e12139a2dbcf0709cd0e7e771839e88db3b841cf44619dba11b222bcedb08ad11567408454854339fc15043939cfa0e4c2308e8887270e4c74a44a79bde11960f08dda853b36ac14e42979b520a5a148cda50521118e6d0828283c30a6c23184651b3e07846d8446588ca36fa231c4631b9907666b781d8850335b4140424d9ad20932233cd6504510a6e2da829b08ce358c2538d7488cf119c6c145b59a9a16be69b85ad9a4216ae68585a999f2169e671828f999e09fe0c88cbc8497318c110419188ba0644147827f190a31841254191832232c222ecc4b08b7309461c42179772085a151cbb7042d091e151824708b63cda123c2471e7d0a8e151845d08b63cd222ec2471e790e7e1cf8ef708ba3bb21cfc39f1e0111b62368ef508ba3baa236c39f1dfd115e22b8ef308ba3ba222bc39f1df9115622a84611d1911561c98e9885430a842308e8a85430e4c74b429f853e1184743429f87263a4a14ec29d053e07846dc429f88ca371a14ec4631ba90a5e14b829d03c236da14ec4651b890a5e2318dd285230a4414b81e11b690a5e2328dc28523118c6e8428385060a440f08db2852311946e0428388c6373a0ecc1d90506129c6be428388ce362a140c2a10502129c6bd428188ce3622126c29f049a129c6bc424d88ce361a114c29d0452129c6bb422988ce3612111c223052e02e464482828447064465a422184420a44140824d190d08860c88cb2842f08a422a84570446085c110846c8b4b00fc54f45a392f61c6c3e5852a8b4339e473b85a11cee112473c45a1929e2ab21dfc90b120e0efc16a43c1923e0f02158cab10c1e0ac22cfcab10c260ac2251ce531caa106c251459d954e063c1b74597833a1ae435a44518f3e114224ecaa71062127224acaaf0c1e1252229c9f30b222aaa0a1c00108a502c60cf84830292050a048c19d0162) (ReplayFast.packedGroup 6 0x288419945c18b82347c69545778fb217d42bb45e58d9e1b4c0e845a181861b642a14243988e090c0e9447988f22aba22ac5a10bc90a4622a85e4849b09341484223844633b2348c0b919dd179639a85e4853b1cd47584297852e1a4414e8dea8f5f0a5c6f3463f852e37921cdc39b155a0f243d987af094516462c88a21155d16462c88aaa84f709ec54f45af8f921d44410863e85bf005416f40e581ca16ba3f0c0e101b6220c3ca4785861e05ec24587848ce322c435d86708f8303943f04009944a0022386c70d1561198e5108aaf15560b8c2c884f88c63193c33140c18f8e2ac43e480c08c2b1f1435d861489031204170863089272abc30884928707125c1c1450f919219c2244c5270a1d0b0e24483750586050a134c269154d113605f86ca870f12041c382e10899196632c8aa888bb16f422e45679552159c3e047db8fb62a923ffc8830ffb22040be47fb94f214422b3c56d0ace2aea3fbca5f0a091fd605b8aba8fdb1f1c27e47eb8b121a32150ce6f05411fa6558898b05e91f9e510812a809f013c29847e58aea06d216fc62905bd1f8e318817a8fc30384459885f0b5d1f76558864f08251f6e14482ac8a4729a429147d9891a123c0bd45e38b42178a1e7c3cf155d1f4e13f8739075207bc66647379cb60e4e39b8e6b07251f4617f8aa88ccf199c55246b38f461aca3e0caa9110a0cbc3828aaa8043008400f8687153d16be055884f0ac50a7e2d7829e8dbb22fc36e47bf82021b761bb8aac842b220410a44f7956213dc59385728db71b7436d83aa8bfb17f455147bb955e14340ac86a28f7338dc2eb85a10bc6179c2f9834b0dda0e2c2db84611da23b047578735054239bc72f8e4d1c660ddc70b8e208f4b1e340be888112711e660c4818d02f503de07b8a9e8f2b28840db89ea826b19ec097813507b902a6054818a8f23349c69e4127953e30dc093424183a222042b140099072002211bc241046e2aea3c7ca1b144a11da3c6c8c5119205f21c1c383057e0bec16f478b8346003418580330f011e2601983268423048c092821105750f461bb861307a109a61348ae704c11e1616e83750c611e060bd83db0a611116552861b07dd0a6e14d8aa687473b24765844507451d3e69987231a690f5613881c283f72aa42ae83d483ef07dc0fd8aba8a1f143c2928aaf031627543a7477f88862aea266c4ad099a062a3bcc7351d5d1db636e86db02f91d8e55386dd0ec51dae1f38b1707c90f1e55683cd15b60f1a165c2cb03151d8e07080db0ec62a9a2acc449127515465578559169a1542041c083153d1da62b287528ec7208432d85428ebf1f1c52f8a508eab000c200818a8ea700f40e043d595520bfc1ea474f8006064a3a6caa9059a009a3a5caa5045e2b741154747927217fc44083468e870c7c528474192d629e4528473f829a071237bc821104a070a338c6d10ce1081e1038aa48d6303cc02d80f48af720bc35845558aaa15ea15acab1040a0ad235fc3730186117c35f41fd99be33840fa81fd03151bc6235809707c11bbe0e080730385198609181251575178641886608b1702542c544b99d72179c2f9834b1d823b4423085b707161bb2125c035031a0702093c1d30496049c623440f955a0f0c59083c4864311241c0840f12850a6e36b8320851f06ac0c942178de2333454f8217186e0a6c1d486df051d0d5625c83548b4316842f0429f8dee168414f44578972115a1c9c5a1072516f637885bc88c71a4423141e18de21a4437781e11bed0a46348829088b71bc4377845b1aa90a5e34882968b8f1a442e342238de2088a0f1c6f103c5064637786f1032102e637880b88b4f1bbc37886910b4d08a637786f10d2208a470e473d8dde1bc414d473b8dde1bc422d8d4e8e731bc4377828e84ff1bc4377827e84971bc4377824a83a71bc437781d28b7f002c2df429980160a622f9c4b90be50e7e25c839e88c312e423045e58dee17922f1c6f70bc50a862d082a088ab168473a84548e6f1bdc75047358dee3a8a399c15d08f5066636888d1127106560ca819902f5127e24f8aa68e632a9c1348aed04d51cbe0d081a302f51c9e2528d091a211c964fc89ff15791c8e3fc87f703251c7e1c0895f15560b8c1f041af8e0a06bc55d471b84e2063c0e040f990621d7440d40f781f22b3c07b47199182230c0be40a587f602940c54715955a0dcc17583688e272aa4019865887f70fec2018aba865b2aa41b080390659114e22989f314422aba041c08315450c26181830902f51c46553818906dd1c3e04c8aa50c4208b20cdcaa703360a1c134470d92e21442382c35d06be2aea381c2a505b20d5a37fc7c7154a081c143826a8dfb37b45558e0f1c221bee1b18df51bae378237cc34b0b6e0e2c376428587020d32005c6f1050a002c0f78ccc8017088c00546f79d36126c74e46f19902053464144b989722aaa377c217153d16862d08aa88ddb3cbc12346e3831e1b862c285528dbf13bc65d46cd955e0b8c2c284f88d970634018402f808600bc29841cd839a2aba364c17d036e06e2362c38112be0faa0dcc6d50d2e06e2360c85b0ac5049e62f812718b905a60b4854a8d7f10d421640c5818a030c49d46bd8da21b540be410b92e22942018c0310a610426084810b0df11a0e0be81b70e4e1a0a16fc2df0a6d1ae601a85308d6b))) (q (q (ReplayFast.packedGroup 6 0x35405d824904b618cc554861d107a2a8a319c3db062e0b042b883268c3b05242e7c571038115ee55482fb0cb10966152865882a711a412c414582a6051423d4551955215c41924545956222ec3fb44db8c362a921d7c3af15490a660b48d010531129669684a4894f058430e89b50d45104e558897d0a410e6632e88311035090e2fa8ab10bfa192c5ba8504848308fc552416f829218aa0b4ccf5040e33da0b2cd1f1a561c9a0abc613029f2ac4209856a822700a40c541118c9e1442069c165154a081c0a7824101a6044c0888115084d04663bc8ec0822704640b78112822b04545584119955e04645108168822b121c121411381a6053c1208ab102ca2a94103839901a609045588aa5040e121c25382411562034c557814f154a081c5108169090e2aa40b0816502262a8c3eb81150d8205f455586130a06055c1d344a784862ab21ccc4270c260ddc2fa854484872ac4309850282e316941934157832e2ac4243855d053606e432685a509ee167c25084d3034211ea08acab10722193414d40d382ca053c5578a2102d204640698aad084e04440b789eb02271d840db81070d81034e12080d302de2a944428aa91562184c0ce82070a061f643198447153d03ae223878881a72abc5108817155e28844f58241156217d465d81e301722a941038cf51a020a645578a2102d2046455485711bb2347c0b08ed91e0a055c70181710eba1d843c18ce1154e352c6668cd519d233fc68b85c11a56076439385c71aae0a0431f85cb0e02184c1bb8503106a1f74247848d04861e1c0b68d53049a378437e8e230b9e034c42d8aab10e2044c0ce8449022a1f62069ce6706ee17d41668aaf02ae380c0b28e551e3203f407583991d6e1544555865313aa37b475384db1bea052c70587b91c56041c2c08a9f089209c401e83db0d6a1ac40694115862e18ca089caaf0fc221c40898115127509061208aa2886f129c23141fb9552062c01c81fa82df05bc55742418d56053c55787cd086e209c42d824080ef02541bc8076886f053c355851115522abc55587cd01c221c417f87c7154e19340cb87cb02ca2a9410388670aba0f4421383a7153e1f542248947129a212c21b866d01c219e451087ff13ee27f442386970af62af2336caa70f7a16743348149017619b2433c6ab0a222a943e680e110e21f1c553864d10ce2ab20a1c487071a0b040a1487582f60f6c157859290e70b3419746ab9552045446788711546209c3e38aa71176200c5528207155e2aac55682c30aba0b3417f8197144205a40b08a9f088e1ad424286ab091605ec39782a5028e11ea438caaf0f2a05be51087ff023205a20abc15702de15423c3c17119c20ea41418ccd0f0e1e0c0b4486f9a6608ec69a477d8f8e2a9c061818104e21bfa3bdc23f1a1234d4688879082e31df43bd816882cb05940b885508e17317c62e870b0e122af23c6c17d0f1a158a14ac613052921b609386d398421b64611416d9a26349c2a6414f829e05b42a84207840e1b4c55345778c260ddc2bb486b820e160241ac097106921a631f8df890cf0ddc24380c107a2081c553476782f6153e04a83e088272cd4209454b8f861f140be4427955a109c5b2853a886f2abc4e7855102ca153a1bec7670a5509161be8b5f0a95042634a8245058a05f43638108885f10bc21b428f8802247414748638c362a92165c2cb05d6218c0c5486585c6186c378486387ba0be2430c24d1a7a354a2eec5dd0baa0e92429c8530a3921760a484dc90b30f1402f83cc81630574058424d8d220932231c69108c50a0634882808b8b1a442e241d98d2207622d3c6910b4d08a6348822890af2ab452f83d290a72d64288428f851e062a428c75d10621e5a426c447155901ae0358069038d01c655782e3092a01c427c484b954e19340cd4849855e0c62423ca2907410dee1bd88bf15591b161c086c5015221161f5805907c1210e307861d0a41210618f819f0f091bf66fd86fc85e72ac445d82f28f7b00f438d46ed9c6639342ef85e30bce17cc1a586ed071616dc2308ed11d821de41508e5f0bee12bc71f472b889210e4223893b11762ab22a2c4130a8a0c62391c723154519fe39587a90f35066e553819b15ce19fa347ccdf0f7a33822b0c68f1545153669f8d0908c91226557854d16da15821b3cec91d96275c24441059c02380c08283668a2b2a8c35d87cd0a2920fe2248668907b1f1c2f0483b954a0a24116806d044d1396038852e80ff01fc272483784f6145241ac289044d209644188249057058417742138f9a084a229c58508a50896555835715ae0892413c7cb0f9a05f23bfc44f0efd209636a88008d23358413d8d5e81731a4405c881f19a902e605c8cec903f337c6708b0519990d260cb83150aa60eac1a447019c32385c1bd88bf1559122676484891d951816302868482531c0438381928227044c094817c8f932aa42ae82c1064d1b4e3e48aa28d9f1b3c369817c83db07b40f48aba9033004c0078aaf0c5218440ae81da902f27d45a889ea839b2abc0e6858f05c6205659884fa90270d4c3ec847a902332ec22e8ce919d607bc6668282873b2a9c061827104cb2a9c1ce8264901f2ab44a7853490131b6418f8938900b06dc3c9432394420c8a401c37b11762ab221bc43715751c6638c80e49003231c4af89388e6b) (ReplayFast.packedGroup 6 0xa3a1c5c45709ce0e2a2fbc72513e50a3e490828e887f06dc21f422b8d8208aa2d4ce0b0d7238ca20fcaab05ae0d6c18d439f9c7e38e41cf43eb87d60f9c16b841e8b4f296c52845979aa609322b5c3a91a26349a2a0caa900760d84195453d812e20ea1cfce4b0bbe17dc2f182a10bce1de47608ed108c20e7a29cc3bd13e514de558882705e514a60bd852585ba14da28ac845054912864c983a685371494293818a82a3026c2c28aaa81b309dc0e140c1841205ba04dc09b154902be1c48439018610b204dcaab015e2a7c554853f107e15ac5518529090a026c39386d70c2624ec49f88831102152c19f833706c200f43ae85290a7e150441880d30a8e113406c40af95562a7c294853f090a2aa41ae835b06c2162404d8aa310421c9c30980b70eba14e429e86d70bc216bc14d883d0f8a1f0c06084f70ffe0e242c084a1015e17c4019827d055e10840a882a5011e0fee11a822c874b2794114c6db127506ee36780d2833705f40b5c6c70c29034e418849f16ae13ca067c5a7045216a41b18dd6819325f453c875e816712ac2d4409b954a026c5538727153e150429e820504d209f4057caa90a7214a429e86d3015e17c413a844f036902be294853f15521c04242409d955210e4193409b954e1c9c387809b153e1c9c55382710a5214fc2a0853d04d20dbc06780c3107e1b6455484850cd224fc01e80b7089e2aac1c0895f07aa1bbc19b809d054a02bc1fd860107c6023c552409b954e1c9c3878aaf154e2a7c29c85290a7e150429e859104d2033c069809b1546297c552819b04fa0dfc55484850f1202cc5518a5f155e2a9429e872712fa034c52885910a822a7c04d819b07a22aa4134828d0e920dfc5538a6f14ea14fc05d80bf0db22aac0a183db01921ffc2cb86bb09d220fc0b540c995561d2429485410b2216043eb84a10f4206ec3ee879a81670e9413d827501921ffc55580b30a29032654f85290a7e1214554827d0a7216044a78327037603243768aaa81670d7405947dd82c2204a3c4caa306fe1d241348aa714be25f4528828d140609c439089f7074a1ffc36c859709d21e24056c855133d026e2a08a9f0a7a09a40678aa70e4e14e4294853f01860e9404d8275154a0e242f58485016e02b2069c541153e14f4134828d155e25f455387270a7214a429f8591146e28f43ee8aa30f9a1f2c55287ff033609f43a483330b02034c55484851406253c0d380270bda17c438047dd8a8214f455380c306dd1c9e5578ab112fa1c9c1308aa28e4f2ac44be8727040e0bcc5514727953e2a9c558897d0a7e150429e836f018620fc2c087dd0e4e13f23eec8811106209c55147d793ee24ec4a3867c84c32ac452f87ec848334cc1208d348137098404d83a48fab20cc28f47d394de1442069caaf01a613a23dcc83515490a8e42d82a28f6b05ac0c944e989d6064c34a84e88f5b067c3ff46df999a1b7a3c4c9a50ca61a543c946af9bda2aac5548dd906c61aba36fc6fd0dbd1e1e120818a8f071aa40c587559ca6100472a46df87521b7c0b447539ca63954354875507911cf6203818a8e771eb43da81928e7334cc69e472794be2a8a387c205154917ae30185ea885f394c1fe8e548167053405940ad955210bc55d832f015a10b2298caa9006a14c419f832a8b6f16dc1c547018dda2aaa057c327065602bc3fa46ed8b121c12369cab10bda180c2b946918bda17c455d44138c36104c55741278da6049a1d7c3af0dd905a60b486d30fa512e61d784b8842f1b4c0b482168b531c042d441e182d21b4c34881e088b71b4c0b4845a872f1c041cb41918da606422d3c6d302d2169a37ec6d30e791be636981690e751b1636981690e7109fe369827e83a71b4c0e943a982d20ea22dfc1690b7d002e0b4800b1a0a346a1a5c3af06950e2e1d7838a8d731c0471046ab82d2340233cc16919fd19b63808e228cab1a6435c463390621a5c402402d806a00b230bc14908f513860a8847a8167138405980c989ba0324270456b955210e4334422982d21c043698ded04510e7e1d7839f0df1136e34d8654890700f40784445800e2aea1bdc6950f6a21421a3caa9077a280c3a940df956222ec30b40d581aa2aaa06cc95f0d6a1bbc15786c481ab136c06180bb017e035422486d901b20dec49d88811106096c124825f04aa2aa42418445018602fc06a84490db203641bd893b1102220c442893f04b60924128825501be2aa42238aad05c60d1c551883d0d6a18cc1ed82af0dde0b042a287e9090a05f4152861501320ae4387444585622a8c35a854b0bc10ae6032864a81b302ec05f80d50db2096c124825f04aa2aa4171848309b615ac39588851106220415c834707b603e435a88211545035606a80d9088a19b4193832515522c745554445888a096c12a80bf0176120c0a48733154911161ed82c11551035633c80bb017e120c06a825504a2092412d8aa905820b241ed80f1154a111401c86aa88db11b412646c182c21e4a33cc63315562aa433c8b1d007a0c9233cc6330cf11ad601e861c8d571ccc0478147031519e6554803d064d19b62b88aa88c6715c455444cb963a0c9206ac0d701aa02fc05d825504a2097c12d86331562183c314857305622aac554844500aa2a9439984cb09a6051c15283248c970e044af83e28c671b645558aa901ae)) (q (ReplayFast.packedGroup 6 0x75c54f8271007a0722131c72d0b4508863cc826282cf2a9c144820504cd058e68486f8824f1a5c3c940cd92be1af449f40b79546037c05b80cd155e25f453c8a5f0a2103360668aa9154e2a7c0578aaa819b02dc54f8aaf154625f406f8a7914be29443e687cb0aea2aaa05bcaa315622aa45538a9f016e02bc55540b795522a7c01e8aa704e22ac45578591154a02dc05a828905da1d94555861d01be257c5548aaf0b2215c419a894f127e1b9c37282f10d7902de5528aa9153e127c6668cbb024e0a0c61b8c4704422ac45538aa5040a184c408867915522a7c01e8f05019a18dc55580b7155200f42238571066902de05b88810ade160205bcdd91a9632ec0f180b905321aac68b85c103b2171c68984a51aae0a0431f8aa9155e00f455583630b9638a41cb80df12be2a947338aa71d6e164476c85df036e122475385710a6a0cd46f6894f088637e44a18e0f110a220c3ff866d090a15041d5872d1c6e02dc1ad82450b32166c0b38d1f02da354c12686af0d720ebc76483a30a4e09f40b184208c3b25fc44089ea894322043e0449f95622a9c10286130a6a053c1c7838d093d1226557859114d625a43fa89f30ffe0ef43968335091209144a784a08bbf2aa4368893f089215c419a43718d8e0dc2244c8f111ea1222222c42f088a128a25cc1c7159e07121e0c8110cf10cee70686b881bf037c5548571153e10e401e8335155502be32780ae861b2ac40e8826081bf037c551830d153e2aa401e85711066220c440854b0eba127211bc49b08fe098206fc0df155505060c6859e81bf37645548141154a186c1868e671976078c05c82990d56342468a85c1154638fc76c857d0b1a0d8c06f8ea706b215c454f8127007a0f0440883351bda19e44a78447088634447148237094a17142e385cd072e347c6938d3d1ab20a0431f8df91c1e19b471b8e4b0bbe178c25c8aa90ae200f419a894f0676160225ccab11e0609843f4897d0972126c4c4876d0ef21eec30e40df8b220c343ae8aa3154a1fd444088830a96037c19d8a9e8c3b0a8449d87a11cbd14d613881890d690c361868aab15522a7c21c803d0ae20cd2186c30d15462ac43f48a9f155200f40a08aa50c36297c55582e30aea1aec3e6870f0da213d424d897d01321eec2b88335129e111c395893f0a6a221432584010a821cf22bacaa9007a1ffc2c0856f889215c419a4531854a0cc223ac475031514561718514861b05042988aa508fe2aac171830c8a632aac5528531153d127e3cc886687530ea4002877b03f908861d4822119c106ae62f8c5d03561a1a049c46b01250c363078aa7040a193c22f854f153e030c42d871106190f06554803d089e15d419a439f8d760f4a186c30d10f1032e3d983c0805b032c01642f583ee062a11dc56f0be210ec13c81b482df05fc0b742298c9e13f452f8ab0844332ec4224179800a04a20a0ca9f02822aac5548439007a15c419a4141955e2a8c0a0817912fa098411487c70eba127c36b41e99a6634d411d878682f305e4554857115560bf44098a9e82f30504557897d154a2aac54f8aa90ae22a8c01e8531066a1c3c17a894f0ffe16020a0caa902822a7c01e84390ae20cd455540c182fe03020b9cab1040a193c0a7414190fe2abc30e8aa9153e00f42c88aab0ae20cd44a781e915522abc5528ab10c3a2a7c01e8aab0b222a8c6848d1f1e0a08a443f8571066a111c714894f1db2221444188810656152c36d8141155e21ec35d822102f9050636b84d1127e221c7538aa915560d8c6f68dd91a9232ec0f180b90d5634546958d411aae0a0431f8df91c1e19b414c85c103b2171c2e683971cce3adc55784d10a8624fc0a081791046049c40886791a22349c69e8d53049a1abc35c839f02e6256a443c9f30756160c375487f8eba1872114caab15522a9454f803d0b221d742b8833b066a27ac4a782288c3b2ac45548aa70c3a193c54f80af1555187654f8ab1154a2aac298caa7155200f42b88335129e160419dc271155200f42b88613110a121419d8337067e153c22687d910f2187429848798312063443c879890fb00d419548779a3e34f42a688770e9d08fe6998d350e9e08fc11d84a88db734cc69a823f04760a920f4c93b0db627aa06cc1e901b10a7614e8ec0815f117c17e80ae82e73b2476589d302e62af243dc9690c0227ca059cdd915522aac6f68363016514c6554803d110a1214555833f0a621e0443cc2af0a4921de34f83a890e309c42e74867954e0f6c1b7485b954e030c1b74855877a27ba425ce531caa211e1fe84051575173e01e85ce826704cc09a4845875205a42c38cde849715c412548359aae0a02419c5811556112419a433b8676121454f4813955200f404e40a98dde0a92020c041015120166748678866b0cd419347f593de2dbc4f541f583ea0eda298c0bf0a611fb605581b713e51f7622485808faf06240584767843a1d9a3d0c783110a1502049c38f01251e26046840707c51d7e1b58ce08a9f0e3c2a7472783e21c12387cab114be1f3427e43d5807a0f520d5c1ab02510cd619a83248ab302742ac83268e03015c032876a8a632aa418085308d9f394c72a8783080a0ff40fb42f986b60be2049c09307c10a6e14d8eca8d830ea46894601933626641e944e7883e062a22bc3a908c90a3e7298e550d52) (q (ReplayFast.packedGroup 6 0x253c19344e18292134c2944147828e1382289c28d050e1652108c2110a26145c33047f999c2337c6998d3504821fe41b54295954a056c14a440f955a17f4166840e901b2a7c13d803d01e5000e12080028ffb2a9c3ae849c899b2aa401a80fd099a070a2bccaaf0af2141c09a4117822e0e9c48d81928ff71f640bd82af0a4b0b042924717955215c408982c906b60c922e7c14d0e2e173a001c74f154a000c437818a8d2b1a543d182c4809f02fc019804e8fef1d4439f47d58fee0fdc3ea88830e7d1fde4bf888113e91f561fb83ab13e5182e321860a8a6f220444185368f9f1d243e5c97d144227ca3e0c9ed03320742015c6b1005619620dac27503691c56553818d073913ce4b884f2886b2ab421a8714841b083430b47b382c21ee2279ca5d09e5079e0f3814b03951eae29d808301e51e46557861108fe1eea381c70303150dbe553879906dd015602a86668a3b29e43d98b590a39162e2c587848ecf1b64406826a8b4f22d44b885a68eaf1d7439546c38e921caa35bc61b0ecd12e60a581e7097113d635b86c309e91d2e55782e30b691ce617187aa8e6716442c288168253203c167832681fb00d437740ef81fa03bc094466582fa1a5c332417195520bfc0b842238446337c05c81e319762c0c67043f385fe0fca38cc0dd0ebd093612686c58d8a1c62027c011009d022e5578aa502b21d2c04586a28147028c55846ab831e1ce22abc2ff0aad0b9651482e4819322d406444fd8932082439944f3956214845b584fc870b13cc5534091870a0242322c7570f21083e1c7820f017601e2189c3130c89146628c8aa682d722dc0b543c18d560f023d9c7fb1561007600e801903f9008e011801f03f91eae30d83e28cbb0a341134543877a1cfa0a8c6bb02a20b3c42b434d95520bf4555402586ae00941a6403b955200ec2a1465b86ca0eb22a1c3610cb11456555851505c60d5a297c59113e514162828ab089ff2a9c32d8542826b2abc2978af909fd04ce55386510cb904b609a8133025a0f72364c47d0ca20c4436444f389e62d5c268473f8e7e27ba3d4c03d15510f362b283d48083216402083cc812301f404847a195521574439417395620e240b943e1802e0044157861307c113e640284ef0781139627284f88e5725a4395409f95522aac04f835b0909137655784dd03151e463e782d0860f062c16483068f172a7c01c812101e90e4e72e83928ef71dec551422583160a9416c82248a57220c0a681610a561ff23c3caa70eba12723bdc64d154e1f1c3ae849c85eb101417a402790b2009a3a0ca5d118e1d023b6c28d016d1d7e39686208de3184c378434f963a0d3a39fcb7313d91cf615f83170a491cee54f84470d611ce63b2872b944227ca1fec94f07fa2aa2394c7ff10d50ee65538271077115d60bd8317009d065624d8817144211fc557404f832a013a241caa704e215d21feca9f04e2120a05bc161044d016e1fe805b016d1c6643685bd19aa20140b646f9940627b2003c919108e247c0034445888a394a373cd1f07290c6e555834f163e0c6a21ec43d153d1b96558831f09f9044e0e486ef0225102e55888c708150f1e17583c68db7159437146c98abe1b8a26ec3dd05b214ba237caa502be11ba03fc07f09b9174e1cb85d28aaf155c1af848483cb18940f243f38e0a0fcc197461995621f1c17941538c32054a363cab10f8e1ae652f850486a301241a8452d95621f1c3fb42b38e02062a119c2330e09066e159819a8a37146c2964071955e183c038460b8c16054a2a1c8210a96150a357cd110f22165a355c45d09de2012051c6131091027e04f80a304490fae05283ea885b117c21645058a0a2dd427e45198a862d1c28c46a59a7a0a02342c49b13d502de01e843901e9026e04d80b68d072ac423f860f063119e60e4873f106d19d632688bb1561111672a8405088911de554830110f909ce16a87b308ed00de3c186cf006e06fa10bc21708c9091e13982468cdb1e0c36786a48803347c12642f588020bd2093c831024d1976553818f0739082e3d78df88123082c0484633921a19d2310c65d0d09001e0038abc8c3b1bbc0c5454f8c26153a1d4c3a90e7104a662f812918b9177e3d487ab1579172e0e982828b8f383c24043fd807a10e4079413998be04e462e42f5880e0ff417a45c5808e01ba2cdce4d1cbd07e666f81f919c115364af86d7127d0ea668f8aa510ee0ea42a645998ebe337a2bac79905d915be66f873b19c10efe1df86950f2d149e07080db0c65127e07080e70e310a5e008800f0f1507660ec8296891317142e3434b83b2171a139c34b04e512063368e368447088c35540b981721aaa140cd590501118e675867888b7188455244218d3621d20ddc1bb154d0d2624d834887db1ffc36443af904e1a0a069c0d3154d0a5614a8aa481d703ac55443758dae20f21b9c3f50c360dcc22f808f05c60fb2072c0e101c90b7e00882de8183123c060423b8c6a08ea122c375090100b60c6802c82c7058c231417998be31740bc8686827f2abc3948245027e0df21cac6f908c50a6e14d8ec881bf0e5406f43a3844e015c11742e594f61f5206fc2e50fb2030205bc0b70dae2aac5548571153e00f406f8335129e10e449f895e85e334f4236416d9a3e05b2126c45b04990a662fa84f6816f2aa455380b70302) (ReplayFast.packedGroup 6 0x97e138826483b320d40ec41cd8c6a07620c2c1d30b79015e02b8d4906961b3c05c886d0b79015e02b81e30172002c6848d150b8212240b2886d078104c60af81cc803b090400e868f04bd0246164848480af2aac0988185052a13e465d861d15622a9465d805710da16f202bc64103de201414382fb06a60bf40a9888504e200f461b86d706a20bec1a982fd110a015c4af8101155a0244060831686a3311c0c880c1062e0aac55681010702257c2a78661056e05543434295883a02e443685bc830b352c1a586e1001617046848d14826332ec43685bd0172002c36e8aab026215940c2829506a22a8a0c2cab10c9a121c0c246dd8c82345c2e0816509111b3e00585c11a12345230ecaa306e9107668b841d02ca122220ec00b1a2e1702098caa3052a04c41a8ccbb06e9079e2b881e682632ac45528295197621b42de80b9001618c45518d09104234542e084891a3e34ac6a08d331a6a107443782410fe61b5c07c87c30f8a1ffc0988101155a0932098c38112c2256c1a8867d02610a5643685bd0172002c6a5834b0b82342468a405780ae0a5415744f990da16f405c800b0c3a21b42de80b900160c040068d49009e333466a84f91a2e17040b284888c3b0d2c2e08d091a2915d6557847d0a1514fe4be87e08a1f1ffc4fb41f18d9e07c40f9884a8827116c20944cf84f609c428c448b8b2214fc4f7443d9666122c075caa9059a03aa21ac9fd099d0e462a1814b0c4d06ee45d8390803f2a7c4af88c71316262435e801f03a21ffc1f681b7104a251401f81bb018610f413886b0803f1f3428780830ce22ab44af88c71316262435e801f003210d449c8885049915864138670878f279429b4395955a0ddc1e342c7858e159430e4299886e0e542b0829887a31dec1e844ab8dba200c558433b867637b425543e5954a081410387fc84f3113c13c87e482a30544556403582f600d42ba408981120f92370c0b910da16f236fc15308591516558861916ea151235acaaf02b214340ed40b18d3602c40bd43ef8ca21afa07fc0ff0e450b5e72989191ca9048637986f50f250476552861107dd015e05a8aa50512081437880970c2611ac16b883b00ae062c023c121008e04720dcc761110606e2132c18f04c919961a9864d0b39198616b8aaa8bf317e45534641999a13bc2d8463582ca20d227ac8d109e918ae36f846485732a9404782b90459015e552808f00ae08b224bc01700222ac424b82b08c2b217c3c6450b955e0b6428581348b9317246f68df887c311ac04b82dd07c10a0e4368282823f18d43208aba811b047c046811c8a7328843ae85388bf31d7424e43a98752165a2d8ccd5100914f629e8aa48b2b1ffc1d5825486172aa418580ea874f2ab41d3894f0f55071e52e861b155e25ac0e34549917e0e242c0454381ea12b4015422b8cce08aa294cab10c9a08140d081a30a92167a293ca79116a2942290c27d05162aea28ec5910269044e07a86b102250db6558860f08fe0db219bc2ff066d13ce6958d4089c302ac37c43e7905e20e455e405780ae01941f342d399be33843d887b715790afe44186e484632aa405d83db05a60afc3344075888e2ab422488bb127d01ae03a806b046112a655286130f71103644282ff0fe9077e40e81de838f116c3098520810b1ea41de840d155101d603a8085038d11ee28e8ab088570ef42b289f2881b132c206435195560a942c783510e0510361de87a9064d0c8e50d89f913e5096e6848400849313cc558415382a60924246848f07b62a7a124c24915621f1c551424982a6126c12d824915462a7c05f80bb0fb218645568aab15520c8c55186d90bc10c8e35a831704990a66437817884bf21bc254874e84ab1d7451089ea82a7054c12a8aab04be0a6455482ff12fa2214510881685332aa414c8535153d0a66554815315560bec1ed8a9e84bf2abc06a8a9e84ab2aac12486d904aa096c12f8153155210ac54f80bb1562221417f83170d6a13843df86dd053210345518aad155e288440b897f06461f1430a86eb0cad0c8e12d824915521b6412a825f02a610ac54f80bb062e1ad417f8751110a2ac4270840d155e1cfc5518aa5077a13dc36e893b0892067c58e817d0a4e201c19186d90b4a1992191c32509a611ec31581610d2e0c8a293c82101f1138615a8aa4885710ac0a9429985322ac2236c8211545103606a8a9e866f1574370431b95520b3419787a10a8509461de855d13e504c63fb8aae81e304c404080f082a72a7c0a98aad049b2aa4223803d0c4505b655685f9081a0f0a0a9c153153d00160b48d0908ca21b41e0816d154611b412682410e9e00140fe415382a615c4554421f8f8a1ffa0efc82d043d054e0a98aa3156222ec36380d5155d054e0a9825f04aa02fc05d8aa903be13dc1ba8aa283bf2aac29a87fa82a72aac05f80bb15520cdc0618aa3155602fc05d8aa90db2054c4af816b02021ffc0cf87fa82a71b6412f825b01862a8c552882109c222fc2d885f10bda2aac12a80bf1552094415780d5033e051c5578153090a0b3c269862b08f605844188a2101f20c8c29387c50d32152c1d587ff0ac6040440b81df07020c6a19bc5350ff5054e55282a5011e08b411a80650e0a054c234833707c51386551825f04b602fc05d8aa909c20dd415a8aa489c32aac27088708a2f))))) (q (q (q (ReplayFast.packedGroup 6 0x69e2e386fb0901068e693846481a70b341984061954e1b5c069405580c20152037c8850892105c49d404983d6012403741a18f3217e2028c69900a105ce1f18b2707d105a655282a502e61c120a8ca1f14f6147a09acde308cd04ce0b484570042166208ac1f30a3504160828aaa81c32aa40c582a501a1026e557850d0135036e22e86411975034621c85248137056427d4089999a076203dc4811bda37d2039c3170c521d2a01fc6d7100100ae00f802b0c9a00fc55686750d8e2a8a01fc02b0c9a2ac401f87c7154500fe015815304ae00fc36b807b00e611b407c407b8b162a7a039caa90a6a2a7a01fca9f062a0932015c01f154600ac1038201040608141878545155a04ca015c6d70056126c00f803f0342068c4be859e807f04545568aa3003e00ac24d81bb0d8e1f4401f807b022a2ab4015849b03761f4400f807315461b1c309815306ea178436987c50f862aa42ae8349074a0eac4bf83ed0b3e253c2d28a9f028e02242a1403f8abe25f4371855309ee026c5548265153d00ae54f802b154601ec08a8aad0dae007c138818f0c321d7424381bb02a609b414682870d2e0b1407080db01ba1f445108aa90aba0244441850f07da24ec01f876f129e044a044caa904de09d417580d10e0a110c32c85a5037101ce3e8855480572a8c03d8115155a186424381bb003e022454f8aad0fa2054c1ba818f0abe09c42a98aa901221ef401e8073029a00ac322844902a21ca2044caa3022a2ab430c86d7090e06ec3098153056a15cc1c6838f0e5e0d0414b8aa300f604545568619090e0ad41c6838f0e5e06ec00f87c50f86152c3e88a210ce62aa42ae85530ffe1ca4151894f153e04d4048859f028e14d40fd81a701110a5e54f829715510bae3f584ec852f121c17f855d066e154c32b809b04cb134c3de4115822a01dc54f4115822a0c3c099c24d153d0456551811506ea2a7c29a8aa881232aa41ad809080f701ec1e88a9e80f701ec0998aad1176007c4be8aa304ca08141304265803e04cc556807b11762a8c4be826507120982132ca9f04e2063c328813302a609b403d8311155a22ec00f86df0d8e10c421d84870bd60992099c133153d08f65548705065505ce0478609047a08b20a1caa906b60b24195413595521c4c19f8296811320c43a284e880f72ac43098172803f2abc1718585011211f409a801f07ba01ec0a1845f004901ee044807b155e0b8c23e81350b0a186c558864d040a15cc25b85028287022403d8aaf05c611f409a801f07ba186c36681610b0a15d435a8aa90aba0a9454f81fb090a050c01c844909862ab41ec871b1176160403a874913ca27844ee86d115460bdc2874143811201ec55782e308fa04d400f83dd0b0a1d2c161807707b61cbc017878481130bfc554407b954e1b5c3ae80d31545018e10283c0803f14cc00f86c9155d007e03d8aaf0b0a018c54f814301122a8c00f8aa905fe15741b488b115520bfc412895f0fd20f1c3878295128624043c682cf107d02260a1807b00c622c4553875d12be022424e4143955e14cc558847d0a52193419b8aa880c72abc30d82e308fa04d42c2874b0b920bac02f806300f622ec26f8a9f06422aa4557858508fa1d2c3bd8143066e0dcc55383790f0d0c8655183c707fa1602175c07b11762aa42ae82ff011e2abc30d847d0b0a0b8c2dc85790e72192c22c8469153e0bac3468369153e2a8c45d8aa9078e0c8449c86d9007a1ac22e4cab10a6614a432682050b3e15cc18a84b70aa514ce553875d10621b5c1c28aa28a072ac4294855289db09d4346852108d213b226fcaa70f0e0de63e38aa286e7068c2104369841e050c397855285d72a9c3c380898dae1d1a03dcaaf155a0dcc23e861b05c61ad400c82eb058616143a5807b02f60c3c2af80eb153d01ee047864b155a003403d837901120da422484df127e153436c8aa7040614ca26fc8c71562137c28145538c9a121c2a945c195560d7422c83568b7f081c10282f3154516f64a784390b01117622e880508c6207c1414597954e1d7406943bb87760c1a232cd0908ca347c22b45658ae219e22abc6030c1a1c12056c1930ca602b2298c2a50a4b00e432c43f983de20121e6c1ef08ad04d65578585026901ce1e680730ed107b631283f907fe07b2139c3810795014602887928127183c17180928413242c2ef8272823b082408e41278eb6049a271c0b902c9137e31c8aa485f30b2417c44d189c62c4c26f413182622aba238c4a908e20a343ae84d083a7074c4028463103e172a0ecc18519aa118c3208cbb0b9507362df81cc8017002c05c85c102ca07620c8c18503211206708848089f31ebc2e444f58f5e37ea245c63f0b910a0669f828088cb34fc2cb42238446345a05cc0b91a2d002e05c800a82d305a4232448982d2344a22ec86d08b9107643685bc83a7074c22e402b805603d21f9c3f31551096e362825a81631e640584015802a1cf208bc1171559104e18b87fa88031b14200440f81ce1c621f7c61308250f4618883ee87830f4408a43538da213d21a8ca5f081d0bee17d852480eb10e403a420d891e08321a5c2070ecd013e180804e858f2214245429590a62ac207fc557155103a607480fe84cb1554290401d99aa0074402405780ae3762054c799015107362e081cc80531ac401482c70a61) (ReplayFast.packedGroup 6 0xbcc2df85110dfe0d2c22d80bb018a04045548449007a079c16d83a30572056c13b42db955215c415285510cb20b2418b86250292072a165c56100a509de16e83da84eb2aac55682a284df013c558877d04de25f41798aab155a0a8a137caa502622aaa132c317064d08ee29a830884731fc4212421592e21be2109c651102d077616d82ca83ab0754558400994ee00220eac8c70529071655888c712fa11ea0dac6bd100106c61328246830714d4209416f841e062a0b4c5f10369013e0278aa881831b44109404f80222a940608aa71556013c143841301760ee20afca030d85055609680f4823f3b6423040bd955214d4554803d017903b611c80ec817b15c405e410f86422aa200ecd1f09c60074279405582021b4402a40df821e1042064c6d50bfd02f655486d901760f6c49f83170582145a04ec35d08860cc202ac3f709c1014e41281d0809325344148522806b297c4be88270a4d009e50183bd004d004600883370dae257c0b58aa9006a040444088830ffe08542a580490756014c19b801112be1b5c01a81011102220c2a5816b042a1ffc0248aa50c5e0eac0cf88b1061a2aac55485af0362013c0b4841280a715c401e84cf0c4e05340f64049866e00444af86d7006a040444088830a9622c40b5830d042a22142a6894f15562aa455782370b1e012419b80350022257c36b81011102220c2a585e0809315c401e84cf064e189c2618493154900d619b801115521b5c21c8aa50ae200f40828053067603241a680c104760154256865915560d7c189826f06ba05ec31c808701c205540248aa500222aa42b88439007a014c19d834d095a18c4555826f020a0c4c31c8055018205ec04380e102aa1b5c01a828d056d0126173804904ee09d42ab828d01be08bc11c811e80a70cdc0088aa9020a00f42b88aa5087222c4557823702be02741a482070f8e05bc55880bd0c220d34029857f102612b431284d3097a07141d88501030607740ea43498eba02745548105007a15c42678627029202f4173409d954a2abc0af8337002222c411b8aa9007a15c40b586d7013a081c3e387c315621ffc1a686110ab215fc1a484bd07be0ec204ec75110420cdc0088aa9020a00f42b88aa5087205ac458809d0b42133c31881e7061a065c2a1842909b50d2636b82270cba0a1c01a43418ae20eea19dcab10f8e102a19bcaad15560a8a0f7c1ef0b610c8601c8361064903de0f780f6862b17bc18583591d6d0c0e755830286233354231430b8ef217a2181c7791d850b867268e6085af392c2ec42b59c96398213ccf030be5099678185b684673c142f9421f9e0a16da106c61502f901a628684d100d21a8a104c9070411027604e8aa683cf06040f341eb83d62ab2105c47d066d07b6071840e82ff18ec0bf405f80be2a9a08ac5690229047608e8aa483cb1f341a941df83120832027c00d009d075e1058aaa8323117424440f78322201204ec8210ea2146202acaa90182027405e405380aa19ac07b80530ccd07561ef82e10c7211ba0e7c3970bad034e2b880d283631d8c36b867109fd037e06f8ab0830f2aa4166830a82ff156c2fd844b0369004602f8011154a00ac555406b9a121aba008c06b15560044558817f14421b5c2f087c30f8a1f542ca8777037105fe55284f10dae17840ca87c3043d05a60ce82b710561ffa076c2330549018617186b680bf1d74030401181da0604552806b1562081455581530c262aa40088571012a0e3c2c9876b029e017c321863703da0f5454f40ed8dae165a024caa90ae2024425c803d00920a9435380ed0cb104ee20d82d70275051624c81448277177c1cd41058606027206cc08f07ea1daa035c06b153e2aac1514049854a01240c5409d807a15c4160809c80d72a7c03582b5155a2a944be87c70c3218c42fc406b954a2aac15a86d7155a2aa44be86190f8e2a7c01e81cf070204041f2806b030e05fc13281830a26133c410831480d70ad44be8aad0c322aac55286d7039e0e041f28aa9153e01d42348459062200f43e38a5f03b229d41f7875d0a26133c08281df036210d42b8806b01b20ca409d869102d2023c13c86670baa1c020e7ca9f06222a9415a86d7155a2aa401e897d0c321f1c52f83ef10621d742f085390a8e18b41f28513038607540e781d7083e079218ac5710826189c0ce852b056d0c4615a897d110a095215acaad153e2a9455584f109361f1c30c85d10bb60ad42fc430f955e11fc24a42f79a4e122417b86c083cf09c401e81e685cf2a7c5548439007a0d341c841df91760b9c49f41058f8e077a074c19d0ffd006e69a80e91a65006600c801b02090b9e52f81d914de0b9a010c45700421bf2078c0f1153d0a165558381069e0a120b1cc4702c50bde011817885d71bf40d142b582a6187a151caa9007a111c166824d163a15420f2c3a303c9037e06f814e852f0cec719428199aa0fe213ac181030e0e120d1cd1f0345034655482fd06c20342137c31301bd09b640589ea806b1d441c2401792fe152a00ac377002e123400a40118182104c008803484af1b0468f8d2704ae0a020f5c2cd0bea216203ecaad088e01f40f5420b8416069a03dcde100f5068e36081a284cb061c0c0851882632abc30d813080f713d403d42579a12115a0f9c48f10b907ae55682cd0bea0f120ecc8bb14a1)) (q (ReplayFast.packedGroup 6 0x2aac1b180a5009a311c68f8aad007a15c400d88850286376435685a91c8e0b84150811f0e6e0e4c7298e550b5624740598003035610dc37e8d090665006e5588aa915560bec55283150c6e190c01e8d4b0022333461b81ef01b6059441a8e291bda075c1b180a5009a311c20e800b09f238fc68f8aad03ce006c61b8011155202940268c471a9633340f780db02ca20d47148ded03ae2ac455582fb154a0c54321863703ce00f41b1841d0016184c71f8205155a01240ca827913de05543b8819d075a120c3cc8161051a185c3cb83170caa05ea00dc535003628844f5897f130205f41b18ab10c263a9c7148aad032e1b541578413066202546ec871f0d5a3adc182417d820e05f42c0819d08921e640e6c0f50d621c5a00dccbb1c7e3a9c7148aad15622abc75c879106b206bc7298e55085e1d4c20281f9003634240e642799d4e38a45568a21143628941da8aaf1d72141c1ac8445035d05564f589ef0ee21ddc1d681b902c2046c1d58729155e1a8c224815483cf2aa42b8803d1d4e399c71f8e291a96004406d841d001633340f78165106a13e416b85e3014a1d243b28cbb0dde19b468486811bb203bc1508135060503be68f80ef154a33340f38298809b352c06d841d001633340f78165106a13e45588aa50c2638fc75382051c5212a414480970a7a08b41768067155637b4026836303ae2abc75b82790b521ab46ec40e5955a22c444080e5109e23c41d342b19562183c23f82f70d0508ce35884cc843f02d414483e1090507861588497031a219a0d7ce670b9a075c0d741cd8b96078c2d88223039a059441a84f91c7e38a45568e6708ae10dc1a485c705ae178c2f38233048e087c1a6811905421a0415a8e531caa1d54723891d035616a461b81e0835f0b5c34081ae862b2ac4102861306de0e3c0a743058b5209e2159ce67039e166c0d741a9851202d42358097008e0bec23f820504e200b4100857109060bb41578087035211d213cce471c522ab473382d705c2178c150815b02321cdc2f78e531caa1aa4119892104f2091a110c0b5005a0882147cea706b238fc7148e6703ae1ab416b8019035f178c18a40199c7e38a45568681056a006414740a59562121c05240a181420aca01cc03906c21712097c55d030e09341828664814b063c5548aab05fe2ac4326855d0aaa154c2c48aa5040a1b4c27b82690be209f429086ed0efe116424283290e2600e42cf814703f6029409781ae86a7077c0a4816103961e9c3cd42f78fea13041da41918f7613720bcc57715610576413874280470b6c0c880230d2605e2099c15d02f503be66685cb0c5603bc09941d383a61a4c2b54139955e1a1c09c857d0a15055e1578156842f311c10b41d3988e074c17b434b956222ec35c42e5811e1ce215fca210e922ac41bf8a5d14061cd428787cd057d0a9e53a83a084df2ac441386e4819f3424551873704de033a0f7c1ef04450a061408222853b0d2c14e835282b70a840ad429192ba0b92136c2cd0ae209b2074c68501d21f62136c4cb0c45005e00b826c82b70a440ad422f8fb20c5c15387e281db03b411743158bce0a8418a434f854206c218ac11904660d3410f8246861325f446788d112661e520adc15b06290a5e1848ab0826b04d414b43159d4e047a17dc48d071a0bea16ec2dd0b510c2e150811e82af2ac42df81568363046418581b0819f38fc39b83931ca639543aa85ab123a000c06743039c8e1cdc08fc303062a08cc08f824684f30d9c1a741b184f20d340d8435b93e627bc44183aa823f087c1a6811f06b23adc350435788a22d0c275427f8b1a09fa173c8310a96195a13fc28b0c1503de555857d06be0d5a05cc41d01ee02e40b28d1f04fe0b9c12b87f90d490d4e766835286ab242c483878f0bed0d4e2f7811f06760cdc123415b853a17bc1198247043e056c1a6434f869a087a0f0c4010dce378c0f040bd818602f2143ca21050e2aba0f7c41d03de036a140c089030a0a0208fced3023d0d36768811e86973ab475e43499bc613d219dced9071508ce76c823284f33b6413c43379db20d5216bc39705ad06460c884a485b71b0425240cf819e2aaa034c069155d07ee16d81fa863b193418e427784ee2ac200ec01d15490cce1e6862a840308043eb400992c60022024ca07009104160828aa88663193c080432f805a15c40f9817a864b0b342fa857103e600b41534321955e139428a431d89220bca189c093005a104a026c0971556013423580650e7101365558865012611ac152804d055d07fe3c4841083f3337c67081f903fd0c3615280d2808301040694129825214ea010cd1f154a07a40c58021086d0c26461870e81ef03dc06d42f385fe1b6a12dc0050d3e096a173c1911a4d0b760d186ac84c71d641314225833a0eba0f3c7f9086d01861128aaa8033391c00c85a8809b0c5c026401380c2004c0f3406188be0e1c03042db9552157417f82c906b60cba143c591102a198a026c04d063909de52a87d284eb01bc192421b8eca27aa09dc3c90276086a137c6a90eaa07f20f3c3870161077650183328303280c3a489f282b70d641e74131955a10cc2118429004d036e20e80da818b07740c5404f84460592008caa5009e2ac4555801112fa04c2008c26f009e2ac413a88bb14be2aac0088aa7154a0a1c13881810a6e) (q (ReplayFast.packedGroup 6 0x3e44af816b0f8603243d24047851211ac04b853d016e011c02884e68083113c2b6863702d100e60c483528007000c1518aaa802b043c183400f8ae200f413885350bea0b342238377002a01f43cc831703921bbc020400b802a0f6c2b8803d04e2111c39d82ab03060c5c3cc80fd0619000e008800b01b6347c6a58ccd009a02940088003155a2ac4005800f186e036c6a584ef0346333401c8c470dfa317462f8707154a347c09b823f10c2342433b404d99760a0c1d48d090ced00e6552801102be2abc3088a030e922aa401e82711556036c1028d1f1a9602d4144806705da06940d6803912be22c4064849b12e625d40458055019a0a94442804c80731be42298885013e00e44308d090ced01362248328801f352c0088ccd1562003c62380890016347c0268cbb0b960ea46848676809b2ac40078c47009a18dc5588aa515560294008800302be2abc13f80890016352c27781a31552333423f8791001a30dc37e400d955e0b8c006404d8022352c052800300162aac0af8c47011213bc0d18aa9007a2a94666804d186e1bf2026caaf05c62ac41028c5d08fe07843888189028a13f440c85b501ae1a1c0de80a70669003662e81390d0e04b41ff82f880172ab403684af1c52352c5548011199a107406d81ef1bb20594005883509f201ec0e78aab1bda0d8c35685a90b3600440528aad00062aac458895f01922aa401e8271095e29ac5588aa5040a347c7148d4b1cce15c40068571155a257c01e8271116228840af896909422aac05e811f0e560c8c4ff899b074e2434483890b12120f9c0a8814906a900365578eb90c2211fc100879102b61cdc2d680b3009a0bec31b83db01562abc1008ab108fe18442b88aad1162257c064803d04e208143a48a0315561e4417d82e307b6039402a88850a86112422180cd01c625d43f6852f076a16e428384c10a42028c00684828157039465d811f02c625d405580cd033a112418b854282c7058c1da84c70982092c0514163986e2ab44588a6b199a10344f980910a86266c3438449074e18043198909057a15bc0b1414f8ffe03340ce84490f3208cc0bd41498cfe0efc0c9411f8a6a1d943ac81b710e203340ce84d908920992036caa90ae200f45588aa5155a000c5358205014a2aac17d806d1c7e38a46a5801115620294001800f188e0614044800b199a0a040b2883509f22ab45528613155200f42b88ded03ae0b5c55583631cce1d24024815f029e2abc75c87910c8618dc23f82e31bb21ab42d48e4705c2056c39b8e531caa1aa43a982a50f3e001c20683ad0656058426281da80db14d40368aaf0f2211fc0a48765023d052608f818d0f320abc051820f056213541528885065501360a78535009901b65588aa50a6a013431b864305f615c401e82710c2608145108969023e1d940c68149049e1e64355840d055e108410780951336020c116876b084e01b417a82a5037e1364242411f956214d402686370c860bec1ed8571007a09c410281c10dde09ac26c84d7096a09f40518301089a11dc11e833d06720a94047840302e5001e50d8a25076a141c003400f816a028455540039a3e352c0088ccd001e32ec0f182830622000c1d48d090ced000e7538e67155a000c2578e291a96003c65d81e30022333405282830622002c1118165106a13e46f681d7039e178c5548aab06c630dc4af857111622ac406480bd1bb21ab42d4859b03be0a8408f87370b5a02cc17d81a9154a184c5108271040a0a2423580970a7a0bb424180470eca067410783ab031606544f541a9988e34240774195910a024201cc86f03d20aec01c4067848201aa007c0a5002213bc556800311622ac45528d1f1a962aa4666800f12be30dc06d80c903462aac03382fb154a184c10280b5051214f40d48483155e28840ca4067988e1bf462f8c5d0e0e04dc11f88611a1219da010c26900ce089a007caa515622aa40088271001e02ec05f8aab05f6006c209400f9d4e399c5568003095e38a46a580a5083a004406d800b199a07bc0b2883509f2257c5548aa51bb201ec0e785e3116203245588271155637b41b182fb0d5a16a42cd82a1023e1cdc2d680b3001e2ac417d8aa50c263a9c1028289012e14f423584830352011c1078eb705360aca007c1df14420654007817b155215c401e82710022352c006818d060200bc241878102860a3434c8d09154a07a421b8c47186e1d242778d1f199a085c010879102960b142c381ca83bf2abc75c8359056506560ce874907560d6c40b87710ffe1cb41d6414f84e22ac43098205029e01341c7838d001f003c00d40039a96000c0f3827115522ac40088aa515560bec0ef80bb0329077e55880111a962a940018aab09de347c66680a1188e02240d181df186e1bf20f3ccbb1a3e004466680db05060ea46848676809b2ac43098205029e0e3402641df98be31743838137047e21846848676832b02fc00d83da82fb391c75382d705c2178c18540a1954a184c1028289012e14f4235821f045a011c1c780a082932a94102824f056e1e62026c3db0629000e1388011154a2aa400180bf01762ac455582fb0826060c00dc749007a15c43cc80b10292077c55781cb02c228843d383ac80073a9c7338e3f1c52352c0088c3701b610740058ccd03de059441a84f91bda075c16b85e31552) (ReplayFast.packedGroup 6 0x1ab40e785a90bc6166c1a7402995560a8a012c35101021d3200cc1c305fe00a407a401786fe0c7c282400b89b21502002cd1f186e036c66681a30dfa317c62e865f0e0e08fc035400380060db400240039552000c0028aaf0032005c5588aab0a6a002a00bc017154a065c03b817880332ac4002806315490016002802513be2aa4001802f01ba1b5c07380e30f860e6413d819f0b222aac00c8aa5156211fc154806d0b9e1882012caa9155a000c00c8ab1005e1b5c073803d01c61f0c1cc827b000a16440a98047154a04041c0895f15560b8c2a7804d004a184423f879109ba0c8435884490a9100be0028591155a000c5548aab008e0064552803300aa22143ff819d0b06026417185c105c62ac413f827102a61844102804108fe1e4429a830f0b72141c0c1852100da04b401782ad01f6017426e405595522ab40018aab00322ac401981530dae011c552803d04e21e4429a8066809b0c04039403380220014512859100062ab4555815310621b5c0238aa515620064308875d155201242f087c50ffe11fc080838112be256c13f82e30cc601c43a582850a9e058434c83170f3a0c841ec85c101ee0d941578549054a06cc01984490d1a1ac2002c011199a0134623800300aa037436b80e705ce32ec61b8aa9155a2aac00c8ab1063a00f407187c3073209ec0cf8ded00ae0d8c2e68153008e3ae43ae8aa51c52399c020847f0f2215c404688850a8637640a184490d0e014471f827f00da0f54336837b0ba602e443485c70d02056c39b8e470b521ab468f8004811b2ac423f831d007a067c41886d7020227ac1c0895f02361e4c17182fb00da1a642a783170f0101565548aad00062aac00c8ab100aa0c7401e8271197601346238ded00ae0d8c2e68153002220c436b80471d722a94308875d199a11fc3c885350ae2019c442888311021ffc6ec8143020e066c2a5819d0b06043434380f90306026468f82e300da1bdc61b85430062096c1bd80b908921a6414783d7127e04ac13940678ae204041c0895f05c60bec2a780b1062e065c08387dd0a85015600186d70bc21f143ff8ab1155a000c5558aa500321b5c13f80110eba11fc2f087c51552054c3088041005609c401e8154809b000c5568aab0dae011c5528ab100322aa402a80dd01c6039c0cf87c305ce0e64026827b007a221455581530f2215c42a1844900a20c4a02acaad00062aac36b8aa5156200643088011040a2aa402a86d70eba17843e287ff02021ecc0904055805a013444188810ffe066c2a5819d07c204cc238405191621532026c02d0202257c0498182808f006400880030eba2ab45548a21008e01440a988b105221b5c026854d12be05ac02a8b57103a208c224810106b616541d5880d110a0ef4396837d007a020c1d687df041204a2028c019156211fc0088003008e00645108055002e2a945568aa90a6a01b4438814d00a222e445e81070a960eac3af405195622a9400c8aad00062aac13f8011008e288402a80171552010429a806d0ae20f540f8837b007a09c437782e31a3e0bec3ae80510512025c432802d023a0aba028cc47197637b402b83630b9a20c436b80d51c7e38a47338ccd00a23764048808d0d0e22042a5881b103a30dc2a180b9000a112403d86ad127e16a41c0896112b6391c2a787370f0205f434c8a6b0eae266c39287e7022d005e36b8a210bc20b9c440801680ab1f844d58126808f00645528ab1040a19341748aa9092e0e3c397820b155500665568019117a019a00ccab1154a184c001875d008e20c400c8aaf14421a14440849b0fc2152c36b8aa9155a01545558153110a10ac01e8271040a1234048806701c606742c180e903420264125844d0086044c37784b10d32062c22484770456019449f83390c95019e55480550a6a00440018047106200645578a210eba1a14440849b0fc2152c4428271154a2ab455887ff087e07b434c85cf089a09740ab40478032121c5584019955200f41388011155e2884001875d155a019c0a980470dae20c400c88b1009a15344af816b16ae112408080c906b6221444087ff13b20ef41938109027e07b416782d50fbe0e9a00cc011199a019c0238c470502022400c84ab15622a94309805504e22aa401e8003155a08140dd825d155e28843ae88bd06b60ef40e08d0902ca190c31b83d503e20dec12983191c7e32ec2e58aab06c637b475b8e2900ae14d42f684bf09ae134c68f8ec91d4e19dc04e8a21110a0c5c12a8095075602dc093409d813a07e40fb825708ae08fc17881ae80332ab40018067008e1b5c6ec8e3f002220c46238aa9154a2abc02a8ded00ae2aac1b185cd02a600f41388cbb14423adc3ae8e291cce333429a85711a3e0144048806d0dde0724343837b011a220c440854b1036208c61b81130172096c2248869034e1ab449f82d7003216a44b0815b1c8e04ec39b408d92761124089406d9562081412e814080a315c429a8153007a09c45588205163a0c0403780510b3e09740894051807a15c404882c904e9011e5528289000600445548ab1155a2abc555815314421d74102861308d6025c05b86d7106204840288101011a2214023406780062a940158aaa80ab000c4108011155e28843ae80550dae03e43e187c506b616540dc86970ede214202acaa5155600ac001404d8dae)))) (q (q (ReplayFast.packedGroup 6 0x178c2f3847f0c1e1eec277801900661a041508119069a0cdc123833b1d9a1a8439b8e470b521ab41388004808f0b3c1cf40338d5214c43c14015888e0052013c003104e2aac55782e30002183c3a4847f1552010400c897114061c840c084530cc60ed403885b90b82058428384bb098a181424280c1054a0264552827f0a420fec33d4007954a00440018019003a008445d8ded0b0230dc3a482151d4e2aa42de8dd915562abc000860f1c7e13bc1ac847f00823334623828101120d8c75c8d4b00ae399c3dd827f001a1bf416d88350916005471488690b8e0b5c2f185e71bb213bc6238089199a0a0461b86fd05b620d46f688690b8e1d2410a8ea70092297c3078e3f06b211fc0d1802f0d5a0a842d481191c8e0d3419b824706763b3435087371ca639543a988d9000e1e7c38e881713de0eb4520813d0eea1fba00acaaf08fe183c3dd85f5059a0ddc03b80d9054a005406283bd00660cb2010caaf0002183c3a4847f155600640018aa9155a111c2fa82cd06ee00844428027065a0e54034807112e214ba010caa900022aac3a48019000608545528aad059a17d4557847f0c1e01a41ca837700fa111c196802100670b1c026401d95562abc00080031552209400e80330db220044428881002e209c1ed86710f5900ce0018001003a2abc52f8aab104a11fc01988851102209c33887ff03a2067c55282ef03b2210c0b084a70006297c4638749155e0004554804115560b8c143827f11ea0944096804700ee03ac117404784e200f4239812880672aa40018001003a2abc555882512be231c02085bd033207445528733004a09c41f84025955e0c3c13f812c803b00745548aab00061d2400c882512be2abc0008aad088e17d416680210f8222141968395155e11fc307806880432ab416685f5088e11fc1de810f00fe0e5200ec003104a257c5548019118e1d240008aaf08fe0104555897114ba280c39086f908a62a94442888107ca18443dd88270216007c2d186050d7a19c41b88075155a00741668ae7007a0cb407884dc803f2a945578161094e142428384bb098a12141b0835d0a4211e200ecaaf08fe2a9430887bb07ca22140208aad088e17d4166832d09ba07ac040816d0baa0f0c337806500b21024156828b0acd00665558aaf00020c745544017871a0b0416f4009909a0212000c0090006352c554805700222aac1b18017054638a40008ded0b9a00cc5548aab06c6000c02b802111761fa40008ded0b9a00244be8aaf05c625c47538eb9093600446a58017054638a42b8803d1bb2297c71f8e67199a006444287ff0122218c35d8129154a1ad4343801f188e02240128c370df900660088e670006352c0048e3f15522aac1b18017004222ec6ec80010936015c1518e291bda17344be8aaf1d7225c475382e3186e036c0128ccd03de10742de803d04e22a9400e861b0d6a080441a88690b8e0b5c2f1801905421a047298e550d521d543c1891d054a06ac2bd86fd07b61e2c6234033997637b44b88ea712fa37647338ccd01b60a0c71f804f106a21a42e382d7005e178c1508018803f0b8c23581fe80032aac00180211176004455480571a96002400b82a31c5200f41388dd914be0d8c71f8e67199a0a5c29b84150a2237b42de845b0b9a036c027883510d2171c16b8033000622ec29b8581129a297c552851108b62aa42de8415052e00f413887e91cce1d2440b86f913fa1dcc3ba87770b2228845128ea707da2abc2f1800105c6080400f83db01360a843448681094608e43a94033997614d414180291d4e178c01782a1003228843ca89eb00021d941ed81cc805f38fc34082b50d521d5472381fd05b900a604284b3098a13641da83470eca1fd2012c359199a088c27782db106a21a42e382d70bc606c415082b51c8e16a40d186ac80432aac55682a2803f1d2440b86f914423a9c00ccaaf1d720d640d8401795522aac001801105fe157400b88bb078e160404885bd129a251c138803d031e19a43e482cf008e00cc552801f078e00bc39a87770371005e554855d15562ab422382c300322aa455682cd088e157455580030052008444089e5104e2a94554855d030e111c17f800300ee007c21e8841057e005c121802480432a943a48aab155a0b0c0bf8aa9059a111c2ae82ff000601dc00f872f12fa0dfc18d80ff030e05c421e835d0f0a1a6c0dc8147063e07ec14a808102da023c22d8521045a008411a864707e5006629a87bd04e200f40c783db02960062023c53507b6044a019c97d003e2a92017c749078e22ec3f48a5f0a2209bc5528563003e26b44d882a704ee196a014c1b902e100260148aad00062094004898905950026001802904e22aa401e80471d4e00440198dd900ae352c5568ccd186e036c0278835091600244af882515560d8c0e28aaf06b22a9446387e9095e38a475c81d5052e16fc29b841514e21ca42de880902ea251c07a82d300aa27f43b8867d005e0f9c3848219188e040c3ed402f999a036c0278835001227f4017870b05d50156027883506c612bc65d8283034600ba023c95f104a231c55687e914be09244b8870d104e14dc24f884f101223bc1d3403395562aa42b8803d04e2000c0148aad154a231c3f481c5078e2abc23e82ff118e20944af85bd1012186c3dd8542805f399c6ec8ded00f6) (ReplayFast.packedGroup 6 0x28843a4837f0ffe067435d81e501821e640948099001224743b585d50bba219c05f801a8017002c0db819d0d76030404c801480172a9455582fb0a6a0f6c0068885049a2ab445d897d14a2116c2b8809107ca00f451087cb001606741c78079012a164c3ff876b01061cb41688129075a0534490836b076d002e17d853507b62a942b8827103061e6424180fd0062010c2ee828d03161a64380808f0455001e554803d04e20014510800312fa000400388bb001614d455582fb07b616f407a86b10e2e1d940c789ea801b193412f400b8002000c0028aa5040a2aa42b8803d04e20044510897d0e92205c326818f04be09a405d80bf051a2aac01c8412800f001c5548571000600140008aad0bea0b340f9800b001e2aaa005ca2112fa205c2238231025d002635984e9075a0a342204007800a000c0008aa914ba098c555800b00120034442888311021ffc18f8827033a2a940e380070d76030404c80158306063401e82710ae20a8c0c180910dde04a405f8031008617740c584070ed5001e55480011556002c003400d84e22aac001800504c625f4000800d0fc2105418f8aa50b02184c2248028801b2a940058aa900021934555825f017602fc0c140099556000c002826312fa00045548741040e1f343ff800d0fc210543ca820d09420b3c004400d8c9a167436c880080170044001800504c62974510897d00021d240af872114060774287888311020f940ae8aa508b60d5c0f283c1155a030405680990f461a543b683ac800b000400280b5155602840028aa9155600b413880030016111c55688bb14be112456880b5155e000400683bd002a11fc00e8885110622041f289d9002e02444138843154a022c00c8166803b000c554800b088e2ab445d85bc802b00341de8003001611240028aa9155609c42238aad11762b4405a8aaf00022a94102861102ce17440458015110a2ab404882bd0c0100562238aad117616f2006caa5155600344428aa9002a15c4048800300022abc00b847f07ca22044418005005a09c40058447155a22ec52f844915a202d430881670f76006605885d50b760aec15e819d010e203c1d78341121a0eca00ac003001a00040028271016a00644b88aa505120bb43b2852f155e2aac0028aa90016111c556800300020f944b880b504e22a9414482ed110622044138a5f1086059c2e8808b003a2a941448003110622044138a5f1086221455481ad013e005200ec1890eca169c44288bb15a2113c2b88017003e168c0a7400d9552000c0058447155a22ec2de400b801a0ef400280b515562abc0008003155209c401e801d110a220c44083e513b2209c005801d155200f400683bd110a000c4418881104e12b44ec800115560f941388005016a2abc52e8843154a059c2e8808b0d15002e005847f0a86297c421808a803b2aa401e8271000a02d45558aaf0002000c00e8aa9007a09c400280b515560064557800100062a9410286110512059c17686430c6e17443c580f50d621d94045821103161fd416c851c803b010423f878b01ea1ac40918125068216ec2d985ed0b86099c264829309ba1a44382811480172ab41c185f50015005644286710ffe0bbc0b083a301be089a006caa500022aac001800d07ca221400280b5155e2aa401681670baa16ec2e8801d000a02d4000828904e20bb43b2800302ce1744554803d155e1844555800d07ca221400c89710a5e022c00a401d802e00ec0588087068100563c586b100c1003600280b515560064557800100062aa420a849b12e2005404982fb04e200f4110878b0d62003200ac003003210544c58989036900362dd834080172ab4166832f064a01f2002caa51556001400180111552000400c8007054638a46ec8ccd188e32ec2e58571007a09c429a8aaf08fe0104140808906c63ae46a580571cce18443dd800b000a000c554800100322aac00388bb12be02f441282a314be15c401e82710a6a010417d800d110a22040a788271316076447a83a702520b3c041847306561084012833f0d95003600388bb12be02f401e8271008216f40cc80f50d62014c01287170b22086a005ce3f05f609fc006801d110622046f685cd186e008c41a88690b8e0b5c0108363054638a46ec8ded199a311c1408cbb0b96022461b8023106a21a42e38571110a38fc00a8783001600da00ac6810542115400a40219d4e178c01088270cda1d4c11281a080431a041508014803b0bec1ed8aaf05c611fc30887bb117601042de854301ea0c5c01283450a9d005661b8ded1c7e37646668c471976172c1ac80891a3e00740e980b3075216ac09a829f1c8e005414e401d988e342407740159976033a003c00f15590016552800115562aa417d8aaf000a02ec05f80b0800b2aa40018001155600443a4801d004222ec0038885110622041f28027002a38a4557847f04fe010430787bb001a3a9c1b180571bda17346ec8a5f1c7e13bc1ac8c470112006475c8d4b1cce3334027883510d2171c16b85e30bce00142248571186e1bf40d1802f0d5a0a842d481191c8e0d3419b824706763b3435087370f061d4c2a08047075d001675c8aaf06b200740108007110a220c440800115560f940138ea71cce2aa40088749002a38a41b180571bda173471f8dd91a96311c0448ccd009e20d443485c705ae)) (q (ReplayFast.packedGroup 5 0xf5439883290dde031c13e83ea800f0004002864f1562000c4be86510a7e2aa45108aad059a001c1bf87cf042604c444085fd04dd001e03b8aa904760932001c001000a193c558800b1176000c5558aaf04e200045548439018600f40028aa5001a080c3588aa9007a10e417e86590ae22a9413886490c7a001c004814b0c0e1c9c0df4009954a0a940ac86ef049e03b2001caa500160014000864f155609c40618aaf00060b8c30d800f09361ad4004400f955e186c0008aab08be0b8c554803d08720bf432c835f0ae200143278ab10016297c13880c30d120a8c09486490c7a08a4088820711ea004c0c6844d0e620cfc13e809b108e0b94003400d955215c40008105007a09c421c80c304761e64256811280172ab41518aaa80132aa402d8006800b00040028aab015e2aa2003caa9087200f417e8258800b2aac00080c31562001444286bf155a22ec52f8271155210e401e868912520f4c1678571102500165528aa9007a000421c8ab1155609c406180070eba0024401826d155a098429686c70936116c55782f30d620012003c001073a1c540c4821d000d0026555800115520bf421c86de800f00040618aab15520bf421c842c800b1eec55482fd01a20644070859110aa0242001cab10f8e17842f2826080032aa4005803d04e200440048001000a000c0038aad0f8e0d2c4be8255110a14e43ae87cb0fc22aac510809105f60034554800300021f1c0028007155a0d2c55582fb1176297c4be8011001214e412a88850122002c29a8831007a09c40a98a210eba067435d81e50f321e042b281130d320dec22487e70f6900362ca86450e5a05342e783ad03ea068420c816e80170004001837480130004552802b1555001e55582a2800b001c0008005001211240284009954a0004555815304e22aa401e80050ae22abc00188bb046e186c3dd803f110a150a003c003000a297c55780010f8e22ec34e8aab05c60a8c554801106ea14d42b882370dae03e44118153007a09c455287bb000e113c22185bd00ea01bc1c0814301ee002400b854f07ca02c43cc80310086062c04782b902e6100c2904009870220c43ae87e904c214b44ef87ff02ee160c35d80990dd2203c32587970256032c1e5400781e6150c442831702020114025871e800b2aa4556844700022aac01e8271155e0014001800106e9001629a857102a61cec1558317048a02a4069400180062aa40088001000a25f40038885110622041268aab104e2ab452f88bb006a294422d800b155200040038aab1102220c0018005110a0934556803505f6209c45d897d14be294422d8aa507ca15c401e82710022) (q (ReplayFast.packedGroup 2 0x143278ab1000625f4510865115560bf400585370d0a084c2b887650011002e55582a31559002640984b110e1001e00080050846000400380d11555001e0008aa9087200143278ab1000625f451086490c7a194455582fd08be0714184829508b6001c29b86190b7e0d0c10989eb077a1d944098271007a) (ReplayFast.packedGroup 0 0x54f8aa300be2a9455480070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008005000004080009000000000000020008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008005000004080009000000000000020008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008005000004080009000000000000020008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 156, 159, 175, 182, 204, 206, 219, 235, 250] 0x400080008005000004080009000000000000020008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j7.mp hpred)
