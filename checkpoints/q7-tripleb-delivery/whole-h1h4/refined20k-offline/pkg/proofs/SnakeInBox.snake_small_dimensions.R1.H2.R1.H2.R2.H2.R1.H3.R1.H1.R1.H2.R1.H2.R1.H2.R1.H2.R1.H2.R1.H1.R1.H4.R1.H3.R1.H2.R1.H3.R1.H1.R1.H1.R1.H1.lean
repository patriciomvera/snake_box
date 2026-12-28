import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a804)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x102a03) (leaf 0x123816)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b899)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x128649276))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2023045c8b1) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xdfdb824c)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x5a034)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xbcd722e2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcbd9031e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844e899) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1a233c668cb)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023c460881)) (.fork (leaf 0x17e2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11e635468))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xb7d68236)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1422744a88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x10e1b9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xc7d8830e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x14227c4e891) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1a631c61883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe25bd24e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 27 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xc0d7a2f2)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846c8a1)) (.fork (leaf 0x17e2844f897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdcdb224a)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x122814)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e29451883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ea3cc728e3)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a224447889) (leaf 0xe75c7250)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 4 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x138840))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x106605408))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0xd4da2342)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc658523e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x19631461883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2d459833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0xe0dba24c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdbdb024a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xcdd94242)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e891) (leaf 0x115623444))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1be36c6b8d3)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec59893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2544681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc9d8c240)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239462865)) (.fork (leaf 0x1822844f899) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e62d459833) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 121, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x101153) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xc2d7e23c)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce394718a3)) (.fork (leaf 0x17e27c4d897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394568a5)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1428d4))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xd1d9c244)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c71867)) (.fork (leaf 0x16629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1722d452895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x16228448889) (leaf 0x129822)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 5 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a29451825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb4d62234)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3546685d)) (.fork (leaf 0x17a2744d895) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0xd45a1246)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1722644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45588b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1181e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e2d459893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe05b924c)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5d03a)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbdd742e6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x12589a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x121892)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744c821) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62dc59833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c698c7)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x1722dc53837) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d239c72869)) (.fork (leaf 0x1171a5) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x120810)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3a472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba354668c5)) (.fork (leaf 0x1c632c61883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2cc51833) (leaf 0x145e84506))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe2dbe37a)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a859)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a452889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e80c)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2dc5783f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c457891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdd5b324a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x106a0b) (leaf 0xd0d9a244)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xb0d5a2b2)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x16224446889) (leaf 0xe7dc8250)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb6d66234)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd55a3344)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646a899)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc758723e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c631461883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762d459893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x12781e)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 10 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1622a453889) (leaf 0x13a844))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbfd782ee)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846f8a1)) (.fork (leaf 0x14227c4d897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdc5b124a)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1c23746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xced96242)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e821) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722d4598a5) (leaf 0x1458da))) (.fork (.fork (leaf 0x14224447889) (leaf 0xe6dc6250)) (leaf 0x1e634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c69897)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x4f01e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1da3345688d)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xcad8e240)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f891) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1de39c678c7)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3945686d)) (.fork (leaf 0x1d22e454889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc357f2fc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e27c4d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x118a2f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdf5b724c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x131832))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xd259d338)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1378be))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(conC h 11 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea35462855)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4561234)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744d81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104a07) (leaf 0x123896)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc568ab) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1622bc568ab)) (.fork (leaf 0x2023045c8a1) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xdfdb836e)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x5b036)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbd5732e4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822fc5789f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x121812)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844e899) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1b235c6a8d3)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc59893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b837) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d239c728a9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb8569236)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e440879)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc8589310)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844f89d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1a632c61883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe24e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a452889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xc157b2f4)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb2362)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x122894)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c718a7)) (.fork (leaf 0x16629451883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc738e3)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x14224446889) (leaf 0xe75c738c)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb6565234)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0xd55a3246)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45588b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc6d8623e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da394718c5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1a631461883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0xe0dba372)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13e2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x73066)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d239464869)) (.fork (leaf 0x15229c52889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xbf57723a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb035e)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d81b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227448821) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1ee3cc6b8d3)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x17e2dc59897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xca58d240)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1be35c678c7)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x144858))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc357f23c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdedb624c)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c336)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1298a2)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb5563234)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ba2744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0xd4da2246)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1b22644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f88e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619430))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x18e31461883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe05b9370)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11d80a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0x13224444809) (leaf 0xdb5af24a)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62744d88b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d479873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xcd593242)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e891) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1be3646b897)) (.fork (leaf 0x1aa2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2d44e83d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2022043e871) (leaf 0x124898)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x120890)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1da394668c5)) (.fork (leaf 0x1c634c61883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62d459893) (leaf 0x146685286))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0xe35bf24e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11e88c)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc48831) (leaf 0x142854))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd159b244)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x104169) (leaf 0xb155b2b4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11b806)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0xd5da4246)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xc758730c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19631c61883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x12789e)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10616f) (leaf 0xc05792f0)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846c8d1)) (.fork (leaf 0x14227c4b88f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b1360)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1622bc558a7) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xcf597242)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1d239c728e3)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x16224447889) (leaf 0xe6dc638a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(prev h 4 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5602c)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xbc5712e0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1da2b45288d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xcb58f240)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee39c6b8c7)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc3d802fe)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134838))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1de39c578a7)) (.fork (leaf 0x2023045e8a1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdf5b736c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd2d9e33a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb355f2bc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ea2d452895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12821fac1fb075a1bec3cd402d94520acc15d802d05ba07e20d5ca1f035616ac2b443f3943e0f2c2d4856a82bf207c0af882487e3148c0f143ef8b7216f41cc43ed8a42165a1f5c705103d0ee64138adf10490ede0aa8a22876b289c44089b113fa1d0c4038ae310110ece31f83ac87631a343498a3a875f1e5c56e879a875b1e9c3d081fa875728940ab813903310ea641283a306950e9e1b58342874b223444b8a3a87470dbc4eb8a22873320bc1cc43a190e621b451d439f850609b41cec2310466077a1cdc385101a0e6641981fa872f166c1c88a2b063e0c0a1caca2306d601ec0b943918b422afc2cd436d86d60db4316438f81e203cc0fc438b936e0d1a1c4c7c90f9a078a1c3c299105e20a21c2ca27101205a4406435986b2180a1c1c229044a077a117c22f045a077a1c0cec71dad097e12f8d2a86fb097c694437b84be349a1bcc25f1a490dde12f8d22844308846194371844230c21b2c221185d0d761108c2c86b708846154239847230921a0c23918450cfe11c8c20867b08e460f433b8472307211ec23d18090cde11e8c02866b08f46004333847a2ffa198c23d17f90cae0058bf48653094c5cf432784a62e7218bc25317350bfe1298b9885f308fc5bc4247848e2da217bc24716cd09261248b5a84ff09245ac423b969609fc11d8b3c85eb09fc59c41279432049a177c27d04d90b6e2d08aa30b3d0b6628d859e854b169428485688547137426f8a3a853f07fc20e87d508210a760738a1c84bf347c0008d208497301c2888c0884872dc45b98241884e288211ecbf904022fea11ccc19183604962938529144604945154237986a30dc111c547143d08866138205185102de23580b71449035e5f28be314d22ee203acbcd01ae2f3a005c00b17be2f345e780d9001609341298bdf00ea2e3c5cf8bb10016094c11f8bdf00ea2f845e28bc717722eb45ce829d171503665d18a67174901d65e78bcd170229645c1400b853e01d41298ba1049a2e4c1258b7f048e2dbc06c8223046e08e411e822100163b547698afe8017002c586422184422c6a11ec241164908e611e8b32846f08e45a1422384462d4a06cc24316c101d6129824d047e091c1248bb5176e2e8c5d28b9f171e2e445c08b8316f62da45ad80d9047608dc59d8b3d166e2cac03a8b2881b32d2c5a28b4701b2097a14fc253049a08fc5e48bcb17720a245d88b9f17220a765bc8b7114aa2dca144cbb9174629845d2427f84fe2c9c0fe8b2884ff08dc595425f896e2872129cb9504062e5a126c23f04962df211fc24d04a608fc11d8237169a2d3c5a38b3b167a2cdc59580731651094e1248b5c849b091c5b5424b849609241218b5e8497091c5b6424996aa000c5ab424796c607fc5b24243844608fc5a842238472088c5a04239847a08e4598423d848208f459142418482090c7698ed115f9090e0058b0a8483088458c423f844608ec59f42238472088c5974239847a08e4590423d847a08fc7688ecf15f508fe0058b08847b088458b423b844608dc59642238472088c58f4239847208ec7678ecd15f108ee0058b068473088458a423784462c7411b82391d963b2457a423980162c0a11bc2211621088e11182371d9a3b2c57b423780162c12111cb1304432864587400b942a2c02004c009152e002a10fc009152a002a10ec0091526002a107c0091522002a105c009151e002a003c00914fa002a002c0051496001a102c0051492001a101c005148e001a001c005148a001a000c0011486000a100c0011482000a0ffc001147e000a0fec001147a000a0fdca1b142e28da0fcca19142a28d20f1ca17143628ca0efca15143228c20eeca090015076e503800a83af281400541d593fe002a0e8c9df0015071e4ec800a835b256400541ab92ae002a0c8c71d000d060e38d800682ff1c64003416d8e2e001a0b4c715000d0596389800682c31c44003415f8e1e001a0a6c70d000d052e385800682931b5400141478da6000a0a2c6cf000504f63668002825f1b2c001412d8d8e000a094c6c10015046e29e8006823314ec00341158a72001a089c535000d04462998006821314bc00341078a5a001a082c4f70005040e27a800281ff13c400140fd88a6001a070c451000d037e227800681bb113400340db8896001a068c449000d033e2238006818b111400340bb8886001a05cc441000d0256204800281271004001409187fa001a047c3fb000d02361fc800681170fdc003408987ea001a043c3f3000d02161f8800681070fbc003408187da001a03fc3eb000d01de1dc800280eb0ed400140738766000a038c00707620012037c007075e0012036c007075a0012035c00707560012034c00707520012032c007074e0012031c00307460002030c0030742000202ec003073e000202dc003073a000202cc0030736000202bc00307320002029c389001101461c38008809f0df4004404d86f2002201fc331001100ee0ff8004807307ec002403783be0002019c1dd000100c60ed8000805f075c004402d825e0012015c12d000900a60848000804f041c000402581220012011c08b000900860438004803f0164000401d8066000200dc031000100660028029000d005e0028027000d00560028025000d004e0028023000d004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6760ce8a24898f131c50e467183fe1042265c4cb143913062608a1c8987130c50e464d8cf62892262c4c514390f4e33a8a24872719c4512433580120e4a18bca1f0b5624cc2b34249945224e429d852881b30f4c50f40a1866a02845f680d717c62f945f784d7143a2f3c5e98bbd04922e8c05b8ba48143193418b8bcf179a036418b8bcd0c9a02841248bbf174e0bfc2eb824305ee09fc2fb82f5166a293459b40d997722ef406c824881432e8c0508ba48d47376c27b8ddc8d4328943398ac70ced02be05980af03bd1a7e342842509491a66143887104dd1a5663385ad18d11a3e44e87230f3519fe004839281d303a450e42d98b4a0b62336c391020e16a40fd4653908e213451d4651860228b22fbc5f716910c5e18b8bd686af0d5c74d464f86ae3a62326c31717b1090e1218b748baf175c5c24649944e0a1c37788108437363c10d8d908c8b32fc31e8cc08c87288431b85090c1519066ed88351bb918c600281f88c4f33f40e08cfa8c4733346678cbf198232cc53d8caa8c43363c3d48d908c3b189c511461584d6297c13946138d5619c2307c6830ce50c7e4a7831f1455180609182d48b170c7417d44ad8846221423fc3ad0b1607ea1ddc0b503450cae418882d14750c9e3e782f9874e28ba0e4c3c50ec107063578a250382072451186b714390b460ac815703bd0a561498295143a0a2621d84c084a714942cb424d84c220d4513423f94520c34159423d85a228aa11cc1fd07750886510860b1576181a06ac5070c0501d63ea87d103c5002e300860f044208e41238c17047a0c9c17c800b047e09341298bf517c62fdc5d1828900ea2e945f2847f16e501d65bc8b9100ea2e945d18be517c62e045c180d5095a287203acb9f17162e745d98bc500ea2f6a17cc2f9175a0cac06b8bc0864f0cac06b8327178a2f740058bf68c1f08dc62046019886315219bc237187d091e19b8601062e2f741238327178d18065f9831717ae2f345e78bf117ca29ac5f14317848e2f0c5e08289049308ec5d4424784760be45d7423b862e18043078247049217dc11d460f84862dda300c5d7170d17de5a283e9168d17ae68480071a1517a66a680051a9d0a662f48a1d1c120a6470545e99c12229c70545e78bce28a4736893b1cd5179e735830f1cd90d5e5178e9706ae3a522f2ceb7043e3ae2194cebf00123b02193c2f917660ca42eb824d171d0be619385e504860be22f2c5d71715178e69e87091a7d17860b98a228bbf143c30145d994461494352862e8baf2e0403e8b828bab2f8c5f285d389d613940fd45cf9b1236746cf8d8f1b22360c5438d7a8b8f0f0425045bf879a21e422145bd840607e22dcc6ed102116ce1e3856a8b23146c2ce458d945205840a588e08b171b9c3b44587910221ec51d458586ae0d222c0c6390c6e0eb22bfc00103ce07822bec609144115ee287860885d3393c1748e508af3049403e862302e515ce50e80cf01c2130a2b7c55d0c8210322b6c807144d15963008a20820f165c083859a8abb191432483ac8ab71ac428f859682fb05f45114559945a0c6c181435786ae14ec5144553943a11d42a3c6ab098114f62b28a1e8a7726d45104539943a1314296853789a207ea29ac0b5052609ba188c309062228e2299c707105114c604f8a1c814f0b7416f81f88147028c05381de8a5f289c4068ad9101d14b650e84c501761302295c809144d14a64718a28832320a40c8881e8a4f138c51d45179c9e2454728430f861e28b228ac2fd1459144e16b8a6d05a1062665f81891981141620d84a08a0716fc2de8a3a89ff17742ed84fb8e4e078a27cc6890ce513de422883f03f513d648b891d147513ce6368c8289e315041f644df8dc2203a26ec70509b720a4555882281d703ac50e44d9944a150c33d44d5945a0c6c24e44d39022289a264c951095d12f6383894d080112e6516831d093912d64148aad104d12ce380812f104d066e0cd8a248963240c56e8906895f0bec516449d85f628b2107ce7f041e3a0224dca77033503b650e81bd01d906460678190892b393c7288923124a07ea249ca1d039603b2247c0ed143912360fd86e71021122e44c83b881cf287452b80e6887b09bc544826a884f109c516407d80fa10f450e44899b66371a243ce150416385a23ccea108f112165458346890318c4511421d843a3aaa23cc21d1d51096612c8a2688d7243c4868a3a88b30d541a44457920a28aa229c16d03061d7a228c14b029a1d7a0adca2302b6114c51041ef83de1142229c6370c6111463798a288223287c2b281110ac5113e28581fa8883172c27e425b93a6110212cc2591506096a226c5430d3a169c2cf444b8b4e16ac51d44499c9e0b84728444792aa0bea222c79d15461e6a221c76115c21d7a10ecea5043a3a9a21fc43f143911062928626887f130455784c2885722544134429944a053c0cc440390f2100a213c94105f9104e06f811303f5103e2cb8ac30b3110363d187a51475102e07081fa8813287c20385010a12078c0fd87270db61d82203ca1f0ac62b0c2b044058e021e4a201c8831116289c113826c832306440fd4181997e060466044018f2a2b843c943f78d120fda1ffc19d14490e6e1cd8a268333066451243fd8d5619d21bfc21d06fd01f603e843f14450fee39083f98dc21d821fbc87908d2) (ReplayFast.packedGroup 6 0x16ac2cd44b1896228aa3f3c54b0a92078a3f2c3c504711f8e513841d1366289c37787b68fc3108426784a48fbb07ec1d686fd0f391f6645b88b903c51f5e37186d68fa7289c211860701fa1b0a3e8c133143e1a0c111864c8f970c340e647c5885e18e42408ac10c591f0e488891303f513e60998a1f044613e20e6c2fd14e61af20dac1b5039a28e20f2c1e503c1116622c8a2e8f8305540a981de8a7707a40f045138a2628aa1afc53b06be28a23dfc03d026a00d23dec46d0ce10a2e1458885144d1eee38086d68f6f289c438852a8f6b28942a186830cf1156618685588f6738bc72247b19c5e39021bcce231c020de23c4cddf1bdd1c3e6dd8dd08e1b36ec6e6470b9b2a36aa37ccd6b1afd17ae6b58d848bd317ac2f446f7998a336a37accc519c11bce1ba8cae8c9332646574627993232d21adc35b190508de11b8c608c1f312463045f7846e316a2f1cc4918b50dde1bb870f1b790dde19e870d1b590cf617b870b1b2d0bde17b86271b010bde2f182f7067a0ddc69a45e38bc635b217bc5e705ee1be467945e78bca1bdc66e45e588821bd4663444186ea1bcc658437586ea192464d437586b617dc642435b86760d6c637433b846e0cec62e4237866208dc62543718266289409b860f143d0d5e2a688b9040214842838440843f1a4c10f8881127e26c44fe412b86ea04aa11dc23b06e109fe11d8bd304fe179c5f5433184760cc42f28bd4841f083c1ab47118e220d5a38ac20f0e291e0638887148efb393472e477b9c9639723bace4d1cb51dc67258e5a8edf38a471d476d9c5238e23b5cdf906f91d766ec8dea8eb3375c6f547539bb237a23a8cdd71bd11d3e6d98dc88e9b36d46e347479b1636823a2cd8d1b411d066c68da28e6f0d946bb425f99ce097a39acce904bd1c7e65e8cd08e3b32ec668471b997a334a38ccc8f1949002e0058c7a86e32f4c198423b86e208ec5d54371974e2efa194ceaf06510d067568328866f3abc75942f59d5a3aca050c0a118c5002e050800b18c9091e17a8c4c81431c6419b8371068202841238c148e330bd4629471785ea313a194ceb106510876751821c86af3a4c1ab47159d220d5a327ce8f0c9d1c4e746864e841f39a410747119cce083a2ebce650bad164673185d6890f39842c8437d9c0e0df21bdce0506f50a6670184870532383a243c4871c351c3e6d4870d9b261c2e6be86278bc635a21b2cd3b06c90d7669c835c867f34dc19f45e99a660cf22f1c3770c4e17a469885e31a8117a62f48d508c4f356c6ae425f99f2097a199ccf706650bfe67a82fe8bd733c417b43778df20ddc2f58cef0c4e33fa2f5c5eb1a191be666c86f799861bd665686f3992e192664085f798d60d6e62c833b846e311a198cbe904fd08de2f3823706b60cec6058be7066108de11b8c388bcf2f442f2cba71775090e59b824287032cd4121432987020ca42f28ebc86530ca476243818702179c2f28eba8bcf0ca4761420f841e39f42f38e72841f083c74345d78bae39ec2f38e708baf083c74245918b2239e42f38e6e8b23083c741437d86fa0a64709437d890e387a1bdc37b053238421bdc4871c390de61bc82991c190de62438e1886cb0d941bc85e31a910de62f48d5886cb356c6b2435d86ba0d942f18d4686cb17a46ab435d9ab6358a19fc33f06ba178c6a2435d8bd2355219fcd5b1ac10cf619e833f0bc6350a19fc5e91aa50cf66ad8d5e84bf097c19e86271a0d0cf62f58d1a86670df419986271a090cce2f58d1685ff0dec17f86271a050bfe2f58d1285ef0de417b86271a010bde2f58d0e85eb0bd41b280a118220cfa17ac237187909fe13f835d067a0ccc606427f846e30ea121c2ff0bae090c17b827f05ea17da1dace75063e39da1b7c21f0769047e1b5836f0a6628aa085c2010262047c085441785021922208c1ff082e1042282c5a50b21026650f85a90b65017e0ff809900f6017a1a4ca2f06aa0d22166c4610a09056e0a7815a854b0a9450f417394460b241668172876f28bc4ea89d3076e0d0a1d3c3a7145d0bee17d8a2c853f11ec2e6829e8c17128c55384a88c1328843058aa90c110d1e1a38a2e8dd70d2451740e781ce03aa04bc203012d1b7e1a38a2e8db70d0c51746d9869228ba167c2cf145518be3178a228c5718ac51146078c0e2882302c60514411b163058a208c5b18b451146298c52288a003c0070d8915ae2b58a1e84ab095451346d780021b6236ac90114551b4e4848a2a8da3240c51546cf800a1c7a366c8ff14551b2e4838a2a871b087c1c646778cee2892339c6731449115610184548d93203c51346c79016289a093c125024d078600081e08d872034513420b841622ca159c2b314511b06100810a84af095c513425d84ba289a29fc2050a7d1afe0ff805e806b07f401a42bb857628a215bc2b714510ad615a8a2885730ae451442d785ae28aa16ac2d514550b4e1698a2a80ab000c02a4301860228b217ec2fd145913f610084fc82ef05dc511417982f2288a0bac1751445076600381d882f705ec51146bd860628b235dc8e714511ae64748a288acf159c50f45618ac2287a2b4c569143d158e2b18a1e8d6f23ac51446b5843e27f2004c009141519e633c8a248d5f180c510467b91c228a2072c0e51439038e0718a1c8ceb0d14517419f833e28920d0c1a11449))) (q (q (ReplayFast.packedGroup 6 0xe044b4476d94520e04724877d134a22a23b5c45b0c990dee1c0899f1c4236243a084890ea21dac3b688ff1c6a389c1bd8df51bca374c6e185cf1b61278e1c088fe8e2f0e04454471187021c422f4c99f0ed50de6710899f06f1121e1c084868533267c14c424b84961c5a2f2c8f90bd10cfe47c833e8487092c12185e519c10d7647c835c8e6f23e439b42478496091a11bc243049608da050c24b01410dde12188f904960ddc6e642f7849623e412182f68de7092c12186f28883092c1218440867b090c12588f9067a36aa2fbc243049617da2f3c24b0486179a4f0c2430496179466d435b8496090c1ad43318496090c19840d78496090c06b43758496090c1ba8cb48e33002c38c478187021e02107c381041d1c561c087148baf0e042eb4591870216423b7ce210edd277e710876c93bb267c1bd437d933e37ec1be49db9c4238924ecce211c4d1bc6230846503c507be37881ef144d184e3098a24939b048c0bd49cb827204ec0ef49c98c46324c64e49b9943e02641e385a91371191e325864703f5271e31c8220929f253c24e49c58e06242a4e1c6c715aa1b0a4e0ca1d013e03a24ddca1f0ad626e655c853c936f28b419281350939262e43a898a936b10cc41144d797ca135c5f149a79746117c5d241a1944a04cc0dd81a0934b395c72c85171c7e390a4d1ca1f078226763488562929328940de809d033d0cee121824b06761a5427943d5912a21aa1dec3d5077a08e210dc21b1b06359c6b74629843a1c4c23c899c896318a4564861c88d728ac258870708d6252436649a18e421c940f145c98b922882172c91505ca28aa47dc6831441206e3728528876b228c44a843c8017092c621881b0015092e50f824b14410e061da8a2c8487090c1e8838091f323e447d8a26933f37fc4458dfc933b3ad4194481b848e0282237c81b144d10d623784350ce1266e23983e10fc9266634a8c44932f0c6c16749958352238c357414d829a05fc413492d925a24ac0fd450d8a1a28a20c1ca290dd21da40c1867a93270a0413a48eb88de11cc0f1484791d6289a0b4c8471445052e0b4814b105126464eb86d8931f14042b144c7898e0204260498d944e1bc44c5c4250a55262655384d28a7328740fd83dd0a71261e18e8304927724ec1874985943e24e42878406861f0c3c514498383d226020b2c76302ca1d82089c6af0226181a425ca210d22212a4c0c1f503c1022e047808b093d10fe50e843b087d25fe2d2851b0b3125f61a6834a92f7169428c82da91d30eb44744979875a07ec374876891cf239c3b449078f4e241a4bbc43b0c6525d61b5834a92e7287c2d28509054a2a742b5496f92ca25bc11d4971860e28e2466ca25037623324b7c0c501be130a4b6c5a503f5033e40f88c51052033c0fd496b8402078a4b4ce490efa22a44b3ce571cb2112471e8e4292cb034405c84c292c7390c7294605944218e4211823a84ff288434686350c1108ee5108605156e181a06bc23b01ae09fa471c8e3144125866b78d8291ef23dc511495f8732136c1dc86ff086207ea4aeca2b047a2a1416a495b906610c441248ef9c62390a129c2530a4a23ba2dbcc670b6e31a24accc951939255e51185190c5e04542cf4951819e02e436140db81fa036c36141098c5a042430e494194421424346857c924f134c06e852a92171b8436b409780f2025a484c907143d1e5e3cb8adb0f31241e1e5894110b1241628081e292072a8c1fa48e1944218dc47049019b7236fa47fca2b1c7e11243b88e471cae22a247dcd2d03de34ba47ccd2d0de234ba47bc433104a03f431648f19052033c40f41a5834e069451c48ef8106167a46fc63511bd23ae373876902fe134a474c1fb08fe1b9c473ca9d0ecd23961f38a1c8ffb288c31b87fc91c7143c50f48e1944206a42be8509143d237e31d8a3a91b7374c6f248d99bca37d246bc2931439234e51281c3119b04cc0cc48c786361af20fbc1f703c1231637d882902fe1e72461c8bb11830e6441248bf837a10a245ec3ad03f61bec3ce48bb955a10cc42048b5850209b2459c563011215a2458cab70a7922be71a88ad9c8e395a455c2930c29093612681f891531e042c8821d0e260bd423c8340914f021404784c291371bec222488f829e288c41d8aad02b5223631c81fa838b071451c487d8a8215140f14873993a32ca0e6c1cd145921663b18ad50ec9215620e867090a328b418e880e909b0f9c25e440b943a10ec412815f0816131a409c4231025212e28486ae908f18e4219862c907f2874450883e908700040f14841873207ec37d8828907f287421d83e7098120f61e58763012214f21dfc3bf047120ee51185190c6e18ba265c4cb1556131241cc76101161da2246ca2707360e64211848c90370e640fd86e70d91206650e84cf0862131a0adc14f02b6288a40bca270dde26cc295480d901a28b240ac883079a204621286910941203e51681330939203609983250939202e18a83070d79202651281a5035e067a0adc51902b5201e51185250876274c30e435f936e0d7c51348058d5e036c2be47c58f8a288a401c68309b1200605280a903bd1ffe0f187ed04711436286892d0cf51ff628e862e8fef071c51d47f59366288233bc393158a19da3f8c94d04a51fbe1e182388fdb153c2a681e28fd7154417e47e9928e) (ReplayFast.packedGroup 6 0x2f3a564ca2710e2134a561ca2502a219d2471c72911c52afe516830d0d791cbe397873309412ae622b8adf0d952ade098813507392ac6146827b04dd201e51186b1100d1fbe23387ee9557289434286a0954f0bfc6648cde85ff23e417f45e591f21792199c8f906651cd647c873484bf23e412f42f791f20bda19ec8f906791df6514835505750e0671e8a2b06ca391c1c0877d1c621c5c71685171cad02ce0598045006913fe39484fe954b0f3450f48af91060f34250474d864a12ba2e7cd6f1b12173c3a08db10e9a370c3a88dd30bd237943b88a4b115e1c5a550c45b0d0a19f24accccd0c4619144ac4a99944216043044a97875a11fc1e58858948f0f7c52346478c8e288252ec9d30872296a0d0ca25034229744664a958df620bc25a410787ce1aac08347b99b1e1ee46c84a939996324c32442e58a86287a0bcc2e502f128d64598a350ad102e641980b9104d20fe41f86b114392a4639683e50f252a3e51586cd15de1b52401c5c1144a1a943da8ab510052a3671e82c31c7d2a2e41980b910492a2635885250c650b867278e51124a0b82543c56b150b2a742b44a838b4a27ec4b64a7f856614462888a2093f701ac037846e8d17256c42046818d021a2c51d49e787be16a42cd42e393f6289a0bcc2e313cd00ae51181bd02f200ac2f04a7d87321c7c21983b894f710dc2604a77944e0e6c210871e93f727ec1cd476d944e20bc3b64997932e28aa208c42d082114fe28486370b4a14fa3f0c52309f9129e2538a990fc129d61e4849e89cf13842738494818328741498047006a030414e48f999da1a5c67540a191f202845398c5e8143028463a4a7398ce31a453a8c5685c3393c1708e5094e311943f74a6d844e22d2535ca290a1e1bbc294c67b15de14a2534c08d03f5266e4cd849c8ba309d4142827b14710d0e2e085d1144628bc1b582270685299e2e88a2088db11b423881e294c7106c3384a61947618ec4d6860694b7207c5718820942b228c450826b016a2872472c1c1037a23942cd449b944a126c1ff48bf917e28924efca1f0b4a142c2b449d99132228c137476d8dda1db238fc39903f61bfc41440e181c2127a253c421099e129a21fca1d114210fa38dc71f0e3632fc6608cb7195629ec654498f86aa1baa251c4a301a212823fbc14f1291076e0ed87f689e32534278476f943e07f401a81e301b2263a1bec37d0edd0cfe1be89de85ff0bfc19f48f9814231da3b7c9d90edd0d964ec8e3685330a646ef8df286bb0d7447c83651af127761ae8d7493b70d746b942998532276a4ebcdf713b9266e18f8a2c88bf02dc22f8a1c86e7275c1b98a228d2f1a5c5104477816e11dc50e405d80ba285204bc017012d223e0a8888e8fa71f4c510476b944a1aac3b548e38a8a266a0d4c1a911c615a24aac9550d79271639089c494b306a4471856294af200c51247bd8b9a10743de47cb8f9628b2181c31f06051806515836b0c010b8617982e09387270c51346778cee2892332c5cb0a02152427e45598ab228b2307c151044619940cc40e98496183a03cca1d00f203a2051c5c5014529560e081bd096312c451146bf9146228444a8a1d016a09c2056c0ad0d7d294e1e4876694a314043574a4f945a293618682fc949737d44ee4a4987ce165a283c50709f9291e2d4859c8d6b26c435a45a1811a02042d04975829e25d2509ca2114261aba522c9d70dd5028e20e80a294870a4c13a4a41943a03a452780ea8bd317a44ef4a3f8a2e28aa519ca330c82289a51ecde1146f276c6f8829892db16a44b645db8bba176c0f14a35823207ea519cddb04ca377246ccdd311b22772518c449092a28aa3c4cd8f150e36421bcc78906f1286e51285430d4a19e227dc72909f5286643a886a8c5b18b455e862a86bf0d7c510411d94560b7c08e895c942f118c20c85c5014528561c4885494272b242b24a11944632a43228a0f996633224ceca1f079a2672457c9d9115d262e72b85908313262c51341818312060451c4097871e025a506c51b129a1664563859c9417288431b823a9413288c26381090815096e12d8a22940f1f6c3ef81e281471f7c21c8670807b04ec006803d014525c618589708c47333c3118ca9196502c605880348147077c051803484730f942a283c10471281643c83cd0945280e65f864719810dfe41a837e8a23144450f42e185c20bc451581f912462792500cde51cae37d472389dd126b276471a46878d0e24d435a49ff925a1f0c51589fd824225724fdc42103f52456515831d059d0b56515831d05a90b8e1718915145527e623e847b03c507ae51381eb04ad03960718a5b01c927de03e881e821f28840878a1f13eb1a0c35749f3912a207a12ec6e503c5095e513825d14a6095a4f8c6a70c391b4651586d3157e1b424f6c04301cd27ae34284250941279e496800303f1137e513887109bd279600181fa934b1c1436b4177944605ec52b81768a67225429943fd8a860ff23dac7b514490fde1e683f68f6b1a943da45c98c4236620bfc769107205fc0fd41518b9205445114537899e14da4cfc3e70989262607a80f7147125a650f830d1452143c49e8562868b28bc1aa834487070e0c45a43e388e2152c1f187e4849328a4371824887fb11d41fe48ff816a02dc32648a9928e1e943cb476d944e262436343818eda)) (q (ReplayFast.packedGroup 6 0x19f62e0867c82f71784011817a9243273c5ad491b99921bd207dc0fb1439149e7278e511242394424a84e71236149a46fc8df14cd0dee6ea8de514960df41bd8a371bc22e666e58dce8dbb0e643e18b9903f50bbe11382ee85ff1b74364424384860bfa5d2c14f037a0eea5d1c355045e2c72315ca230a46170c3154b8b9bca2e2a5d0c07703c52e7e2188454973b1e9c1ef879e96db2db44fd462790661b22279c4f30c4d122e036848a9737324c4f04b998dfe1bb43674b979446274c21d86b1167714942584b219b362c82530c45b0c2523e649a88f8805b03dc51485cf0059237e3188cc882032f940808be28f730d7c1aa852a89df1b9c3d0876689db288421284ed09de29845104599811a02042cc46318c8a32aa2dece4f1ca2125417982f10b790cbe65f8cc1030b061459d412b945e053c36d40e583960392093c32f0256049a0c3ccbf1982280c0c381850c611ebe1b28e468a0f170c28344a19b1e36443dc87ae810f021c250486d90da237a2e4c5c916412e566c18b8e9727338c1994b9198e2205a21ac41d08692e3e6cc8b2085470a8c3e14b8d8bc613ca21ac5c508692df65be8e509717292c4564a019b3a1d4436085e91b861dc46e98a00971313cc64f4b8789e61922327c48708f3193c23c4b859b322c846df4a0194021c5a314c9351d1618a25c1cdcf14792e0666f82fe96ff13cc64f8cb28c53391c72b85910c51179e2f385e4915b1dc449a88ad0e2d2df617882f303f12dee1e4876296f30e6445e81fb075a2b6c37386ce8f7f1a944bd45078a46141a04dc04501361efa2aec5090d0604442b483c5022a135c30443b38aba0eca5bbc5090c112dd621883b88ccb14843324b73936226b451d4035806a0e725b8c1e30f7b10dc3de46138d56184c56583d296df11bc5b6caa909191c2e37c870a96d714443044b69878a158a06dca210846036c11d4b678b8617140f1448b80ca0e64218848a96cb20cc4e14b6381ca287201ac04701ce030c01a4b61871e039a5afc43d13852b3e5178227159d177e51089b30bbd2d7665f8b0119812d6e356800896b3023424f484b82a206623e9ca210d22212c3e981fa96af06f405a819889fb147c27e468b91421a2a336c8a31132185215bc2d903f60f6c33641b785760adc1af81b696ab1bfc26d4b53944a02d44694b51944a135c5554b4f943e1694284856a8a6f14dc30549b5906626d2531c5dd14c52d364de8a3a969728844d98b498a1e284a5a3c0b5117d2d1650f85a9078e14f2252c3a71455021e04384a484f30a3c13c826e81ab10944d980d49687222c43a826c94c710e45314b41873210842974b1788b611a458b4b3f8f8e230a59ec88b10ea09ba3ddc6e50f7515be212856e96772c040fc4b39914a0022575ca290dda2baa59bc6e50a552cd644c886a96671b9426b497d810202342cd436386c625f2598c081093d2cbe48d892114752cb61f3855a9657119c1e184a0965337046e74a15912a2852593c92303f51ebe3d781fa964b094c0fd4b098e0e2c22591ca2f069a0d8436c47ad8c7218dc46f87ad03f52c264508af98876274c52d47138e2611e24f1ca2f069a0d8c36f45cf869a0d4451c438186be26cc159422b84562c242e7437b96120e0219dc22b16120dea05bcaf9016e0cea47ccb0913c51c5e58487168e1708ac3854243816e2be4121474f84561d3a244c22b091108de05b823686ef08ac05b8af911f20dda379c0b715f21bca220c0b715f211022fbc0b70bed179e05b8af90bcd278605b8af913c10d6e05b8af906b5035e05b80d689e72be4279437595f202dc1ba471995f21c62005caf90016323c653421d9612087223ccb0908f12c861158dae963f2be4645481795f2321a360c22b1b6115be44188168117022c3ca411b82361b52110c2210d810ece2b783b308192c7651786d914f219d258dc9d514b52c6622d853709552c5e50e829304d52c56089839a96270e1457f4a6584da29941394413870a104a588c293016a09aa53fca2b0a36244c55c46a182a2053c350488d8c6e2232360c6070c120d7c53f41b78a221aba07dc1b701f601e208bc1170d8114e6057826a867b287422d88a1103214e217bcaf9045602dc17b870b0f120cf2314cb090e2a18a2587c4d714ad07662d681d88deb1bd417f4b0d824a165a585c6ef15911e263c48d7a96132c245158e9d13aa3a7a584ce9d06e63a7a115cda5045636943e78da68457289c1158da6960f32e43114b05883e2bfc2544b03824a0dcc47e895c8953129454d84a891af11dc22d88d708792c0631e81871445104e2fc869f0942021c2094aff8d5e104c3034afd944e1f1c43a86c295f7289c3738ad095f331f40a88c7e9393288c6558cb713912bde5178355044e19d257ac0ab050609b2579ca2f044e0d12578c9351c8d1cb6395872d03c52bbe1d084d295db06f45e64aeb9452244435b4ae9945207b411f46f78dee1792573ca2903da0d5415d423988ce1cb411c4ae193960bf237ec6fd0f312b7e65f818519812b76149809f04dd2a4e4118ae910411b5e0f18a070dad269e11a826a86630cc405bcba3174a269c05b8a1c94cf327c6598a9282a305445338a2495b30f9c450879e95a7276c6c34ad1944e220c212856c959f0d541a28a790db12b36140809f04e1135e2e585cd03c50cc619880d709ae) (ReplayFast.packedGroup 6 0xce1928677012228841d28091064a0ab443887c7144207bc01c85090a0208640198245136e2e8c0ff88330609086651080390a021424435832501221af415384af163a288c19282ad10e21f1c0f7899103a22874149809f04321dcc4c981ff136a0c145d14677844612ba1d2c42507ed0c1627d817e83a311d40d64039864a12bc1568a210d0622cc55b886b064a1af415384af012221c43e38a210d0600e423a81ad14462c7201cca1d0096287451081ef0526027c4c985fd074a081401c8a22812321ac3e5886b060a28840f78325055a267428084af0d7a2adc15389fb102a024430a88a303a22c721e7c5cb14a10c16111874c855b24ec35e41d1943a288c2e086a7087626440d686770f9211b2048ca210d0607bc19288ab15ba0a4c5668235156e0a1c18282ad03a214242fe83cb0a7a02443af41d1956e08d451086831166158c1e780b3073a0e940e88a228bfb12341cc8b9a874b28842e08be70c1201c446385fd091907460a9810a809301243b741ad8b821a9c3e8416187122dc2094c7c70ad206b44598a21136620142be8a35125a074409481610c02288c25a8897074a0e844f486b4914f1704353864c90d728a41928c131442143c2a1899c904b05444068ab28f53203433c460b826a2f422ddc5bb0655086602581ef064a0a4c4db803104322a74192844312761af2281ce5f0b210f1e1e3860b011a26ea27fc5030a79086610c87230f521da2188c36706c20c42263c7c7143a027c4148a5b106601f40718a410382072c1c78a23040a13fc432817e87af04441e087d8828b10ec4e9881f0d4e04241eb8a7d0796229c2638859028a11b233bc8251412042423b839904da0f2c45382870ebd13fe33b84ff10d501d657287d500ea13ec0e442a3921a243c1514c1794460dac09185e0939b288c1b589cc941f32745078b80982b03a434a8b9080771a9c1444039943a2d8401c803b0431304e49e86bc9753088c24e49b7864a26dc5e8849c815f287409a813103be02bc5d44539852614e2285ca2900da01c42858a350cf52f4609881de81e338f45e88e3e80f328740788078956719cc5598678982311a43394ac199920cca22bc6d31582115a1ebca2313a60f5a104c20904d92f1e4ed8bc6878711941e14c0b8662302a5fdc723144617045fd431f863e28b2568cae315a1303e6ce86c0981b1bdc3228a208de7288437986450ded302e0748b908f5b218c43083928ee71c8c3b987688e1735ec310870a8f571eac3d64c09956a19e2603c28314c9301613d828f04e116d664e8a10890310ec412442f873216d41954009912e27443598008865310bc240421d843a0ca256dc82515b6208a601ca250d0a11a45eb4c0182a21b6a5f8cbf114412fce1d68bf28b330f242cc849e97ff0d7c58e483b94461a942e0883a8ab728741f388a117fe20fc2ad846c8137026c1cf484d9142213237ac9b312c918c637a863104852ffe355854d0fda11b453d4b6587ca29c24b2c42316c915ce2b9896513852ff6493817f09a52fee44e86a70f8a0eb43ee83dd075d2fe66f089d697ef027c5214bf593ba361a0aac7071761017e0aa805e97e70f7c3cc4bf1884a1a14089483b9446146431b883a902720cc40948bd875a22f41ef879697df0d5c0f14bed955a12025f5c0af14852fa60fe839c8d971f0c3ec86ca8c4f10843134be78b8222343044be18cc618225efc153074d2f760aa83a68c1b1704446860c868304541cc42f585ea0d025edca2b0a4a2eea5ecc51b0da92f5e51285c10d4a19325eac6ff151d2f4e4be81fa90771204556883a8b6328445c045af8b5e16c451d43c391060f0c4f54455884610cc22a4bd185921b6a115caa70455035651085cb0d0a03525e5c6850ed52f2606b85e2978f361c5e2cd9d162d2f0e113827d14c92f061ce82f8954323ac41f443f8b822a82196ca1d07ce1ac421f4127824e0cb25dfcd6717692ef603e8b3a977728ac4e98707151d2ede6ea8de4976b17ac3108b8e976711ec5d742bf857e06da1cac155072900b607880f501e600b25d1c87115922e6e55486c894c70fa414e474f9066209a1caca2303960e5239ac06d00ca0b8a2fac46114c5104e11889808183289c2fa8412815302a4060403d8022003c01e435d8e6a0d7212fc25f06b91cde39a8736866f097c39b421d843a0cda17ac21d05e91b06360874e963f1b046e24b178d82370a050c0a1163d0cce6728332902f31cc40b47d3870a1f4a1cbc93b072d2b865708a2c94c32e8c51749fb88ee2c5a06dc0db144d263e4c78a2e91cb298451246138c2628923ddc7c90f75235e23488d6918f01c44fd47f7918e28b23a6c74d145906ee3fb8a2480bb015c02e40978376239200ac015012d10d63ea84348a0f22e4283456f8ade289a3f7c7290fdd2ae655c8a2a9007200c51243e38e4a0f8a2f2cb9b0bc90bb617582ed071d2ec650e88a107ce2b64083852d07592b361138acc975f21c41ea45dd943a26244e0425b9446177421c86a504b527b650e80f313d913161ed84c487af148c4f843bf87ae0efa5d6c227050209b22e9c49f13f6174a597cb2f1ca12eae44189eb0786135a4f8ca23087627c25d4c07b01c5215621c8854974f0e6408f437b9d160dea4f0c9e10bc92df61418adc81cb01f40724b5b96fa393a59dca2313a61a9459d4a678d4a)))) (q (q (ReplayFast.packedGroup 6 0x7fe05381f305ad06d644183cd093d02be3918bae8067106c457402385ee2ca200fca21003e20544fd8ab70e99007e3a68ab70066007c01181ff044608ac1758a210b82288c3e38a1d0396172c2e684fb009621c40a88325052606d457980af055a2ffc000883d0aba1232175c87108ea28842e585cd09f60a1e3e38b3484571a0c51040339886091c050800b156e1ad460a8ca30e3618544558a1d0c82372c6f6813319aa088c09881ff02a2008c0198325055a28842e085cb1d162bcc33a8a23195627246db83510ee62e4c6498e3d06ba32746598287100200041828e2d0f96359c115428783fe28842e08cab18862adc35a8c150046054409988ab143a088c33a8c93193a32cc12380a119462724005871b19aa2e4c1ae803314461dcc71e8a2b06a22bcc6db8e8b0b960bac19282ad0c2a19046e58ded026204d41cf826d1ace0a1c1a086ef060a143c3e488b706690d06716822a85d71a0c51042e785ce0bac4c441ff864a07fc257429185220da433f41ff803e07fa19ac9b311da204c269882f14690a6e3448c1084bb01f424941ff956e27ec27c4023804628ba0bcc39d0a71008e12e829b03fe287451085c11446072c0a88a291366143c19286ef0cee19ec51586010686273460b83270dea008c0bc429b94421a0c51484250bbd0976514832518250916353867c83ff28845178a2913661a0c00f83250cee28ac2a1882503fe288c1d38ab7093907fe35385c10f5107c62448750838b0a0c1ce8bf6836b0a0c55b8bf68363074c19a41ad883a177a0c4c6830a1e15a20c1c1b1038904a6211860c80eb01d45fe41118f8e26a44188b0a81df0da414d833481cb25b42d140bf92da14f200fc01f145d017e2d4856680a71fcc3fc88e680931a042b5401f80922ad4432885b10ae21841928537003e2ea4344849d00a61f2c514805f136e07fc55b813101ca2fac13e80be81cb07fc1928ba9156a1a2451483c7093a14dc0198a1d0fea129c3b98a2b076e113c1eb895e817f288406a850f1366268c12e818880bf0c945d4868900a61f2c51480011442109428789a309ae177a029c8af079a281421081110a7a0594534401f809227a44f78ab510ca216c42b8861064a14dc40686bd093a0d0407289b7156e2fdc141827b0502027c149804b003e2ea43778a2102521a0c2878ba30556060c0a88674803f28a41838a21003e1af41838053093a2ad412281ad069a288c0da805f00f602fa00fc0ef14421a0c04f8ab7175217043af82a709fe070425a8b63053a1c1c03e801f01ea28ac1d486db06ce173a077ca23039602ba05fc0bf01dd039655b8bf705060a4c0258325175200cc000841303ee28ac072803303c207c40fb832517521bbc42382ab077a1b641d184c6908f1bbc09440e594520ef4510855d0d0613fc25a83b901ca288a27fc83109fd0d060248325093a243451487cb143a2adc29b8ba910c2215c4328a21048a0d7c1aa88470d0610941e68340877b000420981f71456122c57c8a23163a2b3c1af884714421a0c2ae81fb077a22cc28081608abb1574510490d864a012424e8ab70fea2c7401986bd05562c741af8773145619dc51047f5943a288c0e88a20809301241188233136d188e4e989b48093012450e829304d611dc4558815144114de49d86bc889f28a43fa844e86770e645aa81fa843326cc33b404980921f2c22d8325175200cc5148c13093a2adc51080d50a1e268c0d6816114461b943b982191455051651185db13e1029622d8689022214da024c90d014a310c12380a1001619046e58325055a359c0248ba91d1637b40198a211926328438d8e5f101a1d3435e8cd5156e0c2c19b86b50c2a305464e8cb90c4605145678773163a36dc71e82ab1c5a08ac6598cab08b606b20a2cd671886091c0508c9319422adc35a8c15193a32e43118b9313b6185445188ab00161c6c19b8a210d0619046e58ded144628442e081ad17021d7c0a284771ade2eb41368db7050e0cec71686ef0a1e22cc2fe490d88b62054510486b834a068a3afca210a1215a408a86088a1714245f344178e120b5a052c75f14521bbc19282ad00922ea40198a210d0626cc28782191456104c24e89b71166142c55b80a50732105c136475f88b620545104049944221ac3af87cb046a18543e687c90c82372c35a824b01421d7c6218c151946324c64e8cb90c462884341800b0e360c945d48e8b1bda00cc6b382ad0e6e1d3435e830b0092288422d81ac8093288c6558b1d159e012465982ab1b6e38f4716822a90d7116c40a477393022f74305422b85220a341928e5f101a1af466a830705422e4c0c08e4f13b608aa024c98117be2f7440081df0c16012235cc4250bbd113e51487c30d722bac227475f94522884287832518262ea44ce47299346078a35ac0d706622f344558bb88a6f1a2429b4677945224e453545ff91060f3422142d59456048c16a44ff905a0e641e584fe83931ca40e4447b87960e621a0c11116310c16341850f16d20582019c033145d0a9e0998c090fa1091658e84af03a2288a10cca29182626cc2878528814711ec05141838c1215a445983408253288451489b3127229ac287867b0f8e21c440986830a1622cc2b18a3507320f140c181290e4e135a019c32510d600cc54086bc812328ac71f844912c500e636485ff09a5) (q (ReplayFast.packedGroup 6 0x12c260cccb71999305e28084068a7f146429f4b959af618845ca4c15945e053c5a44289943a1ac414440e58a860392609c875095710942554c1186e61ff2262c7c308ad0a8e50e87c305461312604c6891442135c28784190d5d0ebe1ee83ae96eb0e645ba81fa93e3288434280a514522ecc5104171824a05c44f84bfd8dc60f4a5f9cbf3143d2c96515831f064a1b5437f87ed16490216042879c82bf10ec44c815e8c6707ec44684330c65042651186a7087604222ddc35f0b752f0650f83cd0ac12e7e323856492ef1a9c4bb4b49945e0dac2424abb978228ba55cc1e309f62d2235dc5950b1e2ae2210c421173d1ade35b8abb0d75132e2658a1c87f3220c1fc4bf78dc2135a3a5c31f06011d2650f87e70ac724e4287899c8a931d2c3a48562832b287c2a48764814b0294513819515ed2fce1e68562973f133c4198b9e8b770dcc36f424399260edc12143cf879e28820cbc3ef0b7502960558197016a287451682fd125a0c3450f8689079a0b3444185ff07f61b9c3f380a4949b293451641178d56112c2cf410d821a045a5f6c9390cf52fae50f868313092f9e510868303592f4e0838bd297bf078c4d08a6897bb088c24e44fd90fa13f2585c50f16152d760d381a295bf2d7456f4ac5958a1582317c72b080900ee50e88a10075187631780c50c3912964a684a497b728b4099874c97b30dcc36d4bd1815602f440a4aaf902a1a442128aaf03692f2e516830d0d792ece50f83cd13092b7e3228a031446000c56f81f88a97015c27d854a975f1bfc41b882897530f6c2d48390852306fc1908290901b228438388f1103e0eb421b89a110192e8e4928bd8974305440a7880688ab22341cc845503f52e6e517837313a61b7c0a78a22905710cc419882a87d710ec4e983ea86d328bc1b48a2f029e1b7a261ca1d07ce2284358843b09852e6614b898888af115c51542ed85da26222dac14f1442324c2da4b8d82a20be2028ca230a3e1a944468a08809f1bec52d402f805e013c0288a3887ff070435283fe96e324ec18f830096d30e6437d87c70fc52d960b483ac96ab0dcc2424b49940e209259aca2f044e2cbe51782d106892ca61af86d895af28bc16886748ecf2b5c3b34b1b873a28521d7c7a7075d24f6515836b0239242e4d0890a8e2f36fc6ea875d0bd21dc449e871696330f9425e454b8a961f92589c4e7097d2c2e50f87e70ac505d63f6817496031a9426c4aef945a2bae00f8a1e95cb2adc25c49f7844e173a34fca2708d221d4342842513ee1a7a4eac3e7129a0fb21e9c3d30ed1237e19888de816f02dc50f437386e627545154acd879a1a242554ac3875a0eba07ec0fd0f852ace451821508011d860508c43048d1cce3b08a2680eb01d451344ff89fe287a05fc7310dce1ccc05f40c18bf6030227cc4f9144115762ae8a1e814b029450f45fd8bfa289a093c31f024d2a6e3e68bb284870d6c12143758526228c383840086b70d6c1ba40b38c1602ca3f9c35b0fe519c63388a2c8a7301a429c475f8ebe287a41ec83d143d2a160348bf295032f9c5104a6f945e089c36d4271912a09c21e3c8b7078d209645b882494d71704561429b85362892057c7c7015d00ee01d8a1c94d3153c5b24a539796289242ac7cd10a929465ee8a2e946f2f7c51746278c4e289a4b2c965144d1bd637a8a269243252c490443f8d4e10fa39ac06f0e6928465858a26890b28bc24286da8c5b18b4511439387262892504ca2317da18ba1d4c1c1075104460888a268beb1f342fa47bd8f9a1ef2126c24d1bb5050609281410b3921be437820a91f328a471688f8940b2e8c51349fd8f8607ec37f86d093ef021c589458582a20d7c33a43a3874616124f0c30d0d79275e4eb8de11bc619046dc870c939b05441d186da936f182c25c414b829607ea4dac2050d4514c64e5849c82eb14842ce410594560b5c53782d2804b04145d04021804a00840ba4271914622842988270935307bc12a424d9bba28cc1264547943a0f8423885468ecb287c280899c87a72a6c3b2439387a62b2c1c949a593a610cc52d4963943e1a242a189b892b328b418681cc8c3318642be493d9cae391c49a8a4b1732379a0d6c1ad14410c3e49e830e925b24ec17e490f86be2c72486c22305f9237e62b8a1f18861a545c648c194560dac4fe484787461b6a412c6e31349206618f8abe901b253456c41ff945607fc0fc47f59456253454747f386ea2e023f1c89509691f5e4fb848e880b225420247d59bc628da1f5c89907d51ea61f487928ee71a74356832a8ec30cac577401596020052385c723152d1ad664e89c919722562340c1250a4a178233fca2b129a2f6a33eca210d222d2233bc45f04d519c600f8a1e8c63228c44c827086eb0cc41258c5f1722327c1ba88df1441183650f854312e5173e1408bf68aaf173433845518aa212722aac7a714a514e603583c9163113e62208630898f32ac4f044bf965e393a059c0b303bd0b3644182cc890328b418e8300889f359c385441b884206d2024ca1f0896150c02486811509012650f8543089601221ebca270faa1f8a1e3c7030fad0ef644c8480876f1a5450f43a980fa12fc07143418e0e2c6a19ac8a305262062182c1250e120b3a17bc3cb13750bae08488c0848b155c2aa876084330864514422b88ea091200fc01f145d) (ReplayFast.packedGroup 6 0x136650f896d03f60f2c562411397da28a2052c0a508ee136206dc0db036e044c4f280a68c1b183450f47bf8a861efa306c6830c1932e6219862c996f169450f4cb582b2272a658c88b04dd32be00787c1021532b61db85e4994f35c42f54a8b80ca2a2c1cd4bd386be19d24cfca1d07ce2f4c4cf45af8b5e2892652c31b0d791b0660787890d8131160748c311889328e34a8bc9170d30be62b8c2e99430edc5c34ba39bca374c593cbc5162e1e263c48d8293db287414989ec95d30c7c35e42b78d56150c15b4a738d2e1a0c0cd49e189f60fe40f1499986362782198cb8913320cc23c2c5110a1e28a41aa8ae88eef287c49c8bf28ed31e143bb8768902f28ac36a8ba3164d1b2e3658a2a81d303a45c8881714e6178a64fc8a304dd1b4e6498a21154e2e043228cab170d03f61b986d301fa208262dcc5b0da51ed62e087b49937225406746d386e60dac3694c999886035a0fac1f5132d1d3e218874e8d8f289c4d986c68097012c2cb45af8d121362217c8310b5e10ba64bc7d10939322650f8939191127d636c8a2106be143c4fa45c78de21a242e341898312287a329c65312d9324660489c8991f287c5108c8d8d222eca645c5e3170d32261e28b0a8f571eac4464c878fbe1d12620c8951881321611889cb168d178603e84370872287451181bd029e1782641ca21084a26cc33e4c81879a21e43b1479f929a1c1c3cf4c5f99662b0206bc0d71722205c5398bc8985f31c462f8817186231145e44c0b8ade289a568ca1f18861a54605456f8dde26cc568856e8e331c646174c738c92302438d8c6f18e531fe3248c090e3627246394b2586362c9211bcc71046d2c5e6cf8b16963f367c58f46c19b3e1b024eecd9d163d1d064ee874098fb27746c449db93b61d02199cccb06652e066658b808ec31d846504c4d8ec2328a005c761001502860508ca09813028465146498142002a05bc0b70c910cc605b8c9e81d30cc4074424b8662092a06bc0d701d123b649d831f0d790a9e49c88ec817f02fc50f4137826e0a9a060c5f9018113f65b384fc8e07018c3814b0f80ae302234fc69f1441242e031890a89f32c3c51240518b9601421adc35b09f12a6e3918a9a8d731ae45104aa5861a2a9261ecc4d1449306e0a78c3c8ca3194451649af8fb6306a343c9af0d0d2da60388b6897472e8c515454b80b2152a542c065150910463e6841096c70c7c5b14ab3863e2aca1e3c721078d29a63928a6890ab171442a464780d2191a5e9c52d17a51d6e1e5875b0eae17f2476c50f0f861bbc4d988ec8e4f1c9c412c7db10490f5639183d498f70e2c2464c7994c228a263bc425159931d622d8bce9617287c3418b0a98d7317c1db8b90985f1c6c617425f8ec2335c6358ca304be2e4c64986b498e72e4c12f4c2f985e097a638c0d70495156e380855a98df288c6548645183131b61b9838a951310ec4e98a8898d7002c651871a852b0a541374ac5958a287a54cc0170032004c1b989d303fd2756245833a91f307bc2b644c78a9a1aac4ea44418882131a122c8e7048a2a6246cce2d0ea617a446c88f898d301f41b98ada8f5328740e587a8950f2a1c50f4c67906602ec56d4c65929a291a4a1c40d1476250c3ce4b3180fe2cc2631c543143d318602380e6981b0a0c13740cf810a033a3ebc94d13ce0b640fd456b853a228c3eb44c7981a131a08aca21143e1a0c2848609022a15aa62ec06d00ca29f23b3c3ad0ece25e2552c93b154a110a0e9c3ad11cd06e60dc81d312e1316e06287c298b306fc0d14c55944a1fb45294c53839a1af43f5831f04a513763e484dc98a3287c4b685430d0625cc0fd83cb07e6313e29e851112760aca626c475183d206e51489b31035312e21d8899103d312633c8ab50c99271618f831b0f39132e50e83e10d56132a3ddc8b70f76051c4e24c478c7e0caa042c0850f25310639188bc896312c45114b4b9442108c5a544a3879a128a3e2ca230b821a9c3e24651863a19425f3ca1d013a0e3c07644fd83c6140427e45318a6228b2590c4d717cd1be65c78b210f121be261fca2d027613522aac8830aa92b16562856693d711a44f54c3d82a2294c5104abd93ce2af45234c3b8d2e1a0c0cf4c3986e6121261bc293016a089c13a464780e2191a2bdca210d2215ea61ac2350ce92ce635589ef139e252c59c44cd87ce1332619c28315b930c662b8695184d30be35a8b92985b324c35a44c5898a28aa5bdc88b04d92d8e1f4821708011ea650e8b7b0f522d8a615c5fd1441237e46f86488daf1c1436b49b5936a0932548ca1f078226ea4f9c707129a2a423a2c70713e5041651581f305ba04123a0c7410e8a1e246c3499f933e28720a2c51f02892f5664986b4913b28ac4e98bd50c651c0e44e87030e5a1e4a2f1c3310bc50e061c086c8985310ec266c8a109990e060f7838096f7012c1498b62955711a4555417186e605c24bcc3ad16f625e2500c22708b124464ed87471b0e122450046b794521ba448886b6941f288c655814f1926335450745b5944a335c2da8b8094331f1c50c4c2798be2e42612cb93066616d466a46b78d6e28a2611cb11046205e21fec3fd1449308618f8bdc837f06bc0df8a388a5314a4514481b945222dc40d4c1f944a1aac26c4b47968e289260eca270f8e134a60dc8950e02207a258c6b10876))) (q (q (ReplayFast.packedGroup 6 0x1dc51583e9143a01cc516807711060a6c51583e900ba05442e585cd162e036c50f8a1d013e220c2128acd01f2039c24988a300fa0d0436f838b0db608d455b87b9091a24b4370850909d1036e40a8a1e80bb287c1f4807711060a6c51685930fa2287451585230ac2027c34284250e0e017450e81cb1106109434287c70bee09a414e80db143d01766f68acf0ade38b46db8e8b0f96359c5e78c711af619046e58e5f0c4238f41e68acd01f2039c24988a300fa296c02e89d3139e2c9c62184ef01ae099c1af89b11736149c4884073945215bc3dd8227067a2eac26b809f050201cc13884ab180203e412e8340867b1a145148077145615bc3838593129a0cf22b0c815143d148e03b801f143d11ae30e81fa87a713cc36943c784460c62124c6f91b7d01de51780771456096c5138077049211842c985cd14561c1c342894d067b163c2c48a8f0c9a053c61c424980ee28ac12d8a29144e2b3a03bca2f0eba28ac513822700ee1c1c4e6894d0b1e2a3a03bc75d145601dc45b897480ef1d7403b8939143d01de35d8a27078e1d7403b8a2b0b261adc19e8bc307a6289c3ae8077044e092458e43d39446274c0b481fb07920f641e987830ac10f4e5158a2313a605a41d6897907a61ca444486e303c6148c504863508d515862b089a08493287c3a4850f04911aee3ae8a2b12261aea46aca2313a61ff222bc1fd0f8101de5158a2d0b261a1458b8457116e22e43ec8acf0de201dc5a6864c88af164c5158b170f96089c3838b8b159e0d24511837302d20eb45d188d5129a115a5d1c6850632088c3a48b2717f92e2e5158b17044e2b3c6088348962f054457b475d944e28a43ae815115e52096499853c8ebb28bc5158593144e28a45168b171cbe0f1c6f68dcb044e0d543e58b8b163a0d241b987fd02d2289c5148355044e2c7451186451952116c5e78c710c921c745798e8b1ace18846bd8e2d1b72310c06b8c0918de309439b89db15a612245e28dd30eba17a41ef8824971728b42c98a270d0a2e2c5148a27159d2e2e5a685890c992d3651585931446274c3fe81690b260eb43e8822714561c1c59384af142a2792593c9a1125a065258bc8d70fa21d32412ce3d14561a8c24a8b8a878f28ac1e385cb09f62c5c4128974962f289c1e385c114462b3c51449e5863e0c943ce43c793ca28ac4ba87db078d27965138a2b0b261a1451487070e4622545178227145a04dc56783490e9a0dcc0b487fd075a25343ce491199aa2442064ccab0191277e1dc811f0af124466488c7f172624424bac3e517dd23ee4f882ee90ff20d43228ac0906f273c0c84835971210aa0eec1dd16991ede113835512e91dde1c486e10bf91ca643f87a30ec51c5e4008bac8cab324c35a442b995632cc215833283630d9c14b81b081c72fd407142bf876e1b4a018c57f00620afa26fcd6f09bd17de5ff8b1d06aa2c522e3c3b7171103265c480c88b672e24279458b906e2a4a2b0c523177513a650f87e70e5103f662d80fc80ff020c03f856089cf12644b444df98fa2c9a25fc509150d12ae44184aa890f20dc105447987f61d94378442b99262e1a1eacdb90e2d0e360418a1f0fce16ca18cc319143d0dfe6b78a4b18fa2e8a198c58b1459036e1e680da8633143c3bb40db90ea11a434280db13d50a6e040807f095509f623c8e5f090d099e0408afe84872f3c06b8c93193a32cc5108a1d0486246c08081868057053c015421b80b2016c2e3417b98ae30bc2fb8330817333042f68a20803b089c13e8a42802b04ec50f8a29002a28844018a23159d005609d801d002a28940fe80b881b703e460940b9944e1f1c4388a1f0e4625341ea88950e0e2e7405c860d144102e644a8a270f8e21c41cc815d085602e406284df144227e426b86830a021b1200ec015145e04ec5128a1f003a006c0fe8ab502f628a409d8a25156a287c11180da82f7289c4388723129a1f1c44a8707173a05ec3068a2082f70e640ae85330856122c05c8951143a137c51083a313be13e20aeca2703f61b9c61541418be217cc3db40f789ce28c427484be81c72f1410d8b1681b728945678af71446054435288fb0c99032665986d2805b255462040218f8e123200ac13b143e28a400a8af71452289423481510b5e1a945678a22802b04ec14d8a1f145628bc0fe817b144e1f1c09d8a25053627bc4f48469143e1a245158a2f1452007400d8151187a16bc0e0869d0d4a288c5108425002a0d7c4d68bff13ca0fdc5138a21084a28ac1b58a1d10ea28a435e8319062609a413380e701c601e407b80c901e603d4016815d014e0e341bf8a38802b289c517813b144a11a450f81510b5e1a945118a21084a0dac0e08689187a287443a87c71452088c39a869f131a0e1436187d3047625b43b98835168a0f7c4a3893b0282036c010801482f7288451388750f8e28942348a2910061094511836b0dbe0e2c3dc898d0d8620c465d8a2710ea0e144f789e90d1228a40e0869d0caa279435e80db02f606da65dc6e109f105ee160817a93cb24ec391830d081a32021bfc1ef06fe1b2214dc13b0446287c14d8151144a11a451480af13c9277e13483a885ef287c49c89df12da0bdc0fd410594560c6c0824c9597520cea5f6cc6f192a1ad2255c68509552d7e4d38b5e958b0d5458e49e595ee289a025c3e90095) (ReplayFast.packedGroup 6 0x43c64887370e8e32ac5168a1d013e397c6f68e2d0d76289c6db8dcb0c8212243a885e9039a0c1c1858439156e1ed4257832300ee228c3a4827b018606040a989e30306324c66a8c9d172632cc1bd4077812225343838077080110e6514830b060e027c6e586bb1b6e32ac6b38ded1c5a18546028b1d052e0a840c08c931c9e32746598ac10c3a236c52587b111b238c43c08a3d05ea373c3898dbf0b222e5472b8d6f15e2283c1d38e3c86f7187455386f906f5043e04889d30b820c6451487cb145a1c1c50e809f00e61aec51381cd1276185c4518749134e09ac34c8233046201c423f843910460e641e5844301861fe43fd810f195d185e18c8a29039a01cc35d8a27143a027c04889d30f961c1c52d8a5d0c2e289c34185c100e21824327847e818708c41198a1d013e0e7405980450186039a039c091172e0c644888a23145e287404f8a2d14da28a43e581cd143e024441d847f00e6228c3a4826b046608c421c8b3a80e70c645148a23122228bc3e58091143a027c53681cd143e20ec23f870714ba01ca314c8d90c5124d672b821d095b1644389447f92761c1c483847f11461d244d38699095a188c237447f8e0e26944e98a7d08fe1f3c442826c8873287404f807d087229044d080c3040202ca495ca9711d22dc404248558cd221543f34911943a289c04f8a6d145d1ec67168a29116e259c2c8871305ea083e107875f8ef623642248e3c87bb38c445b4091863202441ee8a290609193e28089a0860b28b4515831d060a1af21eeca2d14560f7418e84ae87bb28b409983dc8c0335ec310874681230c645148091039a0c165168a2b063a28bc30087b505422c72048ca2b0122214466a40919b9628b418c8a29145638fc2248ded1c5a0c1451386411b6e287c00f8d7b1886091c5e780d7181231bc38d87cb1ace1cdc310874709122e4c30e87530bd21dc472f88db14962bc472b8591041e0bd432780911c6228f46e78dbf172a35bc2d88c931939045650f875f153a045214ccde105311dd63d88e5486cb0d943ba490b86ca392246cc9350ee922de49a8e488eb337546f3471d9ba61d62324c6490e39002e005871c8e37192438d48ad80161c6a3c0ce8b0f011c5674587148e273a2c38946d78dae078a444c06d151504a60328128885f20b421746ed8dda28a243bcb01144921ae5008a2e8b8f035c2e340d581aa289a015c02b1445015e02b8c888fa32d5c5124703994a28b2030c0610e051f360308b0e8f6b2b9451647ad80c2242a038c07114411e266248a2483eb07d45154783933228b23bec7b51449152e0358b6888fb11f42a540e381c6124a1eeca1f14461704353845b0b5d0c165178a2b145a0c645148281044e2b3c1a18305026612e2182ca23060a1a9c50f845b14ad0c165328a1c85ab28ac1b582d5156e0a844c3429b94461d3c182829a81e71a9c22d83dc8083287407980410ad5058e0b78163068d08de11b8b908ecf12243a945939ace164a3b1c8a108010c6650f8543143e1a0c18c46ed8dda24ac33d475d91421e6a3a4c895193d1ca61e689848e171c8c53246fd9446274c46a8b64825301bc09446f99ade2e546df46e3912a1c8c56143959446048c1ca44d1845e243a1eec3dd09a230a236eca231952191462f44e390ea27aa07bcb1309c603da1eac6211af62b4c6078e3f145211247168e8b1ade2e542b783d50c82372c46c46bb945e089c56242438ac2090a35bc3cd08061d8a347cac10c391a1e0f782b48bcf0c3449d85e68307060c435464780161c6c64987608c3b359c6bd8621178d17ae1d6868e8bcf21c438545c999421bda2c9cd6f17290e364f4838c8b1f0f4424f45898dda15b20c3c561030d15be4ee8789163d15865f284eb17c50976441825d010d155e10c8a268a170eb437e81fa80e31a0c03480710a15124e6bd8bf5092506160c286068aab35c46c185c88a4707040e187ac89df33043238cbe89d301bc03884a08957289c1cc80d4892718845e24479944619146548b891966246c6498b86885b359c5df85eb163d0fe6516813309710f1e1f08160871b21dc343433d9926179a194c42d082a155a162cc0917aa309214dc6390651099e5258e8b1159036e4e98439190d035620e87cd138501de06d80770432287a03bc0db0f96220c03b846100ba28b450f8073079a13bc06a868504ce0f3418e82ad07f1099e3788501071a2a0212ec55503971b8437840d5945a288c06a8a2d063a1f2c50f8883079a150c156847881ab28a406a86f1000226dc5728a5080ef164c02e8a2d03960174516831d0b2601dc0a88c9680ef01745168077171a2adc25c407780ba036c193836b0716220c14d84250d0a01dc58a41cb944617043e884b881b7289c02e85930d0a036c51185c113a623540b481cb08ee116c2348461143a2f0c2018267075a089c22c8a1f058a0f34039876311ce1d9c49d825c84cf28a41e384b884bb07bc3be41cb81b6164c51185c100ba28b43e884b881b7289c03bc05d06d6089c342845914520f1c25c405d80ee01742308a2b01b628a43dd897481b7036c0e6893b0329036e02e8077145a220c37886e1154a0732039c721134207343f385011276267202ec05d1446170403b8883053628ac2c988d513a605a451687d1110628ac1d686dd145207ec3738a2d154a0bf202eca2f07ce)) (q (ReplayFast.packedGroup 6 0x28945168133064a1272041c355045e19d203bc49311b501ce383889510550046066800d144a287404e81c30022287c3838a2d075604cc469819d0852054434b8a23021e274c04d80730f8e2254391807680e700443208dcb179e003450e8c4301ae289404e8a2d11a616d466b8c711812070c64986b5172635ec5fa80cd075604cc2148a23143e067434b8151021e026c2c9808311b6097c30080730ea237b45368a4b1b6e253c1be8dbf1b9e28f472f84b9039a11fc3928721001e06b41f88bba8137274c383809b0f8e253c3918c9a821f18dc5bb40d38f8e326a066c00d144a28b409984b91455020e31089dc80e718846074011945a0034512813300220c942574011801a28b45128133125a01cc0068a1d145a289404e8133038628a45278a2714da067450f8a2714520d54113801080e728745138a2d00e60034512809d02661c1c0e18a6d112a10a451189d301b6287c0ce87230e4e020c0068a25145a04cc25c4083810603340068a250266253a066c793004a2a3a041c93914b2141c1e28ab880e700345128a2d026612e451540418e260bd2008c0d3019a26a42df400f9c5a060a006ca1f063228a40398041145a003444c8723003e003c18283af0e0e11d40578acf07c621c43de87c7091605744f789e90d061f1c00885090d0620c4416894307de18fc5f08a868023281437084d70361003e00f88991446170435381d10e461f2c438800f0e0e1f1446a892a801f1f1c51187cb0e46074435385c1113228ac18e8651120e01c42f388c306e60a6a006ca2f143e28b40398041063228a40c08a1d013e04fc09b8871003e1a0c0878a2d00e622540208319145206043918871003e1a0c09b8707143a2ad44f489ef010600340fe800f002204d4059894d084e073406c879d07f60ecc26b86090a0214240f184110bcd020e0398a2d00820c6451487c7030204fc39188710372087403989ef13d228b444a80410f8e060409f81370e46007c341870706e60d0408f88f100fa20c4416894307de083c10285cd0cc612fc0414205945a01cc0208319145204fc5ff81cd040a179a087ca9b021e1a0c38388950f8e0dcc478860d0105043e112800d001e004409a80450166109c08742258f8e1c8c43881b9043b1b6c36f8231073a07341548cae841f09a44a687a8840b18fc4a041b9959e1a0c0a881530f8207341ce8001120e2ffc2fb848d083a06c63f3811483030c643e58a28828738b40c08a28827f287c5168073112a01043e3813f003e1a0c09b8a230e0e274c41580a30b82020c3fe86a90d36050c51185c113a61ff434d86a90f8e27a432d80c30a65050e057821f0cb2030c29940838e4621c438388950dc60eb449588e901060f644738223150e1b84482413f86321f2c5144137863228a41828a2f145a0c645148a1f0d06083c50e813f026e28ac0a184b8826f04dc2a181b8826f28ac25c820500820c645148a1f027e087c0398a2d041e288c34181370d5206c2102ca2d14560c645148a1f1446083c09f8683063a0c040998a1a8187287c0618933065504fe516831914521f2c0398723008221c45118a1f0d06083c50e8ab513d227bc102813f036207040e1864d10aa1b84122420580e628b45158a1f063a288c1808133100504fe515831914521f2c25c8073143e01043918907145a24ec34188950f8e088c09f80c3096a1c241028914836328ac25c8a2d12760c64514830b060e28ac18e8a1d0362287c341809f00e6225402087c704462adc0618b23096a2624384848f18d2144c15086d8841f28ac0a885c1145e288c1b58b8d05aa1b7a102c073008222543e3837300e2230a0f5ce2d145228ac71f84490c5106e60e081c30cf1065e50e809f13d901060208a1e830322dc4b385910e26083c10e417f9c5a28a46e7875914961ec45788e310ef628f43c08ddd05ea2114084c71305c2262a048c30d15cd019e3c08090809b1c4c17a4041863228a4513807300ce01045168acf14461f1458b89d303a204243a68bfb0b2a1b8a020c067144e28bc1138281063228a41aa868300e628b45678a23162e274c3838271039a06043ef87db0fce28bc18c8a2d143a289c11385cf050209c40338707145201cc34183550f962b3c5118b1713a6073404f8275009a24ec3918a270502215c430853311e20104131825904ae09040f7864302fd01360c0886306e212bc5b187db0fbe214c14b893b06160c1c39186d90a4619cc41e876f166a07a412b8197009a26220c0ca1d013e289c14082750b9e1c8c299804104c609641208643129a326a020ca1d051e0c2c183809f144e0a045cc81b90081019e18c8a291456289c0398acf14460fe44014041944e20a4478856b0082019c0c0419784ae0954120864309ee2a4c03e8433091e0fa41fa41839c621ec2033ca2700ce099412c418187d21e6c1d6820503f209840f5407380e6287a098c61d019f1d4446d85e904cd024625682f480e701cc0488a2d019e007c426410f81b20fec3f3876e819f033c5168a27021e0894114860b0e99043e0678a27063228a451682810e9a09b413981311002084429d40cf81222134039c0730ce201cc50e8293144e027c21e407380e628ba061ca1f09fe14240cb8a8680ef23c40678841120e1d2a039cd7b063228a43e586211ace2f3c63880731886035c604871b143e) (ReplayFast.packedGroup 6 0x2bcc5138bd1155e287446980f7033a28ac4a687071c7a36dc66b8bb90496310c0748c0918ae178c34a8b89160e2e4c30e8d7b0c42359c38d83370e8e12243488425036a087c40a888318162a1472f80c91bda22540e88b2b10c611141278743061e17f44868972828715843f940c98c821d4c7168dcb11b60cfc38380cf028628c429380c9113e26920cec1cb145a2bcc6db80f719ae2ee41258c4301d230245128a1f1442289c5e88aaf143a234c62b85e30d2a2e245838b930c3a302c7168d7b0c42359c38d83370e8e122432083af0b62164c0ce87231cbe06c20ceca25145a287c51081cb15e6289c5e88aaf143a234c07b8c0b0c8235ec3108cd71ace2ee41258c4301d2302438d83370e8e36dc2448c570bc61a545c48b07172618746e588db075e16c42c98dbf1b9e06744a68a2313a61c1c7168883084a1a4472f81b1112a074459580d3088a093c4b9853f0e861504133419d9cbe0672133c8f50dad04266bd8108839728a425f8a2081ef12b451083f901ee220c2128d671772092c50f8c43102a2abc1d280e908be28745e78ded1812099c149871b0812287c1d28aaf143a0a4c133881508be1a144418425036a19ac32f8a2d17b62bcc1f789a7133624b430688c712fa06540e581fa8813335419b8a2d1cbe007c57980c1134e315c6db8c0b1b96231c30686950efa178c2ea8b89195607ac21580c90bca128a060c36b10d60e2c1e1868511061094193852b0dc2135c3038bf10d5e2c5406083c90a72117c37885d3143a08041498c6115750fe650f84ad14422abc50e8a2501ee2d1c1118267102a10943488883081228b41f78af307f22c743e38033165621745ff8bd90f7225cc53b86e1120a0fca204ca1d14560ebc5164267897e28a2127ca1f079a2784133876481ef28842568425087e03dc1fb8a1e81ef12b451080f7102a287a07bca21095a288c1278a29087e28b42778a2b13a638f46548bb9049619143248d6719ae0cdc22f845d143a234c1078c0917da2e4c4ed8c571886178c50f8695171216c46b78c7d0d82119c2318e5f0d2210940da821f079a1f1c3208bcf1c5a220c42e8af318ba133c6db88c71b960c7c26f87510012236c07b833f0ee21e0417a87130b22395c5788bf91b9e36fc5da86f30ac2175420489730446109a277ca21145a10fc256846708c60c6c267ca1f079a2f74156876513c110fe1278a29144612b44418a21084a28b457984cd0d0a170463186a514ce10fc33c89fb143a08d41f788c7143e0f34213853d032a072c4b644cd99522ee41258a21144619143248d6719ae0cdc5128a2915e636dc6f68e2d110610946e58641143e310c34883cd155e03a450e8bcf18122fb45a98b1107de2e4c62b8235084e276c34a85e3118e101c24485c70a121d442d885d50bd235bc26f86f311b62efc5258dbf1b9e28f472f800e836337b42248af71b9636dc46d8dbf149606c2127c4ad099a288460584cf044e11a422e8a25143a30dc1278674899f205450f44cd895a28842668815143d133622f8c0b044e09b41278674860f0c5418386bc82cb287c1e686911446285c5ee82ad054a1d945a284fb02ca223465c81fa897f323450f44ad944e2bcc5148a21143e1a445d944a393b635bc26f8bbf091205fa23fc563143d11ae1228e2a8363373c3a98a3d0bd206c2229c4ef0ba9114609686cc8213164c1ec40679c7a28ac7168a2914962bc43bd810900cd09de1478276887b288c0f185db0a3e28220bfce2d0e3a17a471e8dbf02fd10e65168325026612ba1bbca4b001d095606b8c9d177232cc5538b8109de09520dcc0a10e35050e71680e31ade236c6c18a4b028638c451e8dcf1b7e18845c7417f9b9e05fc5db81b884af2ee451e87d504ae0dda20ecc4f150d106e05a8293087909de13b8274882b38f4716856f0e3a033c2f4817e882308cc118853087f308cc64243f188a2114c36a43ef827204ec611416d82da2c920e5c689144e189c0e584a284cf0f342a282668067118c01943eb8896209451d417f9c7a28ac6ed8a330c8224040bf40238baa008a00ec0b500390b8662b82e087b338b45148a271b6e038c6df871d1b9e17a43ac8a4b001e2bc451e877b0213376c6ee8a330f02213c08482f487ab2d040fd43af944a28bc1d387d1046608c44e5437b92ae11aa1b8cded019d0c8e272841a86332af409d81391636230a180c89f12410b8650f8c430d2a322a16ace51092a23cc63242a98aaa36fa14dc94d0a4a103a146c94d12fd09c654881e284d304e424e410182021102133c54113c109962c989dc84c71bbc49c85fe84c3397c0674259979e116c3558431099e133212bc1010ac226d212ac5d5016d09162248a3e845314944a683e70d62103a112c90d157908761ef83b50979083e1258c44840b08e427e40dd8c72037411d41eb989a27220e8c4631431070e56f85c880e71f1c03941b994962bc4033c753147a17a4718877b1c86396403341b191b238c43c0890b126901ce4e98072835b105411d41a187aa28aa0cece2d0ea62fe419f81ea83071f1c2fe41818762043a0aec68d07621034437413f988603a209bcc6b192104d63ed83ea809b175c02640cd851a1742008c00d145a04d40088b97019904d6512814f034103360068a25145a04cc25c8a2a809b1c54026409b8e0223aa008c011001a))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc5118ace828728a425f8a20826328bc5138a2100a205440a7815902ae288c50f83cd0d2204c4514835502ca0c6c0a1853082cb28ac4e98b970a4a03dc50e841b10f2285c0b2831f02f624ec213890d002a272c11781e903ee0aec20e85a9102d05ee50f840707e21424280896d03f613ec29e883910fa04f42284143845a260a098c4bf1441040e5e78cab1772178c6498b871446090c1ad4101943e1a444b988950e460eb4620844515461c041fa81e30a02026206fca1f04721a4444a8723142e25cc1d688bd088a2a8c38083f503c60814081809881932f3c50e83b7020101465178a210362183402840c18b8218dc28e89768167289c40a8a1e80bb21443264051944206c4199868515e6289c2128883078601440a181311456030419980c900a2372c5798a271106288421281b10d0a11a4333865d0cd237b40bd81b108b628740648667018228845168333026228ac383894d00a22bcc5138883084a1a14133805d150a22a42858799097a1e8c44f8a1f0166037c0da417b846e397c0bd4143810e12a40a1830104c208d42468c6d18cd04c60608051144206c419982e30e4204c2060ca2106662bcc5138345019206c4516833315e6289c5758a2100a203045158c630786220c21286850cba11844fd8235046e0e6424685fd07161b844a6811f03c61e441f64345902a287a130cbff068908de1e48b31093e02341c84051944203240d8833315e6289c32083c3110610946db834b1c5a1a146b38bb90496288c65486450c921a941a78d7b0c4201441ef8561079216dc079808709c6127c5e7866f0cd237b4046823719aa302419b8c6f0e8e2e4c244861d06da28ac71f84491b9609821b6c525129a168a1a7ca231442289c1a78815143d0d3e0d88a2d144e2bac63186a51442170444184250d0a27ec11a88c7069e06c451689fb046a318c3528a210b821a1418d830f0a6e2d121a7ca2b0a4a09742d08a74869712fc510434580ca01bc5824333944212fc514430f944e109444188c70602223422a839b01760db41c54301944e0e64441842508de07ec1878c3483630c040d88227068906c60d88a1f14420324513886910290c0651084bf145106c60d88cd71ace2ee41258c4301d2302438d8337143e28845168a251bda0c045798a271b6e372c5578bd1181628745e788cd117e0ebc62b83ef145638f434a85e31af6324c2e386210e8e1ad41e984891726397c0844301944212fc51441b186662bcc0d88a21143e03245138869102906c6516833319ae359c5dc824b188603a4604871b066e28846378b9313b6287c5128af3144e0c045578bd1099a28744698c570d2a178c5c485b115e636dc2c98dbf0c3a38b42448a271bda19043a98bb70bd2292c0d84333945212fc510430184c6289a0e8ca07081506c65798c0b144e19046e58dcf147a397c0074175944e0dac1938c7a82171f9c0f189a114e103de51184330c7218b2072c34f06c20d2a064ca210192183451080c9145a06c45798a27078603dc085872109ae397c0e88ded1106109434280e51b9604c4515894d04ce05ec1e483df010e127c16686f1011a05d2072ca271446014435285f500ca01ac1ef89a1032a147c50f88ed01c905ee5dc820f145621345e78c0b1b6e18846bd8d670496072c03785d514060974655864902f607ac65987370e8e12241998c9311bd099e3908685039a24ec133413195e6289c44184250d0a0dac19383470f721cc439781950de1042e0648a210c1a03dc0988a2b0e0e2534542884d179e03240d88af3144e07446f68a2118160f0c4418db70c4235ec6b38bb9049601446e5814307f228840648a2d03622bcc5138883078603dc0988a2b0e0e2534542814300a2213450e8301084a1a1402e84bd11521e5c085889106de0ecc05943f9841e302438d81cb00de1754501817b1cbe2c1c39b8747091209746558cb30666324c46f43339c7a28ac199891b021109764e985250d4a18ca0e5ca270732220c212846f03f608d45ff8afa8287289c2e5877709ad04c60648a2103622bcc51383c31106109409881cb107504c60648a2103622bcc51383c301ee0b8c02881310f4e0f7c4a687968263032451081b115e6289c1e18883084a1a1451186a5028632a45dc824b1442288c3228649145a06c46e580f701922bcc51381d11bda302c7168e5f143e2b443be8c09026604c44838480828701441e4825d093e15340a142e395e6289c4418a21084a0dac193838b118e0b8c3d383df121225543cb41438a3e1682028ca270732050c1c48c3500a20c3e1af8afa84cf2a940ca86f10e5d074623480ae82170eb44a687968167109430486070a222ffc5b9810b046608c4270858f0165072e1b58327068e0e2c3dc8bf717e106c651084bf14510676383851b18721fd2098caf7144e190444184251b6e29a43428a2b1c7e04c411a814306d60d1c1c587b917ee2c520a1ca27084a220c4638a23107601442fa85fd0dc22f7a098c4490c4235ec6b3865505f21cdc6498747193a122436e8130819303dc6bd862119ae359c5dc824b188603a4604871b066e1d1c5108a1f0d22072c5128a2d15e6289c6db8c0b084a2abc10f81b517a2122450e8bcf11a6315c34a85e317122c1c5c9861d033a28ac71e81b10e46397c6f68dcb0192050c08441b1944a28b450f8a210396) (q (ReplayFast.packedGroup 6 0x169c2d586528013003c510860d00460144012800f1442002402e8a2f02a6289c2128883109a28744a687070d0a00cc02683c907be2a1404382cd093e0dd4390845f0fda268404684eb04d6039c290859d008a0e72026c0331bda01445108009001e009402e8a2f0046302c6db86211af6053c66a8d671772092c64981b9066e1d1c24480a1109a2f3c0a881cb00de09745018cab18322e4c0268e3d1cbe310c12a8dcb021101360118a21001e01745178c0b1452289c0e5806f00a2109434281510892013450f81b50f6a2ffc57f404d944201746058e2d144e19046db80090c4235ec0288023004a003c517814f19aa359c5dc824b192606e419b8747091205440e5806f04ba32ac0508a0318322e4c30e8753006637b42f4820f11be283c37b8593089e36fc3878bb717f22364026403394420174019800e809b288402e8c0b1452289c71686411b6e37b451e8e311216259c0268e530f660de46e5870c80bb008c5108051145e29e411384bf14520d22012c023001e00243108d7b144201446b38bb90496397c517814f19aa324c05081b9066e1d1c0128a271816017462b820f193a1ad46128a1f18861a541d285e31bda0f4c0d0405d804600945108c0b14520c12012ca2f00a2008c53c8a21044e116425f8a2880472884007883b145e28840128c0b0012003c72f8e2d1446289c2fa83c30c8210944418db70c8a2ee41258ca90c921a1402881511ace01746f6807f0e0e274c352894d0a4a03dc37e8a1f15a2150c6048bed058a1cdc4ed861d091203a439080b3017e13f401187d71b960b541cc86cf016e033a074ca8511d102de47a8e3c816726840e6893b032901fe02e8ded001228bc72f8a21004a302c7168a29144e19046db8a230c8a2ee41258ca90c9201446b38a2b1c7e11245688c0917da0b1439b89db0c3a12246e580ce80bb2884012800f006711a40594025945a003c5118009145e1a941968a211076089c3228bb9049632a432486850c4235ec02881511ace287c62184bf15a2150c34a8a291c5a30245f682c511fe0d5439b89db15a6264460780f701be37b40128e5f1b960d24019825b043a26843518495032a24ec15681cd0592315c71e85e3019e11e41324033944200240078a2f097e28a4113805114462ee4568824b0c8a0b146b38ca90c9230245f6873713b6009472f86850d4a054450f85430e420d544c880f701be37b434a8c431456068423c85e318ae0c7402e82ad032a1bc2012ca1f0a86288c0a884bf1452089c1aa899101ee20ec342832d0d4a23fc1d683b50d6e23b445e40239442003c3428598801f28840078a1f079a1a442848b4f080e088c496400f8012008c1d68a2f1cbe18846bd8cd71ace2ee41258a2500a2324c0dc83370e8e28840a780a118de2e4c5698c0f144619146548a1f188603a42da8d6f0b2615bc0078707016e37b40808009144a01445178a2d00460eb450f8a21029e288c66b8bb90496324c0508c6f172618846bd8d6703720cdc3a38c4301d216d40078707016e37b42c98e5f15a6303c09984b91c7a009450a82271b96302c1ec4025944a01445178a210012053c5118cd71772092c64980a118de2e4c3108d7b1ace06e419b8747006628b40118c4301d216d40078133129e073449d84b9101e0eb450f8707016e37b44e98ad30b2635bc2b786911cbe303c4f287950e4204c450f8691151e11fc287802500fe106426288cf0cf904c60988883084a17fc3738b3103f504c66dc8dcb02fd040662b82e104520cb425f86950dee2f3c716844f1b96370438e8dcf04ae17a43ac8376816f225405b400f943e397c6b384bf001e37b40d040b78e463204476879c801f285c007402380ca1a8c00486211af6335c6b38bb9049628940288a2f192606e419b87471442053c0508c6f17262b4c6078c4301d216d42c98d6f0ade1d4c50f8151144618e434880231c5a01bc2ea80331cbe1914654813108422f3c05b86f7089e04044e980f6826301445128a2f1442053c0a88a23143e18e420f823b06be289c1138a4501ed04065158e3f028500ce51084bf1451008e20f89c6801f08e444a8723117a0eb4640810104462dc2004cbb90496310c0748c090e3604c45108a1f102a117c5578bcf143a1a441e68425110601446b38a2f00120e945168e5f1bda007c46b82931b9627ec62b8db71816269c32082310d2a18342f18e2d118e174c2e385d5160e1cdc61289db09121d442f4800f18c21f02004cd67145e2ee462180e900a216d46b7824b181228940a78bed184a31f438d8cd7066e276c3608a21144619140988a1f0d22054435c8ca919262abc5e78a1d145a397c21c8c5705c21a5437b8bbf085a008c0288a2f144a055c0988a21143e1a440a886b914522abc50e8293087228b40a78a23102a117c21281b511061f1c019846710d2133c127821f063e0c6c49d842712660024515890d0276063465a84ed0a4a274c1ce829d01ee0fa4109859d0a762a0a011cded07de372c26a8022801f178c0748a23195211e43228d6f09be236c525800f147a373c6df833d1769056607b846e80cf1c2440b40239c5a19043a985e914562ee420a88db1c9e394403389251246008a0a1c4491b822edc19f87710f020bd438985911cae2bc45fc8dcb1b9d04c65168a270286287c5108131144a1a14028815111ae) (ReplayFast.packedGroup 6 0x1b4a133c897124100c659880310b39021e0438a2684cb289c41782fe81172cc40454261944e26cc2c4425d91f206da12bca1d1142267a12ac4c702c1092651389b314fe0e6a0a5c8f10295032644a89f28047119c0114045808a2872012c44101920092121cca7049108de11b8a2684832e9c1c5423787360e641c040e18d2214242af80e103f508b62bf82d0842735ec154420590ea221429a41e9889238f4477405d897601720d8c505153e0b6202ec4b70771000e10281e90362288c0018a1d14562d240a8805c840b07a451581b1144630520f4ca210006287450f8aaf144d06c6001832c831b292c0c2c37d0ee205dc0c682f4808305fc0c2804083431c4c4778186833b324c35a4195894e0cd44428272831b2bc40bf8712830f396428141859cae1c520bfce570a0505ee6b88c7c82ef397c3c041659cbe1c420a1c4890e3904ce607875082632e24583412386be2374343412187d6287a02ec05d1449043e0ce8a2a8213170412e4083810628ba081c889144d03064e980c081bb037451040e984d228b202dc10f1441015e02d805681630d7430040918e321802001c009000628ac5178bc30122288c5a48153015a12fc51040ad945a28a4526801514c102460048a2d015a289451080910276293c25f8a288123000c0568a25144228ac517800901620244168822d03ca0b1c4c784bf145102460588a2f145a000c0048a2b090a0af404884bf144102460488a288163000c50f8a21145e28b400482fb0d221e1411186bd12762fca056ca2f145a000c0048bc3143e08e40818a2b0a861a943448109063e0c6c5108803015a04ec17e896907a202c41f485970a3e285c028c72d00a102b60818a1f000628bc0048a2d178628ac084831b1442200c60a868908d2150c53389ef13d217043c286a5063e279c3df8239142e22540748a2f000600245168bc31456287c08181091442200c44a868908d2150c53389ef13d230542e087850d4a0c7c4f387bf032604e4242808316aa08bc1638a2901ee2f4c06781e503f615ec12089cb0df61eac05689c500fa217c40f40e981d20dcc4df8b5505a20004116898f087a1bac17e892d145222343d5835912d2062424b8491090e112a074c23910ca03a2084c003145e00245168bc3143e150c17d81090276300c5104109945e28b400180091786287c51582fb02061efc34484690a86288440187850b82299c60a8193027202644f489ef090a08bc04183730cea28a407b889506be07ec2bd86fb0f5600744328444820728bc0018009145a2f0c515831d14420bec0998223180503a64308895118a288c64d81fb0e022d9c07b40cf97a6284a046c7c7134d022651389b3166d000e0018db7144e03a40468a210c8a033c5148e2d1b96190466b8bb90496083c6048c930d6a2e4c38c8a2b0012156430084890ea235ec2248c9d144a315c72f8a2d145e38fc50f8c430d2a178c27986d30926236c19f87710f020bd438985911cae2bc40448bf8819f289c6418a1e811b03a40018a271442170406781031452287c3df8543145a00241868a2f05fa04e409d8193073a211c080808c820728843428a27084a177c50f40cf9772092c074820f1812324c35a8c9d000628843228c571456397c6db8a271c7e002466a8b930e32287c34a8803190637b45148e2d089215646e586010c8212240678493154e13cc62185e2820328b418682fd12aa0c62074c003144e002450f8c830f9628a205fc78f0b2d02ce1ea8a26811b289c5108a2f0d2208d4212867506be0f3c1e18388806f00dc5f483a28113373c6df85550dee0b84654814f075d00de3218a210a9622ec44684b3120a1b12018c08916b1000e0018a25145a28bc5158a23029e0eba001ca210006289c0048685084a00c44ac8a1f011a28a2018ca27084a1a1451180031456048c517839506d60024516891507160cc450f89590c1628a401b850f1802180a001cdb701662ee41078c5703d6191c50f86951886178c41a835d0c0212242a18a2b145e28b45138e5f144210943428d7b0c82288c71f80090006054c0468c1b145238b40818449149a2f2c071803117fe0e746e5801506e100c60048a2f144e1a14212808d14520c347168151145619041e780bf046a0e240188456817f28ac22481511c7e1a7c6f68dcb019d000e51680091b6e02cc5dc820f18ae07ac3238a1f0d2a310c2f1883506ba18042448a2b145e289c72f8a210d0a35ec3208a2306d60c9c1c58003145628bc511836b144e28841c58a1f084a1a142ef8a23144e0c9c3b68a1f0a1e258c2128685016e221c0748a27064e287c2a1812502422aec0fe84d70dca1b1c419839912da0a9405f82da81d32e7c0bb4003945238b45268bcb000628ac2248a2f14460dac5138cab1772083c50f869518ae310c2f18b89196607ac41a8db71c7e300411982311b96324c4e582e119aa2e0407180cf1bda0f34271400391060024514830d145628bc513842514460dac361898d036e0b0416e81770c0614241cc8003030902fe4988772816f289c212852b04362cca018c031145102ce0048a2b0166156451440b398162882046c1510bbd021e37286c680ff289c1e783891385017622d86ab0b5e287a028c40503c501365138425054a2d141cd404587c20a22019cabd0a7e07ea012c1870ded008e1e08810801f))) (q (q (ReplayFast.packedGroup 6 0x28a4526813b0272064c041422180ae06e20e4c5431456170435280a10391044e37481128437287c6218ca2839328ac29281c8840b2c840f1410f912a2cfa04eca270f8e21c409540959956315c62180b517920afa010c021144d024e515894d0e0e2254064814f021e1fd42908a071936207c3968093086e025450e809d037a252445f83ab132a04ec268411f838230ea028c69109ce19f201ec13b088e00f2015c01113ce288c0a78895144e1f1c38382d90732047c41385330716014403e89bd139e06f40158681081e29242cf83e90b56169c5f383a1000a25443eb40618a961f1c4e98073129a14cc3a287d7157a0e6430d86110382142461d860880a328741f3840f024a225406484f100c2078c47585e1098100f60fe803d07d2103c28f805083ff38f433f8e2d0319060e0c18a26817f1e4405f4069944e287c3e3872707ae26cc2878939142201a443e805f073107de50f83cb0b5222c402f41e1979209a208ec11d03fd017e02f8a1e83a728bc0a78b4881fb0ffc07e404d945e08bc51183550106291402641c984a622720e1ca23086603dc52a884a80eb24e451389b310e21bbc03a41ad83f622340d6406980da01a449c81c3145e053c5a4810e8387289c1eb88710dde0a9c0e487d882b7288c28c84b10d6210ec0ad8b548373281c1948ab880bf0f2c02f402190e200820d5c057157105f60de814f117e30ec111897282e7257c1b98c3918f5057e40981d2825709042464127912a1c8c43880730e0e25345ce88e8823710d435888990f8e274c4af813510fa2ea2081cba903f503f6447819a8167276c05940f182be0422070c621170902de517813b027208bc4c18b2e816b30bc62b8a1f18861a545e48b7e8023004451740679c9e39441788923038500be517802f144228b4001800900ce0c341aa81ed173602dc05a852515d21fdc28a890d143e04ec09c86910f0a08bc04c8a6b165e29840fb80f7151e0b5205ac0b71442038450b802f00ce28b400183551736032450f80090f0a1a444a68525016a1c1c0f6830d121a293435e8099027604e41178a6b069203dc16486cb05a9038605b802f00122f0c19640b7805e00245168a2300ce0c3428a813b0272298205ac02f00ce00245168a4d027604e453040b383e2137c0f040a1922614fa033ca29097e2882026c15101ed00c66bd82bf12c20882017ca2f1442287c0178a27000600243e58218805f288450f8691145a0bfc51384250006002405a802f040a0a4c0468031144e0bfc05a8a2d001200bc149808d040a288450f8691084a053c0508a29061a1454486813b02720e745ff852b0eaa0132018ca2313a614946418a29061a20643c18515121a0fbc09d813900620e74059835f00ce19d2059ca21143e1a44513842515fa0e1402680e11425028617f81bd016a288450f8691144e109400189b30eda14bc28785df016e1cd44b685650c1e06ac4a58569137224dc62380b2805f0bfc05a8009145a2ee41078a211926287c34a8c571886178c2d9824b01421ad443f8691144e19042128db70372000c0588707129a040c3e387cf1bda2d0c50a8dcb011607c40788a270c822ee41258c930372028410786b51442287c34a8c571886178c2d9887f016236dc00482ff02061f1c05a8a2d1b9607c421286910f9e2d0c001894d0e0e2854045808d052e09e46f68ae3037a053c1d3802f144e040c3e7814f074e38f43208bb90496324c0dc80a1041e1ad45108a1f0d2a315c62185e30b6621fc0588db705fe1f1c05a8dcb03e210943488b43000625343838a15011637b457185171366320c28782610ada32ac2b28a0305c2246c24988db031a38ac09588d101f900be5148e2d17962f6458e8a4d17fe208409c802f043601fa017c07d1c7a289c3208db70006335c0cf82bf0926236c0c68e4f1ca20ba424a82f3024e00bc219817c81e3288c6548645190626941708a291c5a125448d8bcb149a124c09d88db031a38f407882cb0459040e001894d0e0e00245168a21143e1a445138249000625343838009145a288450f869105fe289c212814f02060bfc05a8009145a289c5a182330462272c08d8c0b1441046e5268a28820702dc0818a29112a0c34045890d149a04ec09c839d17b22ffc57e83850e6a01343e9839b0fae038428d86570aca0ebc08d4103945a0bfc004814f037a000c4a68707016a288450f8691144e109405b8a29061a2f2c4868a4d027604e41ce826b17b22ffc50a89c3070e040c40f804d01161f5c03e80e10e3e187c0b985650a36046a124ca2313a6320c514830d121a293455e813b02720e7450a805b903e29f402d861b05b102de17f81bd016a288450f8691144e109451689b30eda143c2ef852b0e6a25b405b860f0ad226e41d788cb04910bfe5138a21143a2abc50f404186ca0102171c3a7063610420d0c17703420bd2044ca27084a11dc3788b3d01110b5640b82ba804b0edc012402390ea008a110c6211709079e5dc8cad08a61bda012cbcf192628845dc802483c3236c0c64067801228b4514830d1442200c4868003103205442928691144e21d4212803100ce32d45264067944210940048a2d14520c34001852503ce0aec11081e10c72019a166caf102fd0b062358e2c857b04fc45642a98ec222b2144cc4d115904fe09f8c4c84e7326462642698b66) (ReplayFast.packedGroup 6 0x159c3498499065608ec43686c281bb08b435e404d943a08bc3808c4a807f28bc0558a6d145e089c51682810d7e28ac60a8a1f005602ac026811f02ba15142a08a070e46056c01f8a1f145e00ac09581b10a821514503806500de03740d681a70fc506c66108c4082b7287411786b107ce056c38081b10bd5069e380887c82bb047c0268a2f044e28b414086bf1456305450f802b01560044047872301aa00fc3918a2f044e0a0435f812b01a2053201fc35f07461b6407b836106ce0bf413b8447093a00fc0d280fd117905364818c4081a30a0435f802b01ee0dcc4e889bf06920344514404d8056088c026806d01bd0136111811f145a00ac5178a2b182a089c14086bf027204ec08b804d01ee28a44e889bf0746034650f850f0c720374068823b09322014120869302b9045e391822705021afc08b83ad1135034631c80d10475047e0a88af3097e28a204dc973023e25ea047c227143a130c41f86b107ce10ec0ad847310ce218c0d3814d036225b40fd82db011e147c04d8444836323dc1d1896e829b1bec0a6875c834f2d9c4e689ae82fb287c2d4839703ed04ae01580ab11c203f208bc223188207ec47681f6822722445d740d5943e035455e40f598ae310c5e48247143e1a546138c930b6503565b881f6815f092c51640a992e61e8c049c6b3076101ee62b8c431792335c1238a1f0d2a309c649826880d3091c6138c4d19261ad2015c0d5144628bc0a78093145a02ac50f854300560a440578a270226183410c89e3012e045c14981bd011a1a6403d82330462272c1dd842716ba06940fb8989156212342fe806906be07bc37386e118a2122c2ee829d015201f41f4839d053e11f44b5407b945a02ac01580af144e045c1498699145e024c5118a1f01aa086404681bd012e053c4f180110c1a0a44341854314862f640668bff11560a1407a8965091a06840fb83f30bba0a7449d850100fa01ec1f48ae1053e11f44214117945a00ac0498a23015e289c50f80d5043228bc04b814f13c6183414880ab143a05f411a8233046210444e5831f0a2a045c1858899156204aa08bc0110a861aac5d483990432053c05581730772257c438888110f60dcc4de89cf17362ac408b8351037e15e20bec0af144e024c5118a1f01aa00443068543143a1aac5d48399145e053c5ec84dd07c60952095c1a518b1048650f835700ae0812089c0af144e28b401580110126287c2a180d5144628bc0a780ab0242206452680ed0f8e04ec09c81c5073a28745ec8112824302bc5138a1f04320352089c6ab175206c44ea40af805600440498a1f0a8603545178a2301560a045678227186e2eb45148993143a0d5c28788a30d562ea459c84750c1a0e3411081fb0546243c089402b945a024c51780d5034e289c5118a1f005608643208dcb1b6e004462b8c43048e1a5461381eb109a2f3c5e488350c3a236c50e81bd0c8e359c39b8d7b0c421d1c0f8814f13c618343418543015602746f680af11462854046826f046608c413d89cb0a620eec17e817d007e0d7c1b481a4815f289c50f8219109a28740de8683029e2c6425e83df015e08d43e4832707122ffc26b8e3d06ae1404716880514620632057ca270c1a12f41ef83990e0e253450f86830a8604ac4ef8829110221ec22689bd139e048439c8942813b289c44a802d00ca0272015c093145e03540d38a27129a287c2a180ab037603b401586610cbe02ba0ddc0d5145e287c04981a70432289a0d3c94d143e1a0c2a18a23029e0a040e98acf044e28a42878a870e0e1afc25e857104c22a3a0d0c5430d56325206aca23145e28ac516814f05c628bc5118a2b06d6053c51680d5144e0e2c0498a1f0d06150c1d387cf046608c44e5860d02fb25945138a1f145a02ac223892d03ee12342558699114622f44d08739182d00b62f3802c81db28b4526813b02720e7a06aca23145628bc0498a1f0f6e28a43418729143d024e5118a2d0156004450f8a2f01aa2d1c21481c1143a126c0d3814f01260b8c5158291101203b45138219095e278c06683150a2a1f3c51c8ab109160f9c14685e681db288c56784bf145103565118a2d015628bc0a78809012604ec09c839d019a0b8c5158a1f0aae288c56784bf145103365178a2d0522053c0558b1d06c60d4404b80cd1471025e1838a2c812702ac5178a2d1446024c5a38a1d114200441f384290382053c50f8a73084e21345158c1505fa0dac1d38a27088e0e2c1a387cf081e10044b281250e121c0437d823d12da0a8404b8a2910fa1bbc4c280d50a1a11ea063c0410ef60b040d04093945e28b409d8139073a28540498a271446053c55d8a2b0156031c5178a2d027604e41ce8a151446053c55d8a2b0e0e024c25280ab143e1c8c4268a85013a05f450e40c784da213425e8a1d07d21b6c0dd8341018e01f40764093815628bc5168a6d14462b3c514813b029e04e455d8c39012509861b986da849704e409d80ab07050926516830906261af2120ca1f126216ac2b3422f95422872116c31f157908ae3588625081d07262878a27127221c4377805f0bf903065158b390a861aac5d486830b820304544843b0212072411586350c761bfc4a289e90b1628ea0f2ca2f145a287c34182e50106305451185c102ae064c168822f05fa0bec0f28969058e12644fa4083945a)) (q (ReplayFast.packedGroup 6 0x7dc09886a30e6e28bc05b803d073a289c6db8ca907322dfc6498ac1170e246c02082ab055e260456b40419c5a02cc6f687c700420e8c1de403f897e28a201eca2f029e2aea01bca270b82253429289d30e0e2cec50486fd01ee2a1431a863b088a18cc5bc8891113e207448b8b730b0e1232019c01118ae310c1238a1f0d2a309c626802b006e08a45e78bc9026228744a68525145e0a246bd86451b96274c38380330b821a942a187bf089a0a6c2cf82530c661a8c1f285ab00de13a424a8c8f145200f4008802b143e00dc019894d0a861a9412987bf13a61704292863300de28b4517813b0272064c1ce8c41015e289c1cc867506be2bea01ec0f5149a2b046b3835d0c022b4c3d08c41026637b401e8a271b6e0e64373861d0d9e236c48e81ff11ea19941c484b50bfa227c2c3403d8502089c38586bf0f3900ce6e5801118ae310c1238a1f0d2a309c626802b006e08a45e78bc9026228745178d7b0c8a02ac66b825f00f62e4c3a0803d144e36dc32084930286236c10c804d007a289c50f803704321884008802b04522f3c03d8c571886091c34a8c27189a2f240988cd7172636dc2498dcb0c82236c12f8741028628bc6bd8223007e359c4b08b851b9e2fe41be80410e0e274c4a68a1f112a1c8c2a5807301a61e743eb80331232247c05440419bda28f40638e3d089201041ee82631c59013645f8a4d192632a46b38b8712c21bdc070844f1b9e275c386837d0532031c71e844900820f746478e2c807f00ac4e98011129a149451680ab044604ec09c8c65073e043c3e380610a7e246448f82d90a660544359882d030100f601b87070056287c0088229143a25345178a2d01560a0411386bf0e162c643ce803d14da1e943d1894d143e088c09d8139007e14fc48f82d9012625ca01fc0db0b021c1c4e9894d19360eb43ed8a07086613f445c8c790c5500f625e821d13a625342928a1f117e070c3ee80a101fa28a434b8af312e6160c4474037806e37b401f8a2f0022315c6218247143e1a546138289189a372c01e8a271b6e19040268051058a2f541ae86010c3a07c446d8a4b04c6047a028c0110056287c01f8543145e28ac01e805101aa1efc35285c100d208d41874069807a289c50f802b002200fc3df8543145e28ac02880d50732170442382f90cea03dc1af8afb03f501465178a2d145600fc01b803d144e01343108d670c8236dc6e58ded143e00ac0088e3f18ae310c1238695184e0a246268d7b0c8a04ec09c8193157632a463787370e8e07c41318a291c5a11240c68c9311b621cc347404d943e1a0c0088543005628b40558af5181a03b411a82330462228c51489cb152a143c4d98447125a04a451a8032807b00dc51780ab044e22d201bca1f0056004401f87bf0d06150c2e08a2f145a02ac44a803d009a289c05187c710e200dc51388710f8e028c3918a1f0f7e1a0c2a1813b0272064c1ce867501360d7c1ef83cb07e6057c28086e100a100de06a810f0732026c01085fd02ae2aa401b405193f21ffa026c723112a287c0158011007e1efc2a185c1145e28ac60a804d002200ac50f8a2f145600fc60a87bf0b82064c08b8b5501ed013606a814d044e03dc1d180d0807b287c0158011007e1efc34185430d4a28bc5168a2b00d228b45178a1f044e28ac44a803f0022150c01586a501063054047804d05fa01445e981e5142e00f2028c543145a01440154069944e028c2a5803d00d21f1c2a58a1f0f7e150c51688950d4a170409c819315760e7442388f7021e04044b683df14520e5c0c44069949a111c5148abd0a1e26cc09481fa809b28b4055822713260a5c13b8083143e1e1412486830a8600ac2e08193031e062c072867517a6033c1a9857d093228e45cc863d03b226ea01fc01118ae310c50f869500d2091c613828919ae2e4c1ae8601145e00ac0558dcb007e289c6db864103e2037c0088c571886287c34a8069048e309c1448cd717260d743008dcb007e289c3208db703e228bc6bd802b0c8a02ac0268d670c3a188439188db01ba088c2a08c9300ea00fc513802b143e03742a285c504460134496824e80eb056c51389b3025601d20adc11f17f2373c5c289610b6a2a9c134819910e62f245768ca881bf37b406f80ed190628a206fc61d11b6292c641811e818f1ebc06340dd9b9600fc51386410022315c6218a1f0d2a01a466b8b931b6e013430e88db0c42359c1238c2705120d7430081f1145e35ec01580ab02b603745178a2d027604e41ce803f144e00ac3e3858512ca037a06eca2f145a04ec09c839d005603745ff83a301ee037a0adc0d5013616d44b08b851b9e2fe408f89b301b9047e71f8a2b145238b422481848137289c04d810f0b76008206ec03f144e1f1c015896501bd026e04d8a1e809b00fc5138a1f145600ac0268223149a320c514404d8056289c2a58a2f143e056c5168a2f0056289c2a58a1f027604e41ce811f015628b4141827504921f1c015801102a2170c4e686db06c20d9c026828f034a067c0e081b312f60c4406e810e823f047c1af89b30db22b5c514857f058e2afa08fca27143e00ac08f84251415056e526892d145226cc0ad81510256047a0adc02b0156066c53981a9169625b208fca270f8e287c01580110c0a07ec4b68abd063e254c4a388ed157e28a4287827f1166) (ReplayFast.packedGroup 6 0x172c2e680b9197e330445083e713420fcc32583f480f732ac0088a25001a287c6218247186200b4003809f0042324c4398dcb0c8229b46db86211af6335463f874703e2315c0f58b930c1a11246f6849311b6292c1be807b1c5a018446c894d109a05dc5e782f517920144389817f07ba28f46e7821300621bdc6b38cbf198230346038403084a192c1ba823507be11ba03dcdb70c82372c3108d7b000e37b40088a2517d601ec6b380411c7e1eec090407b802228943068a1f000e301c11a875a80f3287c512854319aa02545298bce80d325940088a25143e150c3068bcb00660c7c45e873b0e7a07dc246402d9452302c003809f14d90086003809f14da289a007c17f03d2061a003c0070022288c4018a1e800f28b4007802d02a201a43e38021002228940068c6310e2001c50e86ab11322b3c0418a1f0c1a2ea40b94069801e2b3c513400f80222894003802d00d228a44d986ef10e20e342e585cd09f62b2c50e84750f8e0a1c4f78663001e0d0c5158219143d003e60e8141105a003a034c007143a22645138011144a28a401685cb0b9a054423a800d169228ac55c854f0996151c1f080bb129a041c03c402d8022001c5128a1d0d5611d452b8a1e804300445128007143a1aac016401595562892007ca1f150e112c424800e800f0044512800d143e150c00a86830f120544016807b010601a4513860d0526027c0038ab513d2216c04086e109f2238c5138871002228942e585cd09f6287c34185430c1a0efc3f283c5030600841cc83e9135a17cc0738407062e012407c87430415001e51387c710e2289450f85430d061e242e5860d0726087c4fc86e1000d020651387c710e2287c003ca050306030c1f985a902fa17b404080068107287c2a1860d144e21c4515831b02ea01f615681f680f700544fb802d8022289450f85430d061e240a8860d00f600445128a1f0a861a0c016878880f7289c3e381c9013a28a2016c5cd0b962b3c1a18a29035628aa00ac07b144e1f1c0088a250d5a1a7450f8683158e020c4f480c3156a1aac00a8871005a0704149885b077201f44e080f918ed020e03d8a270f8e004451286ad0d3a287c3418ac7043e030c50286e10d5600b40e08293013e21c40088a2508d210945a88acd0fde03e4531407b93ee00b203cc723112a0eb43cf4075864203ba028cc57043501166b38040805b00b40088a25002a1a7439188950e0e11143d187a50192289c3e3805113d20112028c01100e6289a016cc8f00590056515801506360dac0088a250d5a1a7456386ab03820a4c04f819713ee01e4513811d0f8e28a41c681110dde26cc5648733085e24bc0c4402d94522b3a00acdcb002228940068c570d4a191c66a86ab179e30bc0f58b93016235ec5158e3f195600540088075144900565148e2d010619040168227046236dc0f88a1f1886183404a809d01c61f0400a80b5179201445268d66805b00445128083145201ec5ff87c712ca287c306802c8107289c1138a2700f728a41aa8b1c80eb0e3439186ad0d3a2b1c50f860d00ae24e4341850f031215dc2ba8c410c5e1e5c26b840d13562012020c4df12c2236c5c28a4b1b9e0102030ca2b1c7e11240304041947a0102039c895144a11a45a8872b143101462248dcb11b600c419f8dcf0ee22fe4028406993de099a020c37d0f5e0d9402040618ee20146578804182ee0102026c16504fa0bd2025cdcf147a00fa022c77303ba14ca020c17f0e260bd201fc3dd0ebe05dc17a871302fe061c7278a8d11dd00f603781088067228c44a8c0c80570f9c115868a8023004401580ab143e16942848a2f0066287c00882230d2225ca019c92d0c1a03f434b8bc0802300cc01f8293145e02ac4fb8a27011a00ac01e89d30022287c02284c90d32012c02085c10d4a150c07b825316dd01060198a2f007e27dc51386411b6e372c0208045149a359c0088a1f1886091c6188c57189a30b414487370056191401e804b172e2f3c07a8ac113b607c45e48ca909aa38f434a8cd700f6324c26f8b8711b61bdc1218dcf17f20df40638a3d024e37b2025ca2f007e01045168033008a145418584af0642004401e84c9012e287c14980ab13ee289c046802b13a614940a78ba5168e278c352854313120694129804b156203c40734045806628bc01f8a2d07de00f44fb8a270056287c09d8139038a049a020ca1f006627dc5138219007900fe5178033145a004401e8a1d172e0a445d0802b0156287c01f86bb012e278c513811b156206940208515034606bc4b8403f943e00f402280ab145e004401e8a1d174228b450f803f14522e5c01982e30056274c5d680c1085205bc53740458432289a020c011005600f45cb8a2d145e1aec513811b17421ac401980ab044604ec09c8ba9073a033413588091146042437f8af8807f28a40158011143a1ac4517803d145a02ac111813b0272141c5d4839d007e287435889d305022eb4318813511d601140e8403f8432289a01ec03d006628ac3fb84d51276088c50f8691054900f6516803314560c6c074803f145e1fdc26a8c3f073a27dc49d822307de00f451387c710e207dc010858515520e8c0ac403f9b9628b40198a2b063603a471f802b0c8a004462b8a1d179a30bc1398289007e15642578449143e310c6b3822302761af434a8bc9055a)))) (q (q (ReplayFast.packedGroup 6 0x2cf41188237004e05e402380e709ca06d2033ca1f007a289c2128691115d01862a18a270d2228b4001800912760c344b48a290782143c1ab83891036022419481e2809b00f45138041106600dc50f802f144a150c2128691145e287422d86ab0ed610840ca85ef046a270a020c03d144e010450f802f144a150c2128691000601345118b9717ae1a9450e847705262cf4034803d144e00245168a2f006e000c0268b97143a0a4c0178a25143e150c3488a2317ae11dc59e89a70d4a274c292883b04b610940308109073228a413286c902da2f2a026c03d144e010450f802f144a150c212869100060134149806708ee197459e8069007a289c020802f144a019c5178a2d000619740228a1f0a860c0c16c81ca80d316a4598839080cf00f45138a1f084a1a444574061807a302a026ca25143a116c50f84250d2222ba022ca1f0a86289c3488a2d0006002449d830d12d20a945a28a29078207ec1ab89b307121db2020caef005e289201ec03d143e150c5178009006e0bbc4f88bc3143a117c50f8691114e288c56784bf145100f60178a24806f287c348802f144a2ad401b8a27084a22ba015ca1f000600ac36885a50e0a09c201bc02f143e200c5178a23097e00c2019c00311921f3411c87d8806328b40048a29061a29340f683550566009c056402b93fa000a010c031002228940068021143a21345158bcd04e630bc6e580071bda33540158a271b6e190401e819d19262e4c04881f10066187446d8a4b06fa018401b8e2c807b008450e884d145600c40158a271452320c50f40379906287a019c011144a003450e83e7007611dc0038bcb181a2acc18f855a80630044512860d0c4235ec0088a25001a00845e68c2f18e2335463f874703d62e4c6558a1d109a28ac71f8dcb000e37b40158a271b6e19040f8803d0892324c4398041144e19046db8011144a00340108a1d109a0f9c6e580071bda33545e5803300620c7c71687630bd21bec0308a03006e292a020cd67012a010201ecc0b145100de55380768067289c4d98011144a28743de800d07ce22843558007050600c4019852d0ae611dc11a826c806722841fa873d0e7e1c84585403185ca28741f386ab02f900ae0088a25143a1aac003834314da11dc52b8a1e8043372c3108d7b000e37b40088a25001a335404f80210c8a170435280310c8201145148e2d005632a441d800b007a004451280210c8a00ac654800b107601147168a29006219042e08dcb0c4235ec0038ded19aa00cc6b383370e8e00dc032806f01ee04241b9886b1b6e07c42f480611496236c30e8b9318de0964139403780660044512800d005620ec01880210d4a170400383ad009a274c4a6870704b6176401b809f14d900de01b872113421fb412987f1073207ec3bf84b50dce1b3c11a88f50e161f8414585fb0bf215b2026c6211af6004451280210c8a00ac654800b19aa359c19b8747107601147168a29006219042e08dcb000e37b40268007013e29b2026cdb703e217a40308a4b11b618745c98c6f04e62f3c45083e70f7a109444180f318aa11bc0a383f4807b28ac71e89d3161201340b48bcf1ace019c139833718de1d1c5c98ad3026617a43b8817705ea1c4c0bf8af11496236c30e8a6d1b6d00ce0088a25001a00ac41d8045145200c401086a50b82001c04f8bcb0066301c172831f046a287c54a8a57157a120c22a402b802228943068021006200ac5158b09179e011451486410022289400686a5000e37b466a804d00d2019401e40699c5a372c5148acf1b6e18846bd8c2f0512359c19b874703e217a41398a2b1c7a019c3b8817705ea1c4c0bf8af11496236c30e8b9319261ad2033c94d0a4a1a9424a83df081e287a026c70713a6027c019830d180e269462982350e3d00ae0088a250c1a0044512800d008a28a40038c9305521d845678db71c5a00c432080211b9618846bd8ded19aa00ac6b383370e8e07c42f4804d00ca01bc08480611496236c30e8b93033a0964617404d80560044512800d008a28a40038c930ec22b3c6db80310c8200846e58ded19aa013452588db0c3a2e4c0ce8c2f179e03cc0e5404d800e37b40228e2d1b9600c43208a29159e36dc3108d7b0022324c1548cd50056359c19b874703e217a40108061129a287c0088a25001a150c55e81ca80570dac003804514522b3c0188021013e0044512800d149a2f2c0198c0705ca0c7c11a8231143e2a540348abd06be0e2c22a802b02c605ac3e080f90036123a022cc0b000e027c5364031800e027c5368a26805b287c1e58bea8043372c01086410c4235ec0088a25001a01ec515884d179e31c466a8c2f18fe1d1c0038a23005a2b3c6db81f118ae07ac5c98e3d195637b462180b5012a2f2424988db14960df402282350f92301c6b38c930242010403380311c5a113c6e78af10e1a28f43af837911de1dd40c3804c808b372c01086410c4235ec0088a25001a01ec515884d179e31c466a8c2f18fe1d1c0038a23005a2b3c6db81f118ae07ac5c980950926236c6f68a4b06fa310c5e48e3d1956027c0408db70c82372c3108d7b000e37b44d9824500d20112040ce2d15e21d7c0bb82f50e2605fc0c388ef147a373c1098c9300cd01ee6558011144a003466a8a1f188618342a18683048e30c4649887300f6025403c8aa7179e) (q (ReplayFast.packedGroup 6 0x7f450f860d03ee00cc03d87e9075a07ec1cc81510e421c0437087c90d9e20a403b8bb10bfa075c0e389c3110221ec2f8804880c7000c18d853706d6001c5138037144a1c0c50f860d03ee00cc1d681fb0732054437d86e70d9e2aec1a388c113fe0a84514403b84ae1bec5d84007802a00ec0038a20807700ec02a8003144100ee1138015006e289450e8a21001a000c5d683e70d56019c30a803b1146085451184c10aa22b3c21b8a2900c60d5c4a689a102a9018e01b8a250d5628ac5c68033143d003e0318e2d14520f743af800f00e5028e001805b16f9028626f8766813b310c12383b7184d013650e86ab07ce131c45083e30099026e378832881330a4c4038a1c812f007414a408d9c7a28ac5148e2b0a2e0232008c011144a1aac236807a81131d7c044404d809a287204ac8db0bd2292c0494003800628ba049ce2d145228ac71f84490119024663a8bc8811f0034510408b9c7a022a046c77101170b34039408982fe01ca03cc1cb145d0086008800d00f1000e5168021000501ce0398176810f04b4097814a810b21c46584059901628b201fc059007d020e4238a2e81030234517407f871628ba03dc01109f101de1c58a2e80eb004403b4061839e01d202ac9f70029010e00680948067004452b402f80220e4a015c78b0f1a165a004c00900e200dc51286a50f7e00ac101843310662b6c1b989d314560c6c1568a9910b2036401782df014e00cc450878f017e1e4450e859b024a0e3c02185ad132e083402a4033896a1c243c5878d161a0b3a017cadb06e600cc58180be803f11dc5d6801f12721bbc455802f143a01843b48471165a0e641c484d2804b009416b401d80ce007404f883e80ef289434188a680e71c4c17a4071846a28ba008c011000501a66498760807b10c401e406788ee02f451240639b9619045c1406192720f2c221405b800e000a026c46d14f6078a025ca210006001c5174045944e20bc2dc4041945e00740038a20807f288c0318144807b20b444983b8806f00740088a2080670ee420b8826806332dc1c8402f90e22dea015c8e900d62a5c0fd893b11da0892012c17105a5003600680028047035c62b869503c100760018a20801b00440068a24802b2884001ca2f005e289400e803105ca000c4a686850046117c01b8033144e1094383801513a6170429286a504a6167c01282350c46287c038844d0fae16ac02d8399070e044c44f8b7316bd0096001802b001201045168bcb05920b0c186803105ca253401186850066289c212845f16861b6401e835f12ae323c1cc825c802b324c0048a25008200745e58033144e19040118dcb1b6e2ee40188c57057a04fc107819d002a33545c980b103e2116c5e78ded144632ac621809505c2124c01288db0426292c6e7837d147a00fc6058e2c807b000c00e8015129a008c3428033144e109422f87070cee2d0c451808b007a287a020cc8f145100c600487cb006100f6011845f0066289c5a184650d0a00ac2128b8d17fe1f4c571807e8063323c514402b945e00bc5128a2d0012007466a802b007a0c343f580030046116c22f8033144e1c1c64980411146269c59e826f008a19fc3118030808b00cc5138641003a00246e58db71772315c09f820f0d6a005404881f11726287c34a8c430bc616cc369849311b637b4525837d17962f3c2128cab05c2302c46381e71c5a084c02540418066289c00e8a2d001200dc0158a25007a0c343f58003129a1a1421287070082274c2e0867f0a4a1a944d282530daa167c40b8119036e064411a820714c901060198a27145a00240158a25007a0c343f58003129a1a142128a230082172c2908a1f079e14045238bff046a267408a88830eaa17f2020ca25002a000c4a6802308ca00cc51387070de20e24020813d02920214441860d0bf901060118a250de200cc51384650712000c38387ac807b00cc6058a28805700243e58023144a11940198a27084a000c51483570de20e240438833005500de0118a1d08b600bc5124033945e008c22f801d05de0022011c023005e2892011ca2f0046289c2128685115e287a015c0450399008e00a8003001200745e1884d14390076011801d144e10941fb8a1e804700bc512401d805e287c4018a23159e12fc5144015802a00bc5124015945e00545168009005627ec1188037004628a4631801d144e00bc4728a1d052611dc4d38b3d061a10943428a1f0efa288c019806d00ca08dc526802702f2011c19180e68067008c00a8a2f006e0074513802f18c6239450e8293005611dc13789a7167a00c65148a27084a1a14004860d040e231c2378c51168a1d543dc402b803a289c3428425115e287a011cc0b003b28bc00a80370012235c47d8bc3143a184c2a18a1e802b005400e8009144e21d43e384e30eae189a00ac01d00de01940368469006e28bc0018109144600bc00a85cb007a00c200eca1f006e00745138023005e01ca00eca2f0056010400e8008805728bc2348685006e287c2a18a6714461a840018009145a1e1404c80150b9617340188b490f8630e401587d90066268a020ca1d143e1a1401b802f07f900f6342841f000621e459581b8806f287c3488a2f0012000c01b803d144e10940178a25008201b4032806f0212288c026829300c212fc5148a4d00ce11dc4fd845b134e) (ReplayFast.packedGroup 6 0xc5104007800e289c3208db71b960024002803719aa289400a82fd09aa127419283150642004423b80411bda2ac400e8017002200dc22d8a24802f28745e7819700320a4c4558b7d15ba30bc1398a211926359c14286b50e322e4c3a080a1002d007601b849d064a3354649801d002200dc22d8a24803b2f3c50f8c430045004624e8325001200540088bcf032e30bc00c801d0012001401b8cd5144a2884649832f154e21cc65586a50b8200cc50f401d992612741928011179e09cc6178a1d0526005404f8009032e0c8418a84d505fa001c51386411b6e372c002803719aa289435a871917261d040f88a2100b6028c6f688ab15ba2ac46b38285002d006650e8293002a027c00481531442016c455803515b9005e26f88db14960df404689e312e2262407d803103f2011c086839c8023288417e849d064a00dc51286ab002e315c26a8e3d125a001c51386411b6e372c66a801500b637b400c8c63061a359c50f8c4303ee18343418695006601d41238399184e172c0f58c7f1726276c0f8801f179a010c26f88db14960df400885cb143e1a0c03b85f306e6101c26e801c802300442878e2d00a62bc424a80888023289c0fb8399143e101c2b483c50b4e16ac008838909ba12344de89cf0b0d007e2e58a1f0d061834513809f05260214040848d0bfa17cc3708407003b0f140b04019800e302c514401782a228840198a1e802710ec4508a95009e01c4041400980122882005ca2b145238b42ac85e91ace0dfc04940098012288c01489d3145600dc512831b0aa20dcc0098db70032190400b8c571b961a946548cd5002a016c32285c1107637b4005801f0c2a01c400e8025181a02146b38337143e310c0fb86950066091c048848d186201fc4d982c508f238b44ed84df0142025200fc0190c82004c6db8dcb006e335400b800905262f341398c2f17da2e4c6388c7314461914654802913a628ac1b9802b00e2324c4398aa70e8207c4512883b0d4a28743de8aad1146151c3e4843d0c721284594805b1bda170418d8551002a1fdc50f805100661bdc23b817b04122f1446d8a4b06fa007c049402b806e005c00488a3144a20ec511802913a628ac18d855106e6006435287f7127607dc1cc84b50e12265c092802a8053004c00c8009006e2894510804b0636154451185c10d4a287c01982ad03ee00a44518293143a10ec01f847107120baa014ca230b821a9450f803308ee20ec04080850051012e01b8a2100b6289441d8a230b82004c00c801700121a9400a8a2b0a4a2e5c04c8a1d0c2a027c0388085015a00a449d8a230b8223b46298b6d06f500a651185c103ee03dc5b7402586360ab2009c019001200dc5128a230d4a00541138055143a10ec336854700260f6c0128227002a274c0418a2b0636012c4c88a6d04a2104c40080290939009601f838905d617045104019800e289a00bc00d1441004e01b8a250d4a00542a9806114d900260018a20800b00140018a20800b02a4514808f00c6001401b8a2518c600241af83551442287c30680130d56014c0818024802700dc66a80a914520024649806906aa289c0478c57144a005c00a809d0d6a2e4c38c8a210c1a310c50f8db706be018c6e58c6300262d6c7168ded0032093450e8bcf013e30cc45582930046359c03880850e82137c050848d11b617a40fb8a4b055a236418d808a80a700dc5128a210d06289c00a8431084625941e78071071222ac33685468063039c5de80ea804b28ac082831b03e60b7451185c1004900260548a29011e00dc5128c6300c600540028a1f00a6002401888ab00e2025c0548a29020a00dc0478a1f0012289404d85a51419026e0188009015228a4082801500c622ac0388c33143e014c149809f010a2b740478037144a318c002809b144a1aac45080aa81370f3434480cb01ce085c02382ad073a0fec5a28201144207ec04d810a812f288c3528097006e289451186a50fe1025e515831b03e60b7454c82d3024a0b6c4b6883308662b6a018ca1f00a6002404780a9145200dc5128c63000a28743558097163a04140388031114202aa04bc037144a2874511845b107d01860338a5f012d014e0548a29006e28946318063002a289c02a8a6d159e288450e806700ea288a004c05307d2287c0548a29011e00dc5128c63002a018c00383e707be1e1c3bc8a27143a027c61988ab05262b7404289a7050a00244738a2303de1b8403080e705ce0aec49d8a210aba1232029c3e9143e02a4514808f006e2894631801500c6001400383e70f221e1c3c68779144e287404f8c3311560a4c56e8085134e014c142800911ce20a44138a2303de0dcc1d4810500c2039c1a387d705ce28840a880c5056a1a0c5b5406d80da00dc51286ab016201c405540b1806e289458e83a3007e0e244ad40af943e150c50f868305ed02b62a18a1e81572ea45ba40a9800e302c510408f801a2882031c05b144100ee01b8a1d144a116c01d405f806e2894355800d07ce165c09281071142000c0038a2700be003426388fd0712203202fc9970e12084404289a70e9e0eb456c89a10fee03fc49d805f16da136201dca1d006e28943558007144e018c4a6808f098e288401d87bd1341018e5168a1d144628844508a1d07ce00dc51286ab0a5a000c18d8537001a0dac0038a2700c6))) (q (q (ReplayFast.packedGroup 5 0x40088227144e005c00c8037144a288430680230732003c5148071143e001c1118015110a21ec4408add143a1aac00f86ab143e1a0c3068a2700de259405589ad114a276422580a50be62a1a00fc33b06e626f44e78347089605440138390800312342fe8001155226c44d686e70dc2065c23786ab007a02ac452844b150e0e4428083c68003003c51480230b7a005c00c8037144a28843068e2d0022089c51386411b6e01c462b8c43048e287c34a8c27000237b46e58cd5002a12342fe8aa903de1b9c091846f046e08fc08482031276359c09b8c7f014e2e4c71e89db03e217a43b8807302fe2bc452588db09be010c0108bcf003e2f32013c05d0065008e01b8a25143e2884341800f145200441138a2700e2000400b8019000e088c00a806500d607dc2d483f318a224ec499893f055a23b40f782b900b20c8415b8a1d013e2b74149888b050a00e4176877300620fa41cb400f8022089c5138071002e00540118011044e01c450f8019000e088c01b8a250d562ea40078a208047287456e802313662882011ca270dde222c01b8a25008a249c0578a20801f289c3de86f5001d004650f80170032001c1118009006e289400a86151156228c50e86ab175200445678a6d1452019c58e835f1442183402b850f006624e403d89cd010e14a2008ca1f002a005c4558a1d000e088c00c8037144a1aac5d48009163a28841af860d00a601e2007ca1f00ae1f641534001800e009c015839d03fa00dc66a8c9300d2310c12380170032315c50f8695184e1ad45c98719000e088c2888a21144a1a0c54385a70b560fcc3068001004638b40048acf144e19046db80271bda372c002801500e208c44008029155226c44d6802d00de2b7c0848cab10e62a9c3a081f10bd2003c037835f00122b3c5138019000e088c451829300da2872007cc0d1ace137c46d8a4b001e01bc008400f979e014437b8243001d00b6513839903f611bc37f86e7010a15242c386cf114620da015c037002e006450f8511144228940008009159e289c00a86151156228c50e802b0f920132015c037144a1aac0048acf144e2ffc50f800704461a0c54385a707e61834014895f139a0292014ca270732259424681fb15aa220443d80850a921bfc45186cf0e3e273c27a402380122b3c5138037144a0ac44d98b1d00e21bd450f860d005a015c15384ab0fb100065108007004e00dc51280151452008c033809f1002287400086ab143e015c03d40239452288400b801514da302a00eca1d05262d82008c6ab002100660068a20802f016c5104007800e28ac51084d50005004650f80ab007a22940244007800e) (ReplayFast.packedGroup 4 0x18340fb864100361a54341824718621c6435a8b93001600240008a2b001e2c741138a27006e2894003860d044600940fb839904620dac1a381530466077c0fe80151002016c442808515ba228c50e87bd0076017c3c584b4801712344d98a29127a007460f809104d21d040f8800a801f016c0008a2b006e289400a800f00aa29b41a18a1d00ce1aac0198a1e801f00441af800114560c6c0038223001e01f42464011806e1834512400f801a00dc512801500b6289c4428add143a1aac56a888110f60d7c4b2800114560c6c004836b000e088c50f860d055a07dc1cc81fb001e00dc5128a1f0d06005402d8a27110a2b7450e86ab0022054419c80a516f500460008a2b144e005402d888515ba28740038223002600ea007ca290a1e062433d86ed0b1a169c2d5892912ba136c225812503b6075c0ea8597104e12dc0174001800e088c01b8a25002a005c00c8a1f002201c41138a2700020d7c510860d0d06259400f80370032287c0078a2900022894510835f0022089c0388965069a0d440038223002a01ac0fb82ad11da016419082b7143a027c1498989042e00c200fc399091a270c442887b11022b7450e86ab034226f44e7844b150e0e442f88026800300441138a2700e2287c00c80070446002401b8a25002a288430686830046)) (q (ReplayFast.packedGroup 2 0x4515836b1442016c4558a1d0c2a228c1d38151146e2ca401b8a2502ce10ec4cb81f50a8e1c2438b8a27143e0e2452d86830a021862002ca2100120004515836b1b96001c1118005006e33545128015001a016c62b8ded001e2c741a38227046608c40128c9300d205440a98a271b6e077c4008a1f1886) (ReplayFast.packedGroup 1 0x145e28b40008003144100060038223002a0004515800500e2288402d88ab0076005400280710012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000080a000000080002000000004000004084004000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000080a000000080002000000004000004084004000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000080a000000080002000000004000004084004000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 74, 86, 91, 98, 122, 157, 175, 205, 207, 215, 234, 242] 0x404000080a000000080002000000004000004084004000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
