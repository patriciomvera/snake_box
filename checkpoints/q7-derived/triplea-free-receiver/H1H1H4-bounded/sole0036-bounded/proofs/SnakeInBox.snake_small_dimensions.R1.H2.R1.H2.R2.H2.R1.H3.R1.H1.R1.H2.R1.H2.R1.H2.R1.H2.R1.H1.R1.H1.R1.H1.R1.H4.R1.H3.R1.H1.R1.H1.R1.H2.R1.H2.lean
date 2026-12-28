import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x15687c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b886))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11318d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1161a5) (leaf 0x139e6c4d6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1c23746c861)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x820e418829)) (.fork (leaf 0x1e230458891) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a432829) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23bc748d1)) (.fork (leaf 0x115197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e234464891)) (.fork (leaf 0x1f21e43b869) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13222442809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x2b9)) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbc571238))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1e23bc758af)) (.fork (leaf 0x13225c49817) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d232462849)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3e47a875)) (.fork (leaf 0x13a26c4988b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1021fc3c861) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10e1e9)) (.fork (leaf 0x1962ac4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(start h 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18c7112ae)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c61ac31823) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f23644c859)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346588d)) (.fork (leaf 0x102175) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d639c71863)) (.fork (leaf 0x14a23444885) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1021fc2083f)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3182b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xea15429845) (leaf 0x9211404805)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b634c49853)) (.fork (leaf 0x1f22043c869) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c629451883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x115189) (leaf 0x108609264))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1e23a4688c9)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1766e52a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee19c31847) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x16e2644b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x6604c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a46c879)) (.fork (leaf 0x1c22844e899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1de39c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1ce38c33863)) (.fork (leaf 0x17e2dc59897) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1fc3786b) (leaf 0x121892))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17626c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14621c42883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a452885) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xb4561234)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x188f0a2ac)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622844888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23644c859)) (.fork (leaf 0x1021f43d875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16e29c51827) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c4584b)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x113183) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x820fc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21a424829) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1622b45582d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635469853)) (.fork (leaf 0x1f21e43a869) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1141a1) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1922a44c889) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x63e)) (leaf 0x1822c450841)) (.fork (leaf 0xd219c31827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2644b887) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1f636c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x60040)) (.fork (leaf 0x1d22a444829) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x14e23c44887) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f23643c859)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d236464849)) (.fork (leaf 0xda1942682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1021f43c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15e23c1780f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd216424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a23445885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xb355f2bc)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(finish h)⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 100 [108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082101201401802003) (leaf 0x18ff182b0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xea1b432863) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1622a453829) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1e43b857) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x18a29442805) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf21a42c849)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19231c43847)) (.fork (leaf 0xf61ac3184b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10f1dd)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x9a11406805)) (.fork (leaf 0x15a2944682d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e42c839) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10f1fb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23a464869)) (.fork (leaf 0x13623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x119802)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 33, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x114a27)) (.fork (leaf 0x16e25c43817) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x7c078)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e2384688cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x12ee5627a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444887) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1fc3784f) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1151df)) (.fork (leaf 0x14624c42883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1c628c31823)) (.fork (leaf 0x1e22c456891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d452885) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a2344280d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xb5d642c6)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 1 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1887092ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c899)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1e43a855) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237450861)) (.fork (leaf 0x110a1f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x15a2ac1682b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a424829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b22844c897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x790da1ac35061092)) (.fork (leaf 0x10d1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1e238468851)) (.fork (leaf 0x1f21e43b859) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1101a1) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15226448889) (leaf 0x106605408))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1c236450899)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x2bd)) (leaf 0x1822fc58841)) (.fork (leaf 0xee1a433863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1fa1f43685d) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1d22a452829) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e22443883) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d2364688c9)) (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1021fc30841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12223c0880f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424845) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15a29451885) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1111e9)) (.fork (leaf 0x13a23445885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xb255d2b8)) (.fork (leaf 0x1f62ec598ab) (leaf 0x17d6f32a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x158880)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xea1a432863) (leaf 0x11c888))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1141d9)) (.fork (leaf 0xfa1ec3685d) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c52829) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1a23346288d)) (.fork (leaf 0x10a175) (leaf 0x123816))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x18a29446885) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x19231c24847)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463887)) (.fork (leaf 0xde1ac3184b) (leaf 0xc6585308))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xea15429815) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45282d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23c474869)) (.fork (leaf 0x13623c4688b) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x1e23b4688cd)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xce18c23827) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e25c49817) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214424811) (leaf 0x73)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1c23045089d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13222443885) (leaf 0x131832))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1021f43c875)) (.fork (leaf 0x17e2dc59837) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x10e1f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1fe37c6785f)) (.fork (leaf 0x14622c42883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x1f61f43d83b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xb4d622c2)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x181efc5f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 1 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x15787e)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464859)) (.fork (leaf 0x1021f43d85d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1ce2dc53887) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0xfa1d432855) (leaf 0xd259d244))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d639471863)) (.fork (leaf 0x14a23442883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b435863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e43a839) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3103205409011221842008) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 70, 82] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x13225c43817) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc3)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23d474879)) (.fork (leaf 0x1422744c891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e23c43883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1021fc3085f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43682d) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1762744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1021e430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x135e6427e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a884)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b5)) (leaf 0x1101bf)) (.fork (leaf 0xda19431825) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c49887) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fa2043e86d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x42004)) (.fork (leaf 0x1622a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1181f7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x3105209411821441004) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xc21742884d)) (.fork (leaf 0x10f1b3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae31c43847)) (.fork (leaf 0xd618c2582b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3e861) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd212414809)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212423845) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a4648a9)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xb0559232)) (.fork (leaf 0x17e2ec5589b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [107, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xd219c24829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23bc768d1)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x7f07e)) (.fork (leaf 0x1d62ec5588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1f22043c877) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c230450899) (leaf 0x12f6574ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15226444885) (leaf 0x105603404))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x19231444885)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x19e3346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x10d19b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1c237c6c861)) (.fork (leaf 0x14621441803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x720dc14827)) (.fork (leaf 0x1e2304588a9) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464899)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1111a5) (leaf 0x13966b280)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xb6d662ca)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1568fc)) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xb7567236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c236464899)) (.fork (leaf 0x10317b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346584b)) (.fork (leaf 0xfa1e43a865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1c237468861)) (.fork (leaf 0x10ea1b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf21a41c829)) (.fork (leaf 0x1e230458831) (leaf 0x15a6ad558)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19231442845)) (.fork (leaf 0xd219424829) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234464851)) (.fork (leaf 0xf21dc2c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444885) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(prev h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 60 [59, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x2bb)) (leaf 0x1822fc588a1)) (.fork (leaf 0xde1a433863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1be36c6989b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x5a034)) (.fork (leaf 0x15229444829) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231444849)) (.fork (leaf 0xda1ac2682d) (leaf 0xc958b240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1021fc3c841) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x1101e9)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1762cc5589b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x18c711620)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1a432863) (leaf 0x11c808))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1622a4538a5) (leaf 0x13d6734e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ba344668c5)) (.fork (leaf 0x108175) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18220420821) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c51863)) (.fork (leaf 0x18a29444885) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xa213424845)) (.fork (leaf 0x1762d459893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605009912c25044018) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f22043c839) (leaf 0x12689c))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13265d27c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee19c31827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc6786f)) (.fork (leaf 0x1ae2644b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x78070)) (.fork (leaf 0x1762b45582b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de39c718a7)) (.fork (leaf 0x3185309611021c41006) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d638c35863)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfe1bc3384f) (leaf 0xccd92242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17626c4981b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x12622c42883) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xc21741081d)) (.fork (leaf 0x1e2304588af) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x16a2b452885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1c220430851) (leaf 0xb45612c0)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 1 2 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x188f0a612)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f236464899)) (.fork (leaf 0x1021f43d86d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1e43a855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ce39471863)) (.fork (leaf 0x114a27) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf21dc1c837)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x19a31442845)) (.fork (leaf 0xde1b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4688b1)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1f21e43a859) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 61 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 122] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 9 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1bc33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1ae2644b887) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1c22844f899) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d239c718c7)) (.fork (leaf 0x18e23c44887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1021f43085d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d232444849)) (.fork (leaf 0xfa1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f430841) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x19e23c2780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15369f53c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12781e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744688b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc216428821) (leaf 0x11a804)) (.fork (leaf 0x1f62ec5983b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x2b3)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xda19431845) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021f43a86d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x15229c44829) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1161f7)) (.fork (leaf 0x14227c4d88f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x19a32c2684b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0xd20e414827) (leaf 0x1121dd)) (.fork (leaf 0x1021fc3e879) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e21c07807)) (.fork (leaf 0x1da2b45282d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x110a1f)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a454869)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1c22043085f) (leaf 0x119882)) (.fork (leaf 0x17e2ec5983b) (leaf 0x179eec2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(start h 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 52] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 112] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e07c)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021e43b869) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844c891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444885) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1de1fc3782f) (leaf 0xced96242))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x116a2b)) (.fork (leaf 0x12621441803) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x620b414825)) (.fork (leaf 0x1e22c456831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x128820))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b446885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xb65652c8)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1847012aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x188709610)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1f23846c859)) (.fork (leaf 0x10817b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc778df)) (.fork (leaf 0x16e2a453827) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d63346584b)) (.fork (leaf 0x1ea1f43c875) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x112a23) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1131b1) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d434859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1121a1) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19226448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 61 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 23 1 3 (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bf)) (leaf 0x1822fc50841)) (.fork (leaf 0xd219c31847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2644b817) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x1622a444829) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23dc74879)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c44887) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1021e430859)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464849)) (.fork (leaf 0xfa1b43282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d45a875)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1021f43c861) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x152e9e53a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x16a29451885) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1131e9)) (.fork (leaf 0x15a23445885) (leaf 0x133836))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762cc5583b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x158900)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xd219431825) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1622a453889) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1e43b867) (leaf 0x123896))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10d1f7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14a23442805) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc216428849)) (.fork (leaf 0x16a2cc51893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x10e1dd)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b45288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e434839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1c629c51883) (leaf 0x132e5e4ba)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x17e2ec5989b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xf3)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc3a839) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1021fc3c877)) (.fork (leaf 0x16e2cc53897) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1fc37867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x10113f) (leaf 0x10f1f5)) (.fork (leaf 0x17626c4581b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x11621441803) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10218420821)) (.fork (leaf 0x1e2304588ad) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ca2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1c220430821) (leaf 0xb55632c4)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(prev h 1 4 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1578fe)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x1c619c31823) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b23244c859)) (.fork (leaf 0x1fa2043e87b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16e29c43827) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a29442883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1021e420839)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19e32463847)) (.fork (leaf 0xda1ac3184b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba15429815) (leaf 0x5209404805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x113189) (leaf 0x132834))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1c2364688c9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xde19c31827) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426849) (leaf 0x64048)) (.fork (leaf 0x15a2ac5188b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x101177) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844e899) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14e23c43883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ca38c32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1da1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12621c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1a624c29813)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2a452825) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x1c220430859) (leaf 0xb3d60234)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x180efa2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(inc h 1 1 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b7)) (leaf 0x1171bf)) (.fork (leaf 0xea19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1d43685d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x4c018)) (.fork (leaf 0x1622a452829) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b64f278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea394718c5)) (.fork (leaf 0x3105209411021441004) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1141b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x720c414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1021fc3e841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e22c0780b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x15626c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 28] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23bc768b1)) (.fork (leaf 0x114197) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x107151) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762ac4582b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2384688c9)) (.fork (leaf 0xf21dc34859) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1822844c821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444885) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x19a31446885)) (.fork (leaf 0x1ee2dc59837) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10716f) (leaf 0x122814))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746c8d1)) (.fork (leaf 0x14624c45883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c454891) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23646a899)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1131a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11b806)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 65 [69, 73, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x339c1a3cce9068f33441a3ccd3068f32041a3cc89068f32941a3c343068f332c1a2ccb9068b2dc465d4343995632d200cc34100330064647434186820d0e1958c7886830d041a1c30118d10d0619883418682316200fc329003d0cc619483318662311a194c32906870cf4619432986520d0e1938343864a0d0e60e8343983e0d0e6098343982a0d0e602834397e20d0e5f5834396a62fb200fc01f06870cc41a1c341068700641a1c32b06870c041a1cccf068732ac1a1ccb50687311c1a1cc59068731a41a1cc790687323c1a1cca506873204644401980320d0e1958c7a803300641a1c30118d500661a080198032316a1a0c33106830d04625433186620d0e19e8c3486630ca4198c33118450ca619383298652301a193cbff064f0bec600401f803e0c9e6558cb6803f007c193c341064f0064193c32b064f0c04193c33d064f329c193cca9064f325c193c327068730d41a1cc4b0687316c1a1cc6b068731ec1a1cc8119190c9e198832786520c9e610832798460c9e60a8327980e0c9e07b8c00803f0c9c00fc32b003f0c0400fc019003f0d0400fc33d003f0cc400fc329003f0c9400fcc91003f324c00fcc7f003f31ec00fcc6b003f316c00fcc49003f312c00fcc3d003f30d400fcc21003f308c00fcc13003f302400fc01f06872fac5f84341867a0d061a08c36867b30ac19ec2ff18590c9e1958327864e31f2195cc6f0657000c638432786020c9e1938c6c8603317c180c30118c10c9e00c8327864e317200cc34500330d0400ccc4d0033313c00ccc3d003330dc00ccc2b003300646164327864e0cae1a28c50864f0cac193c32718750cae19e832b865630a219ec343067b0cf46084343868e0d0e1a18bfc868f409c1a3d02517d10d161938345868230e2193c32b064f0c9c613432b867a0cae1958c0e867b0d0c19ec33d17f50d0e8128343a0462f9a1a0c32706830cc4612432786560c9e1938c0c86570cf4195c32b17f10cf6811833da0422f92198c32706630ca4605432786560c9e1938bf686574084195d01f17c50ca61938329864a2fd2193d01f064f40745f04325a03a0c9680d8bde86430c847ea43239fa60c8659a8fce8017002c736431f801639aa18ec00b1cd10c6e0058e66862f002c732430f9cc6002e5958e6080130024005cbb300150c36004830d9762002a003c009000f2ebc0054005800a001e5d2800686170014185cba3000d0c2600283099742001a183c009060f2de40054003800a000e5b7800680030004001cb6b00050c16000830596d2000a181c00106072d9c001430180020c065b2800285ff000417fcb5f00050bee00082fb96b6000a176cb3705db2cb45a442c9966a0b265958b46858f2cb4163cb3716890b1659582c5966a2d0a161c9f900150b064fb800a857f27d400542bd93e6002a15cc9f100150ad64f7800a856727b400542ad93d2002a14fc9b700150a5e4da800a852726cc005428f935e002a144c9ad00150a164d3800a8507268c00542819342002a13dc999001509de00582779322002213ac00b04eb262c00442739252001a134c927000d09564918006849f2484003424d923e001a11ec91d000d08be48d800684572464003421d922e001a106c8f1000d082e4758006841323a4003420791ce001a102c8e5000d080e47080068403237400341ff91b6001a0fec8d9000d07ee46b800683e3234c00341ef800e07be468800483b7001c0edc8cf0009076600381d9919a00120ebc00703af232c00241d5800e075646480048383001c0e0c8c7000906ee4568002836322ac00141ab9152000a0d2c8a50005068e3b5800283431da4001419f8ece000a0cdc7610005066636e800a82e31b6c005416f8db2002a0b6c6d7001505a636a800a82bf1b4c005415d8d9e002a0adc6cd00150566365800a82af1a9400141538d46000a0a8c6a10005053634d8002828b185c00341438c2a001a090c613000d047e3088006823b183c003411b8c1a001a08cc6090005045e3038002822b181400141098c06000a082c5e10005040e2ef80028203176c00140ff8bb2000a07ec5ad000503ee2d5800281f316a400140f78b4e000a073c45d0011038622d800881bb116400440db88ae002206cc4510011035e227800881a7113400440cf88960022066c4350011032e2198008819310c400440c7885e0022062c42d001102fe2158008815f10a400440ab884e0022054c4250011029e20e8008814b106c00440a18832002204fc4130011026e004809b881e002a04cc0090133103400540978012025e204800a81230024048c4070015023e1c48004811b0e0c002408b87020012044c3650009021e1b18004810b0d84002408386be0012040c35d000901fe1ad800480fb0d64002407b86aa001203cc353000901de1a8800480eb0d340024065800a01961a4800680bf001402fc345000d0176002805d8682001a02dc3210001016618f800080af0764000405583ae0002029c1210011013608d800880870464004403f8202000201ec0ff000100ee0478004807302340024037810e001201ac085000900ce041800480630204002402f80fe0012014c07b0001009e03c800080430004010c0750005007602e800080370164000401980ae000200bc0530001005601f8000802300f4000400f806e0002006c0310001) (ReplayFast.packedGroup 6 0x155e0e3855783a2155e021855781b20b222aac0ed1641153e592854f8f12153e40a87ce85e70bcc597454d96421536349854d97861a5a2a5c569052915265128549943a0bb2109c2131649151e51a8547946e0bb22a2c65b0a8b199c5a044358e0610d229ecb290a631ddc4154529963a14a62fb85299076166a292cb3b0a4b157c292c4ed0a4714bc291cb9f0a5914862af852184a20a6a28fca2b0a3f288c176451d967614761c6851d89d614762ae852c8a37274c28dc9d502f11466592851984de0842289c25d0a270944289c4b70a271e245934439964a10e621c87ce8a031e54280c789043108461088b2489ff14c459d44ef89de3cca272c4e51f3113f62778f3489f313bc79b44f789ca3e6a277cf2b09df0c2c79644e59f2613961868f9489c70b1c271c78d0f5911be398846e89c32cec270c38d09c314b4270c08b07fd137e12b84df964a137e12b84df84a2137e12e84df964e137e3c487cc892312447a744dd89223d4226dc4911ea5134e7b184d3877a3d92267c1e5099f1df40c044cd872a0d5a265c1e1030113161288298896b157c25ac34f167912c621684b194fa12c62588b3c8843001c2104449896a1126597844988920bda261cb3b09870d5c261c52d0987023c16244bf965212fe2ae84bf966612fe59e84bf8efa12ee400883089731df452644b78fe62c9a25ac9d11665086610c8b24874b254c1d2c951074b2cec1d2c3a5166112c618584b0818719b4061c0c3164d12ce59484b38d5e20aa258c3b106d112be52f84af94ce12b62938b3a895713b429542f985f22cba253c2f7165d12963fd88308947274c251c9d502f5127e594849d901220c224cc52d1675125652f849594ce124e2948b3a89233d1c248c0051e91104e39d8412891f095c15040cf819e123e06d81ce8917034c245c0e1039d122659984898e3a122637684898dc20ab652782ad949a0ab614782ad855a0bb2242c935090b25241634127824e121609c818088ff2c8c52f447d967a11f658b847d962a11f60cf847d83762d0223dc20d08f718bc23dc20b08f32c9423cc25708e72c5459e446f8e5a0bb2232c0691639008e59080238046119601280ec88bb1214293445b967a116e588845b849e2c5a22cc0c70591115e5278b3288ab043422ac6b31641114e59284538f9e114e3e484538f1a114610582c6889f257c163444d943a2cca225cb2508971e2c225c7090f9d111e592844791fe111e47b843f858e10fe3c6843f8c3e1f3221cc40b086b1c141764433849610ce132835c88631cbc218c73505d910be2d08b1c885b2a1c216ca7f085b2c94216c4ab167910ae276852c88532ccc214c9d9085322fc5264427873a109e1cc84279642109e2fe8b30884b1bd4212c6e305d9108e59d8a5e826b04d40e3441f89de107e56a8b3c883b073c20dc18d08370654164422381aa088e11181d0883301c45984417963e105e30f8650882b155c59e44138e82104e0c8841385da0dce18682c886db0dcc1b6c36d058910465998411944a10464de8a54881f2c7c207c0510c9510362aa8b3c88172c94205c70308171e2c3e7440982161026087840790562ca217ec2fd165d0fd65338b2287e34064814400180023bda1f5c0011de90f9e0008ef287bf000477843dd80023bba1a1c3431b450f661a18da087af0d0c6cf43d5868636721e8c3431b350f3e1a18d98803f007c6984347868e34721e4c3471a350f1e1a38d18878b0d1c68b43c3868e3452181c30319ed0f061818cf487530c0c67943a1860633c21c8c30319dd006600c8ce4871700646714341868233221c4c341198d0cc61988ca0870f0cc464f4385990232121c1cc8119050cae1958c7487030cac6394301860231921bfc30118c50ca61948c5480e701cc621437d80e6310219ec33d18610dee19e8c2e864f0c9c6024375864e300a192c32517e50dbe1928bf086cf406c5ee4365966e2a4a1b1cb370f350d8659a84fc86bf1afc58f435d90622ca21adc78906b70d641adc49b16490d663c483598f2a0d5610b8b2486a72c7c1a9c5c90c950d4659e835196760d462968351879615521a7ca7d156901f61fc807d80fa0ff21a6cb2f069b0a9c1a6c32f05e50d260f081c680033ba4000c0011dd50d0e6ca8343860a365a00cc3410033333400cc01906850d06198834186820d2200cc34100330064652433199020cc61988c8686830cc41a0c34119150d266518349995632ca198c33106930cac63b433186620d261808c6686630ca4198c33118ad0ca6039832986523112039cc3d00e730fc037c07300df2c84037c5f900df01bc58e401f868e007e00f8d1e868f34441a3c3071a25007e00c801f8682007e655801f803e0d1e65a8347994a0d1e6408c88803f0c0c00fc01f068f0ca41a3c331068f0c041a3c341068f0cac1a3cd0d068f32ac1a3cd0f068f33dc1a3c34b068f338c1a3cccb068f0d1c1a4cc450693315c1a4c349069b319c1a6cc7719150d2e67e834b99f60d2e668834b96ea334a1a4c32906930cc41a4c30106930cac1a4cccb069333341a4ccb30693328c1a4c347069331141a4cc570693319c1a4cc7706933204643434799760d1e65c834799fa0d1e67d8347987a0d1e61f834781a20d1e33f8b20803f0c0c00fc01f19f10c0e6758303860633b200fc01f068f0d041a3c019068f)) (q (ReplayFast.packedGroup 6 0x561968015866a00561618015856600562158015829a005659780158c0e005659d8015873a005608780158c16005615e80158586005616080158012005613b801580ee00562ae8015802a09ae1ff826b8e7a09ae3c4826b8f2a09ae1de826b964a09ae133826b825609ae092826b825a09ae58e826b859209ae2ec826a85ef0b5c59f426b964a09ae254826b967609ae533826b963e09ae555826b8a5a09ae354826b8a7609ae29f826b886e09ae107826b85b209ae457826b968209ae316868a84cf2c94133c3bb04cf2cec133c55d04cf0e74133c00904cf073c133c1d104cf119c133c06304cf1764133c17d04cf0114133cb3f04cf09ac133c1dd04cf14ec133c52d07e901de32b8a9e802b2c9c00acb2f002b2cec00ac39d002b157400ac4ed002b0ffc00ac52b002b14b400ac3b1002b0eec00ac583002b2c9400ac78f002b091400ac23f002b099c00ac0b5002b177c00acb3f002b01ec00ac077002b011400ac555002b0bdc00ac1bf002b00540be4583964e160e131858383da0912215c68908571a1c2fc414d967605361ce814d857a0536160814d829a10ae593842b87ea10ae54f842b8cae10ae2ae842a829b2cec0a6c2bd029b05342c1c55d0b07160454f45778bb205fa0a6c10f029b2cec0a6c39d029b182c0a6c3ff029b1cf40a6c607029b0acc0a6c2c3029b0b040a6c3f5029b14b40a6c577029b0ec40a6c4ed029b12dc0a6c3f5029b05342c1cb310b071eb42c1c12f0b0729942c1caab0b0707442c1c06f0b0701a42c1c6110b0722842c1cb1d0b0708f42c1c84b0b07164c2c1c9550b07255c2c1c9590b07160c2c2c5850b1719f42c5c6c50b171b0c2c5c58b0cf7035433dc64f0cf7046c33d458b81e6162e05984c28aef0af42bbc581153d053e087814f8232053e414814f8ad6053e14a814f8532053e3c2814f9712053e3c3814f964a053e2c5814f8d0a053e364814f964e053e40a814f8f12053e25b814f829a053e34186c0827b04f40a7c14f05910cce19985768d4f1814353cbc714ad1a9623382c88ca7159c32946a3964a1a8e55086a38c8a1f32350cb330d43274c32d467f8cfe2cf234fcc950d3f18c464b469d9a661a763838d348bc7178c0e7469b96661a6e4ea865a8d2f2d54078469196621a4644f8691979a22722cdc59b16390f8659083e18c1e0f861f080f28d1716d4327468584a21a16125868584a61a1659e8685964a19fe53e86568cd310b432b4667953e195a169c2f505a72d4417e42cb965e0b2e02482cb83be0b2e0f182cb85ea0b2e16582d385a62cfa32fc33d00e5197616882c88cb729545994657962e2cf2329c37707f1193659f864d808a05f216dce6f05b7212c73842cf9d020b3e74182cf859e0b6e16d8b3e8c830cdc31d463f90762c7231ec3f90c7b0dc431ecb2f0b2f165c599463b876a18ee1b584008c2f2c8430bcb270c2f177c30b4635964218d61ce8635964e18d61b886358c1e185e07986178482185e123861789e6185e01a82c4871b18541c6c38d0c2f0e5430bc3ab0c2f0b1430bc36b07f518561fe861587f218561b883aa866f0cdc30246098c1217e219bc3370c2b2ccc30ac597165d184e30f86138c5e0b1a305c2b30c170b04305c9850c17182c301461180de184603885f88c1f0dac307c3710bbd183658c8b3c8c17182c306c1e50c1b0acc306c9870c1b0af4302460b8586182e159860b930a182e4c3860b8c1618362fc860d88d61836303860d857a1836306860f9642183e038860f8396183e3a486048c1b1ac458f460b930e182e4c2860b8566182e161860b8e9e182e303860b8c1618360f2860d80de18360e5860d83a21836235860d825618363048b1c8c17261c305c2b30c170af43024609966218265df88a28c0f1d04303c197164d18165288b328c072bcc59d45f9913e2cc22f8cb131679171633982c68b5b17142d645e78d5e2c822f1cb5703950eae1d585e387620b122f0c7cf16490436418810d906a043608682a086bf0d7c2f0c39d01e5177e05885df81720b122eecb250bbb1fec3e745db964e176e12085db807609122ecc1470bb304e416445d78a562cea2eacb290bab0d7c41745d383da1eb22e5c87b0b9722145a045c584ca17164018b268b672cc42d9c21d0b67093445145b18c9616c620785b18b962cba2d7cb290b5f1abc417426f8d5e09be1ce855484bb0974137c26f0b5f2ca42d6c80b1649030e47a80c391fa0b1a060c0c10187030c1624219902208664048219964a086609c821983d208622d5c801105d16a658e85a98b4616a65de859c8b4f295c2d3cbc9149d085e592821783da085a2d2cb330b4b15242d2ca4f0b4b29442d2c9bd0b432804176459991721666462831186222cc22cbca550b2f2f4452845958d2e2c822c6cb1f0b1b17242c4c90b0c95161e35785879642161e0348587873a03b22b2c46d0acb11ac2b2c565149913ee27a84fb89f62cf227acac509eb2b5427acb3b09eb13d4593431386262cc22c0cb3d0b0320042c0cad1162d03d607a8b208aff195458f457d8a9215f628f84148aef22f45984215842a2c922b9c7890ae71e3c121c243164d117622e8b3a869304ac1a4456d8eee15b63c1856d8256071a2b2c8b91661158e3bb88348ac32cf42b0ca7d0ac3202458b455b873a149a2accb310ab30cbc2acc2a70621) (q (ReplayFast.packedGroup 6 0x2c9a3dcc8a116611ed64518b308f6721dc597459d8b3a2c721b2c42d06c90a7614e8b28852b0a54594429b85362ca2297c52f16751a363468b208d2b1a5459045a38b462c72078c0f11641192e3258b1e81e703cc5904315862a2cc21abc30906ad0c6618c8b3081df03bc59046518ca22c7a364c86d165d104e15e86c8833b0674209415f964e057e0af87b382d21fd23d7cb290f5f1ad441747ad8b822c7a0cfc19f0f5b289c5a047ab91362cc220fc4fb083f107c59347a984961ea612b87a9964e1ea65618b3c8f4f28b43d3ca2f16811b2614986c88d971a34365c5950d9707c4365c23d0d9510de186843683bb0c140ee43038606306a3d2c30318311ab63568da88f471ab46d5479d8d5a36b23cdce011c091e5e7008e068f0f380470147859c5238b23bfce291c5d1dee7148e2a8d571aac71e47798d5638fa3b8c6ab1c751a2e3458f24873f0e7c7ae46898d123e3a343c6871f451a0e3418fac885710ac7ee452b8a563f9a33dc67b1ff91dbe3568dae8ed71ab46d847699c0238223b3ce011c151d967008e0c8ec738a471847619c5238ca3abce291c691d3e3558e408e931aac72147458d163c9a39cc68b1e511cd61cf8f5e8e630e7c7b0472f8d123e42396c6871f491c3e3418fae8e171ab46d947078d563912382c67b1ffd006600c8d2e8dff10ac7ef46fd8a563fa200fc01f1a910ef632b83bd877a2c6a23bc43b08ef051c0bf447188e211de23b82c88def01a42ab46f18aea1bc62b88b408ddf01c4377c46b038d1b9637586e58dd21b9658e86e580d204d236ec6f90dbb1b9c17646db93aa2cca36cc90f163d1b5e0bf86d796ba132a25cc9d309711b561da85f08da7293459946d1926e184a367ca7d16791b3603786cd80e21a32365c143058d094e125825384a61b2e59e86cb964a1b2e53e8b148d93057c17646c796461b1e3c687ac8d8b1bac362c6e90d8b1bbc362cb1d0d8b01a40e446c3857a0bb2360cb3d0d8313b45934539885a14e629c8b188a6f14dc360cb3d0d83096433446b982361ae608f84b68d6f22e435bcb310d6f01ac15345998f121eb2153c8b9054f1664153c2a716611ace33186b38cd60b1a32acb310cab01b42ac459f8dda167e37085488717167c58e425984b20e2e40c8b2486df2c8c52f434b8f5a2c8a1a3cb23068f1eb41a3c78b068f298c2a4433d8d6a0cf635c8294864f2c7c193c64b064f1954193c8f7064f23fc193c11b058d0c9605e82c480e732ac658401f803e00661a38019803201ce1988073870a01ce1958073860201ce194807380e60c9619e832586060c9660c8325982a0c961928327963a0c9e0258c12864b0064192c331064b0e14192c32b064b0c04192c329064b01cc192c33d064b0c0c192cc19064b3054192cb1f064b1704609401980320c961a08325995632c200cc019064b342c192c3c1064b3424192c34b19bd0c0e1938303864a0c0e1b3830397b60c0e5ec830386de0c0e5f58303969a2fb200cc303003300641c5c389071732ec1c5ccb907170e2c359ccd10d672dc466946ad9b4a1ab60f28da68d571aac356cb270d5b1ab4359cb290d6738e4359c2531c6d1aae35586b3967a1ace71c86b3902e38da356ce390d5b16b471b46ab9c721aae12e8e368d173c74345c3091e3d0e7e345839f96420e7e7ab839f873e3d52345cf570d170e947aa46899f121a260038f8a8d0f3e7c343cb330d0f27547ce46839f4e1a0e0048fa88cf719ec341cb270d071a0c343cb3b0d0f3fe4343c41f1fed1a0e7fb86839ff21a0e33d867d959a2c9a33dcff90cf713ec7fb4527893e2cf2076c3f50a4d00b6590802d81e200b6076802d96da00b2046cb33011b274452b402d87f200b61fe802d80fa00b603a802d811a0b12015c02d00572d54015414b84360a820a0c14b0283050459f464f9cde193e41e8e708c1717640bc4087964a021e043860b810a083a14ccb290533044c14c45dd8f9a2c922c5cb270b1719cc2c5c793096d149e57585268b0b0a645944583964e160e3fd858a8567001416341ed8f1e07b60f68b24848b1eb4591419ba01e404200ac2bd002b0acc00acb33002b0ccc00ac605002b295c00ac2c1002b00540cdcb21033727440cdcb2f03372e5c0cdc32f03372cc40cdc19b048b09142c1c3a50b0725342c1c5830b0b15ac2c2cb290b0b1abc58f4583857a160e15985838c0a160e2c1858583ca1616160858583361616305858587fe16161fa85858a5a16162ee85859652161614c8585852a161610d85858a7e16122eec6af163d162e3c484b68b0b09ac59245838226160e35b8b288a573f84295c42d1fc510ae7eb83f484d72cf4135c56104d719fc135cb2904d7206414c4245966209161598245858609162fc82458c12091603782458bfa091658e824582560916303824583ca07420cdcb3b03372534301414f8f1217720a6c245164d005600a814d94be2c8a09dc20d026f193c58f4015802a2c8a08cc13b023304dc59f410f82ee043e0bf810f808a043e2ec810f964a043e2b0810f8776043e59f810f8282043e09b82c880ef074403bc12f0f59005615e80158566005659980158666005630280158582005630580158336005652b8015978e005659d80158e9200560f28015829e00565948015904600564ea8015823200564e88015965e00565cb8015865e) (ReplayFast.packedGroup 6 0x1fd61d587f586da0ffa3f9c5f316810f761ee8f048c03180476047f19d423b023f7cea11d750f0e73a8e86861f0c3c74643919cea3a3218dc39106350ca61e183288e9f0e4419446ad9ba61ab21c2cdd307090dee1bd8dba86fb0df46e0474786f63702345cd4f1ad11a266a78d6e8d0f349c69c43a19a4e34fa1bac3a106e90cae19583748c6b1d3c300c7470bff1a2c187c30f062f0c5c1e1c3c30b631a242d8c6870a5718d41bec37d0a571804295c5ff09df16c4277c52b078b0e841e2435f8d5e0d7a1d0c33107410c0e18187f0860313bc180476189de1fba039c4ef00e51d5e27787f08e9f13bc3b0474789de1d5a345c4ef0e9d0c3e277830e862f13bc18b43c389de0f0a344c4ef0d151a1e27786888c6b13bc343437d89de0df2300c4ef0c6917fe27785fe8b6313bc2d8452b89de14aa1e2c4ef07890e8627783a089ef13bc27b433189de0cc22e8c8211539173e4bd85d08a0b28e43a345039472173a240ca390c010cfe240833e86831414281407380e60d023f8c07319850e1e1c383408fdf0e1c3f744f789ee32fa180c301197d1fbe1808cc486630c0419847058e0a4022190cfc506411dee7e1832089bb13747dc476f8ede3ee2248c4910ef51dae3b5877a8fdb12447b847e58ed63dc2000cecd00011f8e76580008ed33b343b447e19d961da23d2ce991d611e8e74b8eb08e933a64759400b801639fa387c7491cfd0f5e38783d68e631c3c398470b8e161cc23cecdcd1bc51e6e6e58de28f2f372c6f243439af20d0a341cd7b068513f66bd8682803f007c6b043c1803e357a1c4c38907810d061a084fc8f0f0e2427e44f789ee32ba180c301195d1e16806901086cf2fac1b3477f97da0d9a215cbeb08551dc65f6842a89b7136c7db43d987b21dc23bdc3d91ee51de61ec8f6c873f0e7c7b44771873e3dba180c301193501ce180807289ef0c0427b47059fe61c1233dcff10cf50c867e6832086473f2c19144dd9f0213723b7cf7f09b9124678884908ed73c3c24840019dce00023b4cee500010fae77183ea8ecf3b841f543e79dbe0f9a3b2cedd07cd0f7e76d83de8ec73b641ef43dd9daa0f723b0c7611d791d5e3ab8ea28ec31d5c74f474f8e9e3a223abc74f1d090c3e1878e768e9f0c3c739400b9cbe002a3a4ce5d00150c7e72d831e8e8b396418f431d9cae0c7239cce5506390c6e729831a8e6b394418d43178e6a0c5a194ce4d062d0c3e194830e8e6b0ca472743d79c4e0f5a398ce2507ad0f5671183d48e5f38841ea43d19c3e0f42396ce1d07a10f3e70d83ce8e4338641e743c38e420f0a1c8ce1507850ca619483908e430ca470b470f9bfe1d92385cdfd0ec91c1e6fd87668dff37e43b346fd9bee1da236ccdf50ed11ab66f987968d5737c43cb468b8d161e6a1c2cded0f350ca619483848d1737bc194c3291ba11a266ea8329865236e2343c3291b790d0e6c883428d07364c1a143839b1e0e0a33ecd8d07050e066c583808cbf36241c0437f9b0a0dfa1bec65f06f90dee6c0837c86530ca41bd465f9b060ca61948d668c6b35ac194c3291a9917fe6a88329865234da2d8cd3b06530ca4692452b865234a21e4cd0707910f1e68283c6878b14ac1e243759a020f12194c32906e914ae1948d02878333841e044fd99be0f021d4ccdd075113e666d83a8874313e41d0432b99ae0e82194c329065513e666c8329865232f2198c329198101ce1988072870f0e1c0394329995a0ca61948c9889ef0ca464e43038606197a277c7a50cbd0fc680a83f089cb405c1f8436797b20d9a215cbdb06cd0c8619086fc86470c8c295432186421bfa191c3230855137626e870e89b7136c34144dd89ba1cb226dc4db0d0d137626e84f689b7136c27244dd9f0e1cba26dcf850d11124626d873087b3124439a439f87b20e7a26dc4f909b5124627784dc87b30f6424844f989f23d12277c4ef1e850f661ec8f4089f317fc27c44ef8b6213f21ecc3d909dd17fe78d87388b633c643a243d99e2e1a2a187ce4b061d0f5e3ab870687ab1d843a443d18ec61d3a1e7c77f0ef10f0e3c286aa87231dc41c8ce130ef50e166f5878686870d0c385438387b21daa1c0c3d70edd0dfe1ea879c86fb0f443d1437b8d5a0dee6bf83ce86eb33fc1e1432b99aa0e42180c30107090ca6194838286030c04195432986ea0e02180c32906010dd61bf837598a60dd61be8375982e0dea1b3c37506cf0d9c5f744fb89f619f21bcc3790b631b645974587a026161e80b83f0821b043414e44e386d618d2102c4e3164504ee102813a87db1afc2c3426f8d7e09ba1afc35f16410f861f683e0897f16c458f42ad855a2cca1a9c56b097d044e089835289131c84244425384a2094a25cc4b91665156e2ad8b3a8b5716ac59445d5821617522a5c54b1651133618484cc896b15a425a453980de17fa015c02b163913d627a85388b4f169c59945218a422ca2123c247164d09061208b2682470c1c091420f841e2c922a8c55116791f7e3fb8b268edb20bc5944305860a1db23edca5716651f664168b288fab1fbc59347d18fe22c9a17ac2f5165d1f3e5888b3c8d271a4c59047c98f922c923e6c7f5164d1f2e3e88b248f831f3c59247bf8f962c92347c68f16410016002892a8f7b00244fd46df860e1b7a30cc0030c310da618583688aa7154c59e423f847e)))) (q (q (ReplayFast.packedGroup 6 0x13b43d6cb3d0b67152432b41ab82fa06ae5c1818080a3012458e402b966600ae357802b964200ae097802b8eaa00ae0f2802b8dde00ae411802b8d7a00ae1ce802b8d7e00ae20f802b805601465928051835601462b3805180a216ce32285b386f216ce55485b387f216ce22385b38bba16ce19984d98f1213662d984d9964e1366276847280a31af4028c56700a32c94028c6af00a32c84028c12f00a31d54028c1e500a31bbc028cb3100a3122c028c82300a30e74028c6bf00a3107c028c5e100a304f4028c7ad00a3012c028c73f00a31f14028c7b700a31ed4028c4d900a30fe4028ca6500a30ccc028c61300a316cc028c05108e51ed60f287b582fe1ed636a87b58db61ed659787b3916e1b223d6c17d0f5b135c0c0473f809604da2f0c8230bc31e842f0caa30bc106ae01581ab904606ae0d5873f8f421a8a36ac1e50dab133c36acb5d02fd0bbe59282ef8f960bbe3e482ef8f120bbe53e86c085c713b459e41ab805606ae59281ab966606ae3b981ab8d5e06ae59081ab825e06ae3aa81ab83ca06ae37781ab966206ae24581ab904606ae35d81ab8d5206ae20f81ab820a06ae27681ab964e06ae2c181ab8f1206ae3e681ab820606ae0d582e38f960b8e09b82e380960b8e09e82e381f20b8e0be82e396820b8e36d82e391620b8e3ed82e38502104a0d5c41f035704140d5c4ed0357160c0d5c82303572c9c0d5c78903571f340d5c10303571dcc0d5c6af03572c840d5c12f03571d540d5c1e503571bbc0d5cb3103571aec0d5c6a9035718a40d5cb41035722c40d5c281035729940d5c19d0357184c0d5c077035708f40d5c06f0f55041659e81058ac20416521834e80a3107c028c4ed00a32ee4028c4b700a30fe4028c23d00a309a4028c3330f69012e02580518f5a2c72015cb3300571dcc015c6af00572c84015c12f00571d54015c1e500571bbc015cb310057208c015c6bb00571aa4015c41f005700ac028c55d00a3142c028cb3d00a3073c028c1c700a301bc028c06900a32c74028c6e700a31be4028c54900a3195c028ca7900a329ec028c6dd00a3181c028c7bd00a321fc028c5cb00a316d4028c42f00a303f4028c56f00a30b1c028c8ff026d00ae357802b964200ae35e802b873a00ae35f802b805601461fc8051820a12ba015c41f005704bc015c75500570794015c48b00571af4015c6af00572c84015c39d005700ac028c5d900a32ccc028c77300a31bbc028cb3100a3208c028c6bb00a31afc028c6a900a30de4028c1ab00a32e5c028c3fd00a3022c028c07500a30de4028cb2100a304bc028c75500a30794028c6ef00a32cc4028c48b00a30e74028c2f100a30b14028cb1d00a3000c028c03500a300cc028c03100a31b9c028c6f900a303c4028c06f00a304ec028c6db00a326f4028ca4b00a305f4028c6dd00a31ee4028c05105c7172c171c42f036303f409b413b972e04ee1fe813b86ee04ee1bc813b883e04ee55a813b94ca04ee257813b885a04ee0d9813b824604ee164813b887a04ee0be813b80a204ee171813b827606c621b81b1858e06c628f81b18a7606c659e81b192da17c20d5cb3303571abc0d5cb2f035722dc0d5c08d035727440d84105883e041606981058a16041628a81058d5e04162368105805604162ec8105966604163b981058f060416411810588d6041659881058d7a041659081058d76041635f81058d52041628881058a2e04161998105835604163ed810585de04165978105972e0416270810587fe04161788105963a041637381058df20412178c09305e3025416241ab966606ae09781ab883e06ae36d81ab948606ae4e881ab937a06ae0be81ab965e06ae02481ab80a206ae5cb81ab963a06ae27081ab87fe06ae36e81ab802a06ae3de81ab90fe06ae2e581ab83560bc632b8a9e8357107c0d5c4ed035714d40d5c53f03572c9c0d5c7cd03571e240d5c79503571e4c0d5c20f035700bc0d5c62d03570b140d5c13703570c240294105883e041628a810581a604162ec810588da041659981058666041602c81058ee604163c18105904604163bb810588d6041609781058d5e041659081058d76041635481058fb6041617781058a92041628f8105965e041659e8105866a041627681058776041629a81058a7e041608281ab85e206ae16481ab887a06ae0be81ab85c210da082c06f020b018c082c1b3020b1ee4082c1dd020b06ac082cb3f020b0bec082cb41020b041436ac7a10f990bc60e882f183220bc63e687a080a723dc163402b904600ae599802b8d7e00ae35e802b80fa00ae032802b80ba00ae01580539486014e4e88053965e014e5cb805387fe014e1d586d480572ccc015c78300571ddc015c6bd00571afc015c07d00570ccc015c5d9005704bc015c06500570174015cb2100571f6c015c2ef00572cbc015cb9700570ffc015c3ab00572cf4015ca1d00572894015c6dd00572c74015cb5500570124015c1d1005705f4015c2e5005710f4015c02b00a7014c16442ef8f060bbe19982ef825e0bbe48582ef83620bbe17782f185e205f20d8c77303631e0c0d8c82303631ddc0d8c12f03631aec0d8c6bf03631aa40d8cb2103631b240d8c7b3036316e40d8c5bf036306c439fcb410e7f2c7439fcb550e7f03c439fc1d10e7f08d439fc7a10e7f2c9c39fc73f0f99) (ReplayFast.packedGroup 6 0x20ce39b861689632c74258c6dd09631be4258c6e709632c84258c39d0963107c258c4b1106701bc419c0ff085d20c60048831884a122a417c82d105f04bc417c6bd105f1abc417cb21105f0e74417c6bb105f1afc417c6a9105f107c417c5d9105f04f4417c2ef105f18a4417c631105f1e84417c7c1105f29f4417cb3d105f13b4417cb27105f160c417c7cd105f056c417c74d105f040c417c6ef105f2cc4417c82f10631cdc418c28105d920be28c882f965e20be599882f964220be258882f968220be034882f916220be58e882f8c0a20be50f86dc89632c84258c0f1096300b4258c0310963023c258cb9709630ffc258c82f09632c74258c09509630bc4258c3ab09630ed4258c083096312c4239482f865e20be598882f866e20be36e882f905620be50f882f8bd22d02251c02b09472ccc251c82d09471abc251c6bd09471afc251cb2109470e74251c0e109471464251cb2f09470214251c12f09471aec251c6a90947209c251c8030947201c251c82109472c94251c5d9094705f4251c04b09471cfc251c04f09470124251cb1d09471b9c251c6f909471bcc251c6dd09471bbc251c4a3105f01bc417c42f105f1e84417c0fd01fd20b6599882d937a20b632d882d851e2ad207fcb3101ff107c07fc5cb01ff1ee407fc8b101ff2d0407fc0ff105b0404416c7d5105b1ef4416c4ed1033152459e44a39642128e37784a39662128e59984a3873a128e07884a3805a128e0e884a38666128e19b84a3972e128e17084a38da6128e14284a38a92128e28f84a387fe128e59e84a38a6a128e2518591886e0bfe0c282c881c30214070cb3301c300ac070c12f01c31abc070cb2101c30e74070c6bb01c31afc070c6a901c3107c070c55d01c3142c070c56b01c32cf4070c7b701c30d74070c80901c31044070c80101c3205c070c0e105ff200c17fcb2505ff2c9c17fcb2f05ff176417fc18d05ff08d417fc19705ff0b2417fc0f105ff10f417fc06f05ff01a417fc07105ff05f417fcb1d05ff2cc417fc04b05ff1cfc17fc6e705ff1be417fc6dd05ff10bc17fc54905ff03f417fc5cb0f7902160158085825e021635e80858d5e02165908085873a021635d80858d7e0216354808583c202160f1808583be02161ae8085900602164038085964a021641080858bb2021604282ff843e0bfe2b382ff8a320bfe59782ff888a0bfe0bd82ff85fe1cfa28ccb330a332c8428cc9d10a331b4c28cc3330a3322dc28cc41900590bfe2b382ff964a0bfe10f82ff96660bfe1bb82ff8ca60bfe02482ff87fe0bfe19982ff866e0bfe19682ff963a0bfe36982ff8dce0bfe37c82ff85fe14662a4851987762cf2042cb33010b00ac042c1e1010b0d74042c6bd010b1abc042cb21010b0e74042c6bf010b021428cc6db0a331a6c28cc6d30a332ad428cc3330a332c2428ccb3d0a332ee428cc591095d0216015808583c20216599808586ba02164038085964a021641080858bb20216401808583be02160f180858d7a02163578085964202161ce80858d76021635f80858d52021640c8085905a02165978085810a1466257851988d614660dc8519966214660788519805a146604785198666146619b8519972e14663698519850a14661ff851984f614662518519967a146640085198a92146659385198dce146621985198466146658e8519810e0bc2251c03d09470cb4251c337094700c4251c41f094713b4251c25d094714d4251c3ab09472c9c251c09509472c74251c6dd094720ac251c0150947287c251c5e909472d04251c2fb094718b4251cb3f0947083c251c0b709471e543ea42ff84f60bfe14282ff825e0bfe25182ff80920bfe02282ff963a0bfe59f82ff8dce0bfe36e82ff85fe14662a48519943e146659e85199682146629a85198c5a1462042c82d010b2cbc042cb25010b1764042c085026d20b6599882d93a220b6369882d895e20b61998591837200b2042c0850b2306e4257408596660216590808581e2021601680858062021604780858666021619b8085972e02163698085850a02161ff808584f602162c88085963a021604a808585e202161d58085810a20b6041882d967a20b62a4882d946220b6183882d886e0b222c8c591105b1b74415c33310570cdc415c32f10570ae43dc482580de20963ac81c8904313a4410c4f1103b2cf440ec801164d2066015881983c22066599881986ba206640388199006206609788198d7a20663578819964220661ce88198d76206635f88198d52206620f88198aba20662858819967a206620888199002206659388199022206640b8819965e206623288198096206639f88198092206658e88198dce206637c88198de6206636e88198a9220660e488198c0a2066037881980e2206621788199662206607e88198b96206645888199682206608087bc88cb04bc23248179666205e4e888178b2e20565848ab49023069c408c23501e111965928465964e11962198465964211961408465901a119619b84658a92119637184658dce119623281c8901b2cbc406c4e3101b2c84406c39d101b1004406c2f3101b0bd4406c079101b020c30b480b80f20b12403c49f100f1fec36048058eb2071a401c80d10071ff436047f7964e1f163c487cc8f6f073c3dbc1d30f6f1bcc23247b58bb21ed610f817e8f5b)) (q (ReplayFast.packedGroup 6 0x43e35e810f8d5e043e590810f873a043e35d810f8d7e043e354810f883e043e416810f907e043e1ae810f896e043e3e6810f83c2043e0ad810f8206043e0ce810f85da043e03b810f8e6e043e00a810f857a043e034810f80ce043e031810f87fa043e302810f8d36043e58e810f876e043e0878841916221062c98841826e210610d8841968221063148b24907f00ac41fc4a3107f2ccc41fc83d107f20b441fcbb9107f13b441fc4e9107f13ac41fc283107f04bc41fc6bd107f1abc41fcb21107f0e7441fc6bb107f1afc41fc6a9107f107c41fc803107f038441fc25d107f2c9441fc5d9107f20fc420c069108306e4420c0671083018c420c1b310832c74420c6e7108315dc420c33310830cb4420cb9710830cdc420c3ff1083147c420c3bb10830774420cb3f10831b4c420c04510831b6c0be457787fa15de30a85778a6a15da41fc7a1107f080441fcb27107f2c8441fc39d107f03c441fc02d107f2e5c41fc337107f0ffc41fc3b1107f0bc441fcb1d107f164c41fc6dd107f04dc41fc015107f287c41fc7d5107f19e441fc677107f19cc41fc2c7107f18ac5a04267876e099a41ecbb9107b1abc41ecb21107b0e74257448f8436123a41cc62d1681128e09784a38d5e128e59084a3873a128e35f84a388da128e59984a3894612ba419c46d10671d6c419c12f10672c84419c82110670384419c80110672c94419cb271067087c419c43310670214419cb31106727fc419c37310672044419c477083920c62b3883188da20c65908831873a20c63298831865e20c65988831941a20c625683f4905f06743e248279642209e1ce882788da209e2b384ae8aef00d42bbc02f041d00ae015857788da15de09785778d5e15de5908577873a15de35f8577966615de25184ae896301a4258c0710961128e23684a38eb6128e59084a3873a128e20f84a38aba128e2b584a3967a128e2518577904615de0f28577947e15de32b8577838e15de377857794f215de03484b1966212c658e84b193fe1b72251c46d09471d6c251cb210947127c251c35d09472c94251c82109472004251cb27094710cc251c08509472cc4251c9ff09470dcc251c8110947071c251c41d094701a4251c30d09450dce593837383920dce034837381aa0dce58e8373848e0dce36e837383d20dca042cb21010b01c4042c6ef010b20440e4402b8d7a00ae042802b86f200ae01584b18d5e12c659084b1873a12c635f84b1921612c659784b1966612c625885778d3615de36d8577887a15de3698577866615de1fc85778aba15de2b58577967a15de1ae8577882215de50e8577904215de531857785da15de18382c889631afc258c6bd09631abc258cb2109630e74258c08509632ccc258c90b096323dc258c8ff09631924258c379096300ac258c6bb09631aa4258c4b10aef2c942bbc577104f0fe4413c333104f1b4c55548258cf21f42403cead100f3aa4403cec7100f3b0c39fc7670c7b1d9431ecf0b0c7b3c1c31ec7ed0c7b1de4318cf7b0edd15de5998577965e15de0978577964215de1ce8577883e15de2ae85778a1615de2b58577967a15de1ae8577882215de4008577900615de4108577964e15de2ec85778aee18c64088631846a18c60cb863182fa18c60788631809218c6037863180e218c658e8631885e18c659886318dce18c637c86318dba18c62a486318f7a18c643f86318b9618c62b782c68aef2c9c2bbc4330aef10442bbcb330aef2cbc2bbc12f0aef2c842bbc8250aef13642bbcb1d0aef2d542bbc0490aef07242bbc80d0aef20ac21244d99666136637384d98df213662a484d98cb62aaa258c6bf09631af4258c6af09632c84258c39d09632ccc258c90b09632cbc258c37909631914258c12f09630384258c35d096315ac258c1e109630fe4258c33309630cbc258c6d3096326f4258caa5096320c4258c5770963107c258c447096313642ee44a38dba2c72070c7fb01c3202436040858056021609780858d7a02163578085964202161ce80858d7e02165998085810a038607084a38ace128e28c84a3965e128e1bb84a38ca6128e22284a387fe128e19984a3866e128e36984a3850a128e13d84a3954e128e41884a38f6a128e59284a3894612c61ae84b1844212c608684b182fe12c629f84b188962062251c827100d038604280e19666038601580e1825e038635e80e18d5e038659080e1873a038635f80e181c2128e28c84a3965e128e41684a39062128e25184b18db612c634d84b1887a12c636984b1859212c619984b1850212c625784b1860e12c601684b187f212c61fe84b180fa12c62a484b180ce12c603184b1836612c603a84b1811612c659e84b1858a12c61dd84b1876e12c601a84b1806612c608c8122894704bc251c085094700ac251c82d094720c4251c4a309630d74258c4b10c632c942bbc21b0aed12c659984b1805612c625184b186ba12c609784b1810a12c641684b1906212c635784b18d7a12c635f84b1964212c61ce84b181c212c628c84b1965e12c635d84b18d5212c620f84b1905e12c60bf84b182fa12c613f84b1809612c639f84b1809212c631484b18c6212c63d084b1963a12c637984b18dba12c653284b18dde12c630984b1966212c643f84b1896218f6510863d866e18f63de863d8c7a20ce03e88338c0e) (q (ReplayFast.packedGroup 6 0x43c028cb3d00a32ccc028c02b00a3128c028c28300a304bc028c6bd00a31abc028cb2100a30e74028c6bf00a3107c028c33100a3014403ac75500eb208c03ac1e500eb041403ac48b00eb2c9403ac5d900eb080403ac46500eb152403ac5f100eb195c03ac20900eb2a7c03ac7db00eb0ccc03ac3f900eb0ff403ac07d00eb01d430ec96d0c3b0b1c30ec0030c3b022c1624465825e119618384658dce11961648465963a119621e8465809205f2028cb3d00a304bc028cb2100a30e74028c41f00a30144232c35d08cb0784232c7a108cb12bc232c0d308cb119430ecb250c3b176430ec21b0dad119659e8465825e11962b0846594fa11962a48465860e11960ac84658dce119616484658f82119658e8465828e119610d84658092132a028c12f00a32c84028c39d00a32084028c0e100a32004028cb2500a32c9c028c5d900a310cc028c4af00a31194028c59300a30ccc028c33700a31b4c028c54900a31b6c028c6e700a301440be45939642164e1ce859387f2164e01685938366138a232cb2708cb13cc232cb2108cb0e74232c1a908cb06e4232c4e308cb03c4232c02d08cb0ffc232c23308cb0cdc232c08708cb1524232c2f108cb1b9c58e4331821e0cc659e833196660cc6015833189460cc61418331825e0cc6357833196420cc635d83318d7e0cc635e83318d520cc620f83318a160cc619884658eaa1196411846583ca11963b984658dde11963db8465838e1196598846580d2119658e84658dce11962c98465908e11962a48465826e11962f884658cae1196104846594f2119636e84658c0e11963de846590fe11962e583878c3a0b1a198c56b0663142c198cb3d06630a0c198cb2106630e74198c41f066320b4198c35d06632084198c80106630cc41c3c6f3070f1b8c1c3c74d070f10941c3cb1d070f16941c3c549070f1ef41c3c88b0ca90cc659e8331964e0cc641683318a160cc61418331825e0cc65908331873a0cc620f8331810a0cc6598833186620e1e3db8387838e0e1e0cb838780d20e1e58e83878dce0e1e36e83878a920e1e3de838791161812198cb3d066315ac198c49f06632c94198cb27066310cc198c35d0663205c198c50b066304bc198cb2106630e74198c41f0663078c198c1df06632044198c1c90663138c198c3730663018c198ca1d0663196c198c69b06630cdc198ca9f06631194198c40106631834198c045033f0ee40cfc3bf167d043e599810f89ca043e015810f8946043e7d9810f9fd6043e141810f9a96043e097810f9a42043e00c810f8782043e35e810f8d5e043e590810f873a043e35f810f99f6043e7ba810f99a6043e35d810f8d52043e20f810f89a6043e275810f89d2043e276810f9772043e593810f9c1e043e41e810f8a2e043e235810fa006043e7e3810f9662043e767810f9956043e087819f8c8a067e1bc819f8c92067e485819f91fe067e47b819f992e067e79c819f87fe067e1fc819f982a067e597819f9d3a067e1c3819f8ec2067e2a0819f8a76067e1d8819f8666067e19a819f8792067e27c819f8336067e7dd819f85e2067e6e7819f9df6067e696819f878e067e382819f963a067e6a3819f9a56067e3bd819f8dce067e379819f85b6067e2c7819f9ab6067e6a1819f9afa067e215819f8d06067e6ab819f8662067e6bb819f8656067e33e819f8742067e3ce819f9aa6067e6b9819f8cbe067e6e4819f9bbe067e398819f907e067e414819f9046067e0f2819f9c8e067e387819f909e067e25b819f8f9a067e351819f8206067e0ce819f8bb2067e03b819f80c6067a427c789109f1e4c427c795109f2c94427cde9109f0b1c427cdb5109f1764427c6ff109f370c427cd33109f1cbc427cddb109f1a1c427c745109f1b64427c689109f39f4427c72d109f0dfc427c7a5109f1ce4427cdbf109f39ec427cdd7109f3a54427c6ab109f3ab4427c721109f1da4427c735109f39e4427ce91109f3aa4427cec9109f1d9c427cf0b109f1fb4427c76f109f3dec427c779109f3c1c427c765109b3b0c422ceb7108b220c75a483f866620fe3698aaa900f3a54403ce91100f1f84403410f907a043e235810f9662043e276810f964e043e5dc810f8056043e251810f8506043e097810f8d7a043e357810f9642043e1ce810f8d7e043e20f810f821e20fe597883f907620fe28c883f963a20fe3d0883f8eaa20fe411883f83ca20fe5aa883f8f9a20fe0ce81d0821f1af4087c6bf021f1abc087cb21021f0e74087cbb9021f20f4087c46b021f13b4087cb27021f13a4087cb33021f00ac087c4a3021f0a0c087c6bb021f1aa4087c41f021f20fc087c201021f1e84087c4b7021f1f34087c15b021f1d34087c103021f0674087c10f108b0794422c773108b01dc422c06f108b01a4422c067108b018c422cb1d108b164c422c137108b1cdc422cb25108b1764422c19f108b2e5c2bbc3fd0aef14fc2bb419f9772067e1ff819f87f2067e02c819f8a76067e29f819f8776067e199819f802a067e0ee819f85da067e59f819f937a067e17d819f833e1f6a41fc823107d21061d583fe8e6f2cc439bc6290e6f184c39bcb410e6f09a439bc23d0e6f22c42fc410f8f42043e41e810f88d6043e598810f89da043e593810f9772043e274810f9666043e015810f8946043e141810f825e) (ReplayFast.packedGroup 6 0x9ae10a826b967a09ae2a4826b84d612ee20c84bb8d3612ee59284bb8a3212ee2ec84bb965e12ee0bf84bb8c1e12ee10d84bb89762c9a10acb21042b0e7410ac3fd042b107c10ac4ed042b14d410ac53f042b12bc10ac46d042b146410acb2f042b185410ac0b3042b00ec10ac037042b160c10ac2150bc3083c2f0cb7d164913662ec83e08947005c251c6bf09471abc251cb2109470e74251c555094706e425743e180760f8601b820e81ff2c9c07fc41f01ff03843e240178d7e005e35780179642005e1ce801781e6005e0978017883e005e28580179666005e00b80ff904603fe3bb80ff8f0603fe0e780ff87da03fe11a80ff963a03fe59380ff8df203fe0ce80ff8f9a1e8200bc6bd002f157400bcb3d002f15ac00bc6af002f1afc00bc6bb002f1aa400bc35d002f127c00bc803002f208400bc801002f2c9400bc5d9002f2c9c00bc3ed002f2c8400bc39d002f03cc00bc0b1002f08d400bc233002f15ac00bc55d002f2cf400bc49f002f2c9400bc35d002f099400bcb33002f142c00bc509002f023c00bc555002f04bc00bcb1d002f1b9c00bc6f9002f1bcc00bc549002f021400bc1cf002f2cc400bc419002f181400bc597002f104400bc65b002f0ccc00bcb2f002f0bb400bc3e1002f100400bc01701ff021c1624017963a005e0ef80179662005e5908017873a005e2aa801780ce005e07980178176005e0568017802e03fe03780ff861203fe1ab80ff909603fa1dcc96d058d03fe59e80ff963a03fe37c80ff8dce03fe2a480ff883e03fe3d080ff953e03fe30680ff92da03fe4b980ff877203fe16380ff967e03fe17d80ff81fe128e21784a38c86186220ccb3308332f5420cc4b1083326f422b437393a20dce55a83738aba0dce59e837380ea0dce53c85a080ff208403fc0e100ff200403fcb2500ff2c9c03fc5d900ff10cc03fc23300ff021c03fc3ff00ff01fc1b9c081041d0a0e5908283873a0a0e024828386d60a0e599828380a20a0e59e82838a920a0e2d2828386660a0e1fc828388020a0e285828381060a0e2ac828394260a0e45b82838d360bd2028cbb9108100ae097802b8d5e00ae590802b873a00ae35f802b883e00ae0158051850601461b980518eaa0146411805183ca014637780519662014620c8051965e014220ccb21083320ec20cc83708332c7420ccb55083303c420cc1d10833023c20cc23508330bc420ccb270833162c20cc30b04030674100c825058d0146097805186e601463aa805183ca014624580518056014602882019666080610084198506106622284198f6a10665928419967a10662b384198d7e106620f84198bc21066135841982b215221b9c6af06e71af41b9c6bf06e700ac1b9c05106e72ccc1b9c20106e72cf41b9c56706e72c841b9c39d06e70dcc20ccb2f08331064251cb2109470e7428c4419825e106659084198eb610662368419906610661ae841983c210663778419838e1066598841980d218fa1b9cb2106e70e741b9c65306e70ccc1b9c83106e71b4c556420189d6080635782018d7a080635f8201805608060288201966608062b38201850608060978201964208061ce820184020dce3aa837383ca0dce377837396620dce413837386e6106659784198832128e41d84a38fea128e04a8b1c86e7208c1b9c4ed06e72c9c1b9c4e906e71af41b9c12f06e71abc1b9cb2106e70e741b9c6bf06e7107c1b9c65306e711141b9c33306e71ed41b9cb2506e717841b9c78906e71f341b9caad06e7104c3ed420189d6080635782018d7a080635f82018056080602882018ace08065908201873a08061008373965e0dce20c83738fea0dce04a8373963a0dce41d837396620dce235837288332c8420cc093083300c420ccb1d083303c420cc83b08310dce2b3837396420dce1ce84ae84031abc100c6bd04031afc100c05104032ccc100cb2104030e74100c6530403209c100c33304031b4c556410f8442043e0f082a080a300ac028c28300a304bc028c6bd00a31abc028cb2100a30e74028c6bf00a3107c028c4a300a32ccc028c10f00a32cf4028c05104030de4100c90b04032cbc100c20106e71d541b9c82306e707941b9c48b06e71bbc1b9cb3106e70dcc26cc50b09b30fe426cc33309b3136430ec5490c3b0c1c30ec15d0c3b119430ec6a30c3b051c16444d98cae136655287da86e72cf41b9c28306e71edc1b9c1c706e701a41b9cb1d06e71b9c1b9c54906e7195c1b9caa506e729e41b9c7db06e71b741b9c88b06e7181c3de420186f208065908201873a0806100837387f20dce19983738da62aaa100cb3d04030a0c100c12f04032c84100c39d0403142c100c56b0403127c100c35d04032c94100c82104032004100c5d904032c9c100c433040308041b9c54906e728741b9c6e306e711941b9c81106e50806593820189e6080659e8201964208061ce8201883e080632d8201954a080630682018c8208061788201963a1362028c10f00a32cf4028c02b00a3128c028c28300a304bc028c6bd00a31abc028cb2100a30e74028c6bf00a3107c028c05104032cbc100c7a10403080430ec7550c3b208c30ec1e50c3b1bbc30ecb310c3b20ec30ecb1d0c3b2d5430ec0f10c3b074430ec23506632c9c198c19d0f9908065908201873a080628c80758ad601d640b835c80a3))))) (q (q (q (ReplayFast.packedGroup 6 0xd4e4e9835380de0d4e03883538b360d4e2d1835396620d4e424835382da0d4e2a483538d420abe5ea84568477194c5974053858a014e1b68053876a0ffa00bc01700a71bac029cb1d00a71abc029cb2100a71afc029c6bd00a70e74029c06900a7014c11dc02d04772ccc11dc333047712e411dc46d095d014e5908053873a014e285805386a6014e37280538d8a014e4088b26802f005c029c0530477119c11dc6af04772c8411dc39d0477159c2574051873a01462768051967a01462a4805180a208ee307837280a7014c11dc01704771abc11dcb2104770e7411dc467095d01ae1ff806b972e0ff2029cb3300a7005c029c00700a71abc029cb2100a71574029cb3d00a7014c035c6f300d71b8c035c77700d71694035cb1d00d7020c035c2e700d70ccc035c27900d72c9c035cb2f00d7183c035c04900d7110c035c2af05e5014e2ae8053967a014e285805380d6014e5998053802e014e0038053825e014e35780539642014e20f8053838e014e0e7805380d2014e58e80538dce014e2a4805380a608ee593823b900208ee32b823b94f208ee176823b8c0e08ee3e687a080a71abc029cb2100a704bc029c06b00a71bbc029cb3100a7142c029c1c700a701a4029cb1d00a7005c029c50900a72ccc029c3e100a7110c029c42100a7212c029c55d00a72cf4029c00700a71b9c029c54900a701bc029c1cf00a71aec029c6a900a7107c029c19700a7014c11dc82304771dcc11dc5f10477195c11dc209047729e411dc4b104770bb411dc7bd047721fc11dc5cb047716d411dc42f047703f411dc56f047704dc042c8ff058d014e35780539642014e0348053963a014e373805380de014e2ae8053967a014e2b580538d76014e3548053883e014e1ae80538832014e40180538822014e17680538f7a014e43f80538b96014e2da8053885e014e07e80538ade014e09b805391fe014a041c55d010715ac041c26b167901ae0358083964e020e59980838f06020e00b80838d5e020e5908083873a020e233808383c2020e1358083967a020e5dc84ae80d72ccc035c78300d7005c035c00700d71af4035c6af00d72c84035c39d00d71afc035c4ed00d72cf4035c08300d70214035c6f300d71b8c035c5a500d72c74035c33300d709e4035c3f900d700b4035c23b00d708d4035c22900d7138c035c06b07672cbc1d8c8b716610216041808589da021659e8085966602163c18085802e02160038085825e021635e80858d5e02165908085873a021635f808588ce02160f080859022021604283b184d60ec624f83b183920ec659883b1964a0ec603483b188660ec658e83b18dce0ec61f083b18a920ec627183b188320dce19b83f8810713b4041cb3d01072ccc041c7830107005c041c007010704bc041c6bd01071afc041c6af01071424041c50b010715ac041c26b0107127c041cb25010710cc041c08306e71bcc1b9c6e306e72c741b9c2e706e72cbc1b9c44306e70abc21042e792160dca13cc6af04f32c8413cc39d04f31afc13cc69706bd020e2768083967a020e0038083825e020e5908083873a020e042808383c6020e0ef80839022020e59880838392020e034808380c6020e58e80838dce020e1f080838a92020e221808389c6020e20c80838842020e19b80838b2e020e15580838802020e30b80838766020e1d78083810609e659f8279808a0bd2135c80106b905062a4860480570d0413c40178056005e00b81418de605061f68b1c80a32cbc028c9d100a322dc52c40179666005e0158017802e014635e80518d5e01465908051873a014635f80518aaa01460978051883e01461f68051963a014637380518df20146251805184d60146411805189760146199805180a2050659e81418a92050632b814194f2050625881418fb62a7a028c6bd00a31abc028cb2100a30e74028c6bf00a30fb4028cb1d00a31554028c07100a32cc4028c3e100a32e5c028c3ff00a3208c028c48b00a303cc028c41f00a313b4028c4d900a30ec4028c53500a314fc028c14100a30144173c30905cf1784173c51705cf1444173c4c305cf0b9c30ec2e502f9178635785e1964217861ce84ae87c32cbc1f0c90b07c1136659384d98bb2136609e84d9964a13663c484d981fe13663e084d9802a136654182ec89771abc25dc6bd09771afc25dc02b0977005c25dcb3309770fb425dcb1d09772c8425dc39d097703cc25dc5550977128c25dc26b0977208c25dc07109772cc425dc08f0977107c25dc3f9097701f425dc37909770f8425dc60f09770dc425dc2c5097702cc25dc4b70f410f8659783e190760f864e883e18b7e1eca0a0c0b30283160c1f04119823205060a082c884d71be4135c6e704d72c84135c39d04d71554135c07104d72cc4135c0f304d709ac25dc333097712ec26ccb3d09b3152426cc4190c0912ee59084bb873a12ee07984bb8aaa12ee37384bb8df212ee13584bb866612ee09784bb891612ee03884bb966212ee03784bb89da12ee25d84d98a2e136628884d988da136628c84d98da6136659784d9937a13665cb84d985da13661ff84d9802a136641584d98a6a13661d884d98a7e136607f84d9908e136642584d9964a136626c84c289772c8425dc39d095d09ae097826b891609ae590826b80e209ae598826b873a09ae20f826b87f2) (ReplayFast.packedGroup 6 0x1e0c082c773020b04140d3c235034f03540d3c60f034f073c0d3c125034f04b40d3c245034f0b240d3ca65034f130c0d3c30d034f15240d3c2ed034f15840d3c5f1034f195c0d3c9ff034f2c940d3c209034f2a7c0d3c1a7035b1f6c0d6c145035b0ccc0d6c2c7035b25b420041058ee604163c1810590460416357810596420416038810596620416531810587c20416031810580ce0416034810580de041635f81059afa041659e81058d7604163548105820a06b62a481ad8ac206b62f881ad8cae06b659281ad841206b653c81ad85da06b64ff81ad834e06b60d682f9839e0be60cb82f98f7a0be643f82f98b960be62da82f98ade0be62cd82f9908e0b1a0d6cb25035b174c0d6c1ad05f3299417cc24505f3051417cc2c705f321fc17cc7bd05f31f9c08041a793fe069e2d481a78b3a069e2d181a79096069e02581a78b6a069e2e581a78f7a069e0cb81a7802a069e0e781a7824a069e09681a78976069e12281a78592069e1b981a785f2069e3f381a789c6069e16681a785ae069e12f81a784c22cfa082c773020b208c082cb3d020b1aec082c6a9020b04140d3c575034f15e40d3c571034f1bc40d3c7a7034f29940d3c5f1034f195c0d3c209034f25ac1634105860e04166918105803204166a581058782041635f810599f60416357810599a6041665c81058f0e04161e481059a5a04166a381059ab6041634181058f060416590810580e20416598810587c2041616d81059d9e0416031810580ce0416034810580de04167d881058d7a04167ba81058b52041621581058b46041674e81058606041632181058c920416025810589f204166558105992e041679d8105820a069e60981a7878e069e27781a7878a069e59281a79bd2069e69581a78742069e2e981a7860a069e6a181a79ab2069e6a981a79b6a069e0d681a7825a069e6bb81a79ae6069e34481a79b9e069e12281a79ac6069e2ec81a78cfa069e32f81a786fe069e3cd81a78f22069e34581a79a66069e6e381a79b86069e3a381a79c22069e12381a786f6069e18b81a79bbe069e6ed81a79bb2069e38581a784be069e13081a78dfe069e36c81a78d56069e38781a7859e069e39781a78e5a069e39081a78f46069e31a81a78e8a069e39c81a78e6a069e73e81a79cf6069e73c81a79d26069e74781a78722069e75681a79d52069e75281a78ed2069e76481a79d8a069e30081a78ece069e3b281a78ec6069e78681a79e12069e1ee81a78922069e1ec863082e3005c0b8c6bd02e32ccc0b8c6af02e32c840b8c6bf02e30e740b8c4ed02e32cf40b8c35302e307240b8c07102e32cc40b8ca6302e30f840b8c2db02e33b3c0b8c06302e3019c0b8c06902e301bc0b8cd4b02e335f40b8cfeb02e313940b8c78502e3143c0b8d00302e31c140b8cfc702e3128c0b8c77b02e315ac0b8ce4702e314240b8c4f102e33ec40b8cd2302e333ec0b8cf7502e3334c0b8c41f02e3069c0b8c49f02e30d740b8c26b02e308d40b8c23302e302ec0b8c22902e302b40b8c0d502e3183c0b8cb2502e3200c0b8ce1102e3358c0b8ccbb02e33ce40b8cdcf02e309140b8c4c302e310640b8c10102e316a40b8c59d02e310ac0b8c5a302e33a740b8c84b02e3190c0b8c04b02e30d5c0b8ccab02e3325c0b8cc1302e3177c0b8c36302e3073c0b8c52b02e3077c0b8c13902e30b3c0b8cd3302e3021c0b8cf6302e310040b8c17106fb0ccc77d4363824a0d8e096836389760d8e164836385a20df2080c145020304041b1c3630a0b1d0c282c5050f3d130e18384c38976130e0cc84c38b3a130e2d184c38a56130e42584c3825a130e1ab84c28a5712ec295c59d0a57168c295c84b0a570d5c295c42109870df4261c65d0bbd12ee22184bb887a0b221b9c59d06e7212c1b944a39f7a128e5188fba834f005c0d3cb33034f1abc0d3cb21034f01c40d3cb31034f298c0d3c3e1034f01a40d3c06f034f15ac0d3c509034f13b40d3cb3d034f13c40d3c41f034f127c0d3c35d034f09ac0d3cb25034f200c0d3c265034f174c0d3c247034f06b40d3c1a70947065c251c18d09470c14251c4190947066412244199666106635d84198d5210662a484198832128e0a084a388ae128e4ff84a3937a0bb220ccb330833152420ccbd50833104420cc2ed08331ef420cc88b0833172c20cc5b50b350c162ce83058b460c16425830580960c1618283b385920ece2ec83b3887a05f20b8c4ef02e30c0c0b8c4f902e30f1c0b8cd2b02e30f140b8c3a102e3354c0b8c68902e30dfc0b8c78702e30f240b8cd2d02e335040b8cd5902e300640b8c3c102e3351c0b8cd5b02e31a0c0b8cd7502e319f40b8c79d02e314ac0b8cd7102e3197c0b8437d80960df62df84a682e337240b8cdc502e30df40b8cddf02e3376c0b8cdd702e31cc40b8c70702e31bf40b8c6ad02e31c3c0b8c72f02e31cb40b8c72102e31e8c0b84305888610820b8c74502e31ce40b8c73502e339f40b8ce7b02e339e40b8ce9302e33a3c0b8ce8b02e33ab40b8cea902e33a940b8c76902e33b240b8cec50e7d05b60b681718aea05c60b883058ae20c1637883058f4e0c121b9c5a906e7168c1b9c04b05e50d4e599835396420d4e2de83538efa0d4e4e983538e560d4e0e4835380d20d4a0e4c0f1039308d40e4c1c906e72dec0e543539666)) (q (ReplayFast.packedGroup 6 0x6e397801b9a82006e3a2801b9aae006e73e801b9ae2006e3d2801b8cbe006e3f0801b9b86006e6ed801b8db2006e396801b8e72006e73d801b9d2a006e756801b9d8e006e3b3801b9e16006e3f6801b8ede006e7bd801b8ef2006e783801b8eca006e761801b9d52006e747801b9d06006e740801b85c2006e16c801b8592006e092801b82fa006e0d4801b83be006e091801b80360b3a011c46d00472c84011c39d00472ccc011c50b004700b4011c33300471b4c011c51900472cbc011c33700470cd4011c32d004701ac011c3cd004703c4011c03d004711ac011cb310047298c011c4670047034c011c41f004713b4011c235004708cc011c0b5004708a4011c05100472cf4011c11900470c1c011ca2f004728c4011ca2d00470b24011c6f10047008c0dac077036b07740dac075036b2cfc0dac087036b01140dac2d7036b177c0dac079094d05b6599816d8d7605b6354816d866605b619b816d8da605b60a0816d897205b6516816d8db605b6183816d82da06d62d181b58c8606d602581b5876606d60be81b5827a0bba011c1df004706d4011cb3f0047008c104c04904130b5c22441c980f2177a0dac1df036b2cfc0dac2fb036b01140dac2d7036b2d040dac449036b17a40dac84b0b3904163578105964204161ce81058d7e04161bb8105965e04162df8105820a06d613781b581e206d604781b580620db2012c025036b159c0dac6af036b2c840dac39d036b121c0dac4ad14bd06c64ff82ec835b3d8c0d6c1a71ec905c67de81718a8e3eea082c06f020b01c4082c069020b166c082c83b166100963578025964200961ce8025895e00960128105964e041600b81058d7604163548105883e04162ae8105810604165998105967a041641181058eee04163c181058ee60416531810594ca041612281058f2204163c981058a9204162f881058cae0416104810594f204165508105858e0416176810592d6041612a81058fa204163a081058e7a04162f18105839604165a0810580de041608281718b6a2c72082c1b10b45020617680818a920202012c6af004b2c84012c39d004b0094257408194f2195a03acb3d00eb158403ac78b0a91009600b8025820a00960128075963a01d653180758d5e01d6590807589e601d635e8075966601d6034807584de01d6178807584f201d611980758ad601d63bb807589da01d659e8075893e01d65928075873a01d61ae807584ca01d627880758d7e01d60b88075965e01d6485807593a201d603a8081956a02065098081885a02065848081966202062d38081866602061888081856e02062ec8081810e02061078081810210020b8c6bd02e31abc0b8cb2102e30e740b8c4ed02e32cf40b8cb3302e31ddc0b8c56b02e30d740b8c06902e309e40b8c23502e304ac0b8c1d302e3077c0b8c1e302e309bc0b8c24502e313cc0b8c2f102e302540b8c0ad02e302c40b8c0b502e308cc0b8c49f02e32c940b8c26502e313c40b8c6bb02e31afc0b8c6a902e3183c0b8c1ad02e30a0c0b8ca1302e30c1c0b8c16f02e312ec0b8c75f02e317bc0b8c07502e30b2c0b8c32d02e30cdc0b8cb3f02e30bec3d34075921601d2012c017004b1af4012cb33004b15ac012c105004b1ddc012c4ed004b2cf4012c49f004b2c94012c5d3004b1abc012cb21004b0e74012c35d004b0994012c803004b09ac012c4f1004b1aec012c6bf004b1aa4012c41f004b05c4012c235004b00940dac06f036b01a40dac071036b2cc40daca13036b0f840daca63036b09140dac411036b1d7c0dac60f036b29940dac16f036b10c40dac141036b15240dac333036b22c40dac65b036b1a6c0dac401036b0dcc0dacb41036b2a7c0dac56f036b18340d3c9730771009635780258d7e009635e8025964200961ce80258ad6009659980258eee00961358025893e0096592802586ba009613280258ba600960b880258d760096354802584de009601281a7834e06d659781b585ce298a0d3c6af034f2c840d3c26f034f1af40d3cb33034f15ac0d3c777034f127c0d3cb25034f174c0d3c39d034f0d740d3c265034f09ac0d3c6bb034f1afc0d3c6a9034f06b40d3ca13034f298c0d3c5fb034f10440d3c141034f0b9c0d3c549034f1d7c0d3c333034f22c40d3c65b034f1a6c0d3c431034f20340d3cb41034f012c0d3c049034f168c0d3c0fd034f04dc55540258ad6009624f8025964a00961ae802584ca00965998025964200961ce8025834e0096597802587c2009648580258b7e00964e8802580ea009655a80258eba009658480258b4e009619980259166009618880258de2009601285a2834f2c840d3cb25034f174c0d3c1a7035b183c0d6cb25035b2cc40d6c32f035b10040d6c311035b01e40d6c2a5035b177c0d6c5d9010d069e50981a78bf6069e3af81a782de09120b8c0f102e306d412341058d5e04165908105873a041635f8105820a05c658e817180d20722082c6bf020b1af4082c6af020b2c84082c39d020b3fac082c4ed020b1394082c785020b143c082d003020b1c14082cfc7020b2cf4082cb33020b128c082c77b020b15ac082ce47020b1424082c4f1020b005c082c6bb020b1aa4082c41f020b0d4c082c1c9020b01bc082c069020b019c082c063020b01c4082cb31020b0f84082ca63020b05c4082c823020b) (q (ReplayFast.packedGroup 6 0xce08c8033825600ce092803380ea00ce25d8033859200ce0438033858a00ce03c8033802a00ce3ed8033946200ce516803383ba00ce59f803385f600ce022803385ae00ce3d38033894e00ce2f480338b5200ce3788548802b290c3334011807a004619a8011865a0046599801186660046233801188da00460698011883e004627680118a7e004629d80118a6a00465938011848a00463c880118f2a00463c4801189b200461aa8011841e004600880158db6005625d801582c600563ed801583a2005600e8015833a00560c280158fa2005659f80158cee005617d8015968200565138015943e0bb2008c33500230cb4008c011002b074400ac17d002b007400ac045002b0b8400ac591167d00460d78011824a00460ee8011859200461868011886e004617680118022005600a8033967e00ce05b87d080472c84011c39d0047142c011c06b0047022c011cb3300471dcc011c77700471df4011c46700470794011c0d30047145c011c41f00470fe4011c07d004700b4011c371004706fc011c1b30047019c011c2c50047000c011c023006703cc019c0b1006700ec019c0b3006700e4019cb270067160c019c4b700671e44019cb2500671764019c123006704ec019c4bb0067290c019c9bd00672a7c019c2ed0067195c1334023873a008e03e802380d6008e045802387f2008e1b88023858a008e001802380ce008e031802380d2008e0378023883e008e0198023806a008e1228023804600de59e803780ea00de59280378bb200de0918037876600de02580378b4600de0cc80378a9200de333813a804701ac011c4ed00470edc011c3bb00472c9c011c11900471e242bb401b804a006e285801b8d7a006e357801b9642006e1ce801b8d7e006e20f801b88da006e233801b9666006e28c801b965e006e035801b8116006e00d8023963a008e13c802380d2008e1f68023812a008e0498023805a008e17880238756008e1998023876a008e59e80238da6008e03f8023953e11ca00dc6bd00371afc00dc6af00372c8400dc39d0037009400dc50b003711b400dc51900372cbc00dc06b00372ccc00dc4670037034c00dca630037006c011c6db00471a6c011c4bb00471b4c011c30700470ccc011c54900470fe4011c02d00472cf4011c3790047018c011c0670047008c01bc3bb006f085401bc3b7006f20b401bc119006f0d7c01bc2ed006f15dc01bc2bd01fd006e00b801b804a006e235801b9662006e599801b94c6006e35e801b8d7e006e357801b9642006e1ce801b8a16006e236801b803600de0e280378bf600de01680378ebe00de1998037866e00de00a80378da600de142803785da00de0b7834a8037005c00dc02500372ccc00dca6300371af400dc6bf00371abc00dcb2100370e7400dc50b003711b400dc51900372cbc00dc06b0037022c00dc4670037034c00dc41f0037006c01bc06f006f06fc01bc1b9006f06cc01bc069006f018c01bc067006f008c01bcb27006f014401bc3f9006f01f401bc15f006f0dc401bc0f3006f0b1401bc215006f00ec01bc0b3006f00dc086cb3d021b160c086c26b021b2004086cb25021b12dc086c5d9021b086c086c791021b04340b6c21302db152429b4051966601461998051865a0146028816d897205b659e816d877605b629f816d8a7605b608c816d83ba19320afcb3302bf09140afc78902bf1e440afcb2502bf17640afc57702bf2cf40afc26b02bf15240afc21b02bf1a840bf4023804a008e35780239642008e00b802380d2008e0dc8023837e008e037802394c6008e35e80238d7e008e1ce80238a16008e23680238a32008e597802380d6008e045802388ce008e0698023883e008e2768023967a008e028802387f2008e011815f8c1e03ca028cb3300a31aec028c6a900a30ccc028c33700a305b4028c4b900a30504028ca2f00a328b4028c0e100a30c1c028c6f100a32c94017c5a3005f012c1d94023967a008e5908023873a008e23680238a32008e59780239666008e233802387f2008e03e802386e2008e1228023858a008e03a8023805e008e59280238866008e2ec80238b26008e2808023843609aa00dcd7d0037005c00dc025003711ac00dcb3100372ccc00dca6300370b6c00dc6bd00371afc00dc6af00372c8400dc39d0037142c00dc46d0037146400dcb2f003701ac00dce9d00373b3c00dcfc700373ecc00dc46700373fac00dc3f10037145c00dd003003733ec00dcf750037334c00dc6bb00371aa400dc41f003709bc00dc0f1003700b400dc33300370cdc00dcefb00371b4c00dc4b900370a1400dc02300372c9c00dce0f0037006c028cb3d00a309ac028c14100a328bc028ca2d00a32004028c1e100a3057c028c79100a31bc4028c6df00a3067403b401b9a46006e00c801b9a96006e1e0801b879a006e79c801b866a006e01e801b81a6006e269801b8a6a006e2a0801b8a7e006e29d801b9b9e006e122801b8336006e7dd801b8f22006e3ca801b8f12006e382801b85da006e6da801b964a006e6f4801b8ef6006e00a801b8572006e2ec801b9aca006e75b801b9a66006e1ac801b8686006e6a2801b8436006e3cd801b9ab6006e723801b86ba006e385801b9aea006e3eb801b8e1e006e33e801b9976006e6e3801b8f0e006e6ef801b8792006e37f801b9a5a) (ReplayFast.packedGroup 6 0xee674183b9972a3a0215dce6f05770aec738438b99760e2e3368cb886fb35941bec19d1ac50dce3538b3286db3adc1b6cb9b1d690d9e21583678af60d9a1b1ce6f06c7210c738435f88760b221a9c28f0a9d0b5674182d585aa3a021a6c5df01e10c5e6eb831686871bb41a1c6e105d90c66409831994fa1f0218bc6ab0e410be633782f8860b0e94182c94f060b2c84181c39b16610bee1c882fb9d560bee76482fb8ece0bee1e182fb9d4e0bee762863c85f3030417cc66505f30c2c16342f7937a1f6a177cf6305df25a47b240d781ae0c62173c43505cf2a0c3e0425984b22cf2169c71105a50b8640f82e18ba20d9216ccd3505b304f4699403784aa00da16bcf6305af3d9416bc3ad05af0ed416242d38e120bb2166cfbd059b11c47dd42b98cde0ae633282c6856f06340a641bb83761f6a141c65905050abe3bd8704855339bc154c2a91ce10aae6b282ab832e358a141c6611681085e1ac8217842e2c9a079cb2101e7177c0794279964a09e63098279858e09e63cc87ca84d704b4135c12504d71764135c4bb02f1099e152842084cb1d04132c73b05d9091e1698b2e846b2c8411ac5f50d19038e03780e381c608d65908235874a1a32119cb2f046717d4119c5fd04672c74119cb31046701241a6415d93a6057210ac87f0f7904c65a781318262182a109c04b042716f40bc421196420846359854c8413188c104c613041319d439b4201982608060258c14838b36d40e2c1ed1b6d06d675b81b59d6a06d60b681b5910606d630d81b58c4a0b1a0c2c791030b11941a5416d9d6e05b675a816d80a605b643e8b4082bf3ef40afc51f1f75057636d815d93a2057609d815d881e2cba0adc7ff02b7203c36040fd963a03f62da80fd8afe03f607e8024829334d40a4c1491a6504ee0bb813b96fa05f2086cb27021b0634086c1e9048d041658e810580de041603881058b3604164258b30818b028c062c0c503b902de24680b785561082051c2cd05ed0276597809d85ea0276179809d85a2202a049c5bf0c95023e4b1844e810f2c94043c20f00ff194403ec0a300fb0274162407786661b4a03accbb00eb02ec65c40539d6e014e4448eb480a33a0c028c2d91d01003e0078b22807b057401ec15b0f9900ee0ae803b82b21f0201cc2af0cb500de08d8450805700ac1b0403393a20d3a017c1690f91009e2ec8210804b2c74012c38b004b2efc2d1402394fa177200dc61300372a142ee401780de2012008cb2f002316fc008c83b0d91003e35e800f9666003e011800f8666003e012800f88da003e00d800f8a16003e357800f9642003e1ce800f8d7e003e20f800f801e004658e801184f200460348011811e004613780118126004604a80118fea00460298011955a0046551801188e6004641186d2801f1abc007cb21001f0044007c069001f0094007c017001f2ccc007c6bd001f11b4007c023001f0044007c1bf001f06e4007c467001f0ccc007c01b001f034c007c46b001f2cc4007c3e1001f1114007c6af001f2c84007c39d001f142c007c6bf001f0414007c3ff001f0164007ca63001f018c007c1b3001f009c007c06f001f0144007c823001d004601180118d7a00463578011964200461ce8011804a004628580118d7e00460788011811e004600d801184de0046018801186da00461ff801180b20046599801188da00461998011897200460698011802e004635d80118d52004620f801188ce00462358011966200461f0801194c6004619a8011848a004655680118da600463ed8011904600463bb80118f0600463b98011802200be59e802f806600be2a4802f8f222c9a011c0250047006c011c50b0047005c011c6bd00471abc011cb2100470e74011c6bf00470fe4011c02d004701a4011c1051639006e00d80239046008e01280238d5e008e5908023883e008e0f2802388ce008e59980238eee008e011802f963a00be13c802f80d200be1f6802f812a00be049802f825600be047802f94c600be532802f858a00be0e8802f861600be11a802f964e00be2c5820080471abc011cb21004700dc011c06300470094011c0d300471af4011cb330047006c011c823004711ac011cb3100470f84011c6bf0047005c011c39d0047142c011c46d0047298c011c023005f0cb4017c335005f119c017c06b005f0ccc017c06f005f06fc017c1b3005f01a4007cb33001f1df4007c1e5001f107c007c00f005f2cf4017c245005f0054017c075005f1f6c017cb25005f1524017c307005f0664017400f89da003e29f800f8a76003e29a800f8776003e593800f848a003e08c800f8f2a003e3c4800f83ba003e107800f964a003e59f800f801e00e6022803982460eca01bc6bd006f009401bcb33006f006c01bc823006f11ac01bcb31006f0f8401bc6af006f1afc01bc017006f2c8401bc39d006f142c01bc46d006f298c01bc023006f0cd401bc32d006f2e5c01bc333006f01ac01bc773006f1ddc01bc77d006f119c01bc1e5006f034c01bc6bb006f1aa401bc41f006f09bc01bc0f1006f004401bc033006f2c9c01bcb3d006f2ccc01bc245006f005401bc791006b15243ed4033967a00ce0788033807a00ce0188033811600ce599803394c600ce3b980338eee00ce0f28033964200ce11a8033816a00ce1198033845200ce0e8803380ee)))) (q (q (ReplayFast.packedGroup 6 0x7b40a643ed965e0fb608383ed82220fb61f283ec8cc31284164465d963a19762fb859a836328240d846598a9200e230ecea50c3b3a9c30ec61d1d3918067f5860194be18068018704879b3a2c1e645c3964a170e3fd860087e30fc45924529963a14a62e185288c031e2430046558caa2ca232bc5f70d3119563be84068ca717dc346464f82562c72322c2a90c8b193c59846438d5e1a32320cb210c831ac4346463f965218fe3fd876c8c7b09c47be46358d7a192a2d8cb1f0b6317242d84631965218c6404876c804f009c592461d9d3618761dc83c284db2cf4136c3bb04db09b420645c5876e2cfa185c30b0b890c9659283258c261efa017cb25005f29f4017c02f004502ce05983248c2f17640c1460b87d6182e248860b9e0e182e3b2860b87ce182e1b68ebe876b184c3e443ad876a0eb2011c02316490eb61d6860b834e182e00182c48c0f1abc3254235964208d635782348c070a04301c15905d918063e08601841a1f2a2ffc1e10529031e06580c7818e10522fdc4e31665030665d80c1997203061c580c181822c9a1e3c39f1f81004e58e80138efe004e009877083130f1c0c445ef9aca17be3998d6289233c2c248c4910bdf0c0c2f742bb8f220d2a154c2bb05530aa458e45ef9ef611b22f4cd350bd30b4c69941c59b6a07166db81c5838a17a63ca8b268bc32c942f0c7cb0bc32f2c3df45df88d612b22e8cb250ba31e243e545b1963e16c6358864a876311ac1d8c3b116650ace31082b28b4f092c15040f58b4e03d22d4c6630b5319ac06145a7872e177a159c63305670acc03e45a586662cca2d1c7fb0b4720042d1cb250b47126c59e459d88c21a922c9c68d0b27162c2ca44ff906a13fe12c82a088b3010c22c4269966209a645b82698d2209a63d5826984d213fe41b82c684bb097427fc2570ed9117e59d845f89d2117e22f84fe8a5b14b459d459196761646274859188c213fa277cb3b09df038424c409381262c7a271c33309c722e41fc40418082138e5918a5e85f7138c17dc4ef05f50f6627183d989de201a1c4c4ef07b108061c48201840217fa27ec38909fb08042d8401f803e1a0a27bc01f09f90c06100830089bb08043b043c9840213da1d0c38907410dd6100837480e701cc1e444db84021d5a26bc4ef0ed50c3e1c4830f84020c3a248c4ef0921135627184dc89a30e24343446d89c61dba1cfc4e309b50ca627787e4860713bc3bc427189de0e7a0f3c20103cf0e241944189871234aa023c3891a59006600c8d4680831344020c4d70083042c020cb3b0083079c020c2a100830a54020c4c90083156c020c39d00831264020c0d3008311b4020c09f008309c4020cb1d00831354020c6db00832ccc020c30300830fe4020c3ff00830ccc020c07700830164020c03f008312e4020c777008310ec020c35f00830f04020c06900831bdc020c1d10083132c020c1890083063c020c041008f011c59f430389a20c0e26b830382160c0e59d8303873a0c0e264830389320c0e599830383ce0c0e14a83038ab60c0e069830388da0c0e04f830384e20c0e58e83038db60c0e1818591897216463698591905216463bb8591888a164621d859186be164659785918252164648085918dee164626585918096192a181cb33060722fc181c445165d079e59d81e78992079e26881e78ab6079e23681e79666079e08581e789aa079e26881e78db6079e22281e783ce0c0e597830386061b4a138c271163d10a62a48574860710a4181427189a209c62228271966609c61f08271966209c61cd8271964609c6138859194be16462358b3a8607230c181c8b706070c0c1fc458b8236162e11e82c6897b10b425ec4bd156915e61fa857995c215e620f849889c32cec270c56b09c115de592857794fa102a2bac46d0cb515c610686b28a8f2c842a3c6b30d2501b6036834884e32c8c257402b807e00ae045802b805609c22a0c8b9166514de304852b910214ae43c8b408a332cf428cca7d0f9d116606d8458826b1ba409a4517963e145e2de864a8a1f01bc287c5fd038d0bfe30982ff858e0bfe54284de8313062417f4505963e1416095850581262c72280ceb70a03221c75a43c1824a0f0609682c886c70db43f74345926e0d165658602803f006400fc3c1003f352c00fc01f068b34cc1a2cb7f1a6901ce100807380e60d16669834599a20d161a2836286db3b3c1b6c36d1da113be79c84ef86f23cea271cb3309c73ecc271c3411f61006600c83899a420e260978d22803f351400f43638eae0e22154c2a906c70d8c59744d994f60b1a0fec1fd0b35130e2e4864a894f05fc253cb5d03010df6155837d86fa2c9a246ca7b156911c664a847180fa325a237cb3b08df107c29742b19cde0ac61588e7084cf110c1334313862611be5c9831488a72cec229c39d09590d06236834194222cea040c0811679051665d81458ce632e2090c121028b051425b433b86c20cee1a0833a88a32c9c228c46f0f99096612e8258889f12841aa435f88820d7a224c463089306540e54437888210de21d841c849f093c21bcaff086f2c142294431964210c62fa868c83f707ec218c2070d651066238841488232c94208c81307e31e2421c42b7964e0ade0f482b687db028c1234205840a07ea1eecb2107bb17dc34643cd9d4a3afa1e2c1950299) (ReplayFast.packedGroup 6 0x20747834849903a3c2a421c0471a810abe7e382ae900b3aa4402ce8b0e773b2439d45d789da160a1dcccbb077301d41dc45558abe2cf207ac0f50aa9124664a830081431264050c0a10bad0f6640e83d99d2a0f6674883d99d5e0f6676383d98ece0f6600083d989220f661ec88059e0e201639b8804908309ac597483f88b60b1a41ec5ad0fb1168650585a08e773a9427bc81d09ed191603881ca85770aec591460b941e1cea2f7c0470bdf1edc2f7c1c50bdf0a5c2f7c81d0bdf35042f7cd570bdf35c42f7c65f0bdf370c2f7cddb0bdf1b642f7c4dd0bdf13e42f7c1890bdf34f42f7cd530bdf35b42f7c37f0bdf36fc2f7cdd70bdf1aac2f7c3d10bdf1ce42f7ce7b0bdf2c9c2f7ce110bdf01d42f7c7210bdf0c042f7c7350bdf0cac2f7ce790bdf13442f7ce910bdf1a2c2f7cea90bdf0dec2f7cec90bdf0e142f7c0010bdf1d3c2f7c3910bdf3a9427bcec50c1501ce59380738162090a00fc019003f13dc00fc073003f2c9c00fc01f0bdf17bc6be4073803201ce15584f68033011c00cc01900e73504039c0730c8b05245924073808e01ce00c80739a8201ce03982a98d3a352a0e2c1c516450a5e3228297965e0a5e1548297852e2cc227bcd7509ed20ee2ae883b875601aa419c13b1067049c1af48318e4e20c6025813a89572cec255c55d0955108e2358422808f011c3dbccfd0f6f115467d42db89ba0b6e27c82db87520b6e66882db80ea0c02158c81d05633a74158ce9505633ab4158cb2f05632c8c158c1c50563373c158c7e105630f64158ce7905633b1c158c73505631d9c158c72105631244158c6ab05633c1c158cdd705631d94158cdbf05633b0c158c37f05633aa4158cd6d05633a3c158cd650563358c158c0510f6d0a5e16d829785622c72132c81d04cb3a54132cead04cb1da4132cb2304cb0714132cdcf04cb0f64132cec704cb39e4132c76704cb1cd4132c49104cb1c84132cf0704cb1aac132c76504cb375c132cec304cb36fc132cea904cb0dfc132ce8f04cb35b4132ce8304cb3594132cd6304cb0a5c132482d832620b60c3882d8146106a415c10b0b0919ee1fa867b94be14ba33cc4550cf31ad42c2458784b2161e3fd858488df2b842374529963a14a637585288a0f2c9c283c7890a0f1acc25b43c78f1617821dcc679164d0d861558d6c867f3a5419fcead067f3abc19fce9b067f0ee47474323878e0c8e2c3832386460cfe33d9004804314fc010c05900430d84010c02b0043141c010c021067f0cfc19c45df8bbe2cea414c485166116c658f85b1920616c2413c4270f39207e40f8b3a904b16fc303441988322cf240fc48b103f1184297481d9df620762d28ef8902f1c44598481186822046571846e901b1df441a46978bee1a5a1dacb25076b2a141dac1d9076b07041da40d781ae0c423d9cb210f671a343d9c7b30a9907fe34681ff83fe164a405c0af1017071c405c09f0aad201e1a78b24900b3a2c402c765100b3aac76147f589da14ba3f9c77710690bfe12b82ff85fe2c9221ccb25087309dc21c4787920a1e1e1bc878792161e1e59787878ad61e1e1cc87868fdf107c3f7c4ed096d1fb647b8b1e8ddb1b84376c6ed0fdb2ccc3f6c5490fcb274c01c47d188c21f4627885d68d9f092c367c2510d9f1b3c59242b5857a0ad615a87cc8f8b170c10847b783220b22160c2c10fbd1ece4a486b28f3f194c58e479d860a1e761ce86428f3317642534787865e0fe23c1c9050f070de41ff477f88c210721d7c1e5075f07843ec4333865a0cce1d7840084770ccc11dc8b9047722dc11d4779921612fa3b0c761027918d658f8635920a18d23b8c5ab164d17062e0857e8edf17f4346431393a20e92157cb3d055f1e14157c4a3055d039e59880e781b2039e07383128d470ddc351cb2f0d47172458f45ed8bda1fca1d2c3410d450c161d28305860a2c823b5cb1f0ed7184c328476180120b4a3abc4850d1903ae03780ea8eab1fec592474d81c205323a3c1a316811d0e0f2874383c2101a075c3a501d703ac34647418836074239fc3a50e7b109c39ec39d0d191cee1a0873b94261cee3848b308e6f3a7439bc3b91d350a163698285850a1812388c71116751c263848b3a8e670d04399cadd08dd1c462358709873212b2378cb3b0de315e4378cb9f08dd1b9612c829a8dbf2cf436fcb250dbf177436fc44b0dbf184c36bc54908b51b562df86d58b821b5659786cb888a05da22ac455163d1b16276867e88732a0c21c46c189d61b06279881c8d7f0ad423946a796761a9e2bc86a789321a9e27684508ab72cec2adc56b0ab51a964e886d28d470ec4369469788d62cc2348cb3b0d23003c348434186822cca348cb3b0d231abc348cb210d2315ac348c39d09310fb659083ed874a151a1d3cb1f074f23dc1d3c62f0ca106160c28b22810f1154043439f87c60fb2190c39f0641006600c8d5c80e700646ad404780e6011a182c305074f0e9c59d44558d7e115622a8b28805714fc01540c5819a0312080c16f020103f607e8b1e8d0f1df436a414182822cca232c6e108c91a0e3658b208cef166459146538ca62c82321c643164114c62988b288c0f181c58f4345868a2cea18cc31916490416034810480ef0d0403b447b84b211ea00bc12f002d00e601c8b328cdb2c8c532466786ee199e2828b2e8ccb)) (q (ReplayFast.packedGroup 6 0x92c41e436387ce0d8e23683639ef60d8e1c483638ba20d8e1b183de86532cc4194cecf065305b4194463d8e2e15fa26bc4a905910ca63b283299d7e0ca618183298ba20ca631e832889ab135c26a432986521352236c4d708d9197e194846c87bf0f7c42d438390b20e0a00cc0190cbd19f642c865e808f011c6ac44d1808e355a1d0c8431aad0cae19583a086eb0dd4268431b863621721f5c3eb10910f9e1f3884e863f0c7c428431d863a214a1c1c38310a9197e33e885487030e0442b43a98cbe215a0c4c3a9031100862d280208d4f0fd43534127843e049a452c8a5165120ce4198b1e91571664591488f8eee223a30ec7770c3922a65318b228b83170458f443984ea10e23fac55f0fe91f463e88b3a8dab16f436a40e388aa038a37dc12f0df50ce62d283389147228c58f44ab89562cea418c1e510611bc61fa86f081db0c14076473387ea1cca402c13103cd1d163be87458eee1d160f2874580961d1636a874582ee1d162678745963a1d16034880a8e732cbc39cce9d0e730b54402462b9aa618aa18bc2c5062f0b5416dc01905b719f416dc85505b7377c16dc6ff05b71cbc16dc74505b7214416dce9305b73ab416dc84305b7355c16dcd7105b7197c16dc85705b7376c16dc6d905b71cb416dc73905b7214c16dce8f05b73aa416dcec905b7007c16dc73105b71c3c16dc7a505b7000416dcf7505b70acc16dc8a705b70b6c18bc4f7062f062418bcea5062f34f418bc3171d1506d642281b4914f3d8c453c3ad1ec90e6e598839b8736229e59888a780e2229e1978310914b1abc3b64833920a192a19fcead067f0cfc74e40bb8176186235fcb3d0d7f29f435fc6bf0a3119c61638671826213f231bc9d30c6f24141a7417182e218de17686378c6e1dea1dac6710c3109e61da82788ecf1d9c42443678e8a21420dac387036904c61b38b1c824f049c098c83302630d7c09848a3826e228e5e2857e889f2c94227c5d9089f113c16448a1835a17ba44fc309113b325444ecc97113b21ac44ec621058d226e22a86509133202441a4839891a0b1a158ccb90563051415843c999560f223b4cb3d0ed32b441b64627992a189e64b86278c4e20e218bcd53062d0db659e836d902619fa000c769000300041b6c36d1d8d221e03f820e8827104c3fc485f80de0c42019c90b006518ae6b6886e8b2f2ccc2cbc5490b2d14f6594853d8d7a14f224ec49d16510e1e31583868e6b24b439ac939058d18e61668639860e057a27ccb2309f31b8c15d44918f4a2072246c8f70919033606682f483f3136c0fcc4f903f306240fccd3d03f30e840fccd3303f30cac0fcc1f909210c5e42e83179ada0c5a31bc50107b10dfe00c837f8cfa0dfe42a837f9bbe0dfe00f837f8dfe0dfe1eb837f8e1e0dfe421837f89b60dfe27c837f83120dfe69e837f9ab20dfe6b8837f8cbe0dfe42b837f9bb60dfe36c837f8e5a0dfe39c837f90a60dfe74a837f8e920dfe6a9837f9ada0dfe1bf863790be18de6eb86378d5618de39086378e6a18de42e86379d2218de1ec86379d5e18de1dc86378e9e18de1c2863786f618de345863789a218de1958637860218de64a8637992e18de31b86398c7205b2442c301110d03ce1ab80f290370cac44242e185c2206a44bcd35112f1d84699489589f20622449c5ad11270a1c3ec486d90da1342448cd6d112321bc6eb456d80d215b21e2c4f10789223e034861c82f705e40bdcb7b02f522360bc888d82ee223609685d883bb10ec0eec44103170f043a0413f83be04fe09f818b83160772444cb29111320243b648878656221e3a7888589a222163cd8384910734f4440c189110313e4440c3a91103334c43dc38b06011d963b2884e90f30cac26846658cca2c9a43bc1e510ef1df42c242af855e2cca159cc9505670acc64b45a78436169a255c39d095513662f884d98f9e136656984d88ec72c943b1c78900450dae162836b87560dae1b5840287730e441dcceab07730bec1dccec90771006e592801b80360b1a1dcc00109ed0ac61dc82c6809b0ac4592404380860136026814c8ba31d8c42d429f8bba0a7e14f85d090eb1cb4439c73910a521c64818871916a262218bc37f062f1cd418bc85f062d17161dd85c490c71cd44314201840221c61c888718e6e21c6755873a90df0dfc42f4131843e04c2417cb27105f1fec417486d86020caa435cc9510d718cc64b45c3827a170a434c72110cf1cd442e486588361992431c85d07b121861dc8cb8903b1a2440ec37f103b217c40ecdd7103b1aac40ec3d1103b1ce440ec853103b0f6440ec85d103b1cd43dbc7210f6f0f3c3dbce0f0f6f0e143dbc2ab0f371a2c1bd4435886a1caa190cfc706410ac616382b18c260ac230ec1e50c3b04ac0e842b1951a177214bc2970561099614b826485f70a5c30e41898f6e0622100c2970403207417d41c5838a08063db8201852e080227ec1c509fb1edc27e43758f6e0dd2195c7b70655002e14b800a87870a5c1e144d7903a135a187c1c5061f1edc1874391852e0e42194c81d0651079e0e281e78f6e079a387c2970e1d0dee0e2837a803f007c3cdc1c50f351e5e0e28797803e1e5a42fc1c51b7d217614b8e7890b720747814019803235d2023c0471a85216600c8d7690af07146e14855838a371a429c2971cf5214614b8e7c909f) (q (ReplayFast.packedGroup 6 0x2f605e835d89ba0d76430889e852322dc3524169966605a60b4829190a60a4659d8291963e0a46148835d8ad60d76235835d8caa0d76429835d96760d761ce835d96460d760078494852305a4148c85305232cec148c39d05232c8c148c46b095d05a60b48b3283d700640f5c79703d71c2c0f5c70f03d7377c0f5c6ff03d71cbc0f5c36703d71e940f5c4db03d722540f5c04703d735c40f5c3a903d7376c0f5c6d903d71cb40f5c87303d73a540f5cead03d700040f5cd3d03d73b3c0f5cb3103d732ac0f5cb1f03d73a3c0f5cea903d73b240f5c76703d713dc0f5c65f03d73a940f5cf7b03d73a2c0f5c30303d7219c0f5c76503d71c840f5cec303d71aac0f5c84503d7375c0f5c89d03d721bc0f5c30103d735b40f5c8791aa905a61ae816983ca05a65988169963e05a627f816993a605a60f58169852205a60b4803883d72c7c0f5c85303d72cec0f5c39d03d707ac416c00f0e8513fe1fa84ff86ba13fe42984ff967613fe2b384ff83ca13fe59884ff873a13fe4e984ff895a13fe1a088be86bb2ccc1aec82d06bb0d7427fcb3109ff2c7c27fc85309ff2cec27fc9d309ff1df427fc39d09ff102427fc4ff118715ac461c169007113fe3be84ff967613fe0f584ff801e13fe27f8406905b2cc4416c853105b2cec416c487105b214c416cb3b105b159c416c77d105b0e74416c4ad105b274c416c341117d149e007882c86473f1c191cf7506472cbc191ce9d06470144191cea906473a2c191cec306473a94191c76506473afc191c5d106470e24191cf7b06471354191c2af06471dec191c4d306471c14191c27106450d761ae8527964a149e42985279676149e1ce8527963e149e59985278efa149e460852783d6149e2b585278aba149a460c00f1183038441a48bf873a22fe20488bf84761b4a1aecb3106bb087c1aecb3306bb1df41aec9d306bb00e41aecb1f06bb086c0b4c85302d32cec0b4c9d302d31df40b4c39d02d32c8c0b4c35d02d3101c0b4c00f02d307ac0b4c55d02d32cf40b4c59f02d32c240b4c34b02d3298c0b4cab502d315240b4c64902d107ae29683f480e72c9c039c1eb00e50e964eb83a4917b089410742d3827a0b4e00382d289872c7c261c903098522ee25f813a87f7168c20a439787f20e5e1cb83fa90372c7c40dc4bf103701241b145e9803217a66ef85e98dfe17a639785e989a217a66b885e9875217a66ed85e98db217a639685e9863e17a600f85e98e1617a600585e990e617a674a85e98e9217a619585e99aa617a66b685e990de17a66eb85e98d5617a639085e990ce17a674885e987b217a675785e9877217a628085e98e9e17a62f4881a8b8f2c7c2e3c5c711771aec32540f580d203d245acf63116b3d9445ac96d116b25cc21f4137908a04de09b816c91670de4459c6a30c9522be4448b3c82ab05540bb48ad80d21d02432c78b10cb1b9c122485d964e2176096885d90ca216242dc50510b71d1432541338b9e1c02094c129026704cc16447fd8ee61ff63fe835c90b304bc1224857825e16622dcc55d0b731bbc2dccb3d0b732cc42dcc549011904de58f8137870e04de2dc8136883315f420cc307083121464288b1e8bdf38442f7c0190bdf377c2f7cb270bdf01d42f7c4db0bdf22542f7cd4b0bdf13442f7cd710bdf0ea42f7cddb0bdf1c1c2f7c72f0bdf0d9c2f7c6d90bdf1cb42f7c8730bdf3a542f7c3010bdf0cac2f7cd530bdf35b42f7c86f0bdf375c2f7c6ab0bdf1c842f7c8670bdf3a442f7ceaf0bdf1e5c2f7c7310bdf1c3c2f7c7490bdf3dd42f7cd330bdf05f42f7c5ef10af011442bc04f0e491cae3b382e68e4b3d8c392c19f1ec9196e392865b8b3e196a0b4c1690e55023645b808c850f16b4143c28706b9215602b803f87fe00fe1fc803f80b200fe01f8b3e8667013c199c333167d088e2d68223844621562d780f090a72c8c52f438f8daa2c7207ac0f505e30e3c178c0b901e103d603480f585e203d20a7c14f164910fe21f8b2490a31944428cbc10afd05560aa8180909f079436946b58d6a2622424cb2310930bb4424c6dd1093001c424cb1d10930124424c88f109304ec424c43d083507b60f68b2690871f0c328480b950a202e3c682c682ab0554405482d81c21f623f8ca7d0f911e6e24587b486473de4191437589ba0dd6180837583120dd669e83759aa60dd66b6837590de0dd66eb83758d560dd6390837590ce0dd674583759d4a0dd675f83758fe20dd6422837587860dd616383758e9e0dd609883748f0b15e423946078096181a248c367092103be382819a803b018c00ec1d1003b00740774015802a0d3a272c42d09cb168c55a42af855e13920cdc19b09c919363c284e4814b071c052c1d1014b029441643ad96660eb645d83ad8f021b4a08cc1190c990dd61c2837586ea1e6a17bcb3305ef0bb417bc54905ed0e5e1cb83ac86c7242c597430f838a0c3e18783639d4e0d8e76282e6808f34f402342e78fe20d8a13bcb2504ef09dc17345538aca2cca206c0cb081b084c32540bf881a02fe05f855289af2cf426bc4d708310e463a1839188ce0e462308798819f122c067c0cf08290bee1c882fa83971af43b640bd89b602f626e80bd997602f665c80bd817a11c2073cb3101cf039c0e5c463039514de5988537917214da41ec87f0c110f9e20c86a087bf) (ReplayFast.packedGroup 6 0x2564298095967602560078095873a02565918095812a02ce2338494812b214c04acb3b012b0e7404ac12f012b115404acb1f012b1abc04ac169012b352c04ac149012b334c04acb23012b1a9404ac083012b079404ac00f012b13fc04ac55d012b2cf404ac0b3012b025405dc2370177019c05dc063017701bc05dc6ef01772cc405dc14501772c7405dc3e10177373c05dc5d901771a1c05dc6e70177298c05dc5490177400c05dcfeb0177193405dc7050177208c05dc2af017715ac05dc7fd0177391c05dcfc701771aa405dc6bb01770fd405dc7a10177125405dca6501770d0405dc5b901773a7405dc1b3017702ec079cde901e719fc079c76901e71464079c1f701e707cc079cad301e72124079c2f701e70924079c30d01e726f4079c5a501e70354079c60f01e70b24079c34f01e71234079c63b01e703cc0f3c12303cf19240f3c2c703cf212c0f3c57b085d02ee6be80bb874202ee33e80bb817a02ee44a80bb9a7a02ee6a980bb9ae602ee1d480bb9bc202ee15580bb9ada02ee43780bb9bba02ee38380bb9bae02ee37e80bb87aa02ee1b380bb8f2e02ee1eb80bb8e1e02ee3d280bb964602ee58e80bb8dce02ee59e80bb966202ee53180bb8a9202ee58f80bb87c202ee03a80bb9d9e02ee09780bb9eea02ee65580bb8d5602ee1e880bb90e602ee74a80bb9d5a02ee05d81e79ec6079e0f3820190f208063db8201903a08064338201908a0806748820182e2080644e8201900a0ee20f3cb1d03cf2cc40f3ccab03cf2c7c0f3c30103cf0f240f3cc9503cf325c0f3c2b303cf22740f3c42b03cf18b40f3c37103cf163c0f3c52b03cf10040f3c5a50f7105c61ec817182e2079e42281e7937a20e205dc3a1017719f405dc0bd0177225405dcd3d0177354c05dcd7301770ea405dcde1017735b405dc86f0177377405dc7070177375c05dc6fd01770f5405dc36701771e5c05dc3d701771c3c05dc7a501771aac05dc3d1017721cc05dce9501773ab405dc00101772c7405dc07501772c7c05dccab01770c2c05dc1ef017704c405dc89d0177079c05dc4fd01770f3c05dc86701773a4405dc20101770bec05dcea901773d9405dcec501773b2405dc3bf01770fac05dc76501770b9c05dc46d01770f0c05dcf7b0177014405dc2cf01770e2405dc2c90177097c05dc5d1017707a405dc12301773afc05dc249017715ec05dc1b501750c2e59e830b834e136211bc0f1046f08dc0e8414580d205164478145846e03c2059c85301672cec059cb230167118424a409590a6025659d80958d4a02562b5809582d202566a580958292025658f80958d5e0256097809596460256041809583ca02563778095966202568018095873a0256007809589fe02567f580958aba025632680958e0a025659e80959046025615780958ffa025635480958d76025622a80958bb2025604a80b3963a02ce1f080b38d0e02ce24a80b38ad602ce72380b3817a02ce66980b3912a02ce69e80b39aa602ce09780b38dde02ce59880b3964602ce58e80b394c602ce37380b39d9e02ce2ae80b3873a02ce1a080b38b7202ce3d080b3868202ce58e80b38dce02ce59e80b394c602ce2a480b39c1e02ce66980b3825e02ce58f80b394ca02ce059814580de05160d98145828a0c2e6f4830b8cfe0c2e53e830b8ed20c2e0f9830b95a60c2e36e830b85ee0c2e309830b861a0c2e4de830b91620c2e3e9830b85920c2e246830b8e1a0c2e091830b858e0c2e5a0830b8af60ed20a2ce9d028b35f40a2c3a1028b19f40a2cd73028b0ea40a2cde1028b1e5c0a2c731028b1c3c0a2cdcf028b376c0a2c707028b1cbc0a2c367028b1e940a2c37d028b35b40a2c86f028b375c0a2c6fd028b1cb40a2c873028b2cf40a2c549028b3f1c0a2cf75028b1aac0a2c721028b219c0a2c14506173d8c185c297061705c4185c501061729e4185c9bd06170bdc185cab506171694185c3790801051674e81459afa05161d081458cfa05166b98145875205166f081459b9e05166ed81458e0e0516397814586ce05161be81459ada051643781459bae051637e81458e5a051643981459d2a051675681458d560516390814590ce051674881459d52051676481458ece05163cb81458e62051638781458f4a05160008145967a05167e38145963e05160a2830b852e0c2e185830f9d6e0c3e280830f91160bda0a2ccab028b2c7c0a2cf65028b06b40a2c96d028b0514187c131061f2274187430b9b9e0c2e6be830b86fa0c2e6b6830b90de0c2e6eb830b8d560c2e390830b90ce0c2e58e830b967a0c2e14b830b82e20c2e0b6830b94f20c2e2da830b8f9e0c2e217830b8ade069a059c12f016703c4059c1d101670674059c33101671f7c059cad301672b44059c67301670b1c059c6dd016726f4246409590a6025659d80959046025659180958d5e025622a8095873a02560348095911e0256137809581e2025604a80b38f4202ce59180b394c602ce53280b3833a02ce19880b38fbe02ce56980b3861602ca352c8530d4b2c7c352cb3b0d4b0e74352c00f0d4b14b41fa465f83c2123a27fcb3b09ff159c27fc52d07e90d7610f835d825e0d76591835d86ba13fe13d84ff8df213fe42784ff963a13fe23b88ac86bb05041aec54906bb07941aec7db06bb1b6c3da40bd995602f658f80bd89b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a63c080e99bd203a605d80e999a603a635980e98faa03a60ce80e983a203a603780e981ca03a6074811980c6046603381198d3204660358119890a046629d8119877604661db81198006046609f81198756046630a8119823205161b8814585ca0d5a09bcb1f01f723dc07dc65101f7057407dc20d156902ee6e780bb9afa02ee1d080bb9ae202ee1d480bb9bb602ee36c80bb8e5a02ee43980bb9d3a02ee33e80bb8f2e02ee6ef80bb8e6202ee38380bb8e5e02ee00580bb86ce02ee3d280bb9d9e02ee59880bb963e02ee44a80bb9a7a02ee6a980bb852e02ee0b680bb836a02ee2bf80bb8ca202ee07d80bb91ee02ee74180bb856207aa059cb3101672c7c059c9d10167242c059c8510167171c059c29101670234059c09301672ad4059c20d01672c74059c7c701670a3c059c3650167223c059ca9901670674059c48101671f54059c11b0167162c059c6b301670b1c059c269016719d429c4095891602562ec80958356025625f8aae803b214c00ecb3b003b0e7400ecb23003b2c7c00ec00f003b007404ac4670929016e655805b963e016e355805b8d5a016e6f4805b86f6016e34f805b90da1a2a00ec853003b2c7c00ecb3b003b003c00ec39d003b2c8c00ec01d00b7118424a401d90a6007659d801d825e007605d801d83ca0076377801d9d9e0076598801d8ee600760b4801d8bb2007604a801d9c2200766be801d9a9600760a4801d8742007633e801d817a007658f801d8d5e0076669801d912a007669e801d9aa600766b9801d875200766f0801d964e0076155801d9ada0076437801d9bba0076383801d8e5e0076059801d8ad60076723801d86ce007622a801d801e007600e805b80b604de80181378ace04de7f58137855e04de25181378f2e04de3988137801604de35481378d7604de1ce81379eea04de5918137995604de24a813794ca04de6e78137868204de6eb81378dfa04de396813790e604de74a81378e9204de0798137965e04de74e813780ba04de343813788ca04de7568137800204de032813780c604de0338137836604de05181379bd204de35581378e4204de43381379d2204de75481379d9204de3b38137826204de12f8137856e04de1648137861a04de19181378a022122098cecf02633844098cd7d0263352c098c14902630e84098c67d026302f4098c895026334f4098cd53026335cc098c3a902633784098cb2702630aac098cd6d026321bc098cddd02631c1c098c72f02630d9c098cdd702631bf4098c72d026321cc098ce9502633ab4098c6ab02631c84098c86702633a44098cea902633b24098c76702631e5c098c7310263002c098c74902630004098cb31026301d4098cf75026332ac098c137026312ec098c2b702630984098c1f502630b3c098cc95026307ac098ce8b026306b4098cea5026304c40a2cec5028b071417341379eea04de6558137963e04de0be81378bde04de0228137992e04de3928137836a0f62032cb2f00cb1764032cb2700cb214c032cb3b00cb003c032c6af00cb1154032c39d00cb09bc032c0f100cb088c032c1d100cb1d04032c0ad00cb02d4032c2b700cb061c032c43d00cb0ecc032c065026f013c09bc32d023103ce58f80f3806603ce4e880f3921603ce04680f39bd203ce09b80f3956a03ce35580f3960e03ce39080f39eca218a05dc1690177025405dcd4b0177052405dcb1f01771abc05dc85301772cec05dc0b3017715ac05dc12f0177115405dc00f0177007405dc05b0177400c05dc56701773fac05dc2af0175028e0fb80a383e60532032c0b500cb2cbc032c60f00cb02b4032c1d100cb1d04032c17d00cb061c032c04f00cb0114032c0a300cb0ccc032c1c905f9017674e805d965e0176155805d80ea0176669805d9afa0176034805d81ea0176178805d9b9e017602e806580ca03ce16a80f388e203ce6eb80f385ae03ce74980f3860203ce37e80f39d5a03ce43c80f38e5a03ce00080f38d1603ce43980f386f603ce74780f38d5a03ce43487388177384405dcd7d01770e8405dc67d017702f405dccd30177225405dcd3d0177354c05dcd7301770ea405dcde101772c9c05dc2ab017735b405dc86f0177377405dc70701771cbc05dce4701770d9c05dc79701771cc405dc00b017701d405dc45501770e7405dcf75017732ac05dcb1f01772c8c05dc4950177299405dc4330177127c05dcdcf017711ac05dc31301770adc05dcde90177375c05dcecf01772cbc05dce9d01770b2405dc6d901771aac05dc7a50177014405dc72d01771c8405dce93017707ac05dc2db017721cc05dc86701773ab405dcf6301773d9405dc1ad0177017405dce8f01773a2c05dc001017725b405dc0f501773aa405dcea50177227405dc13101773b2405dcec50177071439540b3963e02ce42980b3967602ce00780b3873a02ce29683f481430794050c88f00f70124039c18d0765016e429805b9676016e007805b873a016e2ae805b8a5a0fd200ecb27003b2cec00ec39d003b2cf400ec55d003b12ac00ec263003b14b400ec0a1003b1f4400ec341003b11ac00ec073003b0adc00ecb31003b135c00ec2c9003b023400ec4a9003b2cbc00ec415003b09b400ec4bb003b185400ec83b003b016c00ec475003b0cd400ec337003b01ec00ec1e5003b007408c4095963e) (ReplayFast.packedGroup 6 0x3ab4068cec701a31d9c068c79701a31cc4068c00b01a31e94068c00101a332ac068cb1f01a30b24068c3b301a30144068c04901a33a3c068cea901a33b0c068c76501a311b4068cf7b01a30c0c068c38901a33d8c068cf6501a31744068c96d007f22741ba400d964e003659d800d873a00362b3800d843e003623b800d8a5a00363e8800d8592003620d800d8e8200362ec800d8f6a003615b800d83d20036091800d847e0036031800d80ce00360c0800d898e003612f800d801a00fe068803e81cb214c072cb3b01cb0e74072c5ab01cb15ac072c52d07e9037e01380df90a6037e59d80df873a037e59e80df8aba037e29683f4816f064c0e84027803a009e3a1802790a6009e59d8027873a009e01380b788ce02de07280b79fd602de06f80b7800e02de20f80b7803a02de6be80b782d202de6a580b7829202de09780b7964602de58f80b7995602de80180b78dde02de0e380b7966202de03480b780c602de03380b7963a02de37380b78a9202de1f080b7888602de05b80e9827603a625f80e9808a03a61bc80e991fe03a648580e99d3a03a607481199c8e04662d58119964e046670881198556046627681198ac204666f48119823205162848145855e0516210814585be051674081459b9e0b6a08ccb2302332cec08cc39d095d03a61ce80e98ad603a608580e9843603a615080e990aa05fa072cb3b01cb159c072c4830959037e42980df9676037e01380df88ce037e1ce80df967a037e2ae80df895a0fd2045c407011710240a54027803a009e3a1802680532cc4014c2a30735009e013802990a600a659d80298052022e593808b89da022e59e808b82d2022e278808b8bb2022e20f808b803a022e097808b9646022e377808b826e022e598808b80b2022e597808b88ca022e04580df8142037e58e80df8df2037e2a480df81d2037e28580df90a6037e59d80df8052037e59380df89da037e01380df9fd6037e80180df82d2037e00e80df883e037e27880df9646037e09780df967a037e09b80df8bb2037e37780df9662037e02c80df965e037e04580df88ca037e05080df963a037e37c80df8a92037e07480df855e037e28880df8682037e2b080df9bd2037e3cc80df8436037e72380df9b9e037e74e80df89e6037e15580df80ea037e70880df8292037e6be80df9a96037e1ce80df9eea037e53280df8eda037e2d680df82b6037e05880df86e2037e08c80df80de037e09f80df8fb6037e27180df81ca037e03e80df81be051666981458136051621e814580a20516266814583d605161d98145906205164258145835a05162178145823a170209fcaab02b9046609781198142046658e81198f0204663b98119964604662ec811988ca046642981199676046637781199662046658f811983a204663a08119831a04660cb8119861a04661d98119909204662e081198f7a046643f8119870e172a058cb2701630aac058ce11016335f4058ccab01632c7c058c2db01630c5c058c051016302c408cc10d059103a609780e9814203a658e80e98f0203a63b980e9964603a62ec80e988ca03a642980e9967603a637780e9966203a658f80e9883a03a60e380e9839e03a618680e9813603a625880e9832e03a642480e9876603a63de80e9897e03a62e080e990fe03a647f80e9858e03a61c380e98c36172a045c16901170074045c85301172cec045c02901172c9c045c4ed01172cf4045c4f101171764045c027011704bc045c6ef01172cc4045c05901172cbc045c7990117086c203407d964e01f6164807d8e8201f6068810c80b304bc02ccb1f00b3274402cc90b00b32ad402cc09300b312fc02ccb1d00b3060402cc06900b3086c02cc1c700b31db402cc34100b32c24046402790a6009e59d80278052009e593802789da009e59e802782d2009e27880278bb2009e2798027803a009e1ce80279646009e58f80278ace009e10f802780b2009e0f2802783c2009e1d780278a4e009e1ef8027804e01f6045807d965e01f6222807d82f601f6025807d897e01f6024807d8afe01f6558807d963a01f603e80e98df203a637380e988521172045cb3b01172144045c3130117117403e4027843e009e013808b8432198202cc21f00b3214c02ccb3b00b313b402ccb3d00b313c402cc12f00b31bbc02cc79b00b31e6402ccb3100b310dc02cc35f00b32cbc02cc8b700b30d0402cc30706b900a600e8029825e00a64298029967600a63a180298052016611c805989da01660e78059967a016628580598b56016608585a6805305a4014c12f00530074014c7430053122c014c5d90053214c014cb3b00531bbc014c41f00530e74014c0e9005316ac014c56b0053042c014c21b0053197c014c4a700530604014c4bf00530de4014c3f900530ffc014c059005300a4045c08b02330cec19c40e9964603a60b480e9825e03a600e80e98e8603a642980e9967603a659e80e984ba03a604a80e9826e03a680180e9833603a67f580e98e0a03a626980e98aba03a670780e98dde03a659880e9891603a620f80e9817a03a60a480e99a9603a61ce80e99eea03a61fa80e98f4203a625780e994c603a653280e9868203a61be80e98c7203a67e380e98ef603a605980e9965e03a61c880e9843603a672380e98eda03a620380e98c7e03a63fe80e98ffe)) (q (ReplayFast.packedGroup 6 0x16637f80598e5e01661b380598f2e016638580598e1e01665918059963e0166531805986fa01666b88059875201666ed80598db20166396805990e6016674a80598e92016612280598f26016653280599d9e01665988059817a01666558059809a016605d805999a6016602c80958256025658e809581fa02562fb809582da025634c8095852e025649a80959aa6025644e888280b304ec02cc13700b3206c02cc48500b3195c58e404d963e0136485804d8a0a22ea016c853005b2cec016c4870059010642980419676010658f80419216010642d8312805b2c94016c853005b2cec016c39d005b159c016c4ad005b119c016c169005b1184016c5d9005b2c7c016c499005b003c016c02d0083087c020c00d00832c8c020c04d0083010402cc17b00b312fc557404d8e860136592804d8bb2013610f804d8b5601363b6804d964e01362d6804d8ba60136227804d86aa0136092804d89821e6a016c169005b2c94016c21f005b214c016cb3b005b159c016c39d005b2c8c016cb1f005b2cf4016c02d009b1264026c4ad009b1644026c00f009b13b4026c467009b1764026cb27009b1d0c026c25d009b0254026c35b10b100b6429802d9676121a006cb33000f001c006c777001b2c8c006c6f3001b2c74006c6e3001b1bd4006c12f001b05a4006c853001b2cec006c39d001b2c7c006c75b001b0034016c02d009b2c94026c04d113100b6034802d8eee00b6204802d8a9200b6429802d967600b61ce802d805a01662b58059810601662598059828201662cb80598d360166593805981e201662d28059965e016607a8059815a016605a8059809201663078059859604ea016c777005b1024016c01d005b214c016cb3b005b0e74016c6af005b00b402cc5a5028100763bb801d8fe600763a1801d8b5a022a006c007001b1ddc006c853001b2cec006c39d001b2c7c006cb3d001b1574006c409001b003400ec1e1003b123c00ecb25003b230400ec52d07e900363bb800d90a6003659d800d8aba00361ce800d880e0036007800d8a5a0fd2003cb33000f0034003cb25000f214c003cb3b000f0e74003cb23000f0074003c00700b3119c02cc05901432cf4050c809014329f4050c03b01431524050c5610143107c24a405990a6016659d8059873a01662ae8059895a0fd200ec00d003b2c9400ec853003b2cec00ec39d003b2c8c00ecb1f003b007402cc04d00b30164050c56b1111016642980599676016659280599012016602c80a1964e028659180a194fa028601d80a194c602862a480a181be02861ce80a081bf107c362404d964a0136404804d94fa013601d804d94c601362a4804d87ea01363d0804d809a008a050c52d07e901665928059901201664298059967601661ce80599646016658f80598f1201662ea805987ea016602c80a1806602863b180a194fa028659780a194c6028601d80a18a92028602680a18b5602862b580a180d602862bc83bc809b2c94026c61f009b29f4026c809009b2cec026c00f009b14b4026c55d009b2994026c45b00990166591805990a6016659d8059963e01661fa8059901201662ea8059825e01661ce80598ace016638880598932016625680599662016620f8059801e016646080598682016611d80598b5601663c0805980b2028611080a1821e02863a280a1845a02862bf80a181fe02862c180a18c46028631480a18206028623e80a18f4e028655387da803b214c00ecb3b003b0e7400ecb3d003b157400ec01d01432c9c050c4ed014314b41fa401d90a6007659d801d967a00762ae801d873a007600e80a18a5a0fd200ec00d003b2c9400ecb3d003b0074050cb2301432c7c050c7fb014320d4050c78101431dcc050c85301432cec050c12f01431d0c050c6ef01431e24050c55d01430e74050c41f014313b4050c7ef0143298c050ca65014312bc050c82f01430d04050c1d1014301bc050c20901431944050caa10bb901664298059967601662ae8059825e01661ce8059963e01661108059821e01663a280598c9601661bc805987fe016629f80598a5a0fd200ecb3d003b214c00ecb3b003b157400ecb1f003b0e7400ec00f003b14b41fa400d803a00363a1800c804f2274338400d90a6003659d800d804e00361ce800d801a0166233805989260fd2006c027001b0074006c12f001b214c006cb3b001b037c006c0e5001b2c9c006c00d00b302643bf400d825e00360b4800d9646003658f800d803a0036429800d96760036377800d9662003606f800d804e0036072800d801a016609180599b9e01661ce805980b2028674e80a19fd6028680180a1823202862ae80a1855e02862b580a1826e028659380a18556028603a80a19c22028676780a19afa02867ba80a194ca028620380a18eda028644480a18ee602863c080a1814205162d681459bd2051658e8145856e05161d9814581a205160da85c080b304bc02cc6ef00b32cc402ccb2300b301640a2c495028b11842ec4123825e048e58f8123965e048e1f0812380b2048e58e8123828e1bda08cc8530233009c08ccb3b02330e7408cc52d07e903a6669813081a31e64068c21b01a3391c068cd4b01a30524068c3a101a319f4068cd7101a30ea4068cde101a3376c068c70701a31cbc068c36701a31b64068c72d01a321cc068ce9501a3) (q (ReplayFast.packedGroup 6 0x19c05cc1b30173298c05cc0b901771b6c05dc4bb01770c1c05dc2b70177152405dc25f017715d405dc7730177299409840b9963a02e603180b980de02e659380b9855602e659280b99b9e02e62ec80b99afa02e60a480b99bd202e66a580b9995602e609d80b9809602e608280b98b3602e642380b9816202e60fa80b984be02e664a85ee81632c9c058c241016302e4058c60f01630354058c4cd0161020623580819d9e020659880818682020659980818626020653280818ee603ca02cc85300b32cec02cc56b00b3391c02ccde900b305a402ccd4b00b32c9402cc14900b30e8402ccd7d00b319f402cc0bd00b3225402ccd3d00b3354c02ccd7300b30ea402ccde100b31bfc02ccdcf00b3376c02cc6d900b30f5402cc36700b31e5c02cc3d700b31c3c02cd00300b300b402ccfeb00b3157402cc64d00b31c1402ccfc700b32ccc02cc2af00b32cf402cc00d00b33dd402ccb2300b32c7c02cccab00b3200402cc2bb00b3091402cca6300b3299402cc79300b30df402cc5b900b3152402cc1ad00b335b402cce9d00b321bc02cc7a500b3375c02cc6ab00b30f4402cc87300b305c402cc86700b31c8402cc7b700b3383c02cc87900b301d402cc7e700b31fac02cc30100b3020402cc215113900164298005967600161ce80058932001625680058e2200161a0800588ce0016230800596620016767800580b2001204dccab01372c7c04dc1db0137070404dc86b1141022e230808b88ce022e3cc808b812a022e1898b2e80fb37a403ecb2500fb013403ec13b00fb2c7c03ec04b00fb206c03ec4bf00fb15fc03ec02500fb23fc03ec11d00fb06b403ec2c700fb211414b405996660166592805990a6016659d805988ce01660b4805988c201662ec80598682016658f8059801e016620f8059801a016659180598e86016602c807d964e01f62e9807d89da01f6279807d80fa022e045809b8ee6026e04a809b90b2026e0d7809b8256026e1e0809b824a026e531809b94ca026e58e809b861a026e1f0809b8976026e135809b8426026e25f809b8b82026e012809b91ee026e08f809b8332026e080809b858e026e2a4809b842a0bb2045c3df011501f60b4807d9a9601f6592807d829201f61d0807d9afa01f633e807d8f2e01f66f4807d805a01f6599807d80b201f6708807d8e1601f6593807d855601f66b8807d875201f66f0807d8dfe01f6397807d801601f67f5807d90a601f6801807d855e01f603a807d964601f658f807d8e8601f659d807d801a01f61ce807d9eea01f6655807d843601f66e7807d848a01f6723807d880e01f63b6807d9bb601f6532807d86ce01f63b9807d8f0201f62d6807d901e01f636c807d8e5a01f6439807d9d2a01f63a4807d80fa026e095809b8782026e0b1809b963a026e07e809b809a026e1f0809b82da026e74e809b80a2026e3f0809b9d5a026e747809b9d8e026e754809b8ece026e761809b8eca00fe236803f9ef600fe181803f871200fe7b1803f9eca00fe2e8803f92da00fe4b9803e80fb2c8c03eca6500fb298c03ecb3300fb2c9403ec14900fb37a403ecd4b00fb2c7c03ec13700fb04fc03ec09b00fb028403ecb2f00fb3a7403ec4bb00fb10f403ec0b100fb0c1c03ec07d01770dc405dc5490177138c3ed40a19666028648580a1902a023204dcb2301372ccc04dcb25013704fc04dca650137298c04dcb2701370aac04dc0750137384404dcd7d013737a404dcf7501372c7c04dc04d013704ec04dc83101372cbc04dce9d0137206c04dc4bf013715fc04dc02501370de404dcaa1013706d404dc1990137034404dc5490137026c050c60d01431f6c050c07d014316941cb40599646016658f805982d201663a180598bb201664298059967601661ce8059900201662d580598baa016641a80598436016632f805980b2028604a80a1825602861e080a1963a028621e83e0812b176404ac095163d016658f805982f601660bf8059897e016642c805991fe016655080598f0601663c98059834e11ca002c02d000b2ccc002cb25000b05a4002c5d9000b214c002cb3b000b2c7c002c00f000b3fac002cb23000b400c002cb3d000b066c002c4d3000b13b4002c705000b2c9c002ce0f000b1d0c002c25d000b022c002c773000b1e04002c00500b3016404ac799012b133c04ac779165d016642c8059878201662548358800b05a4002cd4b000b2c94002c149000b0e84002cd7d000b19f4002c797000b37a4002c70b000b2c8c002cb1f000b00b4002cb33000b214c002cb3b000b003c002c743000b3b3c002cb31000b3f1c002c41f000b02f4002c00d000b3dd4002ccab000b086c002cdcf000b0914002c2bb000b391c002c76d000b377c002ca63000b2994002c793000b057c002c70f000b056c002c7d7000b1bfc002c37d000b1dec002ccbb000b1cbc002cd71000b0d9c002c3a9000b376c002c6d9000b1cb4002c873000b3a54002c749000b0164002c6db000b058c002c137000b0b1c002c845000b0f64002c867000b1c84002c6ab000b375c002c86f000b35b4002cd53000b34f4002c1f9000b2204002ccd3000b3254002cc97000b1214002c62d000b1a64002c52b000b17b4002c005012b22c40dd40599bd201666a58059964a01660a48059874201666be80598cfa01666e780599bbe) (ReplayFast.packedGroup 6 0xfe74a803f9d5a00fe747803f9d5200fe764803f8ece00fe3cb803f8e1600fe387803f8f4a00fe000803f995600fe01f8b1e80f3214c03ccb3b00f315ac20340658556019603a80659afa01966f48065964a019658f8065826e01963778065838e01960e7806596620196767806580d201960c68065963a019625d8065827601960258065897e01962e08065804a0196082806591fe019608e8065884201961638065908a034202ccb2300b316ac02ccb2700b30aac02cc07500b3384402ccb3300b3391c02ccd7d00b32c9402cc14900b337a402ccb1f00b3242c02cc9d100b3013402cca6500b3141402cc09300b312fc02ccab500b31bbc02ccb1d00b32cc402cc06900b3071c02cc1d100b30d0402cc46700b3063402cc41b00b3023402cc0a100b30ecc02cc0ab00b3373c02ccb0700b316bc02cce9b00b33a0402ccf6500b3334c0f5403190a600c659d8031800a00c65998031805a00c67f58031a00600c62ae8031855e00c659e80318ad600c6723803182d200c66a58031964a00c60a48031874200c66be80318cfa00c63cb8031817a00c66f48031873a00c67ba8031963e00c6655803188aa00c63578031801e00c66698031892600c644a803188d600c669e80319d9e00c66a980319ae600c61d480319bc200c637f803187ae00c6387803180b200c60f2803183c600c60ef8031835200c60dc8031862600c66b1803184de00c60788031965e00c674e80319ada00c6018806590de01966ee80658db201961ea806586ce01963d280658106019659380659c2201960568065816a019602e8065859e019639680659d26019643980659d5a019674780659d52019676480658ece01966e780279d92009e0008027964e009e03a80279c22009e6558027963e009e6eb80278136009e35580278e42009e43380279d16009e752802789ee009e762802785ce009e7b180279eca009e16b80278786009e4b680278612009e013874e80b3214c02ccb3b00b3001402cc56b00b3391c02cc16900b3352c02ccb2500b3052402cc3a100b335f402cc67d00b302f402ccb1f00b31abc02cccd300b3225402ccd3d00b3354c02ccd7300b30ea402ccde100b31e5c02ccde900b31bfc02cc3d700b31c3c02cc39d00b3003c02cc49300b311ac02ccecf00b32cc402cc34100b31aa402cc6bb00b3115402ccb3300b300b402ccfeb00b3400c02cc55d00b30abc02ccb3d00b3003402ccf7500b32c8c02cc05900cb0274032c1af00cb06fc032c12b00cb0f04032cdcf00cb358c032c26f00cb03c4032cb1d00cb0c34032cddb00cb35b4032c03100cb298c032c3e100cb1b64032c86f00cb0144032c26b00cb10f4032c3d500cb375c032c04500cb013c032c36700cb1aac032ce9300cb0f44032c74900cb21cc032ce8f00cb019403cceaf00f32c9c03cce1100f3000403cc0ad00f302d403cc60f00f31c8403cc08100f3219c03cce9d00f33a2c03ccea900f33a9403ccec900f313dc03ccf6300f31c9403cc2d700f30f4c03cc25f00f301e405cc0c505f90276592809d90a6027659d809d88ce02762ec809d88d60276598809d8682027622a809d966602762b5809d873a0276591809d82fe02763cc809d8db60276597809d87c20276485809d94c602762dc809d963a027625e809d85760276034809d848a0276593809d84de0276111821680b3214c02ccb3b00b3001402cc56b00b3391c02cc16900b3352c02ccb2500b3052402cc3a100b335f402cc67d00b302f402ccb1f00b31abc02cccd300b3225402ccd3d00b3354c02ccd7300b30ea402ccde100b31e5c02ccde900b31bfc02cc3d700b31c3c02cc39d00b3003c02cc49300b311ac02ccecf00b32cc402cc34100b31aa402cc6bb00b3115402ccb3300b300b402ccfeb00b3400c02cc55d00b30abc02ccb3d00b3003402ccf7500b32c8c02ccdcf00b3376c02cc6d900b30f5402cc36700b3016404ec1af013b06fc04ec12b013b0f0404ec161013b058c04ecd63013b09bc04ec0f1013b2c7404ec30d013b35b404ec031013b298c04ec3e1013b21bc04ec051013b375c04ece93013b1aac04ec749013b0f4404ec873013b3a3c04eceaf013b000404ec065013b2c9c04ece11013b0bc404ec60f013b1c8404ec081013b027405cc86701733a7405cc3d301733a2c05ccea901733d8c39d40659666019659e80659002019615d8065848a01962a4806585da019653280658f26019604680658b020196280806595a201960d680659d3a019653d80658be201961328065858e019612680659c1e01963f387bc80b3214c02ccb3b00b3001402cc56b00b3391c02ccde900b305a402ccd4b00b32c9402cc14900b30e8402ccd7d00b319f402cc0bd00b32c7c02cc6af00b3334c02cc89500b334f402ccd5300b335cc02cc3a900b3378402cc6ff00b3373c02ccddb00b31b6402cc3d500b30d9c02cc79700b30f5c02cc70f00b30e7402cc00f00b3124c02cc46700b3176402cc46b00b33b3c02ccb3100b30d0402cc6a900b31aec02cc45500b32ccc02cc02d00b33fac02cd00300b3157402cc2af00b32cf402cc00d00b33dd402ccb2300b332ac02cc05900cb2c9c032ce1100cb0aac032c72d00cb35b4032c87300cb21bc032ce9500cb375c032c74900cb0204032cb2f00cb3a74032c0650173017405cc0630173)))) (q (q (ReplayFast.packedGroup 6 0x2c7c00ec69f003b137400ec895003b134400ecd3d003b354c00ecd73003b0ea400ecd6d003b21bc00ecddd003b0c0400ec879003b1a2c00ec37b003b376400ec6fd003b1cb400ec873003b00cc00ece9d003b19f400ecde1003b1e5c00ec707003b0f5c00ec70f003b1cbc00ec367003b1e9400eca63003b373c00ec6c7003b219400ec05b003b299400ec721003b06b400ec86702e10016591800590a6001659d8005963e00160068005800a00761fa801d964a00761ce801d803a00962b580259666009629880258eee00960078025810600961438025892600965938025836e00962e9814c803b2c7c00ec005003b0fd400ecb25003b214c00ecb3b003b0e7400ec499003b003c00ec01d166500161fa800590a6001659d8005873a001658f8005800a00962b580258aba009659e8025804a009e23080278926009e007802789e21dc2012c031004b1d0c012c853004b2cec012c005004b15ac012c55d004b2cf4012c031004b00b4012cfeb004b400c012c2af004b05a4012cf75004b0164012cb2f004b014c012c46b004b2cc4012cecf004b0094013c12b004f0f04013c051004f2c8c013cdcf004f2994013ce9d004f214c013cb3b004f15ac013ce47004f2c7c013c55d004f2cf4013c5ab004f3844013cde9004f05a4013cd4b004f2c94013c149004f0e84013cd7d004f19f4013cb27004f0aac013cd71004f0ea4013cde1004f1bfc013c72f004f0d9c013ce93004f3ab4013cddb004f1b64013c72d004f21cc013ce8f004f3aa4013cec9004f1d9c013c00d004f03f4013c797004f1c2c013c70f004f1e94013c075004f2ccc013c02d004f3fac013d003004f0abc013c0bd004f3dd4013ccab004f0b6c013c03f004f017c013c765004f01e4013cec3004f1dcc013c781004f2114013c16d004f2274013c80f004d0096591802594ca009658f802582d20096592802590a6009659d8025805a00960188025800a00962b580258aba009659e80258b56009659380259eea00967f58025a0060096157802580b20096597802580a60096233802580ca00966e780259666009604580258bb2009623580259662009628580258682009674e80259c8e00966f48025804a019e36d8067887a019e25d8067875a019e3a08067856e019e031806780ce01ce2d68073912601ce12f80738b5e01ce3b980e8804b2c7c012c169004b2c94012c853004b2cec012c02d004b00c4012c005004b15ac012c55d004b2cf4012c5ab004b2c9c012cf75004b3fac012d003004b0abc012c059004b2cbc012c053004b119c012c065004b2c74012ce47004b3844012cde9004b35f4012cd4b004b0524012c3a1004b0aac012cd71004b0ea4012cdcf004b376c012c6d9004b1cb4012c873004b2ccc012c08b004b04dc012c46b004b3b3c012cb31004b142c012c67d004b3784012c6ff004b1cbc012c367004b1e5c012c70b004b1c3c012ce9d004b1e94012c075004b0034012ccab004b04ec012c07d004b012c012c5c1004b354c012c02500e707e4039ce8100e70144039ccd300e70b7c039c41b00e71d04039c5af00e716b4058406580d2019640d806580e60742029c85300a72cec029c39d00a7124c029cb1f00a73dd4029c16900a700b4029c00500a715ac029c55d00a72cf4029cfeb00a7400c029c2af00a700c4029c05900a73a74029cb2f00a716ac029cb2700a70aac029c07500a73844029cb3300a7391c029cd7d00a72c94029c14900a737a4029c00d00a7352c029ccab00a7373c029c06500a704b4029c12b00a70f04029cb1d00a70144029c053010309ac040c5d9010310f4040c213010312fc040c5c101030de4040c8f7010323fc040c2db010300a4040c02501033b3c040c32f01031914040c2a301030bf4040c23101030894040c0c906a900961d080259ae200961d480259bb6009636c80258e5a009643980259d1e00967548025804a020601f8081823a02063b28081909a0b1a029c85300a72cec029cb1f00a73dd4029c16900a700b4029c56b00a71574029cb3d00a73fac029d00300a70abc029c05900a72cbc029c3c100a70144029c12b00a7373c029ce9d00a716ac029cb2700a70aac029ce1100a7391c029cd7d00a72c94029c14900a737a4029cd4b00a732ac029c16100a7058c029c08100a70b6c029c09300a72cc4029cecf00a5024e597809386e2024e197809385460bca029c00d00a703f4029ce9d00a7214c029cb3b00a715ac029c55d00a72cf4029c5ab00a735f4029cb2700a70aac029cb3300a700b4029cfeb00a7400c029c2af00a701e4029c77300a71e04029408196462992029ce4700a73844029cde900a705a4029cd4b00a72c94029c14900a70e84029c67d00a735c4029c3a900a73784029c6ff00a71cbc029c36700a7376c029c6d900a71cb4029c87300a73a54029cead00a73a3c029cea900a73b24029c76700a71e5c029c70b00a71c3c029c7a500a72c9c029c07500a702f4029cf7500a732ac029cb1f00a7214c029cb3b00a70b6c029c05f00a700fc029c76500a73b0c029ceb700a73ad4029c053010305b4040c87d0103189c040c15b004f0c04013c5af004f0624013ccd3004f34f4013c62b004d00fe1d0803f8cfa00fe6b8803f875200fe6f0803f8dfe00fe397803f86ce00fe6ed803f8db200fe396803f90e6) (ReplayFast.packedGroup 6 0x16631a8059809601660b1805980b20176276805d967a01762a4805d960e0176183805d931201761d9805d8e6a01761f0805d8c42017658e805d911e017611888bc80b3001402ccb1f00b3241402ccb2300b300fc02cc02d00b33fac02cc04100b3014c02cc6db00b32ad402ccb3300b3214c02ccb3b00b311ac02ccb3100b322e402cc34100b31f6c02cc28f00b3159402cc77300b3299402cca6300b31af402cc65100b3083402cc3ad00b300c402ccb2500b3119c02cc5d900b314f402cc63500b3012c02cc41f00b303dc02ccb2700b316ac02cc76d00b30d9402cc5ad00b3056c02cca9900b3140c02cc05900bb2cbc02ec5cd00bb061402ec2ed00bb0af402ec5cb00bb182402ec73500bb162c02ec7930fa901665938059964601660028059963e0166482805994ca016653180598d7a01663288059956a01661068059885a016659980599662016645c80598fb601660598059823e01663c880598e6a016616380598a3e0166438805992c21542029c85300a72cec029c46b00a73b3c029cb3100a72c8c029cb1f00a70014029c03100a72c94029c46700a71764029c34100a7352c029c14900a70e84029cb3300a714f4029cd7d00a719f4029c79700a7391c029c0bd00a737a4029c63500a7012c029c6bd00a72414029c65100a703dc029ccab00a7400c029c04d00a705ec029c13b00a72cbc029ce9d00a704ac029c3c100a706bc029cdcf00a72c74029c05100a7358c029cddf00a716ec029ca6500a735c4029c6ff00a70ea4029c3d700a7376c029c70f00a71b64029c7a300a70f54029c36700a73a4c029cead00a70004029c05300b32c9c02cce1100b301d402cc4ed00b31cb402ccb3d00b30abc02cc87300b30bbc02cce8f00b33aa402ccec900b31d9c02cc05900bb1ebc02ec7d900bb334c02ec77300bb07e402ec1b500bb354c02ecec300bb35b402ec76500bb21bc02ec30300bb375c02ec4d500bb1aac02ecf7d00bb1c8402ec27100bb219c02ec3cd0ba1016676780598742016633e80599bbe016637f80599ae201661d480599bb6016636c805987aa01661b380599d26016675680598e5a016643980599d1e016675480599d9201663b380598f2e01661eb80598e1e01663d1805980020166598805982b60166401805982da016676180598652016675280599d16016643380598e42016635580599bae016643780599ada01666a980599a7a01660fc8059831201666698059860201664a080598a6e2272029cb3100a704ac029cb1d00a7298c029c03100a70f04029c30d00a722e4029cb2500a71764029c6bd00a716ac029c7fd00a70614029c76d00a72164029cb3d00a70bb4029c5ad00a7056c029c11f00a71e54029c4a900a7172c029c20f00a71824029c6330e690106429804188a60fd201fc853007f2cec01fcb1f007f001401fc031007f2c9401fc02d007f087c01fcb1f007f001401fc635007f012c01fc6bd007f214c01fcb3b007f2ccc01fc03f0083114c020c04100a7119c029cb2f00a71764029c44502f500fe10f803f899200fe241803f8bb205ea018c821039500b6599802d964600b6002802d90a600b659d802d873a00b63be802d93a600b62b284ae804f1fec4064025860e15f2007c00f16790076025801d906200760bd801d835e028a007c78b001f1e34007c549107d00361e0841c800b2c7c002c005001b214c006cb3b001b0e74006c3f5001b0034007c00f003b00b400ec853003b2cec00ecb1f003b0fd400ec005003b0e7400ec499003b038400ec00d003b003c00ec7f31665003e59d800f801e0076348801d893200762ae801d967a0076599801d8eee1272006c005001b003400ec853003b2cec00ec01d004b0094013c027005b15ac016c55d115d009e42980279676009e1ce802787ea009e296802789de009e27680279666009e06f8027868e2cf2012cb23004b0034012c005004b1664593401d9afa0076591801d90a6007659d801d963e0076006801d87ea0076002801d82d200766a5801d873a00767ba801d99560076801801d8d5e007635d801d801e0076348801d99a60076296801d89260076723801d966600762b3801d8aba0076235801d88ce0076230801d9fd6007659e801d855e0076598801d9d9e007616c801d9012007624f801d94c600763b9801d86fa007600e80258b32009659380259c22009603a80258d3e009626e8025912a009626880258cfa009669e80259aa600966b98025875200966f080259ada009643780259bba009638380259bce009636c802587aa00961b3802594fa00966e7802586fe009653288b4803b2c8c00ecb1f003b003400ec005003b214c00ecb3b003b0fd400ec691003b391c00ecd7d003b05a400ecd4b003b32ac00ec69f003b137400ec6af003b334c00ec895003b134400ec67d003b0e7400ec00f003b124c00ec461003b119c00ec2d9003b34f400ecd53003b35cc00ec3a9003b378400ec797003b14b400ecb33003b159c00ec55d003b2cf400eca63003b0df400ecd6d003b21bc00ecddd003b1c1c00ec3d7003b1c3c00ec033003b3a7400ed003003b193400ecfeb003b1c1400ec46b003b3b3c00ecb31003b0abc00ecfc7003b115400ecf75003b166400ecb27003b384400ec075003b1cbc00ec367003b1e9400ec05d003b2c7400eccab003b)) (q (ReplayFast.packedGroup 6 0xa64c48029860e00a63d780298e6a00a625d8029859200a6310802987c200a60558029963a00a61b480f4803b2c7c00ec905003b1af400ec3a7003b105c00ec55d003b1cd400ecb3d003b262400eca65011d005672380159646005642980159676005658f8015800a00560168015805200560f280158d7a005648280158ca2005631a80158e4e0056025801580b20056235801596620056599801580be005670880159a960056233801588c2005616c80158742005629e80159afa005633e80158f2e00565938015855600566b88015875200566f080158e620056387801580ea00563b980159d9e00561a08015806200567f58015822a005600a801d99560076020801d82760076026801d8bb20076095801d87820076597801d9d3a007600e80659b9e019658e806580a201966f480659bb6019653280658f46019637f80658db201960da80658fc2019639780658e5a01961b3806590e6019674980659d1e019675680659d52019676380659d8601963b380658eca019674e8065966601965988065917201967678065a006019659d80658aba01961f7806587e601961ed8065855e019617980659ec6019642580658606019626a80659efa019613880658ba2019675f80659d4a0196745806590ce019639080658d5601966eb806590de01966b680659aa601960fc806599a601962fb806592821eaa02fc6bd00bf16ac02fc55d167901665918059802a01664298059967601661ce84948063214c018cb3b0063159c016402990a600a659d8029805a00a62b58029963e00a600280298d7a101a00ac853002b2cec00ac02d002b15ac00acb33002b214c00acb3b002b00b400acb1f002b2ee400acb3d002b001400ac6bd002b16ac00acb27002b13c400ac50b002b14f400ac015005318d4014c02900630794018c56d00632c74018c5bf00632cbc018c443006310f40064029963e00a600280298d7a101a00ac02d002b214c00acb3b002b2ee400acb3d002b107c00acb1f002b001400ac6bd002b2c8c00ac905002b0054014cb2500530384014ca7d0053105c014c4730053023c5324015963e005600280158c6a0056016801590a6005659d801580b200560f280158d7a005648280158062005602580159772005659e80158b560056593801589e2005602980158052005659e8015883e00560708014805300b4014c0310053214c014cb3b00532c7c014cbb900532cf4014c00500531af4014c5ab00532c9c014c4f1005318d4014c059005320c4014c3c10053012c014c50b005315b4014cb1d005316fc014c3f300530fbc014c2f500530324014cb2f00530b44014c1e50053014c014cfeb0053400c014c2af00530fdc014c05100533a74014ce4700533844014c2ab005314f4014cd7d00530064014c7970053373c014cddf00531cc4014c70f00531e8c014cd4b00530524014c3a1005335c4014c3a90053376c014c70700531cbc014c36700533a4c014cead00530004014c88d00532df4014c77300530454014c90500531944014c0f7005301d4014c2ef00531434014ccab005337a4014c6d900531cb4014c87300533a3c014cea900533b24014c02900bf1ebc02fccd300bf07e402fcd5300bf35b402fc86f00bf375c02fc6ab00bf1c8402fc86700bf3a2c02fcea500bf3b1402fc3eb00bf017c032cb3100cb0ca4032c8b900cb1894032c15700cb186c032c7351311017e038805f81260d32014c12f00532c7c014cb2300530014014c635005300b4014c85300532cec014c50b005315b4014cb1d005316fc014cb2f00531af4014c90500531944014c4f300532ee4014cb3d005316b4014c8590053174c014ca650053047c014c20f0053023c014c07f005318cc014c02900bf1cd402fc8b91311016658f8059800a016635e840680a7087c4464031805a00c64298031967600c65dc8031967a00c628580318a1a00c658f8031800a00c635e8031898600c63be8031965e00c63ec80318c6a00c6482803193a600c62de8031963a00c635b803188ae00c658480318ace2ad2016c853005b00b4018c3f5006100fe10d804080632cec018c39d093100b6599802d806200b6429802d967600b6591802d963e00b6002802d8d7a00b6482802d805a00fe20b803f874e00fe328803f88d600fe598803f917200fe39a803f931200fe532803f883e00fe047803f806e00fe2eb8b3c8063214c018cb3b00632c8c018c39d095d00b601f802d805a00c659280318062014e10d8053800a014e31a80538096014e029805983c201660698059964a016604f80598bb2016658f8059920a016635e805980ba0602029c04b00a7034c029c21b00a70784020c177008305e4020c0a70bb100fe429803f967600fe591803f873a12ba018cb1f00630014018c6bd00631d0c018c85300632cec018c0410063119c018cb33006300fc018cfeb00632c7c018c005006300c4029cb2500a718d4029c02d00a7012c029c90500a71af4029c05300b31b6c02cc56500b3016402fc09500bb14144204059964601660028059963e01664828059807e016601680599fd60166020805980a6016636d805994c6016635e80598ca2016655a8059841a016621680599666016642980599676016623580599662016645c8059868201663ed80598aca01660188059964a016623380598bb2) (q (ReplayFast.packedGroup 6 0x1294594413184f604c65928131964604c63c48131822a04c609181318abe04c60ac813186322cf2091c0b7024726f4091cb3b02470bb4091c55f0ed10476002811d96520476085811d964a0476593811d800a047608e812386de048e59d812387ea048e0918131966204c61d185de82470fd4091cb2902472ccc091c36f02472cec091ca4102471694091c8b902470e74091c57902470ff4091c49902470db4091c53f02432e042c2411d965204760f0829482330a4c1a9404789a2011e1548046822b2cec42940b79646297a030c061016d027e04f8b1e821f08340ff4105858212da081c43906850406076868c81ff165407fc54d10bd03f602580fd8db603f6394817681eb1ddc59940f38bb2170a078c7bf01e3053c078c7c901e31e3c078c5ad0e99035e59080d78bfa1d5a041cb1f010700142f3405984aa0166139847280a3020c65d400380de000e02f80039642000e2fb80038bea000e6be800380a2000e59480038c7e000e59280039662000e197800386f2000e2698003963e000e6558003815a000e47b80039216000e47f800381e2000e3a1800387da000e74e800380b2000e02f80039642000e0cd8003964a000e1c5800399a2000e72380039646000e6e780038006035e7f580d78936035e22280d789ce0fd202ccb3100b30cbc02cc2a300b3034402cc0d700b30d0402cc46b00b311a402cc79900b30d1402cc85900b30b1c02cc79316450146594805180be014659080518c7e014659280519662014619780518716014666880519c8e01462698051843e01463b680518e86014659180519b9e014658f8051995601467f580519002014647b80519216014647f805181e201460cd805187da014674e805180060146068805188d6014659d847e800737a4001c4db00072254001cd4b00071344001c67d00072c94001c149000734f4001cd53000735cc001c3a900073784001c6ff0007376c001c6d900070f54001c36700070354001c87300070194001c79700070f5c001ced100072cc4001cf7500070dac001c4710007000c028c30100a3037c028c2c700a321e4028c86f00a324dc028c22b00a3375c028d00300a3108c028ceb700a31aac028c70500a30c44028c05900a33b1c028c7b700a31d9c028c86700a33a44028cea900a33b0c028c76500a30c0c028cf7b00a30c84028cf7900a309c4028c5d100a33afc028cea500a33a2c028ce8100a30144079c2df01e70b74079c13b01e7299c079c591078103c647b80f191fe151a074c69701d301bc074c5f5038d039665d80e5857232e206fc4dd01bf225406fcd3d01bf354c06fcd6d01bf1a2406fc2ab01bf21e406fc87b164d035639680d587a2035670780d58d560356155889081a32cc4068c39301a30cbc068c2a30621033675580cd9d52033639b8e8a818b11ac59840c1860a030620f80c195ca126205ecb27017b00b405ec547017b24dc163402d964e00b6090802d8d7200b6359802c817702d428740b98ab6017a05ac5f70c9d02ce59080b3858e02ce498854681632c9c058c1db0f65026e482809b91fe026e7ba809b8566026a056c801114902ae00280ab8c0e2c82053c0cd02f9028e4218ab48143068c050c28f05c1027e48588248137229c04d409d878a2c9a04dc4dd0137225404dc4d1013735c404dc3a90137376c04dc6d901371cb404dc873013734f404dcd53013735b404dc86f0137375c04dc6ab01371c8404dc86701373a4404dc0190137377c04dc6ff01371cbc04dc3670137007c04dc73101371c3c04dce9501371d2404dc0650137000404dc73901370ee404dc0c11109025659d809589da025639f849881070be465c40818db6020634d8081834a1b4a03cc57f00f3192c03cc1f100f101f62bf807d8c9601f60fe8079840e162a03ac2070b2501ce59080738bee1a32038c94b0da1019e2d683fa80cb3a5419f402b967a00ae015843e80bf00145944057801e1b7a015c03b0dad008659280219646008659380218f1200862b58021873a008624c8021883e008659980218ab60086233802188c200861a080218e220086598802184b20086085802189c60086010802b8056015e59e805794c6015e02b805f950600f654f803d8f9a00f601e805f8d861f6a02bc90500af2c9402bcb2700af1e2402bc25900af04bc02bc54f00af137c02bcab500af0a2402bc61f00af18bc02bc60300af1a9c02bc73500af1f3402bc33100af0b0c02bc61103a100ae592802b94fa00ae2a1802b807600ae53185b280432c9c010cb3300431264010c25900432c94010c3ff00430fe4010c4e1004314fc010c02b0043008402bcb3d00af015c02fc46500bf0db402fca630a9101663878490809b0b1c026c21d0a8d0106101804184161942018c5ad00632024018c80100630adc592402d8f261862014cb5d005309ac3cc401d868212e200ac2911665001642980059676001601680058ad600164298005967600160168005963e001600280158d7a00565918015920a005632880158062005602c801586820056230801588ce005623580159666005659880159172005600e8015964a005600a80298db600a655a80298fb600a65318029841a00a648280298db600a625e8029917200a62ae802987de00a61ed802987ee00a659e80298b5600a658380298a9200a65848029964e) (ReplayFast.packedGroup 6 0xc1439e413594c61962098c79503d9048e20f87ac823b2c7c08ec787023b23fc08ec0691661046632881198146046655a8119841a028208ac14f1679040e2918b3a819b1764066c2c9019b2c94066c0e1018d02e60d2874680d30014034cb1f00d3020c034c8f70421018e0fd864a80ab095c02ac251000d00f601e805e809f110c027c43d009f058c027c16b083900f62b581148057274c2a94007964a001e003802b964e00ae591802b8f120912011c7fb0047008c594402183ca00860f08136800f001c010c85300432cec010c56b00bd001e02f800786de001e0278007800e00865918021964e008658f8021800a0086010802b807a00ae142802b83ca00ae2c2802a807b0d0405c4021964a008659380219676008601180219646008600380218f12008601e802180aa00860f0802181b20082011c02300c72e042c3403d964600f6592803d967600f6003803d964e00f63c4803d83ca00f614a803d8b0e00f6110803d87ea00f6140803d804200f63a9803d8ea200f6212803d88a200f615f803d818200f637885f880432cec010cb330043008401ec123007b242c01ec9d1007b00f455a4055966601563718055884a01562d08055856a1812027c10b0295011674880cc80471fec37240219676008602f8021965e00860108023804601165918045809601160248045963a011637380458df20116097804583c201163778045808a013e02780559a9601568018055800e0156593805580aa018e031806980d2040e1a080b881b3078406cc2210a9502e61fa80b880d32c94034cb2300d3042c034c00500d32ccc034c56b00d31614034c02b00d30bb4034c06901b30e7406cc06b01b302dc06cc25b0b8902de59e80b78a921da202acb2500ab042c02ac00500ab392402acde700ab383c02acd7d00ab2c9c02accab00ab2c7c02ac69f00ab051402ac04700ab19f402ac79700ab1c2c02ac70f00ab078402ac6ef00ab3a7402ac1d100ab071c02ac0d900ab119c02ac2d900ab0df402acd3d00ab35c402acd5300ab0ea402acd6d00ab378402ac86f00ab1bfc02acddd00ab1cbc02ac6d900ab0d9c02ac72d00ab1e9402ac87300ab019402ac00100ab15ac02ac34100ab2ccc02ac15f00ab001402ace4900ab3b3c02acb3100ab078402ace9d00ab2cbc02acb2300ab383c02acb2700ab379c02acb2500ab161c02ac58500ab0a5402ac055016f088405bcdcf016f3fac05bcdd7016f1aac05bc721016f219c05bce91016f3aa405bcec9016f1d9c05bc02b016f0bb405bc501016f01a405bc323016f0e7405bc59d016f01ac05bc18f016f171405bc19f0d7d01a65988069963e01a6451806994ca01a631780698c3e01a630980698e6a20f2015cb33005726f4015c1190fb5008601080239676008e02f8023964e008e5918023800e008e011802b967a00ae2af802b966600ae4e9802b805601a63698069868201a61ce84ae8057017c015c10b00572c8c015c00700572cec015cb330057274c015c6eb00572c74015c069005700ac05bc1e5016f2c9c05bc023016f2cf405bc55f016f2c9405bc789016f161c05bc2b5020500ae375802b963a00ae22b802b8fb600ae0f2802b868204d2011cb330047274c011cb2500471e24011c3190047167c011c71308ad008602f8021967600865938021964a00860f080218216008601080239026008e2aa858680430474010cb2500432c8c010cb2700431e24010cb3300430084011cb3d004729f4011c0230057298c015c20700572c7c015c8ff0055008602f8021823a0086085802186f2008659d8021825e0086597802183c2008605b80218abe008658f8021800a00862c2802180420fd208ecb3b023b017c08ec1e1023b2ccc08ecb2f023b0474098cb2502632a0c098c123007b2c9401eca7d007b2cf401ec55f007b2a0c01ecb23007b001c01ecb27007b1e2401eca63007b04c401ec03d027f0e742bc41318f8604c644d8586824704bc091c341024705a40e3411d964a0476591811d96760476593811d94c6047608e81238abe048e25a81238262048e59e812382b2048e2a48122823b04bc08ecb27023b078408ec0b7023b2c9408ec11d027f2ad409fcb23027f298c09fc3f5027f2cec09fc12f027f078409fc6db027f05f409fc761027f119c2ad411d964a0476591811d8f1204763e0811d8216161a05bc2210d95001e02f8007800e02de59d836e800f042c003c39d000f04fc003c141000f2c94003c5a5000f04fc003cb33000f064c003cb31000f22e4003c23b000f02dc003c11d000f001c0cbc34f032f2cf40cbc19703330ff40ccc3f5033314b40ccc53f03332e042c2419787fa065e14d81978a7e065e24c83f4832704fc0c9cb230327297c0c9c3f50bbd02a60548b1e817b02f4590417982f22cca056c0ad1651062607a84b2830b2c740c2cb2f030b01242e6408b8106022a054c0a9081900b60eb802c82f31c7c32d41718aba0e32050cb090141019e4008066811b0234599416d84ea09da0b4c4b1164501e6340807882af0fd4237414f8fea2cea0a5c0051651051626e888082830de40a0c141028b2cc40a2c787163d05061ce85fa827f15ac09fcb3b016d04c65928131964604c63c48131816e04c618c81318aaa2cea08ecb27023b2c9408ecb33023b290408eca4b023b0474098c131026f))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40d7cb25035f29f40d7c007035f2c8c0d7c3f5035f298c0d7c52d035f048c599419f80aa067e59e819f836a067e592819f94fa067e591819f90a6067e59d819f800a067e594819f83c2067e532819f963e067e085819f8b0a067e12c819f833e06be0d78784836b00140dacb29036b086c0dac10b0bfd067e02a819f967a067e0cf8b22813f2c8c532408790a6021e59d8087810e027e5c0809e8363092c04e41af90a606be1ce8b3a832f214c0cbcb3b032f065c0d7c055035f2cf40d7c21b035f2c940d7c033163d06a633e81a98f2e06a66ef81a98dfe06a638581a98e5e06a638781a986ce06a61d481a98f4a06a66ed81a98db206a643a815a834f191c3f841a5836200d20cfc963033f257c21f405580be01564298055967601562af8055800a01560858054827f06cc09fc1a9027f06bc0aa41218092060a02ac0550243048409f419d96660676350819d94c615220ccc34103330ec425c40878ad6021e085808680d7042c035c09f00d701ac0ccc96d04a5065e0858197800a03620c9c1950bc5063e58f818f964a063e7b1818f9eca063e0d6818f92da063e3c6818f8c3e063e31e8324831309440c4c4ed0ae505ae3c685e082d32c940b4c703078d04d6556813482bf2c7c0afc41702bf18bc059406380c615fa0adcb3102b73b3c0adc84502b70f640adc86702b71c840adc6ab02b7375c0adc86f02b70aac6b6414d86c20e0201ac0351665052e58f814b853a052e23d86508293062459441459652051612881458abe0a720a0ca5f164503fe45c86b481f72cbc07dc37701f7111411940af82ee02be057818081a30534068c1af092503366a980cd9aaa03366a580cd8d3a21e2062c5df166102ae59180ab825e02ae0d780ab8cca091204fc0051055026e0978676810f07841504085965202160f0829c80f72c7c03dc3a7010901e659880798bc601e6076879e80a72c84029c0ed00a7297c029c4af00a71a34029c0eb00a7071c029c0b5102d010e34680ec80531764014cb25005316b4014c0e100532024014c04301990036594800d810600362988b3280072ca4001c08300071db4001cb2900070014001cb2100072c7c001c0830007107c001c82100070384001cb2500070624001c00d000712cc001c74300072ccc001c77d00072c8c001c00300532cf4014c0ad00532c9c014c02900a70f04029c43d00a701e4029c04100a723dc029ca7b00a71834029c0ab00a7290c029c053091901e65948079800a01e65908079963e01e60c48079904201e60708079964a01e60068079896601e659980798efa01e65918079800601e659e8079815a01e65938079805201e60958079963a01e604f807994be01e68018079878201e60a3807994ca01e615580799c2201e609880799b9e01e66a580798f0201e66be8079829201e66f480798d8201e6401807982b601e62d6807999a201e67238079995601e6027807980de01e605a80798bca01e634b807980f201ee557807b9fd601ee068807b81360aba03ccb2500f3020c03cc65100f3192c03cc11f00f303dc03cc2c700f31e9c03ccb4100f325ac03cc0d100f313d4443404f800a013e041804f8d06013e0ff865080532c7c014c08300531d0c014c00500532c84014c07b0053190c014c5950053050c014c079005320c4014c6db0053110c014c445005300a4027c04f010f1234043c46b105101ee037807b81d201ee0e8807b80f6071a006cb29001b0014006cb21001b2c7c006c189001b12cc006c859001b0384006cb25001b2084006c5ad001b0014006cb21001b020c006c41f001b2c8c006c3f5001b2994006c087001b20c4006c6db001b110c006c445001b10f4006c4bb001b2ccc006c00d018b11ac062c0c501f72cc407dc65101f72ad407dc54d01f7083407dc2b901f71acc086400d810600363a1800d800a003600680fa818b2c7c062c8f7018b0384062cb25018b16b4062c005018b2c84062c083018b11ac062cb31018b01a4062c54d018b0ae40864087963e021e12280878e3e021e42c80878106021e3a18087800a021e59080878c96021e2bf808791ee021e0ff808780de021e04380c581d2031600b80c583a201ee58e807b88ce01ea043cb33010f020c043c64b010f2abc043cb23010f2994043c3f5010f1d0c043c005010f2c9c043c0fb010f01a406240039652000e00280039642000e58f800389da000e59380038966000e0f280038106000e3eb80038a9a000e59880039772000e23580039666000e3be80038d26000e18280038b2a000e03780038262000e3fd8003964a000e2d6800389d2000e275800381a2000e2ac8003865e000e58e800381fe000e15280038bb2000e0a280038282000e0438003920a000a043c7fb010f2c94043c5ad010f021c0a5c4a9029713940a5c3c102b90516592814585d20516175814586f2051609d814580fe05161e081458952083a0a0cb2502830fe40a0c405028324140a0c535110d03ee59080fb964603ee58f80fb964e03ee42c80fb94c603ee53280fb828203ee3ea80fb81f61aca0a0c7dd028316540a0c54d028301bc0a0cb31028307340a0c267033903ce59180f3964e03ce079814190ae05061358b2481e72c8c079cb2701e7129c079c17701e7110c079c02901e703cc0a0cb2502831fec0a0ca650a0d04fe02a829a826f) (ReplayFast.packedGroup 6 0x2658f80098c9600260258009801201162b48045964601163288045808a014e095805380ba014e58e805388c2014e0768053846a014a022c005008b020c022cb33008b0074022c1e1008b011403ec08b020100de0878ab480132ccc004c01d0013020c004c00b0013192c004c04b00131944004c1e100132c8c004ca6300132994004c00f00132c94004c037001304c4004c7a1001301f4004c20d00132ad4004c6db001326f4004c88d00130024043c2ed010f0aec043c1b1164d01f6003807d800a01f6041807d8c9601f6025807d8ca201f60ff807d80de01f6022807d825601f6282807d816a01f602e807d963a01f6597807d966201f62fa807d81ce01f6224807d87da2c9a022c007008b0424022c06f008b03dc022c04b008b2ccc022c0fd008b05dc022c155008b03d4022c563008b1d74022c5eb008b1a6c022c6d3008b054c05c4037800a00de5998037810600de32880378c9600de0058037803a00de0f08037848a00de42c803781fa00de0458037956a00de00b8037841a164a007c005001f2c8c007ca65001f297c007c3f5001f0e9c007c1ff001f003c01bc06f006f091401bc859006f1d640aa400b805e002e002800b800e002e041800b9956002e58f800b9f8e002e599800b803a002e6a5800b83c2002e146800b8442002e10d800b86de002e7f5800b9646002e6e7800b964a002e6f3800ba006002e531800b803e002e20b800b874e002e34f800b8ca2002e26e800b912a002e268800b87ea002e532800b83fe002e072800b8ed6002e037800b8602002e195800b819a002e6b9800b8706002e6ef800b8dfe002e1eb800b801e002e122800b90b2002e00b800b8eb2002e40f800b83a2002e233800b88d6002e6be800b85b2002e1be800b9662002e767800b8752002e06f800b90f2002e242800b8422002e2a6800b908a002e6ed800b90de002e345800b964e002e708800b806e002e36c800b9bae002e1bd800b8836002e0c6800b8e5e002e7b2800b81fe002e06a800b8d56002e1c2800b801601167ba8045863e011639080458636011618e8045808a01f6748807d80ca01f674a807d9d9201f63a4807d8fc601f63b3807d87b201f6157807d859a01f6191807d8ef601f601980ee801f001c007c005001f1e24007c7b1001f1eec007cb27001f003c03ec52500fb062403ecb3100fb0ae42a64039800a00e62a38b26803b2c8c00ec56b003b007401ccb31007300e4012c399095d007600e8025807200962b58025800e00960f08025804a01f60b3850e804b0014012c007004b2c7c012c643004b1e74012c3f5004900e658f8039800e00e62358039966200e63578039807201f62db807d80fa02060028081800e02062a680818cd60c9a03ec00500fb001c03ec03900fb16dc03ec01d00fb2ccc03ec77d00fb1abc03ec83500fb096403ec3a500fb2cbc03ec46b00fb2cc403ec46100fb12ec03ec54d00fb15fc03ec32700fb18a403ec66f00fb04345924039800a00e60038039803a00e636d8039966600e63be80398d5e00e641a803984b200e62358039966200e601c807d834601f603e8081868202061d680818102021e04380898a9a02260a88089850602262f680898232022634680898fda1212043c005010f001c043c6af010f15142a6407d966601f63be807d874a01f6597807d888a0072012c94d09590076002801d800e00762b5801d81060076591801d803a00961fa802594be009638880259662009658f80258a9a0096012807d963a01f62de807d8ca601f62fb807d8dd601f2012c083004b2c94012cb1f004b0784012c025010f119c043c461004f206c013c12b004f086c30b4025800e00962b58025964600962578025904e00960758348803b2c8c00ec09f003b15ac00ec01d004b020c012c087004b2ccc012c77d004b2034012c027004b2264012c259004b0384012c005004b2cf4012cb27004b0fd4012ca63004b19ec012ca5f004b14b4012c51d004b0d04012c467004b11ac012c575004b01dc012c305004b0e54012cb31004b194c012cb1d004b091c012c02501130324044c0890143106c050c5db0589009601283e6810f2c8c043c56b010f020c043c199010f19ec043c0e1010f2034599401d800a0076599801d86f20076051801d96620076041801d803a021e04380a193a6028655a80a18efa028641a80a184b202862a680a18ca202860a880a1841a028659180a194ca028610880a1814200e2051c46b014715ac051c399014712bc591401d81060076591801d803a028e59880a388d6028e59980a38efa028e01380a39132028e59380a387ea028e52f8114803b0de400ec083003b0074051cb3301472034051c8b701472cbc051c3770147027c051401d803a03662b580d98106036633d80d981c203664068b32813f274c599408786f2021e35180878106192a035c1ab00d705ec035c43b0781017e309885080ab0364594403d92162c7a017c00519a1001e5908005807a00160cf800580be0016085800590a6001659d800583c200160028007852a001e58f8007810e001e12c8007873a001e0da8007964a001e003802f80aa00be59e802f813e00be2bc802f835e00be017806b966601ae309806b832e01ae0358b2e835f017c0d7c087035f09640d7c853035f2cec0d7c39d035f01540d7cb3d035f)) (q (ReplayFast.packedGroup 6 0xa6230802988d600a628a80298f0200a62d68029966200a640d802980a600a6033802994c600a6014806382fa018e03180698db601a64858069811a01a655a8069885a01a65848418805316b4014cb7d0053155c014c02900d304f4034c319018d018e0038063965e018e532806394c6018e3578063963a018e40d80638eb2018e097806382fa018e23280638976018e37d8063831a018e3808063964e018e2e7806380c601a60348075830a01d607b865080cf0014033c00700cf1abc033c00b00cf010c033c12f00cf190c033c0e900cf2c74033cb3300cf0024033c65500cf206c033c01700cf11ac033cb3100cf1184033c46700cf1db4033c4b300cf1a4c033c06700eb1f5c03ac6db00e9010e021824480a7001c029c00500a70c14029c0eb00a701cc029c15500a7206c58e4043800a010e00380438d5e010e02980439662010e2a6804394ca010e599804394be010e00480438eda010e2d6804387ea010e00580438262010e3eb8043964e010e021807d93a201f6597807d80f201f63ce807d872a01f605a807d8a1e01f617c807d8a2a090a03cc00900f3000c24c4043800a010e00380438d5e010e2a68043808601e600480798eda01e63eb8079964e01e60a18079804a01e652f807987ea01e60338079860a01e62428079893201e624682e280cf0014033c00700cf1abc033c54d00cf0024033c76d00cf1f5c033cb2700cf16b4033c13100cf0274033c15100cf2ccc033c77d00cf0094033c00b00cf190c033c07300cf01bc033c0b500cf143c033cb1d00cf1874033c34100cf119c033c81b00cf0634033c02900cf05f4033c4bb00cf2cbc033c90b00cf0464046405394be014e1fa87108087001c021c0090965009600380259666009600580258d5e00960048025829200963b680258caa00960128043843e010e5c18043964a010e07080438c7e010e021805387ea014e42c805380a6019e233806780ce01e62308075805205f2033c4bf155d014e0038053838e014e07585328087001c021c6af00871ec4021c651155d00962d68025804a010e3fd80438086014e029806790b2019e0928067825a019e098844e80a7001c029c7fb00a72c94029c5a300a71abc029c04900a7192c029c3f5009f0de4027c4e7009f11141b140498daa01260258049824e2c72021c00700872004021cb3d0087168c021c5ad00871abc021c8210087019c021c0db0087033c021c00500871184021c3f500872164021c07900871f5c021ca5f0087117c021c3050d2500962d68025964e00960128043812e010e04c804388c2010e410804390ba1072012c007004b16b4012c6af004b010c012c859004b0494012c12d004b04ac012c131004b0d7c012cb1d004b113c012c02500931ec42e04043800e010e59380438d5e010e0218049805201262338049888201260e38049804a012603780498096012600784be808701ac021c17f0087012c021c4bf00870774021c06f001d00962d6802582f600960bb802590b2009609680258262009604e80288017001c005c1e5001707842594009800a0026004800b8106002e2b5800b8086002e2b5800b8012002e591800b83c2002e022800b804a2cc2004c00700130074004c00900172c8c005c053001711ac005cb310017002c024c0830093086c024cb2500930e9c024c07500932c7c024c8ff00930a2c024c11d00932c9c024c28d00932ccc024c36f009300f4024c27f00931184024c46700930de4024c1e100932a84024ca6300932aac024c04f009301bc024c697009317f4024c1d100932c74024c41b0093012403ec30d00fb10f403ec17d00fb029c03ec02900fb112c03ec45900fb032c03ec5a500fb048c03ec1a50829013e002804f87ea013e041804f963e013e592804f809e01f63ce807d8b2601f627785dc80eb001c03ac0b500eb013c42c400b8106002e003800b800a002e235800b9662002e230800b88ce002e00e800b8012002e591800b80a6002e0f0800b8ad6002e03a800b80de002e0df800b8366002e346800b894e002e3cc800b83e2002e49a800b827a002e592800b801601f63e2807d81e201f6014807d90161f2a03ac00700eb001403ac1e100eb007403ac00900eb2c8c03ac05300eb11ac03acb3100eb15ac03ac07d00eb118403ac05d00eb1a3403ac30500eb07c403ac94d00eb002c03ac075010f2c74043c5c1010f0554043c13f010f0494043c3f5010f2164043c26b010f2a84043c579010f03cc043c4bb010f1264043c683010f2c94043c4ed010f05ec043c203010f0384043c6bf010f0b4c078407d966601f6230807d88ce01f6029807d803a01f60f0807d838601f63f9807d894e01f63cc807d8eaa00a203ac00500eb002403ac01d00eb2c8c03ac05300eb078403ac46b00eb2cc403ac05d00eb1a3403ac1f100eb2ccc03ac46100eb119c03ac04900eb04ac03ac15500eb132c03ac79900eb1fcc03ac13d00eb1f14014405d800e017634b805d816a01762fe805d963a0176024815480a72cbc029c00900a7242c58f40458176001a007c005001f15fc007c207001f164c007c1f10d19002e002807480130784004c01d0013002c004c0830013192c004c04b00132c8c004c65100132ccc004ca6300130024007c00f16490026002800983c2002600e8009801600261fa80098106) (q (ReplayFast.packedGroup 6 0x1a6182806987ea01a6201806980d21262035c00500d7001c035cb2f00d71a34035c07300d701bc035c0fb00d72c74035c557024101a60188069844201a60f080698ad201a60048069810a01a602a806988aa01a612c806980b201a60318069916e01a6597806980ce01a62ce8069860e01a61bb8069883e01a628880698a7e01a62738069967a01a63348069948a04d2033c00500cf0114033c68d01d9018e2b480639662018e38883f480b315a402cc44500b32cbc02cc8b700b32cc402cc05900c71c441fa4059844201662b4805980120166042805980aa01662d28059888a016659780598762016645b805980b2018e59280638496018e22a80638f52018e0028063963e018e12c806390a2018e23d8063817a29aa02cc00700b32cc402cc39900b3111402ccb2f00b3110402ccb1f00b300c402cc22100b3002402cc56900b3021402cc25900b3015402cc45500b3078402cc85100b30164031c07100c71b34031c31500c70fd4031c53300c700a4031c0dd00c70f04031c35f00c7074c031c19100c7106c3fb40598e220fd2027c067000d00c6002803187ea00c61108031801200c62b48031810a00c612c803180aa00c622a803183c200c658f803180c600c60278031885a00c624b8031894200c647f8031967a00c6018805980b201a63498069818201a610e847280cf0c14033c94300cf250406240638442018e1fa80638876018e004806380aa018e22a80638ad2018e0f0806380c6019e0958067963a019e05480678cce139a031c43b00c7018c033c0cb0049018e21d806389ce018e25f8063916602ba029c0050861010e2d48006806f001c01bc06f006f17f40e84031964a00c658f80318c2600c604c8031812200c63b580318afe00c60258031834e00c638d8031827a01aa014c00700530014014cb230053107c014c00900530154014c45500530884014c56900530784014c811005300a4018c14500632cf4018c031006f00dc021c46b0087119c021c46100872cc4021ca5f00871264021c3e30087010c029c76f03a1010e003804388aa010e0db80438836010e0ee804389ce010e06580438192010e0c1804382fe010e02580439036010e294804382f2010e32e8043963a010e425804387ca0bf201bc031006f002401bc1e1006f107c01bc055006f115401bc569006f071c01bc1370a6500c62b4803182ae00c60028031800e00c60958031963a00c6004803180aa00c622a80318d2e1a32014c0050053001c014c00900530154014c455005315a4014c68d0053055c014c6970053193c014c0050053001c014c1e100530024014c05500531154014cb2700531a34014c69300531fa4014c221005315a4014c46b00532cc4014c5fd005315e4014c34b0053014c014c7230101009625f8182802f11ac036400f80120a72001cb230007000c007cb3b14bd002e37d800b82660612001c0070007002c001c6af00072ccc001c025000700a4001c00900071db4001c6550007005c001c55d00072eac001cb3d0007242c001c631000702b4001cb2f00072c94001cb270007000c007c031001f003c01bcb1d006f04ac01bc81b006f04ec01bc4bb006f10f401bc4430efd003e003800f800a003e485800f965e003e47b800f8d5e003e24a800f88c2003e235800f8d2e003e25d800f9662003e341800f801e00de42c813a800700240014017800e005e35780179666005e00480178eda005e2d68017804a005e005801794be005e00b8037800e00de4e88037965e00de2ae8037975600de59e80378c6200de0568037964a00de593803782ba00de097803787ea00de2e980378006034200bc007002f2ccc00bca5f002f1abc00bc009002f195400bc76d002f16b400bc025002f002c00bc4bd002f159c00bc55d002f2ad400bcb3d002f2c2400bca7b002f18c400bc0ad002f2c9400bc017006f0d0401bc467006f118401bc46b006f142c01bc7db006f2cc401bc031006f0ec401bc00f006f2cbc01bc0ab0765005e0028017800e005e01480178012005e01280178aba005e59e8017815a005e59380178d5e005e318801787ea005e5d580178eda005e2d680178016005e24980179042005e3608017802e00de0ff8650802f2c9400bc06f002f005c01bc045006f071c01bc5d3006f2cc401bc859006f04b401bc5d9006f085c01bc20f006f058c01bc161006f01fc01bc505012500a60038029804a00a62b58148804b00a4012c025006f2cc401bc46b095d00960028025800e009635780259666009600480258eda00962d68025804a00de52f8037805200de0218037801600de2a6803782a200de01b8063802e018e1a0806387ea018e03c806394ca018e597806393a2018e4858063811a018e4288063956a018e2b88118806f001c01bc005006f2ccc01bc025006f1abc01bc009006f1db401bca5f006f00a401bc043006f04bc01bc00b006f018c01bc3f5006f13bc01bc079006f2c9401bcb2f006f057401bc03710a1018e4858063965e018e1fa8078801f001c007c6af001f012c007c81b001f12fc007cb1d001f17dc0074029800a00a60038029801600a60218029825e00a618280298c8600a60748029963a00a635780298d2600a60758029804a00a65998029801200a63ac8029802e00a625980298eda00a632a802983a200a61a0802988ce) (ReplayFast.packedGroup 6 0x3ae53d80eb94fa03ae04380eb964a03ae0f080398ad600e61bc803981d600e612c8039971200e614a803988aa00e61f180398af200e2075c29900f9039e07280e79676039e2b580e78106039e1bc80e781c2039e1fa80e78e22039e59880e794ca039e00780e7803a039e55a80e78d9e039e53d80e7810e039e0f080e7853201f2007c0e7001f2cf4007c0e5001f2cec007c56b001f020c007c0e1001f0de4007cb27001f2ad4007c6cf001f29f4007cb25001f0784007c21b001d03a60028d7c81cf0394073cb3b01cf15ac073cb2701cf0074073c3f501cf0944073c0d301cf0f8c073c1e10b09007600e80e794be2cea072cb1f01cb000c59440e193a62cca041c08301c3004459440df8e92037e3d280df8e6e3a4a06ecb2901bb000c58f4083810622ca06dcb1f01b7017c4194029963e00a601480db91fe192a064c813019303243b1404d809a036e0ab80db97561252063c0c701b706340e840d989a603660d68b3c8187030c12040d7860a035e1cc80d781422cc2069c4ed01a7157429640d180062c7a065c07300e1031e09480c78b3a071a026c41f009b13ec59d403f964e00fe592803f8f12031a01cca5f00732cec01cca65007300e401fc221007f2a8c01fc009007f0a7401fcb27007f2c7c01fc651007f032c01fc47b007f1ae401fc789007f013423c403994be00e659d803994ca00e61fa803981a200e636d803993a600e64e88039965e00e62078039807200fe0ed803f83b200fe01f80d382ba034e10d80d38a36034e09c80d3828e034e2ce80d381da034e38480d39662034e05a8042807f2c9c01fcb25007f1e2401fc01b163d00e652f8039967600e6532803987ea00e601c803f815600fe182803f81da00fe592803f893200fe069803e81a3297c068cb3b01a32994068cab501a3033c068c03901a300b4068c0ed01a301cc068c46b1661033e1068650819b2cec066c3f5019b1bc4066c0c1019b2cc4066c06b0085014e02a805380a6033604380cd85fe033653d8b3c81972c9c065c4b7019711ec04340c9964e032630980c98c5e032656980aa818f2c9c063cb25018f1774063c613018f18bc063c0ab018f08bc04e408d8ebe0236388808d80d62cc201dcb2300772c9401dc25900772cec01dc56b0077094401dcb3d007729f401dc08d007700ec063c78b06950236592808d967a023653e808d94ca0236531808d963e02361fa808d967602362a4808d8246023633f808d88b6023624c808d8a5e0236060808d8c2602361ca808d884e0236038808d8bba02363b1808d811a031e09880c7836e08fa003c149000d00be01780cc800b001406b40c5800a057a028c051000d030e15c8006816b02d40034095812a001a016c02d000d0136002804c8167001405940bd81ca001a02dc02f00b502ee01785e8817300bc19540b1805e2252057c679000d02b62d880068157141c00340a9800a1eca053c0050c81028e00283ec81430014329409f800a164a04ec0050a8d0266002868c812f07ec00340938716001a048c0050d19023617c8006811700141ee40898506001a043c6b3000d01fe19e800680fb00142a640798be6001a03ac0050d2501ce242800680e30014347406d926a001a035c5fd000d01a649e800680cf250400340638bee001a02fc6b1000d0166357800680ab19ac00340538cc6001a024c0050b29010e002868c8063001434a4029963e00a6309857e804f001c013c06f004f0654013c027005304ac014c0b500532c74014cb310053014c224402780de009e0e98027806e009a008c01100532cec014cb2314bd009e2318b3080232ccc008c01107e900963b58b2480230014008c00700230024008c05500231154008c06700231534008c059002300c4008c221002315a4008c08500230964008c1e100230044012c68d004b01cc012c06f004b02d4012c045004b17f4012c037004b2c74012c029004b119c012c461004b1674012c557004b062c012c191004b2c8c012cb27004b1f34012c789004b2c94012c025004f11140134025963e009622a80258442009659780258086009601280498db6012602f8049906e012636480498b92012202fc00700bf2c7c02fc04300bf19ac0354011800e0046033801180b2004658f801180620046004801180aa004622a8011844200462b48011810a00460f08011860a00464a68011978600464a48011926a004624c8011895a0046069801188ce00461e0801180d2004659780118022017e125805f80be2c92008c00500232cbc008c45500232c7c008c259002302c4008c0c30023018c008c6db00230044036cb1d00d71154035c76b00d712fc035c11300d7049c592406388aa018e031806b82261ed2034c00500d3001c034c03100d315a4034c30500d3019c034c94d00d312b4034c49900d3034c034c3c100d3119c034c93500d32524034c00900d30154034c45500d31534034cb1f00d30884034c08500d30964034c1e100d31114034c06300d30c9c034c027071d019e59180679662019e2b4806787ea019e3888a5e80c72c7c031cb2500c71dac031caa900c7111c59140599646016652f805980b2018e2d280638062018e11080638012018e2b4806380aa018e22a806383c2018e03180678a82019e45b8067965e019e1bb806780ce01a6233806988c201a61e0806980d6)))) (q (q (ReplayFast.packedGroup 6 0xabc02dc43d00b70e7c0694001815200066a580019956000658f80018d3e000626e8001816200062688001817a000618080018172000601780019ae600061c180019bbe000600f80018dfe00061eb80018e1e000603880019c220006397800186ce000606f8001964e00060a680019bb6000636c80018e5a0006439800180ca0006000805b8556016e6b6805ba006016e7ba805b9fd6016e599805b882e016e328805b8ed6016e06c805b800a016e039805b813e016e422805b9afa016e050805b80de016e013805b808a016e05a805b9d8e016e05d805b90de016e58e805b88ce016e3b3805b855e016e6eb805b818e016e44b805b8c72016e276805b81a6016e02d807f879601fe390807f817e01fe433807f8066039a038c08700f9015e0f080578012015e02b8071815e01c60428071964601c658f8071843601c64828071964a01c61fa807194ca01c603f8071809e01c6038876a80ff002403fc05700ff021403fc21b00ff2c9403fcb2300ff078403fcb1f00ff241403fcb3300ff0dbc03fc58500ff02bc03fc3f500ff299403fc76b00ff1c4403fc3e900ff2cc403fc0d300ff020c59e40579666015e02b807f843601fe1b7807f964601fe592807f963e01fe02f807f920a01fe03f808f964e023e128808f967a023e532808f87ea023e3b5808f8e22023e0418b3080ff086c03fcb2500ff2c7c03fc05f00ff2c8c03fc3a700ff241403fc41700ff2994059405780ae01fe0f0807f802201fe58f807f920a01fe03f808f964e023e128808f81d6023e4038b3c80ff2c7c03fc90500ff015c03fc1e100ff01fc047c011011f2c8c047cab5011f1944047c20d011f0fd4047ca65011f013c04e405783c2015e03f8057963e015e02b808f9646023e593808f920a023e599808f93a2023e597808f938e023e36d808f84b2023e0f0808f881e023e0bb808f90b2023e54f808f94ca023e3c9808f8f22023e047803e80af2c7c02bc90500af2ccc02bc9c700af1b6c02bc1e100af01fc02bc25900af004402bc25100af03ac02bc6cf00af2cf402bcb2500af03d402bc12b00af192c02bcb2300af0e9c02bcb1d00af084c02bca6500ad03ae10d80ea81eb0d3c07ac0fd0c95014665c805180a203d611480f5872a126206ecb2701bb086c06ecb2501bb2c7c06eca65019100b60ed802c81a32c7c068c90501a3017c28b408f84b2023e12b808f967a023e04780dc80230344008c011165103ce205881881bb15243e740a99c8e02a60048e4880931484024cb810083131459440079666001e58f80079646001e065800781ba001e00380418ad60106454804189f201060668041801a01060248041826e010602080a9815203ce59880f388d612ba020c2590083076c020c1c100830764020c8f700830104079c2ff01e7033c079c8190f9d03760f080dc80d301a404f40a980d602a2078c55f01e30024078c25701e3086c042405980b203c659480f180062c7a077c05f01390166077805980b203c659880f188d603c659180f18ad603c61cc84ae81df2c8c065ca5f1675010e065804281d70024075c24b0539039e748832281cb11840c940e183aa03860ec80e188aa0272038c0e1164d016603880599652016610d805980e20166594805980b203960ec80e583de039603980e58ad6039607280e788aa039e07080e7964e039e125808481cb2ca4072c1e1052903860ea80e183b20272031c1d900c707bc031c07300c70154031407180062c7a031c06300e1020e0ec808383de020e039808383aa020e45c8083811e020e482898880b32c8c02ccb3b14bd012622a804980b20a52006cb1f001b0034024c05900930334024cb2900932e24024c36f0093020c024cb2500930964024cb2300930124070c3f501c32994070c6f101c318bc070c10301c308b40554083963e020e006808380b2020e5948083819a020e5c480839662020e0358083964a020e591808394ca020e02480538c5e014e30f808280932c8c024cb2500932994024c789009322ac024c25900930a7c024c5dd00931094024c6cf0093014c082400d819a00360068049964601265c4804980922c92066c0e1019b0394066cb29019b0334073c21b1649033607280cd8b0a033622a80cd80922c8a051c3a70151012645580498f1201261fa804986de012659d8049819a01261d3804994ca012604380498146012602480e78932039e3a580e78ff2039e3ea80e790260b8a072c003163d038614e80e180062c7a012c259004b1b3c012c24b004b111c01240cb847a0122041c087019500762c2801d97120a52007c0e5001f0784007cb3b001f0394007c56b001f003c00ecb31003b0fd4388400f94ca003e007801d81ce007659d801d81ca00762b5801d803a020e12880838b0a020e1f1808381a60fd2007c083001f0384007c379001f003c55a4039964a00e63c48039820a0fc2007c0e5001f0074007c00f0073039c01ccb3b00732ccc01cc56b007300e4075cb2501d71e24075ca8301d72a14075c08701d703ac077c25901df0414077c343115503ae54280eb810e03ae14c807c807315ac01cc3790073095c01cc03901d70a64075c0cf010d039e59e80e781ce03ae07280eb967603ae2b580eb810603ae1bc80eb81c203ae1fa80eb8e2203ae59880eb94ca03ae00780eb803a03ae59980eb956a) (q (ReplayFast.packedGroup 6 0x2994016c20d005b013c016c0ef005b0fa4016c0d3164d005e00b802d920a2c7a013c005004f0964013c257004f0944013c4df004f2c9c013c0970071005e0018017800a005e4e98017802e009e0658027804a009e59e80278abe009e55a802794be009e216802787ea009e0f080278cee009e59380278082009e367802789da0d4200bc005002f032c00bc6eb002f1ba400bcb1d002f009c00bc0171661009e45c802793a6009e013802d956a00b624480da804f241458f4025800a009606580258ad600964e980258196009601280278682009e23580278aa6009e598802780ce009e45c802786e6009e006802788aa009e58f8027920a009e55a8027960e2622006c003001b0014006c1e5001b21dc006c01d001b0964006c577001900961fa800b815a002a00dc0050037096400dc24b00371b3c00dc6850037102c006ca630a91002e597800b8016003659e800d8022003658f800d920a0036531800d80be0036328800d81a2003658e800d81b60036599800d8c6e00364e9800d964a0036246800d956a003602c800d801a006e037801b93a6006e532801b858e006e08f801b8236006e1a5801b80ea006e370801b8e3a006e182801b854e0ab2006c05f001b01a4053400b8196002e58f800b80be002e482800b8ca2002e006800b964e002e532800b818a002e0058b24801b0014006c14f14bd002e07880048013000c72440059652000e0018b1e80030784000c00900030004002c295000b1154002c3f5000b0014005cb25001703ac005cb270017001c005c00d00172cc4005c01b00170094005c00b01310096004802583c200960008025852a009622a8025800a0096592802581d600965938025800e00960068025828200961fa80258036009640f8025963e0096076802588ce00962ec80258f3200960c08025965e009602580259216192a00dcb3100372c7c00dc0090037078400dc2950037115400dc0b5003719b400dc099003701c400dc0c1003723dc0a5400d87ea0036388800d94be2c8a002c3f5000b0014006cb31001b1c44006ca5f164500160f08005801200160008005852a001622a8005800a00360a2800d964e0036003800d81360036051800b963e002e037800b808a002e02e800b82aa002e597800b80961622002c057000b0fd4002c009000b0784002c001000b0a54002c455000b0504002c711000b400c002cd4b000b32ac002cb1f000b1a7c002c4dd000b02c4002c4d1000b0214002cf75000b0044002cfeb000b2ccc002cb3d000b0abc002c033000b3a74002cb23000b29f4002ccab000b2c7c002c69f000b1374002c0b1000b0e9c002cdcf000b0964002c1e1000b02a4002ca65000b01c4002c0bd000b2c9c002ce11000b0c04002c0eb000b0aac002c025000b02e4002c02f000b379c002c8b5000b35c4002c1ef000b03a40d4400180ae00067ba800183c2000600480018152000600880019fd6000610d800186de00065918001964a000658f80019956000680180018d3e000600080058532001612c800587ea001653280058e22001659880059d9e0016002800b967a002e157800b81ba002e028800b8602002e005800d9c22003604d800d8ec60036113800d806e014a005cb2500172c8c005ca630017373c005cd4b001732ac005cb1f00171a7c005c4dd001702c4005c2ab0017379c005cb3300170964005ca65001729f4005c8b5001702ec005c03b1af9001602b800586de00160088005801200160f08005843600165928005963e0016000800587ea001638880059d9e0016598800596460016531800594ca001614c800584b2001665580058d3e001626e80058162001680180059bce00166e780059eea001605480059fd60016128800589a6001659380059c1e001606e80058126001600680058f1200160cd8005860200166be80058e0a0016002800b88ce002e0ab800b805a002e055800b83b2006a002cfc7000b2ccc002cd4b000b0df4002c639000b02ec3bd40018436000659280019646000658f8001874e000665580018d3e000626e8001816200061b78001a00600066f380019b9e000602b80019eea00060f08001801200060548001802200067f580019a9600061fa800194ca000653180018e22000605e8001966200067678001860200060388001964e00067088001855600060008005808200162c28005967a0016157800584b200163678005804a001645a800583de001607480ba800309f4000cb2300032c7c000c21b00032c94000c3a700032994000c05700032ccc000c36f00030fd4000c71100032cc4000c07100032c9c000c69f000332ac000c0bd00030c04000cecf0003298c000c4dd000302c4000cde70003373c000cf7500030784000c01100033fac000c07d00030004002c03d000b2aac002caa1000b0014005c07b00170814005c43f0017184c005c32700171e34005c7bf001703e4005c15900170684005c00b004f0c14013c0ed004f034c013c341004f2cf4013c035004f045c013c8b10111002e048800b8116002e035800b80f2002a002cb2f000b01c4002cb27000b0aac002ce11000b400c002c1e1000b02a4002cd4b000b07bc002c06d000b010c002c0d9000b0014013c0a1004f01bc013c02700b702d402dcd7d00b72c7402dc1d100b702ec02dc06100b7031c02dc18700b7) (ReplayFast.packedGroup 6 0x36655800d87ea003600b800d9eea0036003800da0060036531800d964a00366f3800d94fa003634e800d8d3e00361a7800d808e003637f800d831e003669e800d860200366b8800d8e5e0036017800d875200361b3800d9bb6003606f800d8db2003606a800d90e60036006800f82b6003e157800f804e003a006cb25001b2c7c006c029001b0b1c006c613001b1c5c0b5400380060036002800d94be003659d800d802a0036593800d96660036009800d800e00360f2800d94ca00362b5800d803a0036000800d808200362c2800d964a0036006801b8036008612c80218a32008638c824e802b0054010c0070043297c010cb3b00430084011c0050047000c011c1e5004715ac00e4021800a008658f802196660086009802194be008659d802194ca0086008802188aa008601080239662008e2b5802380e2008e246802393a60002010ca5f00430fd400bc005002f2cec00bc46b002f15ac3844015800a0056009801594be0056532801594c600561fa8015964a005653e8015902600563c480158bba005600b801588aa005658f8015802a00863098021807e008659880218a4a00ca00bcb25002f004c00bcb33002f001c00bca5f002f2cec00bca65002f298c00bc0170043032458f4017800a005e0018017964a005e409801794fa005e0f280178ad6005e00080178082005e2bb8017816e1042009c00500272cf4009c013002f095c00bcb25002f094400bcb27002f1e2400bc259002f297c00bcb3b002f157c00bca65002f0fd400bc001002f05b400bc711002f2cc400bc021002f005c011c08700470414011c3431155005e592801783b2008a009c0050027000c009ca5f00272cec009cb3d0027157c009c00700270794009c3f500271614009c013002f1c4400bcb31002f001400bcb3d002f297c00bcb3b002f157c00bc001002f115400bc007002f079400bc3f5002f009400bc4ed002f034c00bc0e3002f0f2c00bc0d7002f02fc00bc0171639009622a8025800e009659380258e4e0202009c00300270014009cb3b0027157c009c58500271154009c0cd002702545934007800a001e0098007964e001e52f80079676001e2b58007800e0096592802583c203aa003c007004b297c012c013004b0fd4012ca65004b298c012c005004b2cec012c011004b15ac012c001004b2ccc012c9d3004b2c9c012c711004b2cc4012c1e1004b03ac012c02d004b2c7c012c00f004b2cf4012c6ed004b1f94012c44d004b0d3c012c435004b1524012c64702d1003e002800f964e003e59d800f8ad6003e000800f801e00960a7802581a6009618280258a2a0092016cb33005b1f94016c005005b0964016c251005b1b3c079402580060096002802583c2009659380258ad600960008025810a00962c28025853200960b2802582ea00960b9802582220096083802587ca00962c68025874e0096179802585ea00965978025814a0096037802583660096061803080272ccc009c013004b0014012ca5f004b2cec012c011004b15ac012c001004b274c012ca65004b0fd4012c711004b2cc4012c025005b1154016c071005b1fb4016c0cf156900960018025800a009652f8025967600962b58025964a00960f0801c80270014009ca5f00272cec009c56b00270004009ca650027004c012c3f5004b1c44012cb31004b0084011c0050047000c011c1e10047008c012c01d004b2c7c012c8ab004b1c5413c402188aa00561d380708027000c009c0050027297c009cb3b002715ac009c00100270fd4009c71100272cc4009c05900270154009c06d00272c94009c0e100271e24009c013002b0d2c00ac6ed002b2cf400ac513002b00842c24013800a004e00480139b9e004e00380139afa004e049801389b6004e058801380b2004e5928013808e004e33e80139bbe004e00f80139bce004e37f801387ae004e387801394be004e59d80138022004e00580138ad6004e00080138d3a004e69e801387ea004e38880139662004e036801381c2004e532801383de004e06c801380c6004e42280139d9e004e7ba801394c6004e399801395a6004e0268013967a004e0cd801388c2004e23380138c02004e59980139f8e004e00a80138c72004e1be80138ef6004e4e9801380ee004e59780139ae2004e0b880138752004e00980259bb600961e480258db20096017802587aa009606a802586ce0096439802581be0096012802d9c1e0a5a003c007005900ce59e803380b200ce02a803388b600ce569803388260c62016c005005b297c016cb3b005b0fd4016cb27005b00b4019c55f0067053c019c251006713b4019c499006706f401a402d800a00b652f802d966600b6019802d967a00b60168037967600de1fa80378c1600de0468037806e00e60ce8000806f05bc1a54035800600d614c813680670014019ca5f006715ac59d402d94be00b63d0802d967600b6002802d805a00ce1a580338dd20002016c56b000900ae0088fea804b000c012c0490009005e07280178252031a005c0050017032c005c00b002f15ac000400b9666002e065800b802e002e0f2800b8056002e1fa800a802f000c00bc005002f009400bcb3d002f005c016cb25005b095c016c0cb005b157c016c9d3005b0074016c0af005b2c7c016c36f005b2414016cab5005b1944016c3f5005b))) (q (ReplayFast.packedGroup 2 0xe0758003800a000e01580038012000e53280038026000e599800394be000e59d80038022000e00580038ad6000e000800393a6000e001800d963e0036246800d817a003626d800d8162003622a800d9b9e003600f800d802a0036708800d964e0036155800d9afa003600c800d9bbe0036398800d8e1e) (q (ReplayFast.packedGroup 1 0x297c000cb3b0003001c000cb330003000c000c77500030014000c56b0001000e002800394be000e00a80039676000e2b58003964e000e003800383ca) (ReplayFast.packedGroup 0 0xb230003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10220000000000000110000000010000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10220000000000000110000000010000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10220000000000000110000000010000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 148, 184, 188, 245, 249, 256] 0x10220000000000000110000000010000000010002000000001010220001000000 hsat ?_ (by rfl)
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
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
