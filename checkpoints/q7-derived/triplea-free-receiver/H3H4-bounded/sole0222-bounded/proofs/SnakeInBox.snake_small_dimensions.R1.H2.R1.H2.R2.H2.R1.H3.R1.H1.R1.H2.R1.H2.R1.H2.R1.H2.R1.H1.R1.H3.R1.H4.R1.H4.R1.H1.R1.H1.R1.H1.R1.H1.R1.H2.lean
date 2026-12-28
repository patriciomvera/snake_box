import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19a32462845)) (.fork (leaf 0xd219c31827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e434859) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622bc5588f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e234464851)) (.fork (leaf 0xfe1c43784f) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1ca2d452885) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x18a29444885) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d87d)) (.fork (leaf 0x1c230450899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1f23a43c869)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c236464899)) (.fork (leaf 0x1ea1f43a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc3)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc58871)) (.fork (leaf 0x1962ac4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1131c7)) (.fork (leaf 0xe21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xa213424845)) (.fork (leaf 0x1822c454891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x129822))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1d22a4538a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19226444887) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb7d68236)) (leaf 0x1fa3045e8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x15a29451885) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x9211404805)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc357f2fc)) (leaf 0x1822f450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023e4748d9)) (.fork (leaf 0x13225c4a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237450861)) (.fork (leaf 0xfe1f43d85b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x15229c14827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18ff182b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ba35469895)) (.fork (leaf 0xe21bc36869) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x16e2a453827) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12e23c43883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a87d)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1d232454889)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc057923a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17626c4581b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10817b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1aa34c2a853)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b235c64899)) (.fork (leaf 0xfa1e43a855) (leaf 0x12a824))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x42004)) (.fork (leaf 0x1622a452829) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c888)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1c43786b) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x12622c42883) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc788ef)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xf21dc3a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xda19431825) (leaf 0xc6d8630a)) (leaf 0x400608be1782c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 6 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa33462885)) (.fork (leaf 0xee19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc74879)) (.fork (leaf 0x16e25c43817) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc21741081d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1b634c49853)) (.fork (leaf 0x10416f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15229c51827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3105208c11021441004) (leaf 0x134838))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11a884)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd618c2582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x19231444885)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f236464899)) (.fork (leaf 0x108175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422805) (leaf 0xf3)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x19a2b446885) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xbe57523a)) (leaf 0x1822fc5e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1d2364688c9)) (.fork (leaf 0xf21c434849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf21a42c849)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea854e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1922a444885) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb956b2d4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2a452885) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1e23a454869)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1a2334648c5)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3846e8db)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x9a11406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a25449885) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219431845) (leaf 0xc4581300)) (leaf 0x20230458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1ae32463847)) (.fork (leaf 0x1d21e434867) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1b22844c895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfa1d41e835)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21b434851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16e29c51827) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e25c47887) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb6d662ca)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1822f4588ad)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21dc2b837) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x109145) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762ac5182b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c4b893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11e88c)) (leaf 0x2023045f841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1181fb)) (.fork (leaf 0x1be2844f88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d43685d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ca38c32863)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x5b036)) (.fork (leaf 0x1d22c454829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbbd702de)) (leaf 0x1fe3045f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1c437867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14621441803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb0559232)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b859) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x400608be1782e0580a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ca32462885)) (.fork (leaf 0xde19c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ae2644b817) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x116a2b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1b635c69853)) (.fork (leaf 0x1de1fc3886f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x10f1a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb355f2bc)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1d63346584b)) (.fork (leaf 0xf61ac3184b) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c629c528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225444885)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23846c859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6604c)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b474871)) (.fork (leaf 0x19a23445885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11d80a)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1d2324638c5)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3605009912c25044018) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc216428849)) (leaf 0x1e230458891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1576a754c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19226444885) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb85692d0)) (leaf 0x1fa3045e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1da1c43682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3745e87d)) (.fork (leaf 0x16a29451885) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23c474869)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec5e8bb)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x3a05406805)) (.fork (leaf 0x1622b45582d) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x13225449885) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xc3d802fe)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [96, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 108] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422644b889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x20238450861)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1da2b43682d)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc34851) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x18e23c43883) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb5d642c6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x2023f46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1622b4548a5)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x103145) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1d62b45582b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a625449883) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc157b2f4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [22, 54, 86, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x14227c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1fa1f43d875) (leaf 0x130830))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b634c2d853)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21d432835) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x4e01c)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x13623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xbb56f238)) (leaf 0x1822fc5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1ca2a452885) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1161e9)) (.fork (leaf 0x11621441803) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x119802)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f21e43b875) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12223c0880f)) (.fork (leaf 0x1da2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16e2644b893) (leaf 0x13b846))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc7d8830e)) (leaf 0x400608be1782e058040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 6 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x19a31442845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xccd92242))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d474879)) (.fork (leaf 0x114197) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c50861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1c228430821)) (.fork (leaf 0x17e2bc5388f) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ba354698c5)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1c43686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c62ac538a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x19a31446885)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1e43b857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7f07e)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422444788d) (leaf 0x11e635468))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbf57723a)) (leaf 0x1822fc5e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1d21e438869) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17626c4981b) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718a5)) (.fork (leaf 0x102a03) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc21742884d)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2023e4788c1)) (.fork (leaf 0x1622a452889) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1922a44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xba56d2d8)) (leaf 0x1822fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15a2a452825) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f23a464869)) (.fork (leaf 0x12621c42883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1fa3b46e8cd)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x106a0b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xd212414809)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2644a885) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xc5d84306)) (leaf 0x400608bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe218428849) (leaf 0x820fc1e83b)) (.fork (leaf 0x1822c456891) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1b235c69897)) (.fork (leaf 0x1e21c436851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13222443885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11b886)) (leaf 0x1fa2f45d83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1c43684d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x15229451885) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f23a472869)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10a20c02803)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xc257d23c)) (leaf 0x1822f458841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3182b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1de39c718c7)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1d638c35863)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x60040)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23bc74871)) (.fork (leaf 0x15626c4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b452885) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63bc758e3)) (.fork (leaf 0x113183) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f21e43a869) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3a06c0a813)) (.fork (leaf 0x1da2b45282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1161f7)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc958b240)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1aa32462885)) (.fork (leaf 0xee1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6785f)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1c43782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3105209411822042804) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1d63346588b)) (.fork (leaf 0xde1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1822844c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fe3bc3f86f)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23846c899)) (.fork (leaf 0xea1942a835) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422805) (leaf 0x64048)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x15a23445885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbdd742e6)) (leaf 0x37c3f85f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1151c7)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231c24847)) (leaf 0x1e2304588a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1be35c69897)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15226444885) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb8569236)) (leaf 0x1fa3045e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1c43684d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x15a29451825) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1822fc5e8bb)) (leaf 0x1ee2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11221404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc3d8023c)) (leaf 0x2023045e841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x19e32463847)) (.fork (leaf 0xe21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644b895) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c234450861)) (.fork (leaf 0xfe1f43d83b) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc36851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1ce2a453827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e23c43883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xb55632c4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1f23c4748e5)) (.fork (leaf 0xfe1dc3783f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1c236450899)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x102145) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a626c4a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc0d7a2f2)) (leaf 0x1822fc58841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21a424829) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ae34c2b853)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1e43a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x4c018)) (.fork (leaf 0x1d22a452829) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3c4778af)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xbad6e238)) (leaf 0x1fe3045f8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1a233464891)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2a452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1101e9)) (.fork (leaf 0x14622c42883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3846e85d)) (.fork (leaf 0xf21dc3a859) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea19431845) (leaf 0xc758730c)) (leaf 0x400608be1782e050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ca33462885)) (.fork (leaf 0xce18c23827) (leaf 0x121892))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23d4748d9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1c237c6c861)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18228420821)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x10616f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb3d60234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004804) (leaf 0x1da344668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3ec768bd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x15a29446885)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f236464859)) (.fork (leaf 0xfe1e43b867) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x7c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e234458871)) (.fork (leaf 0x19e23c4580f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xbed7623a)) (leaf 0x1822fc5e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [16, 32, 80, 96] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [2, 8, 12, 20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 118, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434829) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d81b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x10117b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x19a32c2684b)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23846c8d7)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x2023f4708c1)) (.fork (leaf 0x1d22a453829) (leaf 0x15aeae55a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15226448889) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1942682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1f23a4648a9)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1f23a46c8c9)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x105177) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x19216424809) (leaf 0x11e21c07807)) (.fork (leaf 0x17a2b45582d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2644a885) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc4d82302)) (leaf 0x20230450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ce32463887)) (.fork (leaf 0xd219c24829) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1b22844c889) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d639c71863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e21c436869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x18e29c47887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fa3b45e8ad)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12c828))) (.fork (.fork (leaf 0x10c145) (leaf 0x1201c02803)) (.fork (leaf 0x1762ac4582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x139842))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc1d7c23c)) (leaf 0x1822f4588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 5 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19e3346584b)) (.fork (leaf 0xf61b435863) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ce38c33863)) (leaf 0x16e2cc51893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5d03a)) (.fork (leaf 0x1d22a444829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xbc571238)) (leaf 0x1fe3045f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1c234466851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3043085109211421841802) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xf21d434859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2944682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1141f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x120890)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x19231442845)) (.fork (leaf 0xde19c31827) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x820f41081d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1ae34c49853)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c658ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a804)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x19a32c4584b)) (.fork (leaf 0xf61ac3182b) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3ec7a8bd)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x15229444885)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1c23644c859)) (.fork (leaf 0x102175) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x73)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a4688b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11d88a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [125, 122, 94] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d2364648c5)) (.fork (leaf 0xd219424829) (leaf 0xd259d244))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe21a428849)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1622a453829) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13222442809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43284d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x2023f4608bd)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a09406805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3e47b877)) (.fork (leaf 0x16a2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc458123c)) (leaf 0x1822c450841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1ae32463887)) (.fork (leaf 0xf21a433829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c897) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1e2304588af) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e21c437851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x16e29c51887) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14e25c47887) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb65652c8)) (leaf 0x1fa3045e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1c436865) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1e23a4588a9)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1e43b867) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x107145) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x11e80c)) (leaf 0x1822fc50841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 6 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a424829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1d239c718c7)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1f23643c859)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x54028)) (.fork (leaf 0x1622a444829) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x15623c4688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xbbd70238)) (leaf 0x1fe3045f8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2384688cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b452885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14624c42883) (leaf 0x10c611420))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fa3746685d)) (.fork (leaf 0xf21dc34859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b44682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225c49817) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422644b895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237468861)) (.fork (leaf 0xfe1f43d86b) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1c628c31823)) (.fork (leaf 0x1de2bc5388f) (leaf 0x158900))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a16f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12e23c44887) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb45612c0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b23244c889)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1e43b837) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1762b45588b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a22844888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbfd7823a)) (leaf 0x1822fc588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x104a07) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe21b42884d)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1e43a865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11c808)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c2344668c9)) (.fork (leaf 0x1da1f43682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2a452885) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a454869)) (.fork (leaf 0x14621c42883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023e4788e9)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x10c177) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e22c0780b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225442815) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda19431845) (leaf 0xc6585308)) (leaf 0x400608be1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214424811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e21c434851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622a4538a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x15226444887) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb7567236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1c43682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3d45e8b5)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0xf35df258))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5209404805)) (.fork (leaf 0x1622b4558a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 2 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1b63346588b)) (.fork (leaf 0xf61bc35863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844c891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1de39c718a7)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf21d434865)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x43)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc688b1)) (.fork (leaf 0x19626c4788b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5d83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2384688c9)) (.fork (leaf 0x1de1c437867) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15a29442825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x115183) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43a859) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x6a0cc0a813)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1181f7)) (.fork (leaf 0x13225c43817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xc9d8c240)) (leaf 0x19a32462885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca60608ab4864f314c193cc8d064f2f5c193c0c3156900561908015802a322a190cc7d06430b9463f4015802a0c866358c7a861f31146274029861a00a60148c28861b0c34187c31b18250c36186830f85c6300a186c2df061b0c345f940158316005216fc18b05bf0b7c5f0418b83160c3e1708bcc8317062c187c01d061f0c2c187cbb7061f2ee4187cbaf061f2ec4187cba1061f2e34187cb87061f2b8c5c44015802a0c3e16f830f861a0c3e014830f86360c3e171830f98d20c3e622830f989e0c3e633830f98a60c3e5f0830f97e60c3e601830f98260c3e614830f987e0c3e611830f984a0c3e60c830f98220c3e600830f97e20c3e5ef830f97ae0c3e0628ab4805300a4187c31b182900a6014830f85c63012014c30d005300a45fa430d85be0c361938be485bf0b7c186c2e1179d0b7e0c582df86422ef20c5c01d03170c3c5d1401d9736007616f8b9c802b005400ecc4518a1005600a801d864e0076014801d86360076171801d85c20076187801d98820076621801d985e0076618801d831600765e7801d97ca00765fa801d980a007660a801d984e0076614801d98360076609801d980600765f9801d97c200765e6801d803a0c365d1830d976e0c365d8830d8c222aca00ecb9b003b00745ce418b8642062e187818b9776062e5de818b9762062e5d1818b83162e7200ac30d002b0c6c00ac2e3002b00a400ac327002b0b8400ac321002b0c3c00ac30b002b30ac00acc2d002b306400acc15002b301400acbf5002b2f8c00acbe5002b2f5c00acbcf002b2eec00acbbd002b2ebc00acba5002b0054194cb8717190c9e170832786522f42170cbc505c30b845e3430d86360c361868c168637302418dc00318150c36171830d861a301a171cbf905c70b8c5fd430d80520c361868bf680530cb4014c32900532f9c014cbe900532f5c014cbd100532f14014c029178d0c36186831b865a2faa186c31b061b0c345ea431b864e0c6e18d8bc2864f0cac193c32717590cae197832b86562e62197cf1f065f3c745c2432d861a0cb61948bd2861b0c6c186c30d17810c6e193831b86362eaa193c32b064f0c9c5cb432b9e3a0cae78d8b8286530c34194c321177d0c3618d830d861a2ea218dc32706370c6c5ca43279e360c9e78c8b8086430c34190c30f174d0c3618d830d861a2e4a18dcf1906373c5c5bf430f861a0c3e1858b90861b3c5c186cf1516f90c2e78a830b9e262dea184cee906132b1c773400b80163792183c00b1bc50c160058de08607002c6ef43019bba002e55f8dda80130024005cb3d00150bee00482fb9676002a003c009000f2ce40054005800a001e59a800685ef001417bcb33000d0bce00282f39662001a175c00905d72c3c0054003800a000e580800680030004001cafb00050ba600082e995f2000a172c00105cb2bdc00142e380020b8e57a800285c30004170caef00050b7e00082df95d6000a16ecac905bb2b0456c42d7958e0b5e55f8ad685ab2b0416acac915a90b4e55f82d3958e2b4a168c98700150b364c1800a859725fc00542c592f2002a15fc97700150af64a2800a8577250400542b5927e002a158c93d00150aae49b800a854324d4005429f9256002a14ec92900150a6e492800a8533247c005429791be001a149c8db000d0a4646a80068503234c003427b91a2001a13ac8a7000d09ce452800684db22840034269913e001a133c89d000d098644c800684bb225400342579122001a11ec88f000d08e644680068453222c0034227800e089e4438004842f001c10bc8850009084e003821391060012107c8650005082e4308002840b217c00141e38cae002a0f0c6510015077e325800a83bb192400541db8c8a002a0ecc5e3000d07562ee8006837f176c00341bd8bae001a0ddc5d5000d06e62e88006836f170400141b58b76000a0cfc59b0005066e2cc80028333165c001418f8b2a000a0c6c5910005062e2c78002831311240044185888e00220bec445001105ee221800882eb10fc004416b887a00220b2c43b0011058e21c800882bf1024004415b880e00220a9c4050011053e2018008828b1004004413787fa0022094c3fb001104961fb800882170fd4004410987e20022083c3ef001104161f6800882070fac004410187d2002207fc3e5001103f600480fd87c6002a07dc00901f70f8400540f9801203e61ef800a81ef002407bc3dd001503a600480e987b6002a073c00901cf0f6400540e586ea0012071c371000903861b7800481bf0db400240dd86d2001205fc34d000902d61a5800481630d2400240a7868a0012050c3430009024619f8004811f0cec002408d86720012045c335000902261998004810f0cc40024085800a0216197800681070014041c32d000d020600280818656001a03fc00500ff0ca4003407d800a01f6193800680f70c14000407986060002036c1bd0001019e0dd800080c306e4000405f836e000202ec1b50001016e084800880b3041c0044057820a0022028c1030011013e0808008809703fc004404781fa0022020c0fb001100f607c8008807303a4000403781ce000201ac0dd000100ce048800480630224002402f810a0012016c07f000100ae02f80008053016c000402580b2000200fc0570001007601a8000803300c40004011805a0002006c02b0001) (ReplayFast.packedGroup 6 0x168603a80ce8b3f22c42cfc8bb05a9141646685048b3b2af42cec0f10b3b096c153459b9552166e4ce8a668b33093c2ccc1190401165e0a08597828e2b3a2cac7930b271eac3f944db89b6164e4fa8ab88b232ad42c8c07101a10be617c8ac48b1f055c16b458b956a162e037858b8706033a2b3cacd0acf27d42b3c54d0acd148e51385238a462b322c2c5ad0d7d136e26d8aca81b3036455a45818c4e2aca2bec87d1589087e10f8ab88af7141c2bdcb3f0a0915e62828aca8aef199c55b45738236069a2b8c71f0ae31c8c2b8cab70adf046c0d3456d956e15b6095856d825e15b6558856b8b461af22b3c7b315150c4e56283138626159615b82f88abf2b342afc27d0abf133c1ec455d834e15760d8855d809615760b582d68ab7033c55a455388c2069a2a7cacd0a9f28942a7c7ab0a9f2a5c54542ed85da2b0a125c24b0a9f09dc159454d935e15364d682dc843b087455c453f936a14fe4db82dc87ff1a1c1ff453d957a14f6557853d8e3e1fb20b4cab702d310ac0b445398ffe160a298c315094114be22f84a08a5b05a455b452b89ca12a2088c1110a57049c27244019572100620087728437086c55c45178a2e39b228ac5151d7514a628b8e6e8a4f145c738451d8a2a3af228bce690a2f0bdc73545159d6e145617d8eb88a0312640b6448d891a3a0227fc48d1d0513f62468e8489f30ee427cc55b094913d674884f5873e3a4a276ced709db121476c44eb8e4605c21bdc37b06790fe600383f889d3039416944e588f2139623882d689c71eac3fa422384462ae2270c2f309c312c419e44dd896607da26bcacd09af158426bc44909af11e416b44c9862e0f3a178c2f11585131e3ca84c78f4e1fd2262c7b30fe9130e56684c38122130e050856482ab1a440aac155157113060c084c188aa06a225dc1b1097708cc10044ad91d212b647782d4894f070c100448d9cfa12360028e7e89172adc245c5a30917197436244898c821fb223fc27d0565119e0b1846782f606ba231c16508c706140d744498ac211260ba8564888f070c223c24f040511163d284458f4211160fe81c2888723c4220c9a714cd10fe55b843f822210fe09d8170887b2a24566443b813a10ee2f5843b819e10e60378ab0886f0c741e5443580d210d60318ace8843001c210c997084110c65668431950a10c61498a8a807b2adc01ec167007b05a401ec03d084f056c16b4421901624c2202c4290809106e18e841b8942106e1e5841b8a7e106e5338419935210662318ac4881b05ac206c17b0951102e0798ab4881312a4204cb2f0945101e47c82d4880b0c74251440385aa100e39584038bea1dc2200c3d707ff1a3c16e43fd959a0ff653883fd920e2a221fdca2315110fde13883f785160cd21fac45f09410fce2c58ab087e310ac1f8c42d07e32adc1f7c5ad0d790fb625983ed897229ba1f5c381079d04ce09981a687d306bc1f3c17907cf060416b43e5818a0f9611681b087c72ad41f1c8f307c723c41f1c0d307c301d456243df8ace2b321eec35b07bb0d54169404995660126021804980920f7655883db8bd618721ecc56515990f5e55c83d78d0e0f5e394877287a72af41e9c3370fd903d607880f581ea0ede3f68abc876303c455e43ab9e223c82000c0011c950e9e0008e48874b000472343a380023912187c30f1a650e6e1878d3087330c3c697438f861e34b21c5c30f1a550dfe1878d28802b00546604327864e32b21bac32719550dce1938ca886e30c9c653436f864e3292190c32119110db61908c8686d70c8464243698642320a1b2c321190100a60148c78861b0c3463042df85be30e21aec2df186d0cb61968c1e86b30cb460e431b8636303a1a9c31b18190b8e1718bfe86a30b8c5fe418b83162fba194c32917b90d3e1948bda85c30b845e5434d85c22f2200ec01d17410d2e00e8b9e86170c2c5c7434986162e321a3cf1316f10d16560881e86872b042bd4341958e13a2167cabf059d0cfe558833f80420cfe56d80228677124c19dc55107a90ce6566833987260ce62b283398ac60ce6050833989260f5219bc64315650cd63fa8abc804f009c558422184422ae20b8c171156d0cce04e833381320cce30e83338b4a2ac2198c3cb066302441e7432f8d120cbe34982dc865711dc195c47f05ad000672080018002390a187cd25061f0ba46934029861a00a6632802980520c3a186c2df061b0c341954029861a00a60148c3e85bf0cb416fc2df18410c3616f830d861a3092196cc19065b306c04ecab5013b0274196cab1065b17bc559432b98760cae6228c4c85bf0b7c195c31b18210b7e16f832b85c6300216fc18b05bf0b7c5f8418b8652062e0c58bde86532f5c194cbd900ef01dc55a4015864e005600a8cae864f3284193c2eb1945005600a832780520c9e1868327993a0c9e6478327988a0c9e1938329989e0ca661e8329987e0ca6618832998460ca660d83298c1e2aca193c321064f0054193c18b064f0b7c193c2e3064f0c34193c31b064f3274193cc45064f327c193cc89064f31ac193cc79064f318c193c32706532f7c194cbf106530ca4195cc0106573044612432983160ca616f832985c60ca618d8329991a0ca6631832998ca0ca66298329989a0ca661d8329864e0ca65ef832997e20ca6600832998220ca661083299832)) (q (ReplayFast.packedGroup 6 0x1efe6c48d8a8f7b36246c6425584aa36ba3ddc2551b611b7e36f8dbc8f731b7c6df46dd8dba398a36dc6db1d151b6636c8eb28daf1b5c76146d58daa3b2a3dacd351a791eb669a8d3e8f5336246c747a59b1236423cecd891b251e6612a8db28f2309546da478f84aa36da3c6c6df1b811e2e36f8dc28f131b7473247878dba399a3c2c6db1d191e0636d8e8e8eff1b6475a477d8dae3b123bdc6d51d991de669a8d408eef1b7c6e246d38da63c02014c029197d1b463688eee8d0b1a1477a4015802a33623b8c71f09410fbe1f78ab68edf105c3b7c14902dd1dae4d183e08ed3043c3b4c12305ad13462688aca8ecf05fc3b3c06503611d8e03b876380ea1d8e0378763958a1d8e55887638ffe1d8e47888508ec3267c3b0c99b0ec30f840d4475f933e1d7e4cd875f87c2069a3aec8050ebb2664498474780ea1d1e23681a68e8316ec121473f8cde1cfe333873f95621cfe03781328e77027c0fe472d8cde2ac2283c50715951c3e340870f8cca0b72386cab70e1b1afc386c1db0d791c2e4668ab28e131c8c35e45d7956a175e03b85d78b92175a383c12115611c162d18ab08c4f2acc313cab70c4f1afc313c7650c4d1c0e15a870383c20b72380cab70e03059c380c12300791bd613882ae8de7266c562443781e210da377cacd0a25137626e86ef808e07f2376c56b156d1bae04b82d2884319d421046e783961b9a374c12b15611b9e08981fe8b0f161c558427f84fe1b9e3e08ab88dcb2b2c372c4330a051b8e55c86e385ba1b8e1ff86e38e761dca336c66d0dc7199c0fb46e191e21b8654a8a6a87632ad41d8c0b30763025c06843498b460d262d38349956e0d2608c816686532aa41d8432795860c9e55a83278bc60c9e03a832795620c9e56283278ffe0c9e2d2883286430ffc3b9430b8b822b32170cc451895005600a8029864e00a601482e185be0b8619682e186360b8617182e183160b8619482e185c20c2e00e830b976a0c2e5d8830b86160c8655b832186420d265588349808a2eba190c02906430b7c190c32d06430c6c190c2e30643062c190c32906430b84190c01d06432ed4190cbb106432acc190c5a7175d0c2e014830b85be0c2e196830b86360c2e171830b83160c2e194830b85c20c2e00e830b976a0c2e5d8830b975e0c2e2d78ab2805300a4185c30d06173114625402980520c2e64d830b86da0c2e6358c76803b0074185c30b06430d1c190cb7706432dd4190c34906432e1c190cadd171100a6190802998d600a212acdab04ab09546d646df8dbe1b8655e86e19b761b8613c8db88dbf36ec36fc5ab1b711b7672f86dd85e6398236dcab50db73a2436dc3851d0d1b6675786d9800e3ac236bcec10daf10b475f46d59d8e1b560048ec88da73bfc369c5231df91b4677586d195961b4625c8eec8d0b3bc4342cef30d0b1a1426dc4db15991a163428aca8d9f0e0c367c38514d51b3616b86cd89ca1b3620984a28d97072c0fc46c98bca0b52067c4e507bd022e55a808b81a6022e067808b95fa022e1e5808b879e022e198808b81161b2607182d28d6b053435ac143159d1ab66f386ad900237a2354cdf50d5337dc354c81d0d53204c568407f956a01fe042807f810601fe03f86a984a218aa34dc5b70a5915de2bb83f08d2f1dc455c469585a61a56058850c8d2712640d54691800a0b52344c27505a9075e39681d783ae2ae2342cef10d0b13447794683822a1a0e09884e48c632ad4318cac50c63034c318c0d50c6301dc318cae50c6119fe7848f0a8b731c9c2dc466384f60b52310c03305a504f63108ab2827304f409cc139159d05463318aca827f04fc0a8c15105ad15f618c857c8cf7025c33dc0d50cf700cc0fc4673823206ba331c4b30a05197e095865f80de06c232ccc2f0cb3180c6184657894a195e09484a08cab330c32ac6911989194e3468ad08b97172c0d7463580ea18d2216c42d1595194657280d28c9f2b14327c8550c9f2da4429464d86ee19361be82d28b07160c558464b959a192e26d86468c930b8419445e3956a178e03785e28c8f2a2c566464586c20f2a31dc1c30b3118e608c81fe8c6f379c31bc80d1bd118d6562863580ee18d6037863190ae18be3ff8ab08c5b070c100462b956a18ae2dd862b85a618ae04b80d48bbf0e0c2efc3850bbf2d7c53845db8bbe176a053c0a7043d187e0e6861f8166091a30dc8f50c3723ac2f946118b7618461698611839a08fa306c19d0949182e04b860b813e17022ffcab50bff156c2ffc0d30bff027c2dd45f38bea17ce30082d48bdf148416945e980ee17a603a85da8bc702642ad45e188be06aa2efcac50bbf2d3442d45dd959a177654385dd96c22a322edc855158917665438acc8baf156c2eac0991561174e30f8ab28b570a2c2d545d1956e174633485d18b521af22e7c4a50b9f12842e7c1750b9f04a416b45cd897217362598a6c8b972b9c0d545c38f66170e0e18ab88b830e342e0c39305a516fe3b98ab88b7b01bc2dec115034d03ce3fa80f38ff203ce07982b287e310a41f8c3f115850cde19b85bd870603522ddc0b30b7702ec16945b9957216e63d387728b6f05242dbc13b05ad16d655e85b5866e1fca2d9c1c303fd16c641c85b190862b42024c61d009301242d8c5b115850a561c1855a850b0a1414ac2950b672af42d5c7b51571) (ReplayFast.packedGroup 6 0x2b3c1d0cab107430e842eec6810bbb15342ee47c38b4a1ce23dfc09d0f7f011409e47bd956e1ef627587bd95da05ba3ddc0770fbd011602287bb8fc62ac20ecc1d905a91e6604a879981360b4a3aec0830ebb02043aecacb0ebb0f7437ac4d90a0d1bb62e086d787ba0f42368ca550da329443ea468586ce2b2a2bfc40d0aff11440d745279566149e2d685d28a3b2adc28ec6750dd9145e6f58df8860737ac6fe425584aa0c0a180c255060114566ae86d689df3574368434b869635221b8cce119f50d366708d00865b32dc664431b996e333a171c31b06590b8617182e18afe0b8629382e1869a0b8628e82e18a2e0b8628a82e189de0b86170837086d325543ae42e185c20da20c5c6f51579007600e818a86bb00741ae42df803a0b7a324c01d0f310b8e00e82e28aff00743424527803a19221a6c01d0699147600e85268a2f007428e4515803a145a277c01d0a290dc600e837086d300741b442e1803a0b821d4c90510450c36482857e85470a8c27742db85460b6a16cc3a905b1014e1d4805285bf0b7c186479985be31721aec35d0f31062e0c58c588f33062c62f42e183160b82369c6d31e090c2676f8308891b3b743cc4399891a3b521c7c399071d1ee61cc8e9a800338b400047919c5a1e423dace2b0f211eb67038e188f17381c70d400b801637ca3bcc78b1be50dfe3bc837e8f031de43c047778eee1e023d4cd551ad90c3e685830e802b0054679436d802a33c2186c30d06d9062e0c58c488f4b3c1c7854347970e0d1a27ecb8709f90e6e1cd8ed2871f0e3c74e479d871e3a5a1c5c38b1d29062e0c58c3485bf062c16f46d39df61b4a184cee506111e667718308891b3a9c24643999cae0e62000ce3f00011e4671e8000874f38ec1d3478f9c720e9a1d2ce3707491e3671a83a4874738cc1d1400b9bb2002a3c5cdd700150c1e6ea83068f13374c18343059ba20c123c3cdcf06090c0e6e683028f0b372c18143019b920c021bfcda906fd1e066d3837e86df36941b7477f9b460dba1b2cda106c91df66cf836486b336741ac477b9b360d6212acd9904a91de66c3879c8eef36143ce46df9b061e9236ecd810f491b6e6bf87a88db335f43d446d79af61ef236acd790f790b8e17187be8da335d43df42e39aee0b8e1718d5a8d0b357c171c2e31a8d19261718d4a861f348c18743539a3e0d4a294cd1d06a50d4668c8350869f34541a7434d8a520d321a5cd1106990b8e171834a8a53344c171c2e319f1149e67e82e385c6337a28ecce305c70b8c663451799960b8e1718cb48a2b0b8c65c437599320dd21b9cc9706e50dc628a8370865b324c1b842e385c60cb228ac2e319290db663b836c86d731d41b544ff98e60daa1b4c4ff06d10c6e637836885c70b8c18d44ff98e20b8e1718c5685c30b8c62d42df85be0b821aec35d05c10b8e62382e385c630ca00ec01d0c910eae78683aa868f2dd41a344fd96ee0d1a184c68506130c24368448d891a1dea1cdc39b0da91236246877c87370e6c36b448d891a14721cdc39b0a291236756877e87373aac36c439987321e021c7c38f0f090e2e1c586da87330e6427e438f871e13fa1c5c38b09190e661cc8e7a871f0e3c73c438b871639da1ccc3990a4d0e3e1c7852887170e2c28b43999cba1e1a1c7ce5b0f110e2e72c86dc86ff1e3c3bb436f8f221e2a1b2c7990f190d663dd87b884ab095436f430f861e1de21a9c39b0f590d461cc87b4869f0e3c3e1434d87161f121a5c7c70697343c1bf432d99220dba18dcc6d06c9062e0c5832c85c70b8c1ac418b83160c6a171c34b06a5062e0c582e286970d441a5cbed06970d3c1a5cbb306990d1e1a58347868e2e2a1b1c3630edf1c2c56140f381e60aba3aec67d0eb9162e321858a852b190c14a4337866e2ad2024c04915650f9658283e48ebf1dbc55b46f584921bd22efc99d0ebd15b608c856c8b2b165455e45b581e216d22cdc7a30b3514062ef86ce898f140455b4489898e2af21bdc48915790bce179837a8fe710b44b845038a062b2a2bdc57b159511262248acc8127000c049444b8012112a10cc219157115862b08acc8e231fcc55e42e985d21c423fbc7f715791fc63f88abc8fdf1fbc55e42ef85de2b0a412c503159520865428acc8047008c558416f82de2ada0b6c16d156d059e0b38ab68edb1db455c47758eea2ae23b9c77315710d062688340903f2164562481d800a2392172c82f158503ae17280ea8ac7158c56645698ad22b3240dc8571589206642d8ac4902f20d45614815800e24c2154c2a915790abe1578abc8d871b0c55b450b8a162b2a284c50915950a9e1538abc855b0ab455e46bf8d7e2ada362c6c5156d1af635e8ab68d831b0455b458d8b1a2ac22c4c5891561034e0698ab48c3b187455946258c4a2aca06ac0d51569035e06b8ab485fb0bf4562433d85e60cf217fc2ff158903460688ab48c47188c559402180422ac2409c833158520464168ac2901f20c4561473990562b0a0e4c1c90e731ce455c47f584b21fd609581a68fdb06ac3f6c1a70fdb06043f6c1790fdb040c16b47e9862e12823f1c5a715651f7e4288ac48fb3257c3ecc95105b91f56179889689b7289456644d189a2136a3e9cab70fa710ac0b341c185d207023e8c3170795007600e8bb48f8f34d469b47c59a6a34e23e1cd351a75))) (q (q (ReplayFast.packedGroup 6 0x35409cc11f0273117c09cc1af047503ce09c80f38d6a0b5a034c06901e704e4079c2d701e70534079c1430869025647f82d4804b2adc012c11f004b2ad4012c383004b190c012c025012b2b2c04ac09501e71bc4079c74701e72b14079c0f3031f2b0c0c7c361031f10cc0a840f3956a03ce3ff80f3956203ce57280f381a603ce0d8823a812b190404ac643012b009404acacb012b0e5404ac09501e72b34079ca9f01e72ad4079c38301e703cc0c7c363031f0f2c0c7c57d031f063c1a1cac30687209c1a1c46f06870d0c4e6418f8c82063e565818f8c86063e55a818f870606d2079c64101e7190c079c02501e72b2c079c39501e70254079cacd01e72a7c079c51101e72b0c079cab501e711bc079cab701e718fc079c63d01e710ac079c18f01e720ac079c0f3157111be55b846f823e11be55a846f8dfa11be237862f8e8e18be0d3862f958a18be037862e8a232ad4288c3830369025628880958c8202563218095804a02565658095956e025608f8095956a02561c180958df602565618095812a1c3e376870f81361c3e558870f8cee1c3e3ff870f8e8e2b1204acab5012b0254387c02f0e1f2ac4387c0d30e1f1ffc1f046fb8c821bee32186fb95961bee55a86fb870606d21cacab7072b047c1cacab5072b0e0c1cac45f072b10ac1cac153072b1f8c1cac4a1072b12a41cac677072b06141cac413072b065c1cac323072b0c441cac061072b2ac41cac171072b034c1cac095072b026c1cac03b072b03941cac02b072b0f741cac2d3072b2b3c1cac39507a118560a482d6868726bc1a1446d81c20b4a1d4ce1f0753210470e429b9c0a0a6e700829b8f6a0a6a0a9c1a702a71d1c0a9c06f02a72b140a9cab102a71ffc0a9cac302a70c740a9c42f094100963208025956a00961c180258c8600960a980259596009623680258752009630b802586c600961e880258df600965668025953e009655a80258dfa009655b8025823e009630a8025804a1c3e215816e8df7182c55a45338f8a2ae21d4c46d07532adc1d4c15307532b2c1d4c641075311bc1d4c6fd0753047c1d4cab507530e0c1d4c643075314cc1d4cac3075308bc1d4c1a7075301bc1d4c3a90df72ac437dc9490f85185623786158dfa185655b8615823e18563778615957218563af83e88a672ad4299c383036911b6565846d82a611b6237846d8dfa11b655b846d823e11b655a846d885611b63f1846d88c611b6209816e875301bc1d4c07507532b141d4cab10753263438743a18e8e2ad20a9c15307432b2c1d0c36307432adc1d0c42b02a10d1603b80d286872ad41a1c9ad06871c3c1a1c09915610a6e70a829b9c220a6e713829b9c460a6e3c7829b8f1a0a6e72a829b9ca60a6e3dc829b8f3a0a6e751839882a72adc0a9cacb02a710ac0a9422f90462ad20a9cab502a7054c117cab9031f2adc0c7c11f031f117c0c7c7e3031f06143e241538c82054e3218153956a054e0c781539056054e56581538c7e054e31e815382a608be079822f953e08be566822f8a2208be0a8822f812e0f72079cacb01e72adc079c11f01e72ad4079c38301e7148c079c0f3045f059c117c7bf045f17f4117c22f05371f8c14dc533053711b414dc8250537142414dcac505370d8414dc5470537192c14dcac305372b3414dc871053726cc14dc9af0537146c1d041539596054e55b8153823e054e1c1815387ea054e22f8153836a054e1928153862e054e3f181538952054e56181538df6054e0c281538686054e30a81538bfa054e30081538e72054e40981538536054e15581538416054e3f9815392ea054e1d48153868a054e0a9882d85ae05e2415cab71057047c415c51910571bbc415c7c515711bbe3d986ee8f8b1f1455b48238afa208e438882387c2022a40dc31701151bee40d86fb8c6a1bee37d81a68f6f1edc37744138096104e16b84138826208e0ad84a88fc706bc3f1c1b30fc719dc21c4343956e0d0e3df83438f8e0d0e0b683438b4a0d0e0ad834395620d0e16b834395ca0d0e02581b2831f2adc0c7c18f06870d8c1a1cacb068710ac0a8418f956a063e378818f956e063e08f818f88be063e0d3818f80de063e558818f8d02063e332818f80ee063e0d7818f8c82063e231818f8e8e063e1c1818f8c86063e565818f8856063e0da818f9586063e2d2818f861a063e0c783438f8a2ae2186c9c9061b272c39c41b5863a19120c7cab7031f2b2c0c7c42b031f2ac40c7c09d031f12840c7c4a9031f0c740c7c325031f2b0c0c7c81b031f16940c7c3f3031f204c0c7c739031f063c0dac1b5061b0aac186c20b061b1fcc186c975061b0c341a1c3a906871f1c1a1c1bf068718041a1c3430fc70d143f1c0590fc7054c16b47c7813a04f23e2c5b702dd08a63ef8229903608a611487c585020b522eec4d10a0d00965658025823e009623180258b6e009609f80258eea00963b6802583ba00962688025804a177620b85dd8a0e177629983e887430d841d0cac307430d541d0cac507432ad41d0c3dd07431e641d0c02f07432ac41d0c631074316c4387405d80862ac2012c513004b2b34012c11f004b118c012c5b7004b2ae4012c383004b148c012c50b004b0f44012c3cb004b14cc012c079004b06bc012c1a7004b0fa4012c02500bb01741d0c06f074301ac1d0c14d0743) (ReplayFast.packedGroup 6 0xb44174c5b105d30b2c174c7b705d1178601285e18156178656585e18966178609781f68a2319ec55a4337864a0cde18b83378d2a2b120cfc201033f05bc0cfc04f084d02ae055819f88be067a055c6410157190c055cab501570e0c055cacb015706d4055cac301570094055c4b3015710ac055c62f015703a4055c15101571944055c4e901570f74055c317015701dc055c0e501572b14055c337015702ac288cab10a231694193c7ff0b15067e320819f804a067e565819f8c86067e35a819f8c82067e18b819f958a067e192819f8c86067e55a819f8706067e565819f836a067e561819f956e067e2d6819f8966067e2f1819f9562067e3ff819f833e0c9e3f283278f9e0c9e38c8327864e144634a85118c3214461ca85118bc214462748511834e14460c28511808214460748511825a144620782d6864f190c193c641064f2ad4193c383064f178c193cab1064f16b4193cacb064f12cc193c523064f10b4193c0e9064f13a4193c077064f0e54193c58b064f17b4193c5e5064f0354193c511064f0394193c35b0c55067e320819f8c86067e55a819f8706067e565819f836a067e561819f958a067e2f1819f9562067e3ff819f956e067e2d6819f8966067e1f8819f8d7a067e362819f81d2067e364819f89d2067e03b819f872a067e0cf83278c320c9a274cab509d30e0c274c64309d30a54274c0d309d3025c274c09f09d1067e0cf86d78c821b5e32186d7956a1b5e1c186d7836a1b5e56186d7958a1b5e2f186d795621b5e3ff86d78b5a1b5e31f86d78c7a1b5e29186d78b061b5e2c486d78b161b5e0f086d78ab61b5e3ec86d7931e1b5e31a86d78fbe1b5e2d886d7907a1b5e52a86d78d161b5e3db86d78ae61b5e55c86d7866a1b5e13986d784d21b5e23f843c8d932994364ca630d931f7c364c0770bfd1ad655a86b587061ad625986b58ca21ad604b86b581aa1ad601981fc8d2b2b0c34ac5a50d2b1ffc39c451b956a146e1c1851b8966146e317851b8a361a561ee869587a21a562a2869581aa1a5611b81fc8ca30f2c328c3cf0ca303841ee4645838a0802317cab50c5f025c317c0d50c5f00cc0fe458b813a162e04c85828afb07140ff45738bda1b222a2c09f0d2903a61aa80e88a731ff440a402588be0092288c3d10a23142c288c1530a231344288cacd0a23025421e402f8eb600be04c802f824200be58b8202804b2ad4012c383004b190c012c025005f178c5584025805e00965658025804a144632185118c82144655a85118706144621d8511836a144656185118b4a14461ca8511852a14460458511862e144656285118ffe144628885398dee14e62f185828a2307c40d344e1881e138620e82d6891f027c247c507090f02c4169446f956e11be4b383ee805f1904017c643005f2ad4017c383005f2b2c017c1b5005f2b0c017c025005f10ec017c02f08df01bc237cab108df16941ca402f956a00be1c1802f959600be012802f8c8600be259802f87e200be14a802f81a600be017846f81ca11be1ee8824872b01dc1cac075072b01bc1ca4413958a05360a68ab0874304640d343958b060e563ff8ac4868723ac1a1c9a714e50b66561814d8b4a14e204ac9010129047e169811f87ba047e1cb83d0811f2adc047c1af011f104c0b740258f420096012808f8cde023e558808f956a023e321808f8706178a012c641004b2ad4012c383004b190c012cab7004b047c012c025011f2b2c047c4af011f1094047c08f029b19dc0a6cab1029b02ac0a6c0e5029b053416cc107031f0e0c0c7c0b3031f050c0c7c3dd031f026c270414d81ca0536212814d87f205361648142811f0094047cab7011f2ad4047c469011f023c0a6c06f0ae5023e55b808f823e023e012808f9596023e047814d831e0536562814d884a0536257814d88d205361fc814c831f1d1c55a414d956a05361c1814d8c86053621d814c82a70f440a9c5450a150536558814d901a0536320814d93360536321814d8a3605361d0814d829a054e2be8153863a054e0a9818f847606ba0a9cab102a72b0c0a9c5a502a720340a9cab502a70e0c0a9c64302a7034c0a9c07702a71f7c0a9c8f502a723ac0a9c50302a70d8c0a9c3dd02a7204c0a9c00302a70b540a9c275027905364cd814d956a05361c1814d8c8a05361e5814d86620536045814d958605361b1814d86b605361ee814d8b76053603b814d845e05362d2814d827a0536001814d8c6205363ef814d90260536140814d91ea1a22047c025011f2adc047cacb011f1094047c4af011f1904047c11f011f2ad4047c383011f190c047c457011f0fe4047c08f029b19dc0a6cab1029b02ac0a6c2c9029b03940a1c0b3028716ec0a1c3dd01d30f44074c0b10a15023e320808f8c86023e55a808f8706023e565808f836a023e012808f895e023e22b808f956e023e08f808f884a023e1fc808f82a6023e3f1808f87ea023e254808f8fd2023e0d3808f8622023e037808f9562023e332808f80c2023e074808f81ce023e003808f8a26023e11d808f959a023e19b808f8a7e023e0478143890e050e167814385b2123a09cc3d102732c941e740ab956a02ae1c180ab8c8602ae3288336804b0094055c139015719dc055c58b156100de01b80ab81561b5a09ccab702732ad409cc3830273190c09cc0250273)) (q (ReplayFast.packedGroup 6 0x69c18cc1ab06332b1418cc31907c3044c162c657058b21342524279957209e655b8279956609e623282798fea09e65588279958609e62d2827984b609e6153827987c209e63f3827989d209e613c82c5858a227e1ff889f8d82227e097889f8e7e226a13cc27704f32adc13ccab304f3096c13cc2a704f3119413cc7f504f32ac413cc3e104f31f9c13cc4e904f31f7413cc5a504f309e444fc5cd113f0d6c44fc355113f101c44fc5bb113f07f444fc0d5113f073432646fb80222b3a2b2c2770acb11942b2cacb0acb0d8c2b2cab30acb22fc2b2cac30acb23042b2c7d10acb2b142b2c98f0acb268c2b2c25b0acb0a9c2b2c2710acb159437dc1190df710ac37dc4a90df715e437dc8250df7053c37dc4b507d1159655c8565959a159645d8565969e1596232856584fe159655b8565913e15961ff8565885a159625485658af21596412856589a2159625a85658df615962b288c38862167a3e8c3810fa1227e55b889f9572227e566889f84fe227e232889f8fea227e558889f84b6227e1f0889f8fba227e13c889f858a227e511889f87fe227e2f9889f8d82227e3b6889f8cba0afe4f882dc84f32adc13cc46504f3173413cc50704f3209413cc279057f04dc15fc41d057f0afc44fc3e9113f0ffc44f43e1956e0f8636183e18ada0f861ff83e1834e0f864c783e0917f10a445ec31d094122e625288b9964e12a245ac8c7116b230445ac825116710a456148b1958622c64378694915f17cc09e41c9839222be3938200915704642ef48a98f7e1dca453c10f0c8922963b488a5829e088242ac9a510ab264442ac27110a9228e2e785408e7b1cf40fe48a18226080244fc12f0d8109fe142827e913b16a439c489b8402226e11281ae913313541104861884a218244bc455112f06040d54895844a0802449c12d1123044c272488f82f2223e08981b0911b2b34446c4cf111b0714067488b84e22ae2444c65711131294444c41d1099221e089884c84f309e4443c64b0a0d221625088858946221622d888588a2146a441c727080121f626985788afb044c2be487b882a21e6265857890eb0c5443ac461094114c6214853090e7393c439c3251c9915962b2832a90db37dc436cb231be921ae6f3886b858e37a2433c17905ad214e0fb8853904a214e097885290cb387c432cb2b1c3910864ab842090c704840fb42f19bce0bc64038de885df0bbc178cb2105e1218620b82d690bf04640fb485d845a036242dc4d9043d21664a5885992ae0b72197ccc5065f0cbc661485780ee215e419855a8e971d2c42bc75714cd21561ff8ab890a710b435e48518b76212a427c079159d21360bd82d690970364425caf301a9212655b88498d8a212635e884992ae0ffa423c6c5108f2d5c360483d8b7608fa2d0c8330b4323c42d0c5a115890de61bc883d870e0b4a41dca2108f520c643888309073299c41ccb6514e120d6562883590de1ee2419c8f710672ad4418c38115891fd603787f4905f0cbc417c00902a920b617b82d486d3001c1b4479b8f3620b65128a6e9057071c10048279322209e4d282dc84ff09fc56647bf8d3a1efa411ca2108790bd670f82f585ea3872406c5a915851fce058821e8fc733143f1c13f19851f0e74887c39d261f0e1c887c3872e0b4a3dfc69905b91ee63ff87de8f6f23c4562447b959a09da239c47b08e711cc16b46c3956e1b0e36187b7968e1afa3dac1cb0f6b05e4122473793161cde4ca83fe8e1f118456246fb8eda1bee0ea87728def123436942b99bce0ae615c8de8830733dc0c1c18319e91b5e51586d7931e29ba0dec1bd0dad194e34586528daf06e434b46c9956a1b262dd80d4887710ec55a46b5864a1a52350cab90d4317cc350c2d50d431cdc3ba469b8b861a6e14582208cf7027430e4073958a01ce18a80728c5f2b34317c2850ac10bb656182ed862a0bb2093cadf024f049c34d4619885e186618e83f4887317ac21cc439156917865d785e1808a2ec22c7ced90b1f0cac76b45879c3e161e70e858785d2161e41d8ad0829733140a5c14b1985074e0bc81d383a6091a203c5eb080f169430e40a991f6101a051c0a90147028c169415582aa163a2b2c2eb0a7d077608981dd83ba146e0a782d6866f0c7419b41dd82260776213822080e72b14039c07303b913a604e84e9813213a6382861c817b315405ec0bd18a50ba670f82e9908e387210dc21f0437057c11141dd8aca2b120edc1dd03b7076c3b941df83be0fca0cdc5b7043502ae55880ab8b0e02ae5a6858c804b0094055c6410157190c055cacb015702ac0cdc42b0a3502ae32180ab956a02ae1c180ab8156066e55b819b83360ba633482e98bc62ac2168c3ff0d7d066e320819b8c86066e55a819b8706066e565819b956e066e012819b8966066e055819b825e066e22f819b8a22066e2f0819b813e066e0cd82d186c60b461e882d181c20b4616982d181d20b4620782d1883a0fa20cdc02503372ad40cdc5e1033702740cdc6410337190c0cdc38303372b2c0cdc1b503372b0c0cdc5e303372ac40cdc4b3033702ac0cdc12f033714440cdc65103370c5c0cdcac503371ffc0cdc325033719740cdc5ad033718fc0cdc63d03371a540cdc813033704f40cdc42d03371a840cdc7d903371abc0cdc19b05a303a4168c98f05a313a4168c63505a3) (q (ReplayFast.packedGroup 6 0xfc43aac40f0eab15b43aac75511cf0fa4473c1cb11cf114416b48e1956a23862dd88e185a6238606c88e1839a23863aa88e1840223861f888e091cb2ad4472c35511cb0f74472c5bb11cb0734472c0d911c707f4471c20111c713ec470c19d0941237e55a88df864a237e55988df845e237e46488df958a237e43788df8796237e19888df86ce237e1ad88df89d21b22451c8dd11471fe4451c8d711470c94451cacb114712cc451c7a111472ad4451c38311471b9c451c22f114714bc451c41d1147117c451469191ba1a463fc869191ae1a463d1869182ba2ad2302c6050d231a4405148dd91ae237655a88dd84b6237613f82b291b71e9c46dc7ab11b72ae446cc4cf1599235e0788ab488b3116446bc41d09411d5604e8755825e1d563aa820091ab128c46ac4a111ab116427248cf8aa6233e0d588cf80822222440c419094120fe562883f8bfa20fe2fc883f8be620fe568883f91d620fe2e2883f907e193a25fc04b110d0bce25f82f288bb11743f4473d850a1cf613e87108bc322042f0c87f079516be38c85af88562ada203c1b1080f233c0d34375871a0f42187c40715650bc609582aa8537178414dc73d05350b862d782e185e20b8200ac015061d0076178801c86bb0bc41ae431b8b5e0c6a16fc2df06e919261788648871f1cf41c7432d8b5e0cb21ccc5e107310e6e2f0839a8f3b1cf43ce438b8e7a0e2a469c5af197523462d78cbc805300a466b449b8702126e37983848267126c09948cf82d6233e02b82d6919b0ffc466c27115710e161c288cd8706299a465c60b1599232623088c980ea23260d588c98aa623260898889911212821b3c3670edd231625c8aca8a3705d428d400f801e2b3a461c4b9118712cc461ca9711872894461c79711870574537489d958622763ff889c80a703c4029c8c100a5227e18b884c906f20fc41bc83715a1222e558888b91f2222e47d888b8ae6222e2c6888b8b06222e314888b9012222e0df80a8910f05ec21348658d6a2ac2422ce1f108b211470e43db95660f6e2d183da823b1d942e9410d821a047608e82d68ff71fec3ea485580820b5a426c42b09411c3e5168a6a80e71c3c039436d813a0db63ac885e802b00a400ac36d002b337400accdb002b0054426ccc3109b2c4466242df85e20b7e63582de8feb38bc3fac8651c611cf6739873d86c639d22f0ced10bc310647674029805216be65885af825e32ca178cab305e32ec4178cbaf05e31784178c5af156d005666a801485730ae4178c2f11585095e38c82a68473095c11cc2390b051ba603b855a8cdb16b430e4645956e19162d1864482b305740acc9a702b32b140acc25b02b32acc0accacb02b310640acc2a702b30acc0acc1590cdb10ac336c3170941191633486bc82bb2acc0aec15d0201077e04e81df83be162a2eac16f0bab2bb40b844658f561fe2080c0070203096c080c465020320cc080cb6d02032b14080c317020301d4080c4a10203195c080c4a502030be4080c1a7020306ac080c101110d16165948508845f21fc1174575985e15d60518c308acb19a42b2c5d50cd90b066f382c1858237a227ecac309fb16bc27ec5a309fb0bb427ec2b715610f861388ab887af2d6c536401f8ab6007e00f80d4868f16ec12040cf819e2b3218cc4fd063315d41a342ab813207da14cc0750533168c14cc6e9053316b414ccac30533168c14c429d8062087a14ccab10533026414cc5af0533168c13ccab104f30adc0104269822619120ddc589037706ec2c140079566001e003815d933e057612d815d854e0576159815d84b605764ce815d8bbe05764c5815d915605763fa815d825e057655b815d956205762d1815d8e460576424888a800f001c0aecab302bb096c0aec9ab02bb269c0aecac502bb2b2c0aec2a702bb0acc0aec15902bb10ac0aec317094105664d38159958a05664d58159956e056638c815990aa056618b8159917e0566250815995860566216858480a70d8c3e8400784b6001e159800788ca001e3fa80079562001e559800784b6001e2b280079596001e45f80079586001e2d28007800e014e33980538232014e215805380be014e0d380538942014e254805380ea014e03580538ed6014e1928053958a014e4c780538ffe014e34a80539026014e155805385ba014e175805384e2014e55c805384d2014e3e9805382de014e008805382b6014e3df805382b2014e0ae805380a60132134c11904d3069c134c07504d32b14134c7ff04d301dc134c5a504d31acc134c39504d3162c134c5eb1135001e559800788ca001e3fa80079562001e5658007917e001e56180078b4a001e12d8007854e001e2b2800784fe001e55b800784e2001e55c8007800e09a62168269853209a64a88269894209a62548269862e09a61928269958a09a64c782698ffe09a61ff82698fb209a6409826985d609a624582698fba09a63f3826989d209a613b8269959a09a613c8269897209a625a82698b9a09a61958269944609a6134829d84e60a762b9861c84d32084134c6e304d309a414ec2d5053b15cc3ea4279957209e6284827989a209e62df827987ae1cf2003c271000f2acc003c465000f1fd4003cab1000f2b2c003c8bf000f2b0c003c5a5000f096c003c565000f09e4003c007053b0a7418cc76b0633268c18cc7390633) (ReplayFast.packedGroup 6 0x237e15d864682b7057c0adc15b07bd234e19283ca91872a5c3cd40a1904a02860508508914b26740ac439989721422048cacd0123133c048c1c701230714048c39901230b4c048c09109ad226e16b889b881e226e2658508910f0e6c76d437386e6234a43cc40f10f113f627e8887885a221e4ce8887934e221e4d58887958a221e18b84a090d72ad4435c25b10d703c444d44fd89fa2aca37ec41d0dfb12d42844399838a0e665668399899e0e66446839981c2135a1c7ce55071f0e3c1ccc79d073113f637e84fc8fc312dc16944fd934e13f63f084fd959613f656284fd90d613f644384fd8d4613f62d684fd87e213f656184fd86c213f2443c887114b1be435e4887933a221e4d388879356221e5658887913e2b12435c99d10d7269c435c9ab10d71f84435cacb10d72b14435c89f10d71b04435c5ad10d714c4561484d8d7e21365aa86c08fc326743f0c9ab0fc32adc3f0c7e1109b2134565417b821e05ee091817b82f621ae44388a48fcf2ae43f3c4710fcd092612488f290cf03c40ac42ab82420aaa42dc04502cd1f9e27287e78b6e1f9e0e282208fc3269c3f0c31715890ae643582b985722ac21cccea307311f5e66287d78f7e330a126c24d11e51c1e55b8707808a1c1e2d287078e0e1f4a0dcc61d037306e42e940a38146216a37fc0970dff027c236468d88562092345c68b0d1b1a3437fc5b107fd1b1e4d183fe8ca73b84329c4ed091917de4af85f793ba205229fc3610dc914460aa8cc286630abc198cb07055104060808aca844b04f40dbc5f70c0904065598101820206de55a81b78c8206de31e81b78c7e06de3eb81b78fc206de3f581b7881606de3f381b7864a06de46f81b7959a06de12d81b791ca06de0db822582ba08963298225825e089611283318e7e0cc62e383318cde0cc633883318cb60cc6228833188b60cc6367833195620cc6510833180de0cc616e833183620cc617d8866844b04bc112cab5044b0acc112c331044b0e14112c4b9044b07fc112c1f7044b0894288c0cd03610cc61598331825e0cc61e583318bc60cc655883318cba0cc633a83318662144621685118856144620e8511881e144627d85118d86144646685118012144616b86e68663022c198c3cf06630f2c198cacd06632ad4198c4a10663128c198c195066314fc198c3310a23230c288ca250a231444363c5d90d8f0e441ee433187960cc61ad8331879e0cc619886c7956a1b1e36486c780fe1b1e31586c78b761b1e32886c787221b1e11f86c790421b1e0f486c789a21422329c3250ca72ad4329c8e50ca70574329c5ad0ca70fc4329c4a10ca71184329cac50ca72da4329c6530d8f1b1c37fc3cb0dff0cc437fc08b0dff0d6c37fc0770dff162c36446c7870a1b1e25c86c78dce1b1e44285088ca70fc4329cab50ca716b4329c5c70ca71b3c329c3850ca72884329c4b90ca72774329c8f30ca72ae4329c3ff0d8d171e55a85c78b5a171e04585c7887623820dbcab5036f0c940dbc1b70b8f269c2e3cac50b8f0e042e3c075011506de47281b7956a06de19281b791ce06de1f881b791da06de04581b7906606de1c081b78d9e06de1c281b7958a06de51081b7897206de43481b7836e171e2e386538ca61bfe4798ab88b8f0fc42e3c5ad0d8d06de56281b78b8e06de37f81b7836e193a479c27105651b1e36388f38fb223ce28488f385d62212476c1a50941239e55a88e78cd2239e55888e78132239e2b288e7918a239e25b88e7870a239e19886c891cb2ad4472c831045d237e08088de91c700cc06a48e180de238655888e18cde0e5246fc40b0495040608088df952e237e56688df956a237a3aac5ed0ea9237e078824a91bb027446ec43b11bb10e42bdc57b01b1235e1aa88d787260f32464c6011571228e56588a386aa228e266857891370e04045482984962b323eec3ff0d811d562f985d28d230e042ad457b86fa16ea080c2590201155646285558966299a1f0cacd07c3288c2f941018af6040638c81018e4604063ee81018e42040638a810191ae04065598101864a040655a810182020f8656583e185660f8646483e1958a0f8643783e187c215561b38555879615561e68555870a15563678555918a15562838555816215562aa86918c9a1a46566869180061a46511859e87c32b141f0c86f07c32ad41f0c32507c32acc1f0c5ad07c3174c1f0c61d07c313a41f0c3e10d230e14348c0d50d23156c348c43b0d230f2c348c3cf0d23038c348c3dd0d2300cc47143e1958a0f8643483e185660f8655a83e1918a0f8612e83e18eb20f8617883e195620f8641f83e08af723742bdc7f90af7228c2bdcab50af71e8c2bdc7a10af71a442bdc8d70af72b2c2bdc8df0af720c42bdc2b30af7092c2bdc2710af72b342bdcab90af720cc2bdcacb0af72ad42bdcab30af70c942bdc5ad0af723242bdcac50af721bc2bdc3770af70df42bdc57b0eab0d9c3aac8290eab22ec3aac3cd0eab15b43aac7551137027444dc0971137160444dc64d113717cc44dc0b11137288c44dc50711372314538475583ee1d56100875591361d5625a875583961d560e6875588a21d56326875585ae1d560588755881e14122bdcacb0af72ad42bdcab30af716b42bdc61d0af713a42bdc8e50af70f342bdc8e10af702c42bdc5790af715ec3aac42d0eab))))) (q (q (q (ReplayFast.packedGroup 6 0xf863ac83e183ba0f862e383e195620f8649383e1956a0f863ff83e18b060f8603b83e181b20f862ad83e186fa0f8649683e18a0e0f8609b83e187c224c64d487ec87c3141c1f0c4d107c32b2c1f0c50107c324c41f0cab307c313641f0c4cd07c32ae41f0c3e10d2d24c61be85ba925f0d542dd492d814216ea495cab512571d64495cab112572314495c75712570774495c9df1257171c495c92b125b2b0c496cacb125b249c496c395125b0364496c55b125b0df4496cab3125b0fc4496c0a10b7524ae565892b86c224ae412892b885a24ae219892b956e24ae49086bc924f169455942d995620b662e482d995960b6615382d98b5e0b6641282d986c20b6616c8ab28b8f07742e3cacb0b8f171c493c9271257026455a492786c2249e56189279566249e1aa892786c6249e55889278b4a249e3ff89278156249e09e89278b06249e55a8927837e249e03b8927812e249e326892787ba249e002892785aa249e13a89279026249e4378927864a022a2e3c1f10b8f07742e3cacb0b8f20942e3c5070b8f2ad42e3c0970b8f02642e3cab10b8f2acc2e3c3f10b8f0a9c2e3c42b0b8f10a42e3c5af0b8f19042e3cab70b8f2b0c2e3c5a30b8f23842e3c1a70b8f12642e3c5c7124f0f34493c0b10c99249632685fe8863153421845a7956e169e2d285a78b4e249656189238866059a468c3950ab51a8e55b86a38d7a1a8e39182a683bb0774559440b88160a9a34dc8e1034d151609e85458d461dd20a1c1431595063e0c78aca891f025c247439b812e1512184c39b061100a60148cee8c8700a467642df85be2342205cab303bb190c0eec40b157901a608581dc80c7018c03441278f661a6a01bc127156d00d601a803681d303a456547bd8e461ef2356c6ad15991bf637e8aca885f1c7c21741df8132077a490c5a3156521ee43d8aca8ec326743b045f78ce217da198c331157917562ea8ab687af0f5c538484b90962ad20ebc1d70489211e4238ab6923f135416b490f8a4629c228bce0d0a2f383c28bc5171c1524361d9856891071a0c25448418f562472225c84108950986407826184c21ce23fec88315711dc646285068d5b0a2448746258ac6189658d85688c0b10cc302c361104912e625c8abc8bef268c2fbc7fd0bed12e639183b685530ae4154c6ad158909661878ac2820b0f1c082c923020b041412ccabd04b309c415441058972041648f81058c4a04164918105918a041612c810586c604161e281058e3e041638c8105956604163208105921a04163b881058946041644081058a760416082860582c61816533860591de181604486059242181655b86058b6e18165598605807a18160b78605808a18162e9860583721816302892583ce0872484c9091569247e565891f84b2247e1e2891f89f6247e48f8925924a2ad248fc881123d24961e389259246249625c8925924a249e1b089279586249e27d89278e46249e55b89278232249e3af892782de249e493892b84ca24a62ae8929820a069a493c87f124f2bc4493c5df0ec5249655e8925854e249612f8ab48c4b18945594535918a14d629a89258a4629ba491cab312472ae4312cacb0c4b12e4312c2590c4b093c312c9230c4b2314312c4b30c4b18945334923924624961e38925878a24964408925854e24963918925956e24964558ab4924713ec565492189e62b2a48fc4a1123f231448fc53b123f118448fc7b714cd244655e89118c82229655e88a58f4e1c42312c3630c4b0f1c312c9110c4b23a4312c8ef0c4b17cc312cab50c4b188c312c2650c4b02742d04259878e09665558259957a096612c82a689730f1c25cc4b90c4b2aac312cabd0c4b096415344b9959612e655984b98972189655e86258c820eda25cc8a50973096425cc4b309732acc25cc36109732b0c25cc4b90c4b0d8c312c3c70c4b0efc312cab50c4b178c312c15d0c4b2ac4312ca670c4b1694312c2710c4b2444312c8e90c4b23bc312c5a10c4b2ae4312c5f30c4b027431248a5878e229648f88a584b20aca0aec8a502b9247e559891f957a247e32083b6923b2b3448ec28507b1246e55e891b8f661c4248cc361158524566a18915839e3512428cab510a30944428419b83362ae2489c9a7122723ac533490f899e0f7a426c84d156d23b64768ab48ee31dc4486c5af1595240e1c0890292030264480490b864e2b1228bce090a2f21b428b490984a21b2246bcab911af1efc47c481191ae20463268811879620461e78811871a0f72075c39d01d51a260df868885cb0b94408cb691021241e55a89078702241e132881a853b00cc14e481b956a206e03a881a920b178c5584903956a240e03a881a8e0f16b43834901956224062d2832691ff2b1447fc5c90c9d21ce329887390e623fe729838e864f0264193cab1064f172419348fd889e227a47dc3a711f70e3c47dce53074b1e341d2c3a511f71fd471045e3956a178e13285e2885f1c64217c4a3085f10bc55b48f9957223e63d388f98be61dd247bc8eb0e1d23b606b88ed960a156a0fdc1ff03f72c0c0fd45ff956a17fe12885fe80432ac4010c121004301c4010c04300430adc010c09900411fce05a87f291cf209c473c2dd11cf2884537436795960d9e1b3882491cb1184250468d8d1a2b2a2f0c8310bc10db6462836c806300c416948df8562) (ReplayFast.packedGroup 6 0x23ee31c88fb99a223ee67488fb9a0623ee1a888fb9a9e23ee6b288fb8db223ee1ae88fb89fe23ee1b988fb999a23ee67288fb99fe23ee1a788fb9a9a23ee6b088fb8daa23ee1b288fb8f0e23ee6f788fb9b2e23ee05e88fb8ef623ee00e88fb8f0a23ee17188fb9bda23ee19688fb9c0223ee1b888fb9c2223ee1a588fb9c5223ee27788fb800223ee18088fb860623ee70686439c4a23ea2bacab50aeb02644844379839a0c86059824285df01dc177c5c905df0de456242c1813e0b0662282c1803a0b0632c82c18aea2ae215cc3211571052e1778ac2802b00a400ac183002900a616f80298052052e668814b8572052e55c814b8c86052e0a58cda85730b7c15cc0290573334415cc6430573195466e42a985520ae656182b985720b061608ac4802b341c00a499f89aa267e1ee899f881e14320f1c1e103c7078c2df499982ce266621f8860932f1c2c2834593957a164e3cb8592932b1adc4cac04502cd233e55488cf8e4603d2457c0f1115f2af4457c7a3115f1c6407a4873834e21ce0d5887380820b1216fc2df0cc7323c331c1dd191918de559863785aa18de2f98637915a174a160c63705830b045584073906601ce47880728ca7194c3694551885215462028551863a154628585518aa20f32323c4cb019d0b365158a6a84db0b34136c2cb0c8d085e13686628427084c10bc217115d21b6230886d862e233a131c26310db03c4436c38308751e3631c878d930e1e36713878d8f1e1e363c8878d9c021e36276878d9dc21e36246878d90e61e3614d878d8f1a21b6704886d9c4621b643689959bf6384a4c9c25f132703c44c9c381087526461c088ec9313262455b498d816626362dd898d87ba2636266850a93131f643ee45398d8214e629c83fe930f38144c3ce15130f385c4c3ce09130f21b46ff48af956622be2cf88ae90370e0440d4985817626162e0898585a6260e26683d888f7288c23d471b88d60f9a1f7cab707df259c1f7c71b07df199c1f7498182262606096898185ae26062728981881e12a24bfc64112ff230419946eb813e1baa4becab512fb01d41bc497b85fa25ee0c481ac92f317042b4424f8386093a4bbc44d12ef115c16b497591ea2b1231cce4f0c730c94726424f849e18e24b9c2a712e70acc4b9c71912e709fc3fc497189a215e24b7c8c512df12cc41c4117822e0b5a3a5c12f0e971d2c0fb496d839622824b5c7230ff125a62688969885a14224b2ca6d12cb2db453740ff828a03fe0d380ff81fe15723a8c2d90ea31d443fc49639bf6258e3c689639c26388a4b0c42d10492576494816e8b2b2af42caca970b29256e5558a6684f31c7c13cc79f0ff1017602e827892b312cc565400f9562003e013800f8032003a1a1ca23068525562bf895588be023a217c3af094902d618e842e8063038c018c0b50061254e55b89538b6e17524a7c2b30e211f061c983d08517030c11f428585160a1614287c195721f063e08acc92472adc491c043124511064198441870211061c1844188822b124a5c94b156d1efe3df813e929b07744a6c2a50e21066e235819b88aa066e2db819b85ae066e0cd894d826e05ba4a5c7690f8917ee56185fb831a17ee13a85fb8bf6252e568894b90d2204a172c2e51585136e26784da929317c43fd40eb815a03ae07680ea928f148c2b1494580ea154a4a1cacb128710cc2bc494189ca250606789418162158a49fc7a3127f2674537473b8e761baa49ec361127b2b0c49ec5ad156524ee46a893b89ca24ee59784a8902f204c40bcb51102d11b6058846c92732acc49cc5f30c451efe00487be8a5b2adc296c52d127305c449cc10f10c124de2db8937827e1dca49ac5af02cd24ce55583b6926306dc10f492f89a224be27b892f91b624be267892f82de22a64548ab8925b0f9c0d8492b848e24ae0c28242924f0914493c0e5048d240e705890390da382246cc5f311b32ae446cc1b711b316dc111482f905e211a1d0c71f07431c8c1d0cab7074301d41d042d991b20b660ee82d9854e0b660ee82d985b2240e562890391b2240e48189278c822aca481c903156923661328ab490a304642a943878c822aca1bccab506f317fc1bcc379070f0e1c428c09710a11d265658749956e1d2621587498a121d26108816e85b30b643a4c265156910065158401944a100646c84008deb0fc455945c79596171e38c85c78b5e171e28485c7841a05ba1f0cacb07c30d5437a42d9918a0b663ab82d98eb20b664ef82d985b20f863a483e18b8e0f860ee83e1854e0f8609583e1956a0f861f08927924e24ae55b892b8e3224ae037892b834e24ae22d892b959624ae101892b904a24ae2078406924f04ac493cacb124f080c493c825124f16bc493c417124f1094493c06f080d0f8656583e186aa0f823a4c5c70e932b2c3a4c749124f2094493c3f115651d260ee874986aa0f8655a83e182560f862f183e180de0f8610183e18c9a0f8601980d885b3077416cc2a705b324ac16cc8c505b31d5c16cc75905b3077416ccacb05b30b641f0c7cf07c31f941f0c3e10e932b0c3a4c3610e9310a441243e195620f8646283e18eae0f863ac83e193be0f862e383e183ba0f8656583e18ffe0f8649383e18b060f8655a83e180ee0f8606c83e18ab60f861be83e1925e0f8646283e18e920f864ef83e18eae)) (q (ReplayFast.packedGroup 6 0x3422dec8c50b7b041c2dec5eb0b7b2ac42dec4190b7b269c2dec5cb0b7b16f43a6c06f0e9b069c3a6c1310e9b22243a6c1810e9b0f9c3a6c4e10e9b12a43a6c14f0e9b142c3a6c3550e9b0f0c46e4169813a05a621c8169915e156a09acab7026b05bc09acadf02d1045e0e18117848a045e19081178486045e3a08117881a045e05d8117896e045e1018117933e045e09a81168e8b1d3c3a2c5e70e8b17c43a2cabd0e8b2b343a2ca970e8b25943a2c5eb0e8b2ac43a2ca230e8b0b543a2c7450e9b0e143a6c2f70e9b02743a6c06f0e9b10ec3a6c0d10e9b16d43a6c74d0b751e761f3879d85ae1e7622881aa8e9b04ac3a6c5c30e9b12dc101474588321d164d3874580de1d1609581a686b30d643a2c4ef0e8b060c3a2c371069518e620c8639934e18e625486398d0614fe03781a68a0304c40d344ed957213b65118516874b12a41d2c40f15950e8e29f8aca87172b2c1c5c36112850c26516830991d629a2083c265020d09fe181827f9c2609fe154827f9c4609fe1d2827f9c4209fe3a6827f874609fe3ce827f8c7209fe751827f871609fe750827f861209fe2768886820f1ea4083c10704ff09fc280cacd04ed09fe3d4827f933609fe078827f8e9e09fe083827f84e209fe21d827f957209fe549827f84fe14062f885018bce140624d85018a021d163a2891588f6145e16a85178be6145a3d4c1070f532af43d4c5ab0f531d3c3d4c5eb0f532ac43d4c09d0f532aa43d4c94d0f530cd43d4c71f0f5301bc3d4c0d90f5308b4331c7230cc706c4331c11b156d145e4f9869685530aa428b43738cc60dca171c66305c5002e154800a86070aa4181477985521de21a5c9150695005600a87a9922a1ea24d9c9151a9926c61548dec8c7318e472840298052341a16fc2df19a526be0148d08930724546a74963922a35424aec2a91bdd240e1548df08e9b18e472943298c723952156c2df19a1041e08382ad95520ab619482ac820f10e4083c09d020f1d34083c383020f156c083c79f020f0344083c107120717ac481cab11207240c4ae479f81e21e7e55e879f8f3e258e38f80f492bb2adc4aec11b12bb08ec0d84903813a240e1c189038ab6240e0788903957a240e0ee89038f4212e23a6c1070e9b17ac3a6cab10e9b02743a6c74d120720cc481c55b12070344481c1dd120703c4481cabd12071e84481c0f5120712e4481c71f12072adc481c11b120706c411d4793957a1e4e3c989108e9b148c3a6c99b0e9b29ac3a6c74d14e116162c2850688d32b34234c37d08d3260c32644158996105620a850a855f00ec0b84107820e0abe13182af855e11a65548469959611a621c8469820e11a61c18469855e11a62f58469956211a604e8469852a11a62ad846981a211a63a7846981ea11a625c84698e3e11a62b88469956e11a6234890388a6240e08d89038362240e0b58903959a240e05d89038166240e0bc890387ce240e4c2890387ba240e43089038996240e258850c82d712e40b5c91b02d724b40b5c75f1571041e083816b81e20aca083c2af020f1e84083c99b020f2aa4083c5eb020f2ac4083c5f1020f179c083c09d020f240c083c833020f23ac083c2d5020f26bc083c1dd020f03d4083c71f020f01bc083c0d1020f2b2c083c06f020f2aa4083c7a1020f12e4083cab7020f046c083c2f7020f041c0adc1a702b706c40adc16b02b72adc0adc17902b7258c0adc86102b725740adc15b02dd041e0d381078362041e0b581079552041e3d081078972041e55b81079236041e55c81078176041e05981078b76041e0bc81078ebe041e1ee810790c2041e083892c935f240c4d7c8330875240e3d089039552240e2f589039562240e2f889038bce240e04e890394d6240e5338903918a240e03789039596240e48189af83ba26be2ad89af81b226be1be89af918e26165668985816626124c1c5c11305240e3d089039552240e25c8903876e240e55b89038e3e240e2b889038236240e0d8890382d6240e48189af961226be06889639596258e05d89638166258e0bc896387ba258e43088249207156c481c0d912070ddc481c37d1207231c481cacd12072b2c481c179120721844c648c79446231e41685ba820f2574083c107067915ee2bd855a8f1f12c42dd46e591821b9646386e58dca2b0a330c0410cc3011c122438f8cfa0e3e33082dc853718e414dce050537380414dce170537389c14dc78f0537000414dc38f05370a6c481ce531207240c4b149ab885612a2384c709156d1cee39d81fc863316ac3f742e1802a0b8616f82e180520b8615482e18cc60b8648a82e19a0e0b8629482e19aa20b866b482e18c920b8627f82e186e60b8666982e199d20b8668182e186a20b866a782e19aca0b8636f82e18efe0b863c482e19be20b8666682e199ca0b8667f82e1869e0b866a682e19ac20b8636d82e18efa0b863c382e19bde0b864c382e18f520b863c082e180160b863d682e195620b8600e82e185c60b8619682e186e20b861a582e18a2a0b863bd82e18f0a0b866f682e19c020b8670882e19c520b8600082e18c860b8670682e19bf60b8618182e18d520b8618082e186320b82288c511198926a66fd89a99c1a190e31c8642934b01d40d549a184ca268608c89448fcf2b343f3c7e707bd23ee16f88fb8cc623ee48a88fb8552) (q (ReplayFast.packedGroup 6 0xe0c3c9c5130f27117c2a04759806e1f123a9c74d0ea700643a9c0b7159d0d0e17b834386860b523a7c26f004d194e329867e8e8b0ef444046a988c21fa2341c78712b9198618b88e48c8f2af4323caab0f25120656184819c12120635484808b7b23042dec86f122d15de32089328a972b2c2a5c4cf0731009e13280268a032af4280caab06f5120670889a888d323c44ad4459862e116200ccab7003300645584439869e26ca1d7c01d05c50df654b837d944a2592013cacb004f009c1bec0f106fb17ac1becab106fb0df41d7c40f075f10741d7c2a7075f0a341d7c06f110d0df6013837d81e20df6153837d804e0df6234837d86fa0ebe56683af918a0ebe07883af813a0ebe21c83ae86fb11a41bec02706fb03c41bec74f06fb16f41beca9706fb17ac1becab106fb17c41bec5e706fb02741bec06f06fb10ec1bec74d06fb0df4240c8c70d9d11a62348481959a1206013848181e2120613b82b288d3009c234c0f108d31d3c234c5f108d3179c234ca9708d32594234ca2308d30b54234c2f711b9009e56580278eb2009a1d7c74d075f156c1d7c0bb075f0df44c6433f89e615a219ec0e3067b039448e40af899e15e201ac0af006908b6067822d89960b5a0d9c7851361045e51587d880b32c7c2b44027820e009e3a280278bce009e2f880278e9e009e55e802780b2009e54b80279556009e2f58027813a009e08b80278872009a0d0c3c3094505c6475817194d205c614b864e804f2af4013c28d004f1d34013c027075d0236285808d811a0cfa092c661024b1394092c10b024b049419e401980760062013c0ef004f2c24013c1dd004f02ec013c0b3004f0f74013c0ad004f02dc013c9a7004f2ac4013c171004f08b4013c523004f147c013c23b004f29a4013c8eb004f0b54013c1a1004f06cc013c45b004f0b24013c405004f128c013cac3004f0ee4013c59f004f11a4013c7c5004f2adc013c02709032ae4240c5f30c8d11a655e84698e3211a63fb84698b5a11a631784698ba611a626788c88593152c164c49307a906860d08882845b03bc116cb09045b02ec116c0b3045b0f74116c0ad045b02dc116c22d13090a36215828d8b5e15da116cab1045b1d4c116c481045b120c116c479045b1a0c116cacf045b0cfc116c2c9045b0234116c3e7045b142c116c33b036505c655e8171956205c62d58171851a05c611681718fee05c62d781718e3205c655b8171823605c60d9817188a205c622d8171804e05c601d8171959e014624080518622128a013cab7004f05c4013c02700a303cc028c05108d30c4436643af8e9a0ebe05d83af81660ebe1ee83af815a0ebe05b83af934e0ebe55883af8ab60ebe40883af8fa20ebe41983af8c9a0ebe19283af863a0ebe19183af86220ebe1d7846994d211a617b8469899a11a656184698a4611a616a846988d214062b48501852e1406146850190321406567850190021406341833e822f2af408bc059022f2a5c08bcaab022f1d1408bc107022f1d3c08bc5eb022f2ac408bc09d022f01bc08bc74d022f045c280c7a90a0314043f3cb1f0fcf147c3f3c23b0fcf06ac3f3c1b10fcf116c3f3c1150fcf1a0c3f3c8870fcf13843f3c4a30fcf132c3f3c3b90ac1140628087e7845a1f9e0d587e783621f9e22887e788b61f9e08a87e78d061f9e44387e789c21f9e25187e789961f9e1dc85688f5302743d4c5eb0f532ac43d4c06f0f531d343d4c0b30f5323743d4c43b0f5320443d4c4cd0f530e4c3d4c8330f5329a43d4c5230f5314043d4c5690f5308b43d4c4930355045e03781178832045e31c8117881e1fb202cc74f00b3259402cc11700b3289402cc52300b32af402cc0590f5311043d4c43b0f5305a43d4c1dd0f5303d43d4c5b50f532adc3d4c8a50f5316bc3d4c5ab0f53236c3d4c3d90f530ed43d4c50d0f5312d43f34059813a01662f580599562016603780598e9a01663a7805992ca016608b8059944a016629180598e8a016655e80598f52016621d805983ba0166077805981da01662da8059914a01662d5805991b601661ef805989020166241805988f201663418059834e01660d8805988b60166015805989ca016625f8059880e0166567805980b2222610c8889801a009a3d4c06f0f530e143d4c4190f5304ac0d3401982e2006600c80268ea7128c3a9c3b90ac5045e2f581179562045e03781178e9e045e08b875388561d4e2078753883a1d4e55b8753910e1d4e2208168822f027408bc5eb022f2ac408bc06f022f1d4c08bc74f022f259408bc523022f1d1408bc5e7022f17c408bc107022f2af408bc639022f299c08bc385022f23ac08bc43b022f0b5408bc1dd022f16d408bc2f7022f16ac08bc501022f05a408bcab7022f1ea408bc647022f180408bc11715711ea655887a9956e1ea608d81668c8f010c323c0450c8f2b0c323c59f0ba51406323850188b61402323c8870c8f03ec32347538e9e1d4e4b287538e8a1d4e2f387538be21d4e53f875394461d4e2da875385aa1d4e17b88dc8e8b2b2c3a2c7450ea71d4c3d4c8c50f511d363a680d88f532af43d4c5eb0f532ac43d4c06f0f531ea4444c5031113103c444c41d11130fc4444c5af110f0f9c443c79d110f04540d847a98bd61ea655887a980de1ea604e87a986aa1ea61ad87a991ba1ea62dd874d9612) (ReplayFast.packedGroup 6 0xcb200dcacb0037008c00dc5eb00372ac400dc01b00e32b14038c07102b702740adc15b02d506260ee81898c820a9a0adc25b0047056c011c02303132af40c4c5ab031317ac0c4c01b03131e840c4c94d03132b140c4cab103130e042f1415b82b606265548abc82b717ac0adcab102b7006c0adcac502b701c40adc25302b7056c436416b81e21a420b0c8e902c3288c53840238046058600d816193262b12092c0e3024b0a7416940898a1202260448578820b041455e411b8c820d0a082c6410a790236617808d836e30c202ec5771579016e0b58abc804717ac011c01b00470234011cab100472b14011c3810047008c02dc59500b707742f140238036008e56280238702008e55e80238bd6008e0d180238476008e55480238f42008e55880238046016e391805b87a6178a011cacd0047006c011cac500470e04011c09d004717ac011c08d0047068c011c23b00472af4011c7a100472ac4011c07100472adc011c11b00470174011cac300470494011c647004721fc011c8c100472ae4011c4cf00470414011c02300b7112402dc3bb0311008e2168023956e008e55c802380ba008e55880239332008e022802390c2008e0b080238e72008e1108023858e008e02d8022820b133c082c0af020b04142844125956e0496215812483132b140c4c45512f5049604e81258bd60496558812580360496562812580e2049655b81258346049608d812580ba04965618125957a04962f88125811a049611d8125955204961c081258f420496092818983ba178a092cab7024b046c092cacd024b2af4092cac5024b0edc092c8a5024b1c44092cab9024b236c092c995024b02bc092c16f024b1414092c35b024b174c092c13b024b06dc092c19b024b06b4092c12503130f0c0c4c0d703130cf40c4c29d0dd90496562812585fa049617c81258312049211dcac504772ac411dc071047721b412941a3811a068e55e81a38f42068e2f581a39562068e00d81a3958a068e03881a3813a068e0ad81a39552068e38f81a3866a068e1e981a38912068e3d581a391b6068e56681a38702068e2ad81a381ae068e19e81a38476068e1f781a39586068e0d1831284772ae411dc29d04770f7411dc42b015d05ae54b84e282b72af40adc28d02b7006c0adc661158904961618758820f2304561408d957a02363d0808d8bd60236558808d80360236562808d80e2023604e808d87020236476808d83ba02360468107952e041e1e981079236041e55c8107820e0496129812590da04962b881258cc604962358125832605aa083c347020f22bc083c5af020f1164083cab7020f23f43ac408d8bd6023600d808d958a023604e808d84a20236558808d870202362c8808d959a0236038808d91da02360ee808d957a02363d0808d811a041e43681079552041e25c810787a6041e55b81078cc6041e08d81078476056a046cab1011b0e04046c591011b02ec046c0b3011b0f74046c0b7011b01c4046c8ed011b03b4046c0ef011b2af4046c7a1011b0d1c046c459011b0a34046c317011b24ec046c7e9011b128c046c051011b03f4046c483011b041c046cacf011b1c64046c501011b0f54046c2c9011b0cec046c5c1011b0494046434795521e7a1a1caa108c900c6018821e855f1364157c3570af10a561b182958c260a564b8869684c72b34131c45704c71134116421986c615e2013c241004f015c121401b804e006e131801a822b045410cc179036105a62658169899a05a61f38346828f134449b40a58b760292007c063001d0506037856e8263115c098cacd026325dc098c4df019d04a618181299c2604a615481299c5204a60008642820f2adc083cab1020f0144083c4a3020f0444083c483020f1d4c083c435020f018c15740a58e82029602b824080c3145c55c401b8036018655e8061804e018608380618bd6018655880618f520186037806184de018622f80618fda018609483a480372af400dc74f00372b3400dca9700371e8400dc0270037041c00dc5eb00372ac400dc09d00370e0c00dc7e70037006c030c06f00c3117c030c43b00c30a54030c74d00c303bc030c0ed00c316d4030c91b00c3172c030c1a700c312a4030c4a100c316ac030cab900c300ac030c061014b08cc052c23b014b04c4052c311014b221c052c541014b12fc052cacb014b2b3c052c78f014b139c052c0a50431006e565801b957a006e3d0801b804e006e1c1801b8e9e006e566801b952e006e3f3801b82d2006e083801b8bd6006e558801b8be2006e2f3801b813a006e00d8141894205061918141862205061c18141957a050654b81418282051e55c81479236051e0ee8147804a051e2a08147918a051e258814786861b220a0cab7028304d40a0c141028f051c263c4c70a7703b429dc5970a7710d429dc0b70e99131e2ad84c781aa131e056843480371f9c00dc02700370e0c00dcabd00371d3c00dcacd00372a5c00dc7a1003717ac00dcab10037027400dc4570037113400dc75900372ae400dc91b0037077400dc64100370a5400dc0d500370e0c00dc0350037113400dc457003714ec00dcab7003702ec00dc0b300370f7400dc3cb00370c4400dc0630037063c00dc01b098f005c26347e784d6009a3d4c28d15951e4e0258793809e09123a7c0270e9f1d3c3c9c9590f27)))) (q (q (ReplayFast.packedGroup 6 0x1406134850183861406253850183fa14062808ab28a5316ec0344501825614065588501825e140655b85018b461406362850181e21406097850187e2140625b8501825a140655c8501838614060ee850184ca14063f785018b5614060ab8501959a140603485018b76140626c850180fa140610c85d280d32ae4034c1c300d3091c034c92b00d3064c034c0690951055e55c81578a02055e267815782ae08821b9c79706e7046c1b9c37b06e711fc5664353935e0d4a014c02906e50e9e4d7837285bf0b7c675431b85be33a2156c2ad19d10b8e171831a84ab09544d84329874e0ca2183c30712050c16182895c86a70d4c4b143738a52258a1a8c35113050dae1b5837284cf099c2fd41438176050a0c7c0bb031d08ce1198ab4887710ec55a45518aa22b2a200c4d1080122264448ab482f71ecc0bd40a3924a2ad203ec07d0145191e54a8646921f2504566406983ce01a2275c4eb1579212e4258ab68d231a4455a46e98dd22ada309caa10c25181e07b86068a7714ec55b45178a2e2ad20a4c1dd02910abe1578aca815f02bc5654227918a265a109c2270425105620a8aca91cb22ec4a448dd8e3224d22d3c5a30b4d198e3318ab281af035c55a474d8f4218ea312c74d156916162c28aca851f189456640eb851e03aa463c8c512c1205e40b8ac2913316ac4a6487990f22b2a275c7a709d71e5c19a40ff8e4603fe55b80ff8e3e03fe02280ff8b4e03fe0b380ff89d603fe55880ff80de03fa42dcab710b7230442dc8b710b72b0c42dc5f310b710cc42dc85b0cc52226326890891070464441c09f110712dc26f46298be618a23cfc7a70f3d1e4651187908917122c55b486d8cc621b630e886d916e06da425c957109719d435e482f825e20be095882f8ada20be558882f92ae20be2d1882e8c2b046430ac1c30c2b0a2430ac5b30c2b088430ac615109712d4425c51f0b6d185608c86158f6a18560e186158b66185612286158442185625a8615830218523fac4b50fd31d7c3f4c16f0fd31f143f4c4630fd30f9c3f4c55d0fcf031411f47a98f561e7e3cb833489171a1c245447588ea0b5a3c8c8eb14e11e3e4198a708f132acc3c4c6630f1318743c4c8b70be51e1e132878791561e1e2ef878793361e1e39b8787825e1e1e56287878532211a3c2cab30f0b169c3c2c6630f0b17cc3c2c8090f0b22dc3ea40a38102028e2d580a38f66028e2e180a381462ae208dc79702351a4603a86908f071e5c1664761825e1d8608c86c087f72b341fdc5f507f717cc1fdc0a907f508260e7820984120ae23a9c78912051d3e06681a68e1f073c2df427b958a09ee2fc827b8bfa09ee2f9827b906e09ee13d85da887f01d421fc1a7087f11ac2034037887e00de4cc803790c200da374c1211245198e09e866396a61602323c7a30c27190430946439572190e2db864391320b5a189c0bd0625184e3d987f88c0f181c55b46098132182609085ea8c0f03f4303c10f12a50ebe30f82d282f7048c0bdc10f02f7170c0bdcab902f716ac0bdc17b075f09141d7c51b075d17c608785f183960802000c791000300042f8c7f51c4d0bd656282f59c620bd22f5c2510c59049e3d98127824e2ae2262c4c51579052603b85fe824f1354093c149024d161e25b8740823b047442344ff90661ba202dcabd00b71e5c02d434f84ca0d3e037834f89c60d3e095834f8aa60d3e20c834f83ee0d3e562834f918a11a2196c029065b14a4196c963065b35a4196c015065b1b74196c37f065b1de4196c2ad065b1924196c4ff065b0dcc196cccd065b33ac196cd03065b0d44196c983065b3594196c6d9065b1df4196c787065b2574196ce05065b1e2c196cce5065b33fc196c34f065b26cc196cd61065b1b54196c77b065b1e14196c9b1065b3804196c29b065b385c196c129065b0c04196c4ef065b0d2c196c371065b0cb42c3c2e30b0f00742c3cc2f0b0f30c42c3c6070b0f18242c342bf857e0ae22f3ca210bcf262c53845cb931e172e4d182dc8b2b106448745918f2e0df22bbcabd0aef1c642bbc7a3066915c626a83e68adf1eec2ad453f825a14fe25e81f68a7b09942d040d781aa035e57880d68a77259c29dc5a90d79145e03a89908a030f9c280c2d70a03147c12244e782261e72119c06f04670364119c2330361138e13284e3825614fa06ec0dd09c7038c06a44df84ca07da1e9cabd07a707741e9c3d309bf2d8c3f744c784ca217a258c0c30481122604e8489906612264788489958a122603a846589760342224c021158510ee4cd843b8ec210ee562843b8466212a21ac265086b217c21ac5a10aa90eee27f837285eb0bd414d43af824e0ebe0ba85b6874b053c3b44375933611a217ec71f05fb01bc17ec2fd06eb08cc3a643478ae62ac21a1c4bb01b10cf641987de86270ebc19642fd80de198a17cc35d05f313fc17cc37305f3333417ccce505f333fc17cc34d05f333dc17cc32d05f31e0c17cc2e305f3315400e42c984ca22aa086c417021b1094086c10d12590b1e474870e8587097c2d0429d9376153a11dcabd04771ecc38841ad959a06b62ec81ad904206b651181ad93e60b520d1c409034712a40d1cac503471064234419b8e321fda0b8c37706e90456037811482d703cc0b7415b958a056e4d3815b8b9205c2038c37300e331ac27f402385c6) (ReplayFast.packedGroup 6 0x168c26fc47d09bf187426fc9f30ae511d6216847589f611d62b684de878321bc1e0cacb07830fdc1e0c251078325b41e0c685078301741e0cab707831b2c1e0c71907830f0423ac8b908eb2b2c23ac06908eb15e423ac3c911090f0638c83c188ea0f0656683c18f660f0656583c187ee0f0612883c192da0f061e088bd885222f618e8897910a15e21e0cacb078301a41e0c579078325c41e0c885078311f41e0c3c11209222e561888b8b5a222e476888b8bc6222e03b888b9562222e44588978d5e22c2365cab30d9721bc365cacb0d970fdc365c2510d9725b4365c6850d970174365c6cb112f12dc44bc891112f1fbc44bc0f1112d22e621488b98af222e618e8884912f2adc44bc05d112f1fe444bc7a3112f1fbc44bc475112f2b3444bc251112f1b2c44bc8c5112f2b2c44bc3f7112f168444bc159112f0acc44bc531112f29c444bc1b9112f2b1444bca21112f2ac444bc48b112f225c45cc429117325c423e48979586225e3ec88b080d32b0c034c25100d310b4034c40f00d31384034c3e700d31144034c9a500d3197c034cac500d301a45584891850a22463d98891959a224643c889185ae22461f388918a3e1cf2437c64115651a1602e8685956e1a16342885d8b2a2176565885d813a217604c885d813e217604b885d95622176559885d8b462176320885d92fe217645b885d8f1221762c0885d95862176002885d88522176169885d8af22036268880d899a2036566880d8f660fea3b7c5730f111cf6120873d921e16ea365cacb0d972adc365c2f10d972094365c8530d972ac4365c42910190a8615082dc8d0b0944342c96d0d0b2b2c342c5950d0b2acc342c8c10d0b2b0c342c4290d0b15e4342c31d110915862f2878888eb2b2c23ac4750ac32b142b0c2510ac325b42b0c3f70ac321e42b0c4270ac11656342876e8ac309442b0c2d70ac30f9c2b0c79d0ac300242b0c4510ac3197c2b0c1af0ac318342b0c8b90ac312a42b0cab10ac30c942b0cac30ac310b42b0c5a90ac31d8c2b0c6c70ec111f6559847d8b4611f630e847d8ba611f62f683fa88eb094423ac07508eb118423ac89708eb26044a2442784a2109e4b6842789ca0fde09683f7896a137a054c3f701531144054c45b01530c74054441f89d22aca1fbc26507ef22e41fbc34f07ef107c1fbc31d09410d3e23c834f91220fa20dcc265037304ac0dcc06f037321740d841b782261b2a054c4e501530fdc16b405d956e017602e80a9959602a60188ab280d321bc44e4031957200c638c803184ca00c63208031806201a604f806992fe01a62748069958601a645a8069885201a61578069918a01a60f48069896a01a60f78069843201a643a8069899e01a626a8069958a01a6566806991e201a62c8806987ce01a62dd806987d201a62ca823e80631904018cab900631c64018c26500632494018c269006300c4034c79700d30d3c034cab100d301a4054ca250153164c054c0a9036f14c456240a990ce1b82034c26500d32b34034c4cf00d31cf4034c0cf00d3148c034c069015311d4562406991e201a64b280698b9a01a60ab8069916a01a62c288b080632ae4018c265006309a4018c92500631904018c1c30063129c018c1fd006304ac018c4b700632ac4018c5a3006300c4034c0a900d301a40dbc427158901a6478806881532304054cac3015310a4054c2af01530864054c5bb01531354054c79d01530f9c054c2d701530674054c23f015305d445c4069956201a60dc80698c3a01a62f68069815201a648b80698b7a01a61928069958601a62148069910a06da018c4b700632ae4018c1c300632b34018c4cf00631394018c28900631584018c03100d111d62308475928a11d64d28475830a2602213c2650a6106de55c81b78ba606de0db8427880a109e45e8427843a109e228842688e711cc23acacf08eb11f423a4531862e104603a841188c221ca1fbc4110945017655c805d956e017602e83f7813a0fde58183f7813e0fde04c83f795660fde55883f78c820fde2d183f792fe0fde27483f790da0fde56183f786c60fde56583f788520fde41283f784320fde15783f783d20fde25a83f783de0fde26783f789aa0fde56683f782360fde2dd83f787ee14c6280853187ce14c60658531848e14c6124831887ef2ae41fbcab707ef1e8c1fbc66907ef0fdc298c6c50a63088c298c92b02a914061f381b0889f0b5c1b9c44f0a61017655c805d84ca017602e8373918a0dce0fe81c282af23140abc42d0a110176565805d8a020176559805d95720176132805d82ae01763cb805d86e60176078805c82af2adc0abc29902af2ae40abc26502af09a40abc1c302af129c0abc1fd02af055c48ac0f104911406562850191e214062808915922a24ce3cb8933907224ce003893386f62aca492c12d124b12d40fb49158a02245655c891584ca2456565891584d2245655b891583862456253891583fa24560958915956224564908915849224560ab8ab29207064406c4069957201a60e1806980d2240e49584e082af04bc0abc6c502af04bc0abc3f102af19040abc4b702af04b40abcab902af070c0abc26502af1fbc0abc5ab02af055c481c06912072b34481c5bb12071364481c07d120708642e945018a02240e3cb80f48bf716ac06745019572140613285019596)) (q (ReplayFast.packedGroup 6 0x91c10dcab304372ae410dc61d043721b410dc5950437230410dc21b0447088c213cac3084f012c213c2d7084f108c213c4b510490efe55c83bf83860efe55b83bf84a20efe32083bf905e0efe054831984e20c6212ec7b304bb2b3412ecab704bb212412ec84704bb1af412ec00904bb1d9412ec96704bb0b5c12ecac304bb21ec12ec5950ba5047655b811d800e0476128811d823a097639b825d908e0976097825d8876080208ec251023b168408ec7b3023b0a1408ec007023b097408eca71023b231408ec853023b1d2c08ec59502390976128825d8b4209761fb825d92da0976003825d8a46097612e83bf8e960efe25b835f959a0d7e116835f83021cf212ecacd04bb212412ec0090459055e4b381579586055e4628157918e055e0fe81578142055e1af8157839a055e16981578c3a055e2e98157800a055e12e85f282472b34091c84902471a8c091c9ad0247179c091c83b0247192c0ab4007800e2b2a034c17500d30594254400780d2001e1df80079572001e1288007800e048e0918427896a16ca003c069000f10ac003c251000f001c213cab3084f0efc213cab9084f0624213c18b084f0264213cab1084f025c213c09f084f0274213c427089f2304227c8b7089f22d4227c219089f2b0c227c1ef089f1364227c5a7089f16ec227c2d3089f0014227c44f09af09c426bc5ab09af084426bc5d509af00c43f7444f8386113e559844f9256113e46c8662884f01a4213c251084f001c213cab3084f0624213c099084f2ac4213c09d084f0464213c5a70c390efe56583bf800e0efe55983bf81320efe55883bf813a0efe03483bf84a20efe21583bf83120efe2ce83bf83460efe30e83bf8232169a0d1cab3034702640d1cab10347025c0d1c09f034702740d1c8b7034722d40d1c219034721740d1c1ef0347169c0d1c85b034716040b1c00502c72034169403d82c600f2053cab9014f2b2c053c4d9014f029c2bc400780d2001e00381a38c762ae2054cab901530f041104007800e2b2a02ccacd00b3139402cc05909ad001e559800784a2001e03480078be2001e00380a98152068e21581a38b2a068e45b81a3916a068e10c81a3896a068e26881a383460efe43c83bf89ca0efe16b83bf88a212a20d1cabd034719040d1cacd03471ecc0d1c91b03470fec0d1c74d0a4d02a603480a9800e02a612880a98152068e1df81a383462b321dfc42b077f109c1dfc3c90945068e55e81a38c82068e21581a38f66068e48d81a38fde068e3a681a38f46068e42f81a3896a068e08c81a38b32068e2bf81a3839e068e0d183bf82de0efe0cf83bf926e0efe25183bf878a25c20d1c42b03471a9c0d1c5bf03470f1c4b840a980d202a600380a9957a02a612880a9877e02a612880a98be202a621580a9834602a63d180a9884e02a6054844f8232113e251844f8952113e561844f8686113e192844f88321d8a0d1c42b034711240d1c863034707dc0d1c123034724ec0d1c4e503472b140d1c4a30347068c227c3c5089f0c74227cab1089f231c35a4449918a112625a844989ca068a0dcc1b915790efe55e83bf8c820efe21583bf959a0efe3d983bf92360efe3d183bf90be0efe25a83bf82320efe2cc83bf84660efe2bf83bf95620efe1df84498b4e112604784498832137a003c251000f01a4003c5f1000f10ac003c007089323a4224c8f1089323bc224cac508931024224c449089f2304227c8b5089f0864227cac3089f12d4227c14f089d1126128844983121122003c59d000f01a4003c42b000f001c2f5c8b70bd708642f5c4d10bd703c429845bd84a216f60e185bd878217aa298c2510a630acc298c8f30a6309dc298c5ab0a630fec293c6970a4f073c2cc400781e2001e1288007800e149e159852788fa149e55885278566149e13b85278b56149e0c485278856149e1a484df959a137e30e84df8ba6137e2f684df8be6137e1fd84df82c2137e26884df918a14221dfc189077f10ac1dfc5a3077d11f6128847d90c611f623a847d8f4615521dfc5d3077f18041dfc61d077f11f41dfc573077f13441dfc971077f00141dfc089077f0d541dfc3bf0c550dce215837388120dce02283738b4a0dce380837386e62b0a224c5f3089324e4224c5d308932d14224c7070891008629380218ba6008656180218b46008223ac25108eb197c23ac12b11290f0626c83c189aa0f062dd83c192560f0642a82468533094414cc1c305330abc3a040698b3a01a655b80698d0a01a60348299870e107a0dcc7a303731c641bd40698d0a01a65658069956e01a6128806992da01a61fb8069878201a60dc80698e3201a60348299878e0a62034c42900d10a6655b829980ba0a6656582998d0a0a66437829987820a66559829983720a6638c829987ee0a661288299853211d62988475958a11d61e28475894611d62138475959a11d61b08475958611d62de8475877e222a0dcc685037321bc0dcc3c103732adc0dcc05d03730f1c0dc429995660a66474829991e20a664778299958a0a662f982998532174a0dccacb03732acc0dcc475037309440dcc96d037316840dcc3c5037322140dcc4a10373128c0dcc881037314240dcc4610373109c0dcc8c5037315540dccac503732b340dcc7a303731e440dcc7b303731fbc0dcc2b3037306e426fcab109bf) (q (ReplayFast.packedGroup 6 0x2fe45580bf82c202fe0ab80bf817e04763f7811d8f660476142811d8216047608e8163800e058e128816382c60626562818980ea21420b1cacd02c721dc0b1c8f102c727340b1c91702c729c40b1c48502c70e7c4a340bf821602fe08c80bf823a02fe0ab80bf800e02fe12880bf915602fe05f8163958a058e03a8552817f21dc05fc8f1017f273405fc917017f29c405fc0f1017f29f4414402182c200860858021959600860ab8021800e00863d180218b3600862158021820a00863fc802186ea0086474802191de00861428021958a00862f98021817e0086010816282c309440b0cabd02c303c4153415784a2055e0ee81578c820a9a08ecab3023b042c08ec11d02af1ae40abc42d02af09440abc18902af04640abc16702af01140abc15702c323140b0c36d02c30d9c30e41578216055e2168157823a055e35c8157800e055e2ce81578e3e055e08c815782ce055e022815782de055e12881578312055e4e381579386055e0ab8161918205864568161843205861b3816195960586561816182be0586491816192520586558816180ea0586562816191e2058653881618bd2058614b876e82af042c0abc42d02af04740abc6b902af001c0abc59d02af1c7c0abc11902af059c0abc04502af09440abc18902af271c0abc9c302af19ec0abc5d302af18740abc20102af18040abc48902af29c40abc91702af0a4c0abc2fd068d0476559811d84a204760b0811d918a0476085811d82ae047608e821b885a086e320821b86ce086e08c821b86da086e30e821b808a059a0b0cab302c32b2c0b0c1610437055c10dc6410437042c10dc88304371fbc10dc7b304372b3410dc285043710b410dc2510437092c10dc09704370a5410dc3670437086410dc4b504350a560ab829582c20a5632082958fde0a56125829581320a565588295813a0a56085829582320a562d3861c8497042c125c7b3049710b4125c0070497092c14ac2511155092e085824b8b32092e0e6824b87ee092e128824b8be2092e441824b959a092e142824b800e092e125829590fe0a563b1825d914609762dd862484972b34125cac304970d7c125c51f04971484125c2d704970b4c125c35710f505860ab81618c82058608e8161885a05860858161800e058612881619156058612e8161813a058604c816192fe05865588161958605860b0824b959a092e13b824b817e092e08c824b8692092e125829582de0a5633d829581960a562ca829586ce0a5643d8928817f25fc05fc09f017f027405fc641017f042c05fc007017f094405fc7a3017f166c05fc93f017f0dd405fc8e9017f23bc05fc523017f2b1405fc789017f24e405fc045017f0d9c05fc0bf052b07a43a041618c8205860b0829586921e2212ec15704bb047412ec42d02c7058c12ec0f10495086e0b4821b899a17ba0b1c25102c7001c0b1c10b02c722ac0b1cacd02c7191c0b1c61302c705840b1c74d02c7042c0b1c11902c7059c0b1c04502c716640b1c1cf02c72b340b1c7b302c709440b1c00702c722ac0b1c64102c71e240b1c29502c712240b1c4df02c72ac40b1c47d02c703c4159414b899a052e2a48740817f165405fc219017f02fc0a54157957a055e128815781e20a9a08ec42d023b042c08ec6bb023b2b2c08ec21b023b0a9408ec11d02af02740abc09f02af025c0abc41f02af1e240abc66302af2acc0abc8b702af058c10c411d82160476003811d84a20476455811d84a20476085811d800e0476565811d8be20476152811d843604764b3811d958604760ab811d8fde04761db811d850a04763d9811d8f460476566811d82320476441811d90be04761fb811d918a047608e825d958a097603a825d8982097616b825d86c221ea0abc2a502af086c0abc0f102af2acc0abc15704bb2b1428b415781e2055e0858157885a055e0ab825d916e097610c825d89a214c20abc10b02af001c0abcacb02af259c0abcac302af1aec0abc6ab02af10b40abc25102af055c12ec3a304bb0e2c12ec46904bb12d412ec4b704bb134412ec25d05a31f34168c70f0b310a9655e82a581e20a9612882a684bb09c42de421b843609763208ab28437077410dc251054d042e565810b82162aca091c42d10490476478811d94e20476291835e82172adc085c00702170944085c18902170474085cab90217070c085c18b02171c8c085c3190217042c091c09d02470264091c09f02472ac4091c5a3024721b410d410b800e042e55b810b823a042e55c810b8316042e391810b84a2042e0e1810b894e042e0fe810b8216048e25b83be823b094408ec189023b2adc08ec59d023b0474091c4e910b9047655b811d84a2047608e81238b46048e5588123824609760dc825d82560976037825d89761892091c12304bb094412ec0f10565047655b811d800e04762ce811d8e460476128811d83120476152811d8fde04764b6811d87ee047612e811d825e04760fb811d896e047608e82d1878e2242152c123054b0944152c0f10565048e0038123956e048e2ce81238e46048e3c3812384a2048e0c481238b56048e3f7812392d6048e13b8123854a048e3d18123959a048e23a81238b42048e55881238b46048e24581239096048e09182d18e960b4646282d18bce088e42c82d08437087c10dc4d9043716ec10dc92b0437) (ReplayFast.packedGroup 6 0x584018c16300632684018c26500630464018cac5006319cc018c57f0063023c018c37d00632594018c6b700632b34018ca2d00631124018c05700630804018c09d00632acc018c1570061058e04481638df205860b08163800e058e08e81638f2e058e1bd8ab282c302240b0c0f102b902260108089959602262158089811205860ee816182c2058e5658163800e058e08e81638f2e058e0b181698a1205a646d871082c705a40b1cacd02c705840b1cacb02c7001c0b1c11d02c71e5c0b1c8c502c712d40b1c46902c72b140b1c18902c7058c5594189800e0626044818982c20f4a0b4c08902d307740b4c16102d3164c0034089956602260b08089959602260038089823a02263cb8089804202263208089811205a64528169957205a60b48189885606260108189959606260038189823a06263cb81898a1206262688189899e062656681898a9e062651281898dc2062656281899342062656581898a12062626a81898e3e0626204818988ee06263b481898b8e07ea0b4c00702d304740b4c79702d300840b4c8c502d312d40b4c3ed02d311a40b4ca2502d32b140b4cacd02d310ac0b1c00702c704740b1c79702c719040b1c8a502c72ae40b1c02102c726840b1c1b902c71c7c0b1c40902c711e40b1c47112950226010808995960226215808982c202260038089823a02263cb80898f3e02263d48089866a022655c8089959a022646d80898b56022605780898a120226044816392de058e29a8163923a058e2618163824a058e13283e282c303c40b0c02102c304640b0c00702c304740b0c79702c30b1c0b0cacb02c310d40b0c09d02c302640b0cab102c32acc0b0c5a702c3055c0b0cab90499055e55981578c821e2208ecabd023b03c408e410f821e055e1008157809e05ba08ecabd023b096c153402180422b2a08dc63301a501763298acc80432adc010c0070043008402ec59d00bb1e5c02ec05d02371c8c08dc11b023b0dec559411b800e046e55b811b8042046e55c811b8b3a046e02e811b84b6046e391811b9566046e08d811d959a0476078847e82170214085c1c70e75008600380218b3a00863cb80218042042e559810b800e042e488810b81e20572010cab300430474010cab700431674010c7190043001c010c79700431904010c10b004304ac010c0211561042e132810b928a042e562810b91e2042e2aa810b83ee042e45a841e80432adc010c59d00430994010c00700431e9c010c79700432444010c64100430b1c010c0210217253c085c5a3021704bc085c10b02af22d40abc41f02af0b0c0abc1fd02af20e40abc78302af055c0b0c9db02c317cc2e94157956e055e1ff81578412055e4b486c0823b001c08ec59d023b1e5c08ec7a7023b1fe408ec6411565008655980218b4600860ee8021804204762f6878880432acc010c5a3004104361118ab6821704ac085cab10217096c085c96f021707bc085c8e9021723bc085c0210b4102fe2ee869680430774010c5610c6d001e55980079596001e05f80078216001e01080079572001e0e18007800e0436128810d821a04764bf811d95860476219811d823a055e39181578e3e055e08c81578fea093a08ec09f023b025c08ec97f023b2b0c08ec641023b2ae408ec251023b0c6408ec119023b16cc08ec4b5023b10cc08ecab9023b070c08ec251023b0abc08ec299023b16ec08ec2d3023b149408ec1d30c85043655c863a817f008405fcab903150086559802182160086003802184a200864558021817e0086010810d95960436085810d8b2a0436460810d95860436219810d904a043625a810d918a04364a1810d915a0436003810d84a20436086811d8e46047638f811d8dd20476558811d823204763de811d82be04762ae811d80ea0476562811d90ee0476478811d8bd20476538811d852e04762b98784821b02fc086c021021b2b2c086c10b021b1654086c8c1021b2b0c086c433021b2094086c4b7021b12d4086c943021b2d4c086c251021b043408ec7ef023b0a1408ec7b3023b2b3408ec87b023b133408ec169023b0f9c08ec521075d0436085810d804204362ca810d95960436460810d958604364a1810d8866043605f810d89a204365a9810d916e04360d1810d81e214c205fc251017f001c05fc10b017f2af405fc8ab017f008405fcacb017f165405fc8c1017f2b0c05fc433017f209405fc8c5017f250c05fc4d1017f2d4c05fc8ad017f22dc05fc119017f0cc405fc285017f09c405fc277017f0fec05fc3fd017f1a5c05fc47b017f073c05fc2d5017f166405fc1bd017f026405fc581017f1c1442d4021804202fe0ab80bf821602fe56580bf918a02fe12880bf86da02fe30e80bf823202fe15580bf8b4e2ac2010c1570043042c010c00700430944010cacb00430584010c021017f1c8c05fc71f017f22ac05fc119017f03fc05fc0bf021b299c086ca71021b1f24086c11d021b2b14086c3a1021b01d4086c46b021b1154086c10d02c705bc0b1c67b02c716640b1c34302c7073c0b1c3c702c725c449b411d8e3e047608c811d84a2047607f811d817e047643b811d922e0476149811d84a204762e9811d8c3a0476300811d813a04762b9811d8b32047617e8ab0817f094405fc8e9017f23bc05fc4890c5100860858021800e008612880218042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1e1e8838781760e1e27d838789e60e1e11f838782de0e1e25f8568855307a4154cab705530464154cacb055312d4154cab905530514154c75f05530f941544285918a0a163918285956e0a1638f828585920a163cb828589360a1608c828485eb2b2c17ac5ab05eb1ecc17a41979596065e25b81978b76065e06b819783d2065e11f8197832e034a1a9cacd06a7133c1a9c55f06a505165658145896e051625a8145957205160e18145858205163a08145848a05161108145814e05160a283e681072b2c041c4b70107020c1c3c097070f07341c3c0b3070f18441c3c90304010dee2f9837b91ea1fea18ccacb0633001c18cc35506330f4418cc42b063302c42bc40c786ee031e56580c7896a031e2cc80c7812e031e06383198dd60c661ee8319847e0c66215831990fa0f9a03dcacb00f712cc03dc8c500f71e5c03dca6f00f7289403dcacd00f712d403dc00700f70a1403dc09700f7182c03dc27100f7204403dc4fb00f713cc03dc16700f705bc03dc56900f700b403dc4bf00f701ec18cc06d063301940d8428595960a162598285918a0a163cb828594de0a165128285959a0a1625b8285896a0a16100828581ae0a16019828584e20a162e0828589f60a16279828485eb261412142c189aa0b0626c82c187ce20f2046cd97011b3564046c029011b35a4046c6dd011b1dfc046c753011b0054046c777011b1de4046c0bd011b1924046c3bb011b068c046cd03011b0d44046cd65011b1b64046c77d011b1a0c046ce05011b1e2c046cccd011b0274046c1c3011b2b2c046c4b7011b2314046c007011b3a7c046cce5011b33fc046c439011b3584046c6d5011b1dec046c1b3011b3804046ce17011b04a4046c301011b13bc046c34b011b0dc4046c023011b0b04046c01d011b0204046c2f5011b30c4046c08d06331d0418cc809063323d418cc31906f3185c3ea437582320dd655c837595960dd625b8375899e0dd630a83758f2e0dd623f837586a60dd63058375905617021a9c841066905ee565817b918a05ee1bb817b893605ee3cb817b8e9a05ee04b817b83d205ee375817b818e05ee1ee817b89b205ee11f817b8af205ee0c0817b82f22182098cab702631134098c457026316ac098c9530263181c098c35302630cac098c17b02610c2e17e830b8f660c2a1b6c1cb06db05e41b6c28b111d0d5e037855a86a713941a9c4a506a71134366434986721d021a3c07510d50cc61c88331872e1baa17ec5ab05fb1e9c1bc42df8b820b7e272828e80570194015c1b1005700ac06842d184020b4606a82d181ba1882142c2850ad109ae08c826b870609ae13582d188be0b460a082d195620b4619b82d18b4a0b4621682d192aa0b4629f82d1897a0b4633d82c7804a150202ec05d07550b1633f83aa85871e941d5429989460a6614c84a0855f11441f442ab8f2e2292154c3e7047d0a9651282a58f5610f214cc45b09c9036e1c080db80ea036a083cd59020f3434083c35d020f0eec083c31b020f0e9c083cd69020f0054083c6dd020f0dfc083c779020f3824083cac3020f001c083c4f5020f3a7c083cd97020f02f4083c183020f1dfc083c01d020f340c083c753020f0b8c083c351020f1eb4083cce5020f3594083ccff020f1b64083c439020f1df4083cd61020f1a0c083c6d5020f261c083c77b020f23ec083c1b3020f041c3eb419383260b1214bc45b07f10a56003890685270c5c208428588ce067a13bc41904ef266c13bc57f011d09c625b8271918a09c600382718f2e09c61c2827187da09c61e88271944a0c2a0bdc54f02f509360d2855a84971e5c36b4223837608a210dc23701a908660f3823e80db05bc036c16700db01b437d4209800e241a0f2c7f30e8106f668183528347333416f416191362b2a09bcab7026f16b429c4107908a1e32003c007020f2aac2ce40078346001e003810784d6041e56581078966041e17881079562041e10481079566041e2d18107813a041e0de810782c2041e0f281078436041e09b81078dce041e10c810785ae041e2118107820e187210dc00704372b2c10dc4b30437058410dc20904372acc10dc5850437141c10dcac30437165419941e59596079645a81e48413001c104c26b04132b2c104c4b304130bc4104cab1041306f4104c4dd04132acc104c2090437138410cc453043314642a042099596082645a81e58712079656281e5885a079621488b0837b2b2c0dec007037b12cc0dec1bd03cb20940f2c3c50a5d074e2d681d392ce1af20dec161037b001c0decacb037b12cc0dec825037b16540dec1a3037b107c0dec1a3037b06f40e9c7230b3906f600381bd959606f625981bd84d606f60fb81bd904a06f60d181bd956606f656581bd8ada06f64b381bd86c22b0a0d1cab30347001c0d1c26b03472b2c0d1c4b303472adc0d1c2ab03472ac40d1c161034722d40c5cab70317131c0c5c119031707ec0c4c09d031307940c4c5a70c3905a63ca816991b60cd20b1c0e501a50586003816184d605861c3840a82af0cac254411d9d220cb2044c1bb105900c623984a880430c0c15440078042001e56580078856001e04480078832001e01080078592001e2508007800e00c61e28824800f0084003c089000f0b24003c419000f2b2c003c00700630474018c79700632314018c4b50063) (ReplayFast.packedGroup 6 0x2b2c03dc42b00f7003403dc9a100f72b1403dcab300f7046403dc4b300f712d403dc8c500f7001c03dc59100f72b3403dc8a300f701ec10ec57f043b0874119c09704670264119c60b04672044119c64d04672ac4119c3d104670d8c119c4f304670cdc119c56904671ae4119c493011d0876006821d95960876215821d800e08764d0821d958a0876259821d918a08762c8821d959a087603d821d80a2087608c821d8afe0876451821d8f2e0876559821d840208760ab821d836a0876561821d8e0e0876561821d82320876565821d896e087625a821d800e08762f1821d803e087606a821d8ab60876168821d9562087601a821d80d608761e7821d87a208763ff821d81e60876192821d86c608760b7821d8d721ce20b4cacd02d309a40b4c1c705bd055e56581579146055e25a8157918a055e3268157870a055e0e88157883214aa03dcacd00f71e5c03dc8c500f72b2c03dc00700f70a1403dc49b00f7182c03d40c78f46031e3d480c78fe2031e0b485fa80f70f3c03dc3d100f7125c19f400d95960036215800d918a0036003800d80f6003600680c78f46031e22080c7832e02c61aa80b18af202c605883d0801b0034063c07b018f001c063cacb018f10ac063c0c702af19840abcac502af04640abc4b702af12d40abc8c502af15fc0abcab302af0d0c0abcac302af1c1c0abc03102af02740abc09702af07a40abc2f502af05cc0abc4d102af13cc0abc1c902af0f440abc60b02af0cc40abc24502af20840abc23f02af034c0abc19502af05e40ab41c9812e072656581c98c9a072606681c989a614020b9cacb02e715e40b9c50502e70f740b9c13d02e700141bd4031959600c625b8031896a00c6100803192da00c60e6803185ae00c6444803186aa21f2006c07b001b031c006c119001b2b2c006c42b001b12dc006c4b5001b2ae4006c145001b0924006c62d001b070c006c5ab001b0a1c006c097001b0b04006c335001b15e4006c7a3001b0d54006c57f001b1d9c006c3e5001b028c006c5b7001b08fc006c06b001b05cc006c21d001b0654006c179001b0034018407b959601ee215807b818e01ee330807b958a01ee08c807b896601ee462807b8f2e01ee2c8807b92ca01ee566807b945a01ee451807b80a201ee119807b8f4e01ee559807b866a01ee433807b856601ee23f807b907201ee1c2807b850601ee2f1807b91ea01ee558807b8be601ee0e4807b8b4e01ee03d82b185620b2e04b82cb8f8e0b2e1b18270856310ac158c55b05630934158c01f056301ac158c06d135507262f981c9800e07263cb81c9918a07261c281c99596072625b81c98b4607260e482b1813a0ac604b82b184e20ac61b1813c83930724158c2d1056323e4158c3cf05630f44158c6ab05430d8c19b4233959608ce2158233818e08ce3308233958a08ce2598233918a08ce2c8823386ea2b32063c8c5018f0a84063c0c704671e8c119c49b04670c640cb40c78542031e55980c79156031e56580c78856031e25b80c7918a031e4d080c7958a031e0bd80c79572031e1a180c79586031e38380c790e2031e11980c7867a031e04e80c78132031e0f480c792ce031e10980c79562031e06382b185ea0ac644e82b1939a0ac63ff82b188420ac618c82b18a0a0ac640782b18b760ac62ff82b189a20ac615882cb8c620b2e03b82cb85960da6371822886872b2c1a1c4b70687001c1a1c361068706d41a1c38b06870c741a1c37706870f341a1c083090d0cf608c833d95960cf63e9833d808a0cf64d0833d958a0cf6455833d89660cf625b833d896a0cf6462833d90e20cf6119833d812e0cf604c833d83d20cf6558833d818e0cf61c3833d8ffe0cf618c833d8f220cf62ff833d872e1eea119c9a104672b14119c87104670464119cacb046712dc119c59904670d0c119c233067b073419ec077067b2ac419ec889067b1ffc19ec33d063105ee4d0817b958a05ee08c817b959605ee215817b896e05ee25a817b800e05ee0bd83698c120da60e183698c760da61608369836a0da655883698fd20da62bc836995860da64b3836986c60da6438889c854322ac150c11905432b2c150c42b054312cc150c4b505432314150c00705432acc150c797054320e4150c49b054329bc150c1b5054328b4150ca25054328ac150cac305432b34150c70705430dd4150c79f05431e9c150c2b3054311fc150c2830543241c150c22f0543178c150cac505432ac4150c7ff054323d4150c5f305430f1c150c16f054301ec150c36905431efc150c8d705431a84150c76d05431cd4150c2a104c10f1e56183c78ffe0f1e21083c792ce0f1e46683c784c21a821dfc60515950a764b4829c86a72b2c1a9cacd06a7182c1a9412392ce048e48c8122875f1e5c1d7cacb075f0cd41d7c7a9075f236c1d7c8cb10810eae55983ab8bea0eae2f28580872f2acc1cbc09d072f2b2c1cbc389072f0d8c1cbc355072f04f41cbc5ff072f17cc1cbc07512e90e2655b838982320e265658389800e0e261e5838987a20e2603c8389848a0e261218389847e0e26069838980720e260c0838982fe0e260bc838980d60e26430816a848b0464122cacb048b0f94122c5bb048b09141c4c7b5071302c41c4c181071321842bc438795960e1e25b8387896a0e1e0038387959a0e1e2e083878dda)) (q (ReplayFast.packedGroup 6 0x13ec0bdc20102f705a40bdc1d102f7015c0bdc27102f710640d7416989e205a65668169896e05a625a816989ca05a627081698ad205a62288169872605a621782d082af2b340abc8c502af055c0b4c89302d312a40b4c41902d306740b4c3850ab5055e5658157896e055e0038157959a055e4518157896a055e100815782ae05a61688169879e05a61e8816989e605a62b4816989260d3a07ecacd01fb2b2c07ec4b701fb12d407ec26901fb05a407ec4cf01fb139407ec20101fb15a407ec40501fb04ac07ec5c101fb2b0c07ecab101fb000c07ec59f01fb031c07ec42d01fb138407ec33701fb114425240c78af2031e1d984a280c30034030cab700c32acc030c79700c32b2c030c4b300c32314030c00700c31a44030cac500c3092c030c59100c30184063cab9018f1e7c063c15d018f0e14063c1b5018f178c063cac3018f2ac4063c5ad018f122c063c7d9018f1afc063c51d07fd01865668061896a018623f806184d2018626780618bf60cd2025c4950ad10036006804b83ba012e078804b809601863d18061915e018603080c783d2031e06080c7818e03f644c8242818f07bc063cacb018f10ac063c4b3018f12d4063c8c5018f0aac063c3af018f2ae4063c71f018f1f14063c0fd018f23f4063cac5018f1644063cacd018f182c063c4e5018f133c2b4406180c2031e31d8ab880c3012c030c00d00c303c4030c061018f031c0bdc71f02f72b2c0bdc4b702f71e8c0bdc5f102f707740bdc42b02f712d40bdc91b02f722640bdcacd02f708b40bdc40d0e79031e3d180f480c30774030cacb00c310ac030c4b300c312d4030c8c500c30aac030cab900c3229c030c0c700c31c7c030c21d00c32b14030c59100c32b34030c4e500c30684057404b801a012e559804b81e2012e0ee804b9596012e215804b8966012e25b804b896a012e462804b8232012e4d0804b958a012e0258061813a018604c806183d201860658061818201865588061834e01862d3806188320186030817b86da05ee121817b8a0205ee2d5817b8c3a05ee3f7817b86c605ee0bd82838af20a0e44b828390f20a0e1608283863a0a0e566828395720a0e56182838f2209161d5859e80c32b2c030c4b300c32314030c79700c30aac030c59100c32ae4030cacd00c3133c030c60b00c32104388404b9342012e717804b958a012e08c804b9a1a012e003804b801a012e078804b9b8e012e622804b9566012e584804b83ba012e565804b8856012e259804b9e06012e25b804b896a012e462804b9df2012e74f804b9ab2012e00a804b8402012e0e7804b809601866cb806186da018605e80618306018607c80618c7601860e680618b1e01863248061805201863f1806185ae018655c80619ae201863e180619ad2018632c80618eee018636e8061803a01863bc80618efe0186635806188ca01861b580618046018617180618ea6018603b806180de01860d1806199ce018655880619a06018667f80618b4e01861a88061887201861d580619aca01866b080618db2018636a80618efa01863bd80618d0601860d980619c0a018670080618f16018670b806180f601863f7806182f601867708061846601865668061858601863698061891a0186094806185360186180806187520186277806180c209161a582458bda0916404824586e209162c182458d623372119c29904670f0c43c417b959605ee215817b939605ee4e4817b8e4605ee0b7817b82be05ee1c5817b8af205ee1b1869480f72b2c03dc4b700f712d403dc5ab00f71ecc1af404b8556012e2c8804b82d22ae2006cacb001b10ac006c4b7001b12d4006c8c5001b001c006c00d009701ec025c71f00971e8c025c71900971104025c1b500972b0c025c17b00972acc025c707009702c4025c5bb009708cc025c09d0097025c025c1e9009707bc025c23f009705bc025c40d0097012c122c4bf048b16dc122c2d7048b1024122cab9048b057c122c173158908ce0038233959608ce215823380f608ce3d18233918a08ce2208233816208ce25b8908816302c4565417b801a05ee0bd807a843b0c5c10ec8d5043b220410ec79b159905ee565817b800e05ee3d1817b918a05ee220817b836a05ee561817b8e3205ee38f817b885605ee259817b896a05ee08c817b8df205ee378817b8cc205ee46e817b8f3605ee562817b808a05ee566817b864e05ee087817b849a14aa03dc00d00f72b2c03dc42b00f712dc03dc4b500f7231403dc00700f7268403dc11900f72b1403dcab300f701ec0bdc17b043b0874119c09d0467025c119c099046707a4119cab10467169c119c1c9046706d4119cac3046708cc122c2f5048b05cc122c4d1048b13cc122c3d1048b182c122c331048b0914141c821050708fc141c17905070cac141c4a9050706540694233813208ce5588233813a08ce08c8233828a08ce154823387ca08ce3588233872a034a0e4c09703932b2c0e4c4b503930ddc0e4c1c904670f742bc421d9596087625a821d8232087607c821d885600c20bdcacb02f712d40bdc00d02f704640bdc07b02f703e40bdc42b02f726840bdcac502f72acc0bdc4b702f723140bdc72302f705ec10ec0ff043b2ae410ec343043b2b0c10ec031043b027410ec097043b07a410ec173043b13cc10ec1c9071103e607c82ae80f7) (q (ReplayFast.packedGroup 6 0x184038c96d00e32acc038c0f100e30774038c7ef00e316ac038c07b01f9018602d806181e201860ee80619596018625a80618f2e018645280618b26018638880619132018655c8061959a018646d806187b201864468061819e018630588a080b7003402dcab700b72b2c02dc8c500b7001c02dc06100b7026402dcab300b72ac402dc05b00e301c403fc7a300ff1c6403fc44100ff19a403fc3f100ff02c40cb407180b601c60068071956e01c6030807183de01c60f48071812e01c65658071896e01c625a8071800e01c614a8071958a01c60408071881e01c60e48071836a01c6038807f816201fe391807f8b7601fe11f807f814601fe561807f959601fe207807f956601fe04c807f956201fe2d1807f813a01fe0ca807f872a01fe254807f8cae01fe357807f829e01fe28286b480e30184038cab300e30034038cab700e30264038cab100e30a54038cac500e32b2c038c00700e3016c038c1ef00e312d4038c1e900e30204038c40f00e30724038c1b500e32b0c038c7ff00e303ec038c5a300e312dc038c15700e31d04038c5ff00e316ac038c07700e3077c038c07f00e32ae4038c071010709246e340818a0202061f387e680ff2acc03fc09900ff2ac403fc5a300ff07bc03fc1e900ff025c03fc09d00ff2b2c03fc4b700ff12d403fc8c500ff001c03fc1c900ff06d403fc0b100ff2b0c03fc6eb00ff16ec03fc5ff00ff0e5403fc17300ff08fc03fc67500ff134403fc4f300ff0f9c03fc17100ff0f4403fc2fb00ff2b3403fc33100ff208c16e407180c201c65598071801a01c655b8071959601c66358071896a01c60f7807180b601c607c8071813201c65588071852a01c65628071830601c66868071988a01c625b8071800e01c604b80718f8601c60f4807199b601c625980719e0601c677c8071957201c66b98071828a01c616080718a2201c6144807187ca01c60468071858601c611f80718da601c61f3807182f201c620780718b1e01c60e480718af201c62468071836a01c61b180719dc201c65618071845e01c64b3889c80b7003402dcab700b7018402dcab300b7026402dcab100b7168c02dcacb00b712cc02dc8c500b7001c02dc79700b701c402dc71900b7110402dc05b00ff19a403fc64500ff0ebc03fc1b500ff0d4c03fc6c500ff057403fcac300ff2ae403fc68700ff045c5374071918a01c65658071896601c6006807180c201c63cb8071956e01c65598071813201c655880718b4601c66228071896e01c60038071812e01c63e18071813a01c666d80719e0601c625a80719df201c66868071852a01c656280719c5e01c612580718b2201c64b28071959a01c63058071902201c618e8071958601c603f80719b8e01c61d780718e4601c638a80718e4201c602e8071810201c655c80719ae201c632c80718caa01c645280718c7a01c663580719c1201c66ac8071855a01c61d380719ad201c600a80718dba01c61bf80718ef201c61ae807180e2020e666808399ca020e682808386a2020e6b280838db2020e1b780838ea6020e3d68083800e020e74f808385f2020e21c80839ac2020e36a808386ca020e34180838002020e0d9808386b20c4a000cac30003261c000c00101073824041ce0101070a6c041ce1101070ba4041ce29090102065618081959a02062678081851e02062728081892a020617580818a0a02063ec86b480ff2b2c03fc4b300ff231403fc59100ff2b3403fcab300ff057403fc2b300ff09f403fc27100ff2ae403fc4fb00ff13cc0b94061801a018655b8061959601862598061896e01864628061800e0186559806180c201fe3d1807f8e3201fe220807f836a01fe03f80819212020656180818102020e1aa8083810a020e05880838b5a020e37680839572020e216808387e2020e3868083959a020e42680838cd6020e34788e680c32acc030c06101070034041cab701072b2c041c4b5010725b4041c17b01071c8c041c29301070324041cacb010712dc041c0831111032656280c99596032625a80c9800e032617b80c986aa03260ab80c98852032620780c989c2032656180c987ce03263ce80c981f2032622880c98cbe032603b80c9825e03260f380c9956203260a680c9847e03263ff80c98ae6032606481a191d606861e581a191a6068624a81a18896207a0bdc06102f72b2c0bdc96d02f72acc0bdc4b702f712d40bdc08302f722240bdc15702f710b40bdc4e102f715b407c41579596055e003815786aa055e25a81578162055e2bc815789a6055e1f3815785ae055e3ce815781f2055e064821881fb2b2c07ec4b701fb2ae407ec4a701fb070c07ec12f01fb1d0407ec3f1014d02165658085894e021626c8085825e02161f88578810702140414061801a018655b806181fa018638c806080b7231402dc00d00b72adc02dc71900b72b2c02dc4b300b7230c02dc05b02af26740ac40fd956603f603080fd801a03f655b80fd8e4603f656580fd896603f646280fd896a03f614980fd958a03f62c880fd8f2e03f64b280fd945a03f607e81579572055e125815782ae05ee216817b885205ee561817b8b5a05ee0bd81a1825e06863b081a18d8e04da0bdcacb02f700340bdcab702f71e5c0bdc06102f71c8c0bdc4b302f723140bdc4b502f70a4c0bdcac502f716440bdc15702f7) (ReplayFast.packedGroup 6 0x1c4048c091015704bc055c11301570e543ce40919596024620e8091801a02460fd8091812202ae2d580ab8f4e02ae3d580ab911a2ae2048cacb012310ac048cab701230264048cab101230274048c42901232b0c048cab3012316b4048c1fb0123103c048c41d0123101c048c395012319d4048c69f01232b14048c7ff012301dc048c1df0123073c048c72101231c54048c42d0123025c048c5b301232ae4048c5bf01231dd4048c5fd01231344048c5f90123141c048c36301230f74048c2e501231a54048c00501230814048c2bb012323e4048cad101230b74048c5cb012323d4048c8430c9d01c602d8071956601c60278071801a01c62168071875e01c62b68071856601c60fd822a809f016c027c099009f2ac4027cab3009f0274027c00d009f2b2c027c0a1009f1424027c825009f1bac027c4d1009f236c027c363009f0d84027c005009f2b0c027c5a5009f0244027c04f00e31c8c038c71500e31c84038c4e900e30a54038c13d00e318f4038cac500e31ffc038c071015704bc055c11301570534055c0ab01932214064c5c5019306fc064c18d01930c94064c6b50193099c064cad10193205c064c95101930b54064c20b0193083c064c8f50193153c064c8190193133c064c1e30b9501c65588071959601c6412807186c201c656180718b4a01c6284807189a201c60fd8071839e01c62d980718b7e01c603880c98d3e032607b80c981f603261ca8406809f0264027cab1009f2acc027cacb009f2094027c361009f2b0c027c5a5009f0284027c6eb009f0014027c363009f1424027c8db009f1344027c09d009f1e5c027cab7009f0464027c9a1009f07ec027c16f009f1f1c027cac5009f073c027c20d009f013c064c7ff01932ae4064c5bf01930c34064c5f301931a64064c69d01932214064c8f501931fec064c9db01930b74064c5cb019309ac166409180b6024604c8091956202465598091959602460068091904a02461b08091958602462d28091814202463758091800a02461b180918a12024646d8091812e02463268091813a02463cb8091875e02460ae8091856602460468091820202463fc8091852a024609e80918c7a024631f8091958a024644e809192be024604880c983fe032609780c9829a0522048cac501231344048c1cf0123081c048cab9012316fc048c5f301231a2c048c8f50bb5023655b808d823202360fd822a80c31024030c8fd0749016e030805b801a016e263805b80b6023612b8ab6810b2b2c042c361010b0c74042c8850a1501fe4c7807f93462622038c4d100e32214038c69700e316fc038c61700e31a9435a40618f2e01860068061959601860fe806183ee01861fb806185e201862638061839e01860978061808e01865588061956e0186490806180b60186391806185260186562806180c201c62168071885201c627080718ec201c65618071801201c62288071956601c6038807f957201fe3d3807f8d0e01fe347807f87fe01fe2e5807f826e01fe4ed807f80fe02162f980858d2e02162688085844e021617280858a8a0216139857280ff28b403fc8f700ff1b3c2a04071801a01c60fe81c280c31c8c030cacb00c307f4030c1f700c3011c030c0a100c31424030c82500c32214030c35b00c30ef4484405b801a016e263805b956e016e565805b85e2016e558805b9242016e0fe805b83ee016e023805b825e016e0e7805b87ee016e3cb805b8dea016e35e805b8a12016e412805b80b601864b480618246018646d806186c2018655980618d2e018644280618ff201865618061877a018630788d080b72b2c02dc50900b7209402dc20700b70d6c02dc09100b70acc3d4400d9596003625a800d896e0036006805b956e016e02d806183ba01860788061915e0186559806180c201c6038807f813201fe0f4807f83de01fe060807f89d201fe558807f810201fe121807f86c601fe2d1807f881e01fe2d5807f8af201fe3f7807f858201fe269807f829e01fe391807f957201fe375807f880a01fe1d5807b800a01ee2cf8ac280e30184038c00d00e32adc038c05b00e322bc038ccdb00e32b2c038c4b700e312d4038c96d00e301c403dc72300f71c5403dc72100f701fc03dcab900f7195403dc08500f731ac03d40859596021625a8085881e0216270808587ce02163ce808581f20216061821880f7001c03dc0f100f7371c03dcd9700f7356403dcd0d00f7060c03dc02900f735a403dc0bd00f7192403dc3bb00f70c6c03dcd0300f70d4403dcd6500f71b7c03dc77f00f71d4c03dcacb00f712d403dc4b700f701fc03dcd7100f72ae403dc29300f738bc03dcac500f73b8403dc96d00f7163c03dcc4500f712cc03dcf0300f73be403dce9f00f7020c03dc1e700f701ec042c579010b225c042c3b9010b3a44042c32d010b0174042c48d010b1b4c042c2c3010b15640a540839ab2020e68680838306020e01480839ad2020e32480838776020e18d80839a06020e1a880839aca020e36f80838efe020e3a980839dc2020e4b680838b1e020e77c80838402020e2bf8083839a020e16b80838f86020e1198083865a020e37b82c280ff25b403fcacb00ff070c03fc2c100ff129c03fc07b00ff15e403fc40f00ff0f9c03fc28b0f3901ee565807b878601ee1aa807b832620f2038c05b00e3)))) (q (q (ReplayFast.packedGroup 6 0x1c63348071959601c6559807187e201c604b8071814201c64128071801601c6562807180ea028a000c00d00030154000c06100030264000cab100032acc000c09d00030004027cacb009f1074027c40f009f0f9c027c429009f2b0c027c42b009f10b4027c5a3009f1b9c027c4e1009f1144027c3e9009f04bc027c709009f0e54027c69310e5002e559800b8132002e04b800b813a002e565800b86c6002e1aa800b86c2002e274800b8c9a002e561800b82920532000c04f0003365c000cd5900030054000c18300033434000c029000335a4000c78100030184000cab300030034000c05500030264000cab100030a54000ce2f00032b14000c5a300033114000c0970003027c000c09d000302f4000c64900032b2c000c00700030284000c50900032094000c6e700031bac000c64d000316ec000c4d100030d8c000c36100030014000c4e9000304f4000cac300033824000c63d000318fc000c149000331ac000c14d00030eec000c12f000319d4000c5b3000307ec000cab9000335c4000c1cf00031954000c659000317cc000c6dd0003068c000cccd00030074000c8f500031dfc000cd030003008c000c00b00030d44000cce700033594000ccff00031b64000c43900031df4000cd6100030c1c000c6d500031eb4000c77b00030c14000c0710003336c000c37100030d2c000c4ef00030954000c095000316ac000c7af00031ecc000c30b00030904000c3cf0003158c000c1810003125c0004095957202565628095857202562df8095931e0256345864e80e32b0c038c6b300e30cdc038c69500e308bc442405580c2015604c8055956201565598055812e015604f8055801a01565658055800e015655b8055877e015621580558142015656180558dd6015632680558b4a0156026805585de015602a8071825e01c619380718b1601c65628071900e01c618b807187d601c606f807180ea0bfa02acacb00ab2adc02ac42b00ab003402ac0a100ab018402ac09900ab2ac402ac09f00ab025c02ac04d00ab0bbc02ac6eb00ab001402acab300ab001c02ac3bf00ab2b0c02ac5a500ab142402ac4d100ab193402ac36700ab027402ac5b300ab07ec02acab900ab073c02ac13d00ab17cc02ac80300ab160c02ac3f300ab19f402ac05500e32b14038c9a700e323d4038c64f00e31f7c038c32500e32044038c3cf00e30cc4038c30b00e316fc038c26d00e31c0c4104055957201560308055812e015604f8055959601560038055862e01561f58055902201561988055861601565668055887a015641080558b7e01565108702809b2ac4026cab3009b2b2c026cab7009b0efc026cac3009b1694026c42b009b1424026c0a1009b0464026c6e7009b093c026c7d3009b05bc026c945009b0044026c15f009b2b14026c0a3009b1ffc026c06b009b013402ac05500e30b6c038c2a300e30b3c038c34100e30a5c038c0f902c101860068061959601860388061812a018655b80618e32018603080ab83ee02ae09786f480c30034030cacb00c307f4030c82500c30734030409595960256215809583fa02564128095839a0182038c00d00e32b2c038c1b700e3217c038cab700e301c404ac42d012b107404ac429012b103c04ac4e1012b2b0c04ac009012b114404ac0ab012b1c8c04ac4e3012b0a4c04ac79d012b03e404acab1012b2b1404ac077012b04bc04ac5a9012b1ffc04ac1bb012b162404ac6c1012b078404ac1fd012b2b0c04acac5012b1ffc04acab7012b16a404acacb012b001c04ac1c3012b073404acab9012b262404ac07f012b205404ac9db012b032404ac325012b129404ac811012b0cac04acacd012b1ecc04ac1ad012b025407bc3cf01ef0f3407bc3550c99032656180c9958a03263ff80c98b52032644e80c984c208a2055cacb015707dc055c12f0de901c6006805a80030034000cef900032b2c000c00700033a7c000c5ab00031ec4000c7b300032b34000c4f500031334000c22d00030004038c64d00e3116c038c05d00e31504781406186aa01861ad888880b72b2c02dc1fd00b7028402dc82500b7073402dc64d00b70d6c484404f9596013e02d804f8132013e559804f9562013e027806180c201c621680718b5e01c6215864480c32b2c030c04f00c3016c030c09900c32ac4030cab300c30034030c00700c31424030c82500c3236c030c36100c32b0c030c5a500c30184038c56500e315dc038c32700e32b14038c317068d018602d8061813201865588061956601865658061801a01860278061904a01861b08061958601862d280618a12018646d8061956e018603880618e3e01860488061825e0182048cab301230264048cab101232b2c048c82501230d84048cac301231694048c36301230274048c61d012318f4048c13d01231c74048c71301231c7c048cab701230284048c6eb01230014048c50901231344048c1fb012305bc048c1cf0123171c048c5bf01232ae4048c19901231a74048c699012317cc048c82701230244055cac501572404055c8f501570e3c055c5b111fd024622c809191fa24da030c061121501c602d8071801a01c61d78071811a0aca027c05b009f0264027cab1009f2acc027c09d009f2b2c027c04f00e31074038c42b00e310a4038c40f00e32adc038cac300e316b4038c29500e3) (ReplayFast.packedGroup 6 0x2b1403fc32500ff098403fc73900ff01fc07bc22301ef01dc3f640df959a037e44980df8226037e56580df8946037e05c80df85ae037e26580df921a142a030c0cf00c30034030c00100c32a5c030cacd00c32b2c030c4cf00c30f84030c10b00c3141c030c35b00c1033e00681f681570f9c258405d9e060172006cacb001b0004006ca97001b2b34006c0ab001b132c006c4f1001b0034067caa9019f12d4067c113019f1394067c2d70173114425440ab815602e600680b9959602e625a80b9800202e654b80b9955202e608980b9959a02e656580b989ca02e606780b98ad202e627c80b9818e02e622884e08157013c055cab301570034055c12f01572b2c055c4b501572314055c00101572a5c055cacd0157001c055c0ab017302e406fc4e501bf037c07bc42d01ef10ac07bc42901ef13ec07bc4e101ef2b0c07bc7d101ef002407bc5ad01ef2b1407bc13701ef1b0407bc68700fd037e00080df952e037e2b480df9552031a05cc113001902ae00680ab957202ae08980ab800202ae54b80ab959602ae25a80ab959a02ae27286ac80c32b34030c5c100c3224c2b4400d9596003625a800d809e0036000800d952e0036566800d955200365b3800d84020036559800d80c200360ee800d81e2003600680ab89e202ae26780ab899602ae55c80ab815602e617e80b983a202e63fb80b985ae02e638c857e81570004055ca9701572b34055cacb0157132c055c4f10157013c055c4b7015712d4055caa901572d9c055c5c10157072c055cacd01571394055c2d70157158c055c57f015716ac0cd400d81e200360ee800d9596003625a800d8002003654b800d959a0036554800d801a02ae0e880ab89ca02ae06780ab8ad202ae06380ab89f202ae22884e0801b0004006ca97001b2b2c006c4b5001b12dc006c00d01572ae4055c04f01572b34055cb6701571704055c56901572474055c4e501571fdc055c05701571c64055c1af0157197c055c49101572ac4055c5790157168c02a40618002018654b80619552018656580618402018625b8061896a01865668061800e018603080ab89e602ae27880ab899a02ae26580ab82e202ae16980ab83a202ae27280ab85ae02ae22884a8811b183c1bc40618002018654b80619552018656580618402018625b806180c20236025808d83a202360b48aca80972b34025cacb0097001c025c5c10097012c408400d959a00360e3800d838a0032030c00100c32a5c030cacb00c30804030c4b700c312d4030cacd00c3228c030c57900c301840e5404f8002013e54b804f858a013e566804f9552013e77c804f9596013e003804f956e013e66e804f8856013e451804f809e023604e808d812e023604c808d8c160236375808d8c9a0236559808d988a0236558808d800a0236055808d877e0236284808d86ce0236561808d899e02362d2808d957202366b8808d8cb2023630e808d827a02360ee808d8fd60236635808d8be60236408808d899202366e3808d90060236368808d864a0236188808d86460236562808d9c5e0236781808d91ea023602e808d8da602363fd808d949a02364ed808d8fbe023603b808d8b920236069808d820e023601a808d8172023608c808d811a037e036856281572b2c055cab70157001c055c00101572a5c055cacd015710ac055c8a30157013c055c6eb01570014055c09901572ac4055cab30157025c055c64d0157182c055c09d015707bc055c0ab01bf077406fc0c301bf13cc06fc4cf01bf0f5406fcab901bf0c7406fcac301bf169406fc2450665030e55980c38716030e2bc80c39586030e1b1833281572b2c055c4b501572314055cab30157001c055cab701572b34055c42b0157228c055c64d01570f44055c13901571324055c4f301572b0c055cac5015715a4055c5a5015711c4055c1730a65013e55b804f90be013e565804f8002013e54b804f9552013e25a804e80c32b34030c4e500c315a4030c3ad05a1013e565804f956e013e215804f959a013e087804f89ca013e254804f88a2013e16b804f8996013e0638568801b13944bc4001801a0006000804f9566013e030804f813a013e04c804f9562013e055804f915e013e02780c38156030e00080c383ba030e03080c3883e030e1b180c3801a2092055c06101570004055cab301570774055c00d01572b2c055cab701570efc055c42b01570d9c055c333158501c62658071829e01c61618071895201c6369807188be3c0a030c00100c30184038c8af00e30034038cacb00e303c4038cab300e301c4055c1b70157217c055c1dd015707f4055c1f701570bc4055c3f70157073c055c1c301570734055c12f01572ac4055cab90157168c055c3ab01570154055c8250157141c055c853015710b4055c4290157103c055c04f01571384055c4d101571c8c055c71501571c84055c6c101572b0c055c3e7015717b4055c00901570a4c055c79d01570ffc055cac5015701dc055c0c30157268c055c24101570324055c5ab015721a4055c83f0d2d0156559805586c6015602a83dc80e30774038c79700e30aac038c59300e31c44038c89900e32ae4038cacd00e3236c038c3df00e315f4038c92509c90186006806190be2ada02ac61d00ab00143aa4001801a0006030800181320006558800180aa000600080718e32)) (q (ReplayFast.packedGroup 6 0x336c030c15900c3371c030c12f00c30004030c52300c312dc030c8c500c33564030c83300c30e04030c5cd00c30f5c030cac500c31e5c030cd0d00c3263c030c9a300c331ac030cd9700c30cbc030c18300c302f4030c2ad00c306f4030cd0300c31924030cd6900c30d44030c3bb00c33594030cccd00c31b7c030cce500c31dfc030ccff00c31d4c030c43900c33584030c6db00c31df4030c68300c30184046c0b3011b0364046c077011b0644046c8bf011b173c046c61f011b2b0c046c325011b0ef4046c5ab011b1ffc046c589011b0204046c42d011b203c046c8df011b0b74046c1e10ec102062bc80818a3612a2030cd5900c30054030c11900c3336c030c32f00c30ab4030c18300c306f4030cd6900c31e04030c77900c33814030c78b00c3001c030c38100c338bc030c37700c32b2c030c12b00c32ac4030c92100c3044c030c12f00c33a7c030c7c300c31934030c3dd00c30184040c42d01031384040c17d01033874040c29b010306cc040c77b01031b54040c7dd1ae501860898061959601862bc80618a360186269806181720b5a018c00d0063012c018c00100632b2c018c51f13010036565800d896600360068031952e00c6566803196ce00c61008031800200c62918031896e00c64628031800e00c6018806194d20186419806191c601fa018c00100630804018c03100c32b14030c00d00c31064030c9a700c30184040c081011b00cc06a4081959602060008081840202060188081958a02064d38081801a020620c808180c202060038081952e02065668081896e0206376808181ca0352030cacb00c32a5c030cacd00c312d4030c0610103103c1f440619146018632681cc80632b2c018c00700630e04018c31700c10036565800d80960036000800d84020036259800d801a00c60ac8031883200c601580318062020656680818b86020611a80818aee06ba018cacb00630004018c96d0063147c018c4e10061012e015804b8002012e565804b8966012e291804b918a012e003804b9552012e025808181020236097808d82560236558808d9242023604680db94e2036e41980db836a036e56180cf92ce1c22046c9c50e11020600080819596020625980819552020610080818bbe0032030c0db00c300cc328402b956e00ae08c802b956e00ae025802b800200ae030802b96ce00ae54b802b80562b3203fc83300ff1bb403fc0e501a900ae565802b956e00ae215802b896600ae291802b896a00ae462802b800e00ae087802b82de00ae3e9802b809e00ae14c802b80a200ae016802b883200ae0b2802b94d200ae419802b849a00ae015807f81aa01fe01a80f280c32b2c030c20100c32adc030c04b00c310ac030c4b300c312d4030c00100c30034030c419009f12a4027c175033d012e000804b9596012e259804b9552012e08c804b8402012e455800c80132adc004c12f0013074c004cac3001304b4004c12b001315b4004c1b700132ac4004c42d0013255c004c48b0013168c004c50b00130434004c00900970b5c025c4150acd0036291800d918a00363c7821a80032b2c000c00700030004006ca97001b2b34006c04f001b0034025c09d00970264025c60b00972acc025cab10097168c025c0610097012c03fc1dd00ff2c2403fc61d00ff160403fc36300ff0f5403fc31d00ff2b0c03fc8bb00ff033c03fcab900ff17cc03fc00500ff1bac03fc4cd00ff15a403fc4950a15012e006804b812e012e04f804b8002012e54b804b959a012e565804b800e012e040804b809601fe27b807f899a01fa040c00101032a5c040c00d0103027c040c09701030184040c081011b2ae4046c099011b2ac4046c007011b2b2c046cacd011b2044046c31d011b2b0c046c317011b2b14046c7ff011b0c94046c04f011b2acc046c5a3011b0274046c0a1011b2094046c6eb011b1934046c363011b0154046c005011b04f4046c5f3011b23d4046c08d01bf293406fc7df02910206566808195960206267808180961422030c04f00c30034030cab300c30264030cab100c3168c030c00700c30004030ca9700c32b34030c60b00c30274030cb6700c32b2c030c8c500c312d4030c4b300c307a4030c1ef00c30184040c1dd01032c24040c0cb01031874040c58101030d8c040c87901030f54040c31d01030c5c040cac301032b14040c8bb0103033c040cab9010317cc040c15b0103020406fc1a701bf106418440cf959a033e26780cf851e033e24a850480c32acc030c09900c32ac4030c5a300c3001c030cacd00c3182c030c09700c3027c030cacb00c32044030c31d00c30c5c030cac300c32b14030c061019f2ae4067c0cf01bf13c402540cf9596033e46280cf9566033e04b80cf813a033e00380cf82e6033e45180cf89e601fe0b886ea80c32b2c030cacd00c3133c030c3d905110036067800d825e0036027800d95960036030800d8e32003637a800d80020036554800d952e0036006807f819e01fe09680de80c30004030caa900c3013c030c00d00c3033c030c06100ff2ae403fc12d00ff04bc03fca9700ff2b3403fcacb00ff217c03fc12b00ff044c03fc89300ff2ac403fc0df00ff10b403fc42900ff103c03fc4e100ff2b0c03fc00900ff114403fc5a900ff1d8403fc68700ff0ffc03fc29300ff129403fc80500ff) (q (ReplayFast.packedGroup 6 0x206462808180020206291808192ca02064578081928a2b1202dc42b1595012e565804b8966012e781804b896e012e25a804b800e012e006804b81e2012e6e3804b988a012e559804b83ba012e000804b9df2012e74f804b9ab2012e025805b83ce016e095805b8226016e08c805b9562016e55b805b99b6016e2d1805b80b602063d180818f2e02065b380819a1a020663580819b2e020605e8081830602063248081805202061dd80819ad2020618d80819a0602061a880819aca020636f80818efe02063a980818106020656680818586020636980818112020677080818b1e020624680818102023632a808d8f6602363f7808d8e2a0236390808d85260236562808d9c5e0236053808d8af2023644b808d811a02a61dc80a99ae20472053cab3014f1964053cc45014f0774053c363014f0d84053c3b5014f174c053cac3014f3824053ce91014f17e4170408d842a0f02040c00d01030004040c08301032b34040c0890103044c040cacb010312d4040cb0901030234040c23101030344040c19d0103173c040c3c3010102360f3808d9596023625b808d814e14a2044cab301130464044cab70113079c044cacb011312dc044c4b5011303c4044c1dd01131c8c044c7ef011316ac044c7b301132ae4044c82f0151020e5658083896e020e58f8083809e020e12e80838322187a02dc11900b72adc02dcacb00b712cc02dc4b500b7231402dc00100b7148c02dc8cf00b7016c041cacd01072a5c041c965010722bc041c2931589016e089805b9596016e25a805b9126016e251805b8786016e43c805b81720b5a025cacb009712cc025cf03009712dc025c4b50097001c025c00d009703c4025cdc700973114025cab300972c24025c1dd00970004025ce9f00970804025c1cf0097012c02dc05b01071e8c041c79701072d9c041cc6b0107365c041c0bd0107129c041c1cd010708dc041cab9010735c4041c04f01070344041c65501072b34041c075010701bc041c5c301072b14041ce2f01072ac4041c7ef0107168c041c72301071c54041c72101070154041c083011325c4044ccdb01131a9c2df405b8402016e006805b81e2016e0ee805b80b602265668089952e02262e1871080b72b2c02dc4b700b7000402dc1cd009d012e565804b8402012e0e7804b896e012e25a804b801a012e559804b9612012e0ee804b8002012e55b804b8096016e3d1805b8e9a016e55c805b839a016e11b805b81a2016e037805b9562016e027805b959a016e2e1805b82de016e231805b8b4e016e49b805b80aa25c2027c8a30bdd012e55b804b9596012e259804b896a012e462804b8002012e291804b801a012e025804f8cc2013e562804f821e013e027805b92ca016e0b2805b952e016e16b805b84662b32025cacb00970004025c52300972aa4025c8ab07d900c618b8650801b0034018c00100632b2c018c0070063217c018cab7006300c4025c12f009704b4025c12b0097044c025cab10097012c02dc1b500b72b0c02dc5a900b701fc02dc05b011310b4044c4e101131d84044c6bd01130614044c16501131c64044c293011306ac044c5cf01132b14044c07701130c94044c7ff01131624044c1bb0113203c044c1e101130324044c2bd0b95016e006805a80ff033c55b404b801a012e018804b8256012e558804b8226012e096804b825e012e565804b90be012e55b804b8002012e419804b8702012e562804b809601fe216807f885201fe270807f958601fe0c2807f82ca01fe2d4807f8ffe01fe3b0807f8d7a01fe384807f8e3201fe2e7807f835601fe192807f80ee01fe407807f8fbe01fe2c4807f857a01860f085ca80970034025c03100970004025c85f0095002609780099596002642f8009956e002655480098e460026004806183a6246202bc38100af2b1402bcaa900af266c367404b8256012e558804b8226012e096804b825e012e55b804b9596012e412804b8a12012e1b0804b877a012e28d804b9586012e251804b8e4614ea018c00d03ed00ae231802b835e00ae02b84e0801b00c4006c00d0057012c015c02b00c30004030cacb00c312cc030c52300c312dc030c8c500c3001c030c12b00c32ac4030c08900c32d9c030ca9700c329a4030cacd00c320cc030c4ff00c3224c030c07f00c306d4030c00300c30184046c55b011b0674046c60d011b12a4046c325011b10b4064406188c20182044cacb011300ac044c00d011304ac044cab101132484044c031011304bc044c001011312cc044c523011312dc044c8c50113001c044ca71011320cc044c4ff011308e4044c907011306d4044cac501132424044cac3011323ac044c7ff011100c60068031809600c60008031959600c620c80318062023654b808d959a02364c0851e80c32b2c030c00700c30c5c030c7d100c313ec2554031959600c6006803183ce00c60978031805600c625b8031800200c60038031823200c60958031956200c649080318062018648380618ab6018606a8061958a01863b580618b7601861188061931e01861aa8061816201861e88061885a01863ee87f280632b2c018c4b500630034018c1130063163c018c04b00633b84018c4b300633c0c018cef900631064018c03100c30b0c030c6d300c31234030c02b00c304ac030cab100c32484030c11900c3) (ReplayFast.packedGroup 6 0x5bc006cab7001b12cc006c4b5001b2314006c001001b148c006caa9001b1c7c006c01d001b22ac006c00d009704fc025ca6f0097008c025c7db00972b14025c0c3009701d4023c15f125100a600080298a4600a60048029812e00a604f80298052011e3d180478062011e54b8047959a013a018cacb006312cc018c8c50063001c018c965006303d4018c441006300c45624029956e00a65658029896600a625a8029918a00a60008029801200a604c8029956200a65598029812e00a604f80298052011e3308047958a011e0b780478b4e011e00680478afe011e13b8047827e011e0118047952e011e566804e80472ae4011c52300472acc011c09d0047008c4b24029956e00a65658029896600a625a8029918a00a600080298a4600a60048029813200a65588029956600a604e8029955200a600e802982de00a63e280298b4e00a64a28029859200a609f8029957200a656280298a6a008e538802391d6008e47a80238be6008e3e380238b02008e1b180238f96008e4b8876c804320cc010c38100431bcc538401d80120076000801d800e00760c2801d82ca00760d4801d819a0076065801d8162007629286ea802b01a43e2400d88c61f12004c009001b003400ac103002b04bc00ac42d002b012c00acab3002b000400acacb002b217c00ac12b002b044c00acab7002b2ac400ac5a3002b15b400ac761002b1c2400ac719002b0a4c00ac429002b138400acac5002b2b0c00ac185002b059400ac7ff002b173c00ac1ab002b0c9400ac061066d003602581f68013012c004c00700130034004c0f10013371c004cc4500132acc004cb0900130774004c00100133be4004cacb00133a7c004cd5900130054004c85f00132adc004ccdb0013011c004c7a300131e5c004c44500133434004cc6b0013365c004cab9001335c4004c0bd001306dc004c18300131ddc004c65900131954004c64900130074004c02900131de4004c2ad00130eec004c2e30013008c004cd690013340c004cce500130d34004c37100131b74004c351001310e4004c34b00131dfc004cd6500133584004c515001313bc004c75300131b64004c36500131dec004c30100131a0c004c1b300133814004ce0100131e2c004ce1700130024010c02100ab04ac02acab100ab168c02ac05b00ab142c02ac3c300ab015402ec4a100bb06741d8405b825a016e2c7805b9dc2016e28d805b910a016e05c805b8772016e16b805b9d22016e038805b82521232010c00700433a7c010cef900430004010c04700431e5c010cd9700430034010c0f10043371c010c04b00432b2c010c445004335c4010cd5900431e8c010cd0d0043060c010cab30043217c010ccdb004331ac010cab700432ae4010c65500431964010cc45004302f4010c01d0043008c010c37100430d2c010c4ef00430c04010c64900430eec010c2e300433394010c34d004310e4010cd6100431454010c77b004306cc010c2ad0043340c010c35100433594010c6d900430d94010c68300433804010c029004335a4010c6dd00431dfc010c75300430054010c77700431de4010ce0500431e2c010ce1700430024010c02100b706dc02dcb6700b7148c02dcb0900b7077402dc1f900b7073c02dc1cd00b708dc02dc94500b7034402dcac500b701dc02dc06f00b72ac402dc5a300b70eac02dc05500b7142c02dc4d100b7152402dc5c300b7192c02dc7ef00b71dcc02dc6a500b70ad402dc68700b7021402dc88500b7172c02dc32501910086566802189ea0086289802182520172004c00700130034004c0f10013371c004c04700131e5c004cd970013012c004c445001335c4004cd5900131e8c004cd0d0013060c004c029001335a4004c6dd00131dfc004c75300130004004cab30013217c004ccdb00132adc004cab900131954004c2ad0013340c004c35100133594004c6d9001331ac004c0bd00131924004c3bb00131964004cc4500130074004c2e300133394004c02300130d34004c43900133584004c37100130d2c004c51500130d94004c68300133814004c77b001306cc004ce010013385c004c4ef00130c04004c3030013384c004ce2900130084004ce2500130ca4004c01500131ddc004c77900131e2c004cb670013148c004cb0900130774004cef900133a7c004c7230013002402dc7ef00b707e402dc5c300b71bbc02dc23700b72b3402dc2c500b73c0c02dc0d100b713d402dc6d300b701d402dc06f00b704a402dcac500b738bc02dcab100b709fc02dc5a300b7122c02dc84500b7212c0864047801a011e00080478096011e42f8047956e011e467804783fa011e0fb8047904a011e2848047808e016e1e1805b9596016e1fb805b8a36128a025cacb009712d4025cab300970004025c04b00b710b402dc05b010304bc040c12b0103044c040c11901032ac4040cab70103168c040c56d01031d84040c70901031c64040c293010310a4040c4e101032b14040cac301030614040c16501031ffc040c5cf010306ac040c32501031ad4030c07700c3203c030c26100c31624030c2bd00c30184111405b9596016e025805b896a016e02d80818f4602064b6808181f2138202dc04b00b7016c040cab701030204041ca9701072b34041cacb01070004041c96d0107147c2704081801a020656580818966))))) (q (q (q (ReplayFast.packedGroup 6 0x2400ec097003b001c00ec01d004316bc010c46300431384010c40f00430fa4010c88f00431264010c0cd0043032c328401d8012007604c801d95620076559801d804200762d1801d95960076005801d89e200760f4801d896a0076216801d813a007600e80298d8600a6014803183ba00c60788031818200c61e980318fde00c62d580318c4e00c64958031957200c60aa822080530024014cab300530264014cab10053002c014c42d00530074014c64500532b2c014c4b500530004014c0970053001c014c40f00531404014c0cd00531944014c49907d100860058021959600862158ab6803b2b2c00ec42b00170024005c00b003b07bc00ecacb003b04bc00ec825003b0d8c00ec097003b028400ec64d003b0d8400ecac3003b0f7400ec001003b039400ec099003b2ac400ecab3003b169400ec09d003b0074010cab70043107c010c1dd00430e54069401d8232002a006c099001b2ac4006cab3001b1694006c09d001b1874006c13d001b17cc006c803001b162c006c1dd0689002e004800b803a002e006800b801600860ee8021883e00861b1882480170824005cac500170024005c09900172ac4005cab300170074005c5a300170034005c0970017027c005c09d00170004005cacb00172094005c0a100171424005c1fb001716cc005c04f00170d8c005c36100170f74005c00b0043028c010c4d10043073c010cab900432b34010c4e9004304f4010cac300430014010c675004301dc010c5c3004318f4010c63f004317cc010c8f501290076006801d80020076291801d8012007604c801d95620076559801d959600761b3801d81420076284801d83f60076375801d89a200760e7801d800a0076010801d803a00a60b78029831200a6106802982be00a601280298fb600a63e78029957200a62df80298d2e00a604880298d3200a634e80298be600a621f8029958a00a647a80298b9629aa010c0090043027c010c0010043025c010ca9700432b34027401d80020076004801d801a007655b801d81420076375801d81ca0076002801d81320076558801d95660076003801d959600761df801d958600762d2801d812e0076326801d86ce0076291801d813a0076010801d8f460076199801d827a007607a801d804a0076069801d8ca2007603b801d864a007618b801d958a00764d3801d8ffe00764b2801d803a29aa010c00d00432b2c010c36700430024010c09900432ac4010cab30043025c010c09f0043062c010c1dd00990076409801d87e6007611e8688801b0004006c009001b025c006c09f001b003400eca97003b2b34027400d9596003625a800d801a007600e8021804200a638c8029852600a639080298e2a00a60048029813200a65588029956600a62d18029896600a600080298a4600a604b8029813e00a604e8029800e00a601180298fb600a63e48029883e00a62c08029809e00a60e4802986c600a62bc802989a200a62368029887a00a61e8802987aa00a60658029864a00a618e80298a0200a60d38029958600a626a8029883200a645d802984f62ae2010c00900430004010c5230043025c010c09f00430084014c7a3005300c4014ca9700532b3402740218012008604b8021813e00860008021804200a654b8029959a013a010c00d00430074010c00900430264010cab100432acc010c5a3004307a4010cacb004312cc010c4b500432314010c0010043148c010c09700430274010c00700430084014c797005300a4025c1c900971944025c0b10097028c025c209009706d4025c32500971bac025c07700972b14025cac300970014025c0e100970534025c7ff00970f44025c65d00970fcc025c36300970cdc025c13d0097204c025c7d9009706fc025c2750097263c025c2d5009723d453840219596008625980218046000200ec009003b07a400ecacb003b12cc00ec4b5003b231400ec001003b148c00ec099003b2ac400ecab3003b025c00ec007003b2aa400ec723003b008400ec01d00971e5c025c02900971944025c0b100971bac025c97d009706d4025c0e100972b14025cac300970f44025c96700970d8c35a4029800200a60048029812e00a604f8029809e00a65668029813200a65588029956600a62d18029813a00a6565802983ba00a60788029883e00a62c080298fde00a61b1802980fa00a62d580298f6600a62bc80298dd600a649380298ae22ae200ec001003b148c00ec8c5003b2b2c00ec4b3003b001c00ecaa9003b008400ec009003b233c00ec965003b02c400ecac5003b1bac00ec07502c50036565800d8966003625a800d8012003604c800d95620036559800d813a0036000800d956e0036014800d8b4e0036006801d802a007655c801d803a012e3d1804b8046012e54b804b8fca012e566804b8186012e30e804b8756012e451804b8a86012e375804b816a01ea011c8c50047148c011c965004714d4011cac500470c5c440401d95960076000801d896a0076014801d801a007600a801d95720076004801d81320076558801d956600762d3801d82de007655b801d89660076462801d8a46007604e801d8afe0076149801d811e007609f801d958a007620c801d804600765b3801d8fca0076534801d8c361602006c009001b0264006cab1001b2b2c006cab3001b00a4006c5a7001b) (ReplayFast.packedGroup 6 0x1c7c004caa900130004004c7a1001303d4004405b9566016e30e805b8cc6016e456805b86ce016e0ea805b895a1552004cab30013002402dc00100b701dc02dcab700b7099402dcaa900b71e8402dc10500b719044b9400980ee0026004805b80b601fe559807f800201fe3d0807f955201fe24d807f879601fe1f7807f863a2b0a03bcab300ef099403bcaa900ef000403bc7a100ef01dc03fc10500ff190403fc27900ff16ac159407b800201ee2ad807b81a601ee0fa807b81c60e6a03bc00100ef1e8403bcaa900ef01dc03dc05b00f7126c03dc26500f7000403dc67700f72ac403dc09900f7000403dc67700f72ac403dc06f0ab501de5548077800201de3d0807780b601de24d8077885601de132807780ee01ee561807b874601ee058807b83ea01ee25b86c880ef000403bc7a100ef016c03bcaa900ef002403bc49b00ef10ac03bc3d100ef099403bc07100ef000403bc55b00ef018403bc1f5073501c60008071803601c603b807180ea01c6037841280b72acc02dc00100b71c7c02dc05b00e301a4038cab700e3199c038c8c500e30fc42814069918a1a3202ec05d00c30ddc030c0bb01a50176037805d8f3215ea02dc00100b71c7c02dcaa900b71e8402dc0f500132acc004c36100132b0c004c70b00130994004c99d00130d54004c35b0013012c004c5bb00130364004c0d3001320cc004c83100130e04004c3770013002402dc7991561013e2dc8ab8803b100c55c40039566000e56580039586000e001801d8e16007600e804b9586012e000804b8036012e03b804b80ea012e037804b958a012e558804b9336012e438804b8b4a012e3ff804b8c6a012e09e804b8fbe012e1f9804b9026012e140804b91ea1a2200ec355003b0d6c00ec0d90b75000e56180038002000e55980038036000e001801d803a012e55b804b8052012e391804b8b5a012e558804b88de012e4708132803b000c00ec42b1595000e56180039566000e00080038036000e001801d956e00762d6801d91c20076000801d955200763d0801d809a007624d855a80072b0c001c5e100072acc001c0010007006c001cacb0007012c001c04f000701dc001c07500070194001c06f000701ac001c01d000718d4001cac500072ac4001c14d00071694001c66f00071ffc001c12f00071f7c001c83300070a04001c8f50007035c001c03500070f44001c0dd00070f2c001c3d1000701e4001c825000702c4001c05b00072ae4001c21300070b54001c0030fc1016e2cb816e80ab188c02acb4f0b01013e000804f9552013e3d0804f809a013e24d855a808f01d4023c04702dd01364628824809704642ef4031825e00c63378166805705c4015c37700572b34015c3d100570e441524029956e00a633780298b5201fa010c8f511c90076037801d9562007603b801d8b4220d200ac16b156d002e2628acc80030004005cabd0017096c005c0f1054d002656280098b921ee2000c2650001001e5658007899e001e00a8007956e001e56580078f8a001e47e8007958a001e2c88007959a001e2388007818e0a3a000c00700030074000c12f0003002c000c00900030264000cab100032acc000c09d00030004010cacb004316bc010c1190043044c010cab70043168c010c42900431384010cac300430614010c16500430e540d5401d800e0076097801d80160076216801d8012007604c801d95620076559801d95960076215801d8ad62ada003c00b000f0024003c099000f2ac4003cab3000f0274003cacb000f001c00ec01d00432a5c010cacd004310ac010c60b00432adc010c5a3004300a4010c5af00431f94010c02100571874015cb090057032c015c363006100a604c8029956200a65598029959600a62158029881e00a620e8029959a00a621680298c8a00a6010802981961402010c42d00430264010cab100432acc010c09700432b2c010c00700432044010c2a10041007600e8029801600a60048029959600a6014802b8b5e00ae20e802b881e00ae015804b8196012e20381fe8057012c015c00b00572b2c015c029005716bc015c00900570074015c09700570004015c00700571944015c499005700ac0ff404b8052012e565804b8016012e000804b8b5e012e231804b89c2012e004804b819a223a014c00900530264014cab100532acc014c02900972adc025c5a300970074025c00b009710b4025c09d0097012c026c1dd009b03c4026c7ef009b189c026c5b31571012e565804b8002012e004804b9566012e005804b803a012e014804b8132012e558804b885a012e322804b809a012e04b804b800e012e0258650809b1264026c02b03fd012e014804b8012012e04c804b9562012e559804b8016012e216804b8c8a012e565804b819a012e20e804b881e1402014c00b005310ac565401d80160076004801d95960076003801d89f60076278801d803a00a65b38029952e00a656680298c1600a6014804b8b5e012e010804b9612012e065803187aa00c624c81a680532b2c014c42900532b0c014c00700532b34014c60b005310ac014c42d00530264014cab100531744014c02100530774014c0f100532c24014c7f700530f54014c4950c5d008600380218c16008604b802195960086408802187a2008624c874e803b2b2c00ec4b5003b000400ec00b003b)) (q (ReplayFast.packedGroup 6 0x2aa4015c7a100571dc4015c3bf00571344015c4cf005700ac030cacd00c32894030c6cf00c30f44030c8c500c30024030c26500c3123c001405f959a017e000805f89b2017e325805f8a9a017e332805f9562017e030835680af2b3402bca2500af1eac02bcaa900af1cbc02bc73100af153402bc54f00af085c2ec4031801600c65548031800200c63d080318062015e55b805780ae017e24d805f80be01a655c80698e4e01a65598069803601a63ad80698bc61cb202fcaa900bf002c02fc00100bf1e8402fc05700bf126c02fc3cb00bf127c02fc50300bf0fb402fc4db0af1015e00580579552015e000805780ae017e55c805f8f4e1d4202bc00100af231402bc00b00af1e8402bc50300af127c02bc3cb00af015c02fca2500bf2b3402fc4cf0ee100c61328031955200c60058031800200c63d0803180d200c624d8031885600c61e88031956600c600d8031823200c602f8031957200c627580318e4e00c615980318eb600c603d80318bc600c6035803180ca00c655880318cde00c6018807182de01c6008803880bf017c038c7d11589017e000805f8016017e034805f8856017e3d0805f8a06017e057805f959a017e259837c80172aa4005c00100171e84005c2530017002c02fc41900bf266c02fcac500bf017c038c3a101e9017e005805f9336017e562805f8702017e03a805f80be01c6565807184a601c61aa807186b601c62dd80d280bf002c02fc99b00bf1f44562400b84a6002e554800b8002002e3d0800b9596002e03b800b83ba002e07a800b919e002e559800b956e002e00d800b8016017e1b1805f8232017e07f861c80170004005c07700172acc005c7a10017233c005cab70017002c02fc08100bf2b0c02fc75700bf2b2c02fc00900bf094c02fc07100bf046402fc88f00bf013402fc05f0361015602a8ab281030004040c07701031e84040c8cf01032adc040c00b010323141df407d84a6020a01fcab9007f134401fcaa9007f000401fc7a1007f1ecc01fc1db007f1a5c01fc5f5007f17cc01fc4ed007f00fc03ec6cf07a101de0008077801601de3ab807680c3094c030c06f00c301843cc4077800201de0058077918a01de1298077955201de3d0807785b201de0338077956e01de25c807792d601de2d582b280cf0024033c25300cf2acc033cacb00cf0464033c3bf00cf2b0c033c00300cf01c4033c33300cf223c033c1b100cf0d9c02fc18110c100fe268803f8aae00fe3d9843080172b2c005c00100171e84005caa90017126c005c00b007f2adc01fc8cf007f00fc02fc66f00bf178c558403f956600fe005803f956e00fe391803f800200fe3d0803f919e00fe554803f893600fe237803f836a2b0a005c00100172acc005c01b00171e84005caa900170024005c25300170464005c00b007f077401fc0f5007f226401fc5b5007f03fc01fc61d007f160401fc363007f00fc02fc05f00cf2b34033c08f00cf019c03bc1ed00ef209403bc41700ef109403bc0ab080d019e10180678486019e25b898480bf000402fc7a100bf170c02fc07d00bf080c02fc5350b0d00fe000803f83d600fe129808880170024005c00100171e84005caa90017126c005c2530017002c01fc1b5000500961e58025863e009639180258f7a00960b38025807e00e2005c07700170004005c7a100172acc005c11900172aa4005c49b0017094c005c099001707ac005cab1001719bc005c68100171994005c08500170f44005c60b00172b34005c54d0017017c005c2b3001701fc005c00b004b08ec012c0250101017e042805f87a2017e305805f813e017e04b805f9552017e2d5805f80be019e291806781c2019e08f85d880bf021402fc3d100bf000402fc1eb00bf094c02fc05f00cf10ac03d403980ce00e2012c523004b009453740818012020612980818e46020602f8081811602060d88081830202060bc808182ee02060bf808190c202060b3808182de02060168081802202060468081848602061908081815a0206427808080bf094c02fc0c500bf01ac02fc06500bf090c02fc23f00bf017c048c181012305e4048c8610123059c048c16f01230044048c03901230d84048c363009500e61e88039879600e603c803980722b3a047c523011f144c537408d84a602361f280d2810701d4041c1b101071c6c0d34077800201de3d08077956601de08c8077803601de5548077893601de12980778eb601de0e78077810601de10180778a6a01de2aa8077896e01de25a807787da01de148807780ee023644c808d8b6a0236121808d83ae02364c2808d824e0f9a03bc25300ef073c03bc20300ef12dc03bc00100ef006c03bc85700ef178c03bc6c900ef2ac403bc2f700ef169c03b40838002020e55980838036020e3d080838eb6020e0e780838012020e08c80839552020e24d808384a6020e041808d913202260608089819602261218089834e022629180898a6e29ba041c083010b0d84042c363010b0d54042c04b0bfd020e004808384a6020e1e58083836a020e561808380e2020e24e81a68017025c005c25300172aa4005c00100171e84005c335001716ac005c0810017182c005c00b00fd0206129808187a2020609c808187ba02061b180818096018203fc09f00ff079403fc7f30dfd01de2c6807784720762004cacb0013) (q (ReplayFast.packedGroup 6 0x6614c801988b60066265801982ee0066191801980b200661ce8019871a00661c98019959e00663cc801880c32adc030cab300c32ae4030c4cf00c3059c030c28900c30114030c225043d017e129802880bb101402ec33b117d015e06980578c4a015e1bb8798802b005402bc06d00af116c254404b84a6012e000804b8cb6012e337804b8ce2012e39f804b9562012e16e804b88b6012e037804b85f6221a019c253006718e4019c03300970e143e0404780061aa2015c00100572acc015c01b0057002c015c1dd005500c655880318cee00c2019c253006701bc02e40318b920532016c363005b24f409e402b80de00ae129802b86aa0172012cac3004b172c012c881004b18e4012c95110c9002e1b1800b927a1872001c003159500265668009923a00262658024800700b4001cab30007002c001caa900070024001c00300570774015c00100571e84015c26500570464015c2c9005700c4015c02b00672304019cac3006710cc019c5950067006c019c03f0067250c019c5550067011c3db402b800200ae559802b803600ae024802a80630004018c7a10063233c001402d800600b6000802d8f4200b64678ab6803f08ec56640039596000e00080039566000e00d80038f42000e55480038012000e0058003805a000e01880038592000e01980038232000e1328003803e000e01f80038866000e561800392fe000a01fc167007f0d9c0244033800200ce2aa803383ea14f200fc723003f12e400fc01f0ff100c60168031955200c600080318f4200c655b80318e4600c625c80318ff200c612f80318b560aca016c00b005b1904559402b8856059a014c1a70053116c280402584a624b200fc5ab0565002e565800b8002002e3d0800b803e002e467800b956e002e0058025955200962da80258232009607a80258f4e00962d5802583ba009646d8025804a00a60008029956600a600d802984ca00a607f80298b0200a61b18029957200a61c580298a0e00a6561802983da00a625b8029917624c2012c001004b2adc012cab3004b006c012c119004b03d4012c1dd004b1874012c26501fd007e565801f8002007e3d0801f803e00965548025956600960128029805200ae004802b823200ae24d802b86c600ae1b0802b809600ae132802b811600ae24e81a680530004014c7a100532aa4014c0250053126c014c01f00530d84014cac3005300a4015c5e31561009600f802586c600961b08025804a2aca00ec4d1003b133c00ec697003b232400e402595860096004802580020096132802585b200961998002803f007c012c99b004b1f44562401f8016007e004801f9552007e000801f8f42007e018801f8e46007e55b801f8056007e24d801f8796007e1e8801f803e00960978025805a00963d380258e4e00961328025956600960128033807e00ce566803382e200ce3058033800600ce21980338dd200ce2ea803382ce00ce558803385ce00ce34080338066015e51580579152015e268838a806729bc019c3ed00670bcc019c2030067035c019c0330dd900fe132803f800200fe393803f944a00fe537803f94e600fe1f6803f8e8e00fe562803f91ea00fe475803f8be602fa012c031004b1c8c012cab7004b007c012c001004b1e84012c02b004b002c012c02d004b0024012c265004b1e9c012c12f004b2aa4012c49b004b0f2c012c3d1004b01e4012c025007f000401fc265007f126c01fcacd007f289401fc3ed007f178c01fcab1007f1a0401fc05f0a0d00b655c802d803e00b6097802d800200b63d0802d955200b6015802d893600b61e5802d87a200b603c802d806200b6391802d956e00b6004802d84ca00b60168025899e00963058025873a0096001802588660092016c001005b1e84016c02b005b0994016c031005b1c8c016cab7005b2ae4016c01f005b2aa4016c49b005b002c016cacd005b1eac016ca25005b0fb4016c5e3005b2ac4016c681005b017c016c42b0a19009655b80258ebe0096286802582ce00960b78025805a0096494802580ca165a00fc02b003f002c00fc001003f009400fc727003d009600080258f4200963ad802580362aca00fc265003f002c00fc001003f1ccc00fc031003f1c8c00fcab7003f1e8400fcaa9003f00ac00fc49b003f0f4400fc009003f046400fc01f004b2b34012ca25004b29bc012c3ed004b00fc012c747004b080c012c29d004b2054012cac5004b0264012c80b1561007e004801f8e46007e55b801f9572007e1e8801f899e007e305801f8726007e101801f8006007e00f802581ae009625b8025886600960128124807f002c01fc001007f1ccc01fc009007f2aa401fc7a1007f29bc01fca73007f0fb401fc747007f080c01fcac5007f182c01fc8f500ad00ae129802b800200ae005802b805600fe55c803f8e4e00fe3d3803f806200fe3b8803f89a200fe34b803f80c200fe097803f93be00fe4ee803f8e4a00fe38b803f801200fe554803f8f4200fe559803f807e019e56680678bfa019e2f980678bf2019e2658067945a019e36780678796019e1e88067864a019e1cf806780ce01a6562807c80cf28b4033c8eb00cf20dc033c5e900cf046c40e4061800201864628061806201863918061956e018616c806680570004015c8c5005700c4015c72300572adc015c00b0057) (ReplayFast.packedGroup 6 0xb6400ac7070c3900465598011801200460088015802a006601480198032008654b8021959a00862bc8021803a209200cc2650033000400cc6670033006c00cc7a1003322bc00cc0470033110400ccac5003306d400cc5d700332b0c00cc5e30299005600080158012005633380159566005600d80158f42005600880158eb6005639380159572005600a80198af200662678019959a006627e88c2802b000400ac667002b2acc00ac01b002b1e8400ac75b002b1cbc00ac731002b099400ac363002b0d8400ac00b002b24f400ac02d002b2b0c00ac1dd002b238400ac81b002b2b1400ac9a7002b0c9c00ac021002b0c2400ac55b002b0b5400ac833002b09d400aca69002b045c17240118002004655980118036004616c801180160132004c00300130994004c05f00130024008ca9700232b34008c011002b009400acab7002b046400ac8a3002b1d9c00ac57f002b006400ac015006715e4019c01d1049005655b8015823200560018015956600562d3801580a200560b380158cc20056562801584ca00560008015803600561b1801586b600561b080158092005609e8015958600560ee8015804200560198015805600563018015800a005607580158dd6005600a803980d615ea019cab90067070c030402580be009600480258022009654b8025959a009601480258af20096412801d89960076266801d84ca0076000801d83da007625b801d896a00762dd801d87ce007611f801d8a8e091a008ca9700232b34008c26500230004008cab30023006c008c0030023004400ecab7003b046400ec661003b2b1400ec16f003b15fc00ec007003b2ae400ec727003b1e9c00ec033003b1e8400ec727003b1d6c00ecab7003b046400ec167003b011400ec02b003b0c2400ec29f003b09dc00ec98f003b24bc37e4007899e001e37e800680232a5c008cacd00230004008cab30023006c008c7a10023004400ec727003b1d6c00ec66f003b2ac400ec067003b0074012cac5004b1184271401d80020076559801d803600763d0801d8e4e00763ad801d8ce200763d3801d805200762bc801d89a20076200801d8ffa00764c7801d8612007600e802591ea29a2008ca9700232b34008cab90023133c008c5790051002602f800984ca002600080099566002600d8009800600263d080098012004655b80118232004633080118afe0046562801182ce00460b7801192ca00460228011802200962918025804a00e655c8039809600e63b3803980d200e641280398af200e625a803982be00e613b80398a0200e616b8039870a00e6035803986da00e601c87b480d30114034c00100d32acc034c01b00d3000c034c7a100d30d8c034c35500d30d6c034c02b00d30124034c00500d323ac034c1dd00d31bac034ca6700d31d14364404b8e4e012e3d3804b945a012e0158033904a00ce2bc8033896a051a015cab300570d8c015c361005704f4015cac3005700842f940258a46009600080258f4200963e28025896a009637e8025852e00963a480258a0600963ae8025838600962678025810e00963a0802586fa2b32004c05f00130004004cab30013006c004c00300131e84004c009004b1d6c012c02500571c9c015c0290057011c015cac500572594015c523005700ac019cac3006700cc025cacd00971ecc025c5b5009706d4025c833083500ce0018033863a00ce13280338066012e1b682988067000c019c00100671e84019c1b5006720cc20d402b92ca00ae000802b956600ae00d802b8eb600ae395802b8e5200ae132802b8b5a00ae470802b8bee00ae010802b842600ae16a802b91d600ae514802b94ce00ae4c4802b883200ae08c81a6804b017c012c001004b2acc012c01b004b1e84012c009004b1d6c012c1cf004b0994012cab9004b0094015c0290057011c015c503005715e4015cac5005712dc015c4b500572594015c523058100a61328029800200a65598029803600a61aa802986c200a60058029927a00a6561802983ba00a64708029814600a604b857a804b017c012c001004b2acc012c01b004b1e84012c009004b1d6c012c72f004b0094014cacd00531eac014c37d005316d4014c9071589009655c802584ca009600080259566009600d8025800600963d08025899e00962bc80258a1200961b1802586c200960058025927a00960fa8025958600960ee802591c2009634880258ab600965628025804a0e12004c05f00130004004c7a100131d0c004c65b001319bc004c67100132ac4004c06900132ae4004c02b0013011c004cac500132594004c00900532b34014c7b30053288415f4009800200263d08009808e0026562800992ca00262918009800600261328009825e00263378009956200260378009822a00260198009805200260258009853200262da800981ce0026510800987720022034c26500d304bc034c00100d319bc034cab100d301bc034c1b100d30264034c44700d300ac034c11500d30604034c4b500d3247c2bc4067899e019e2bc802a80bf000402fcab300bf006c02fc8c500bf0b6402fc05f00cb2adc032c11900cb0d9c032c04902cd017e000805f9566017e00d805f8016209202cc55100b32c2402e401984a600663b38019959a006655b801980a20066558801980de006608a80198282006602f80198362)))) (q (q (ReplayFast.packedGroup 6 0x12cc011c383004706d4011cac3001900865598021851a008622e8021958a00862598021917e008625480219586008601880218222008200bc015002f004c00bc007002f2acc00bc001002f0a3400bc01b002f12cc00bc383002f22bc00bc45f002d007600a801d80260076000801d8f420076003801d95660076259801d8706007655b801d8e320076457801d803a008e163802392e60eda00ec001003b2acc00ec01b003b001c00ec003003b004c00ec28d003b117400ecac5003b0e0c00ecab7003b22bc00ec1b5003b2b0c00ec031003b005400ec1a5003b02642ad40179566005e2a08017858e005e0058152802b09bc00340138006004e00380138002004e55980138966004e13780138706004e22f8013858e004e2a08013917e004e56180138026005655b80158282005600a8ab0802722fc009cac300270004009cab30027006c009c5ad0027002c009c8e1002706ac009c1a700270614009c041002713844124009800e00262598009802600260038009870600265598009800200263338009956e00262158009803a002600b80098036002633b80099562002609780098f4200260108009889a002622b80098eb2002655c80098f6600262da80098706002607480098012008e2dd802386b60542010cab300432adc010c2c70043059c010c04900430d8c2814017800e005e2598017959a005e0008017803a005e00180178026005e3338017956e005e21580178cee005e5588017825e005e00380178706005e3d0801780a2005e00f80178a6e005e226801788ae005e3ac80179572005e00b802183ba0086078802181da008607780219132008645280218672008613180218f2600860138021814a00860b68021816e00861ad80218076008656780218a16008619d8021830e070200bc001002f004c00bc667002f001c00bc003002f0e0c00bc01d002f007c00bc44d002f115c00bc001002f000c00bc007002f0e0c00bc013002f199c00bcab7002f10ac00bc01d002f19dc00bcab1002f014400bc12f002f03a400bc009002f00d400bc143002f063c00bc09b002f15ec00bc0170043018c0b6401f956e007e215801f8a82007e254801f8a86142200ec26f000d006625789548027001c009c0030027117c009c26f00270e0c009c0010027004c00ccab70033186400cc14100332b0c00ccab1003312cc00acab3002b0b1c00ac30f002b0d8c3464013800e004e22f801384de004e39f800080232adc008c42b00232acc008c45f002312cc008c2c700c900361c1800d81d20036004800d828600360c7800d810e003604d800d90020036469856e80130354004cae500ad001e00380098012003655b800d88562b2a004cacb00130024006c001001b001c006c28d156500265658009800e0026559800984ca002621480099586002600080098b5a002600d800991c2002620e8009881e00262738500800f2b2c003c00d000f001c004c57900132094004c00900232a5c008c01d1599002655980098022002655b8009800e00261288009801a00264128009896e0026000800983ea00260048013809a004e3d080138882004e00a80138af2004e0f6801383e6004e00980199572006600d801980060066011801982ce00660228019809200662c080198bea006600c801f9586007e02e801f886e007a00cc00100331e8400cc4410033000c00cc59f0033244c00ccac500331f4400cc0530033227c00cc899003308ec1a4401583ba005605886c880272094009c0010027000c009c7a1002702bc009c4d900272b34009ca970027008c009c16f002708443a0400d80120036008800d800e0036010800d956e00361b1800d86aa00361ad800d86c20036561800d84a200362dd800d802a003600c800d952e0036566800d80020036559800d80360036001800d80a20036383800d8c3a003609e800d83ba003600680138c06004e1de80138702004e1bb80138c9a004e07580138946004e2508013958a004e3758013839a004e049801388e2004e22d80138062004e2bd801380260096031852c8033000400ccab30033006c00cc7a10033110400cc019001b16ec006c251001b0004006c1dd001b15d4006c62b001b1b24006cab1001b0014006c677001900861aa802186b600862dd802184a2008655b8021804200965668025952e00961b1802586c200965618025802a009600080258f4200962208025957200960e1802586c20096561802586b600961aa802586c6009612880258002009655980258036009638380258c3a00960ee80258aea00963648025806200960fa802583e2009656280258e92009618b802580fe0faa010cab90043070c010c2890043133c010c92b00430884010c6fd0b6d005600080159566005600d801585b20056383861c800f0044003c009000f2acc003c007002b000400acab7002b013400ac01500432b34010c01b00431e84010c57900432094010c0af00431344010c4b500432ae4010c04f00431c9c010c75b004319dc010c67900432ac4010c7bf02690066383861c802b230c27e40079566001e00480078022001e00080078006001e00d8007956e001e1b1800786c2001e5618007802a001e55980078f42001e08c80078cc2001e56280078e0e001e4d3800786fa001e1848007959a001e0158007800e2ae200acab3002b) (ReplayFast.packedGroup 6 0x1c1c009c013002f0c745614015956e00560248015918a005601f8015809a00561e28012801f2acc007c001001f002c007c007001f0014007c641001f2aac007c7a1001f06e4007c26f12e5001e5658007801e001e55b80078016001e00280079566001e32080078002001e00d80079556001e00180078f42001e1468007800e00562218015958a005600a80178b2a005e46080179586005e00b8019862a006655880199102006633b801986e6006602d875a802b001400acaab002b000400ac7a1002b110c00acac5002b2acc00ac003002b0a3400acab7002b190400ac01b002b187400ac049002b1f4c00ac013002b0c5400a40179586005e0218017856e0bb2003c00b000f0004003c005000f000c003cab3000f006c003c641000f003c003c28d000f2314003cab7000f2acc003c007002f140c00bc049002f1f4c00bc3c5002500563838ac280271284009c4a30027042401e400f9566003e002800f9556003e005800f8372003e320800f8002003e3d0800f84b625ca005c0030017002c007c45f001f09bc007c00f00272adc009c14100272ac4009c00500272acc009c64100270004009cacb002710ac009c1190027004c00ac0190dc9004e45f8258801f002c007c005001f2acc007c641001f0004007c01b001f0034007cac3001f000c007c45f001f22fc565400b801e002e0058013800a004e55980138002004e00d80138006004e5658011956e004621580118f42004655980118232004632080118d520046562801188d2004620c8011917e00465618011918200460248166801f002c007c005001f2acc007c641001f0004007c01b001f0034007cac3001f0014007c001001f000c007c7a1001f2b2c007c429001f21d4007cac5001f11a4007c419117d0036559800d918219b2005c00100172b2c005c8c500170014005cab300171904005c01b00170024005cab7001710ac03240098002002655980098036002600280098c8200264628009800e002630e8009959600262d6800995860026214800986c2140a003cacb000f1654003c8c1000f22cc28140059596001600380058966001600880058006001600080059566001614680058012001654b8005959a001601080058016001655b8005800e0016001800580220016000800595660016146800588ba001656280058036001600980058012001652880058f4200160188005805e00160038005800600160088005800200165598005851a001622e8005958a0016004800594a2001652a800591ca001600d8005801a00160ee800580aa00161c18005952e00165668005802600160058005803e001622b8005889a001601880058eb2001655c80058be60016002800f825e003e33b800f82a2003e55b800f81de003e076800f83ba003e028800f8002003e559800f8036003e1b1800f86aa003e1e1800f87ba003e024800f8f32003e251800f82da003e241800e80170034005c1dd00170044005c00100172acc005c28d0017006c005c0070017002c0a8400d800e0036001800d80220036000800d95660036146800d88ba0036562800d80360036009800d8012003652a800d94a600361c1800d836a0036561800d80620032008c007002312cc008c011002b2acc00ac007002b000c00ac45f002b004c00ac009002b2a5c00acacd002b0e0c00ac541002b143c00ac001002b006c00ac8bf002b2b0c00ac5ad002b260434d4011800200465598011803600460098011800e00461c18010802709bc0034009956600260018009800200260098009851a00263d080098012005600380158036005625980158706005622e8015958a005600a8017803a005e00b8023804600963ad8025839e009601280278062009e561802786c2009e18e8027886e009e0da8027917e009e20280278a1a009e0ee8027915e009e2da80278a6e009e26880279236009e0988ab88047001c011c00300472acc011c0010047004c011c28d00471174011cac50047006c011c4b30047008c013c031004f2b0c013c3610a05008e0008023803a008e00a80239566008e00180238026008e1468023800e008e00d80238966008e1c180238046009e55c80278a06009e1cc802786c6009e26a8027804e00a609a8029827600a64bb80298a8200a61638029895200a6024802982ea00da013c007004f0004013cab3004f006c013c4b3004f004c013c28d004f140c013c015004f0e0c013c00b004f117c1634023802e008e00080238f42008e01180278f6616d200bc01d002f005400bc007002f000c00bcab3002f000400bc013002f0a3400bc45d002f2b1400bc7a1002f002400bc01b002f12cc00bc383002f2b3400bc017004f1d6c013c1cf004f0094013c031004f2b0c013c361004f01742864025813200960908202802f2b3400bc007002f000c00bcab3002f000400bc013002f0a3400bc45d002f2b1400bc01b002f12cc00bc017004b00c4010cac300430d84010c0590a15005e00e8017959a005e00080179566005e00180178026005e1468017800e005e2a580179572005e1c180178036005e00a8017802e008601080258a6e00963d08025804600960ee802581e2009644c8025914a009613180258f2604d2011c0070047297c011c00100470054011c0130047000c011cab300470a34011c45d00472b14011c9a70047)) (q (ReplayFast.packedGroup 3 0x21d4007cac5001f11a4007c419117d002e001800b800a002e000800b9566002e00d800b8c82002e006800b9586002e005800f88be22fa005c00500172acc005c64100170004005c3db00172ac4005c01b0017000c005c00d00172b0c005c00900172aac005c7a1001701cc005ca670017106445f40099566002600280098012002e46288b480130024005cab700170014005cab300171904005c0010017006c005c003001710ac00a40079596001e003800b8016003e002800f9566003e320800f8002003e00d800f8006003e146800f801e004e009801789660d9a009cab700272acc009c61d00270124009c7d30027) (q (ReplayFast.packedGroup 2 0xe00180058016001655b8005885600160028007800e00261e483f48003000c000c00b00030024000c00500030004006cab3001b006c008400b801a002e002800b9566002e005800f896622d2006cab3001b0014006c003001b0004006c01b001b1904006c00d001f2b0c007c429001f0024007c7a1001f) (ReplayFast.packedGroup 0 0x55a80018002000e55e800384be000e0788003854e000656580018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000010000001000000100020002000000000921200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000010000001000000100020002000000000921200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000010000001000000100020002000000000921200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 48, 53, 56, 59, 97, 113, 128, 156, 184, 248, 253] 0x2100000000000000010000001000000100020002000000000921200001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
