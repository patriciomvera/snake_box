import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xab664082ad99120ab665282ad85360ab6665829f99720a7e5b88cba853732ac65a401d8532007600e8c8e85330a6414dc28d18f10a6614c829b84ae31a214cc29305330a6462c401f8512007a149c28905270a4c623428985120a6e12a8c3285130a2414dc281053709f414dcc1d0537307c14dcc130537305414dcc0505372fc414dcbeb05372d4c5f6401f803e0a6e149829b85320a6e00e829b851a0a6e12b829b999e0a6e655829b996a0a6e623829b98b20a6e634829b98f20a6e647829b994a0a6e6408c88803b007414dc28d18f5007600e829b84ae31aa00ec299003b007462d429985260a6614c8c4a85270a4c14dc25518690a4e14482938526308a144c28105130a24603428197fe0a061278c00803f007c140ccab196d007e00f828185320a0600e8281851a0a0612b828184aa0a06653828199520a0664b828185020a6e61a829b98960a6e62d829b98d60a6e63d829b99023232140c29305030a24140cc210503308c140cc150503301c140c0e11801007e140801f851a007e12b801f803a007e14c801f84aa007e149801f8512007e13e801f9922007e649801f98fe007e63d801f98d6007e62d801f9892007e625801f987a007e61a801f9842007e611801f9826007e604801f803e0a6e5f58bf08533095414cc29b186d0956615825584aa30b2140c28d05030a0463e428d98de0a360018c708503095c140c28118d9095e62f825784ae3182140c01d05030a0462e401d855a007614d801d989a0076627801d987a007661b801d9856007600e8c2c85030a04146c2ad18a10a061468281850230ea146c299051b0a346144299853e0a6614c8c10853f0ad414fc29f17f90ad681382b5a04a2fa2156c281055b0a6c61c4281851a0a061408c26851b0a64146c28d181d0a6614f829985322fea14fd025053f408c5f3429b85020a6e1498c2485030a34140c28118190a3614c828d851a2fe214cd023053340845f2429385020a4e1448c0a85030a34140c28117ed0a36810828da03e2f8a144c281051309f45fa4281a03e0a0680e8be084fb407413ed01b17bd09de13b8fd484f33f4c13bcb351f9d002e0058e6c84eb002c7354271801639a2137c00b1ccd09b60058e6484d7398c005cb2b1cc10026004800b9766002a132c00904cb2ec400540078012001e5d7800a800b0014003cba5000d098e00282639746001a130c00504c32e84003425f8012097e5bc800a80070014001cb6f000d0006000800396d6000a12dc00104b72da40014259800209665b3800284af000412bcb6500050956000825596be000a127c001049f2d6c001424d966e09365968b4884972cd4125cb2b168d09265968249966e2d1211ecb2b047b2cd45a1423b93f2002a11cc9f7001508ce4fa800a846327cc005422b93e2002a10fc9ef001508764f6800a843726e40054219936e002a10bc9b3001508564d8800a842726b400542119352002a107c9a7001508364d1800a841726840054209933e002a103c99d001508164cd800a840726640054201932e002a0ffc00b03ff265400441fd801607f64c9800883f7002c0fdc991001107e600581f9931e00220fbc00b03ef263400441f5801607d64c5800883e724a400341ef924e001a0f6c925000d07ae491800683d3248400341e7923e001a0f1c91d000d077e48d800683b7246400341d9922e001a0ebc8f1000d07564778006838b23ac00341c391d2001a0e0c8e7000d06f647280068377238c00341b991c2001a0dac8dd000d06be46d80068357236400341a591ae001a0d1c8d5000d066e46980068333001c0ccc8d10009063e003818f919e00120c5c007031723340024189800e06264658004830b001c0c2c8c9000905d60038175918e00120b9c8ad000505c6454800282df229c001416b914a000a0b2c76b0005058e3b4800282c31d9c001415d8eca000a0abc76100050546369800a82931b4400541478d9e002a0a2c6cd001504fe365800a82731a9400141298d46000a093c69f0005048e34e80028243185c003411f8c2a001a08ec613000d046e30880068233183c00341178c1a001a08ac609000504463018002820f177c00141038bba000a080c5db000503fe2ec800281fb175c00140fb8b62000a07cc5af000503962d6800281c716a400140e18b4e000a06ec5a50005033622d80088197115c00440c988a20022063c44f001103162268008816f10d400440af88660022054c4310011029e2178008814b10a400440a3884a0022050c41d0011027e20d8008813b1064004409b882e002204cc4130011025e00480978822002a048c0090123103c005408f8012023e206800a811b0024046c4090015022e004808b880e002a044c3890009021e1c18004810b0e04002408386fe0012040c361000901fe1af800480fb0d64002407b86aa001203cc353000901de1a8800480eb0d34002405f800a017e1a2800680bb0c9c000405b863e000202cc31d0001015e0ec800080ab075c000405383aa0002026c11f0011011e08e80088083046c004403f8232002201ec115001100ee0808000807303fc00040378122001201ac08d000900ce043800480630214002402b81060012012c0810009008e03d8000803b015c000401b80aa000200cc0530001005e01f8000802700ec000400f80720002006c0350001) (ReplayFast.packedGroup 6 0x131e2d184c7977a1672262ca8f16491306500824c86230c4459844bf94aa12fe5e88a5086bb250c1ae44bd8d2e2c8225dc6af09772c8425dc06909770e74076449188da124623584918922293225cc44d164912ce25984b989f62cf2259cac509672b54259cb3b096713d459344ad967a12b640084ad95a22c5a07ac0f5164112ae32a8b1e89531174254c44f06a512961d884a587f6129625284a7917a2cc2252c33307f5128626e8b3889371e2424dc78f092b090c59342b582560ad2249c77709271e0c249c12b038d124645c8b30891f1ddc41a4487890e2ce2245cb3109170cbc245c2a7062111fe0e3847f83a211fe01f847f8192092a23ec0ed164100f60bb803d825a00f223dcb2508f71e2423dc8150f9d11e659e8479958611e64008b1685e70bcc5974475964211d6349847597861a5a239c5690529119612882a088bf11ac295445d944a117650e824c88b7121c3d1445984a20a721c2c7030709115e59484578eee20aa22acb1d08ab17dc229c83b0b3511462978451973e14b2227ca2b089f288c126444d8f122c9a225c12f0f450d2e592834b86961f3a217c42f1e6511262178f30885b10b47cc4435885e3cd2219c42f1e6d10c62168f9a885f3cac217c2631e5910b67c9842d84ca3e52215c24908571e343d643d58e620f521f4c3e91e9d10a61f48f4c884f0fa47a8442587d23d4a211cf6308470ef47b2442183ca10863be8180883f07840c0441d8cca1076061841d82e61076131823c8837001c2104419900220c220bc7f3164d0e964a983a592a20e9659d83a5874a2cc220ac261082b12141ab40c38cda030e0618b2688272ca4209c6af105510462938b3a881f13b4295440d85ee2cba205c7fb106110264048830880f14b459d44058a522cea1f9c6af10550fbe0ca83ef88c607221f6c00707db11a421043eb925e0fae49d824887d33d1c1f4c0051e910f9e5368b2286a31cec1a843e5887e10821f0c0c507c303340e743db825e1e8a1ecc965049105ce49a8173929209220b0cb3d02c32c5c0b0cb1502c305840b9c17316810f5e58a8b3c87ab1cb412643cf8f120f3e59383cf84a207c21e6c06916390f2e59e83cb96220f2e0f48b16807b05dc01ec179007b00f41e2c0a704950ece2fb889a875f25b458a43a9949e2cca1d1c10d07471acc59043a1964a0e863e783a18f920e863c68395838a09221c8c95f04910e2e592838b8f160e2e38487ce871304bc3d1438784920e1e3c683878c3e1f321a5c34b070b1c1412643838b422c721c0c39d07030e641c0cb21070317f4598437f8dea0dfe371824c86d32bdc59d4135826a071a1b3c4ef06cf2b5459e4365839e0d8e0c68363832a092a1b0c0d506c3088c0e8435f964e0d7e565835f8cf21fca1aecb2106bb25141aec93f06b703c41acc07116610d5658f83558c3e19421a9c55716790d463a0835183220d46126835184ca092a1a7c373069f0db411e4051963e0146028864a869b155459e434b964a0d2e381834b8f161f3a1a4c2210693111c26e434796460d1e37587a2868b042c1a2c10f068720ac59442fd85fa2cba1a0d019205100060008ef68677000477a432980023bca193c0011de10c960008eee85370a6c6d1432385363682190c29b1b3d0c7e14d8d9c863b0a6c6cd431b8536366200fc01f1a610ab61568d1c86330ab468d4317855a346218ac2ad1a2d0c4e1568d1484b3096467b430d84b233d2183c25919e50c1612c8cf086070964677401d803a3392180c01d19c50a6614c8cc885ff0a6466342938526328217dc293193d0be66408c8485e33204641428d851a31d2177c28d18e5095e12b8c6485db095c631428985123152039c07318850bae0398c4084ab095461842e984aa30ba140c28118090b961408c0284fb09f45f942e384fa2fc2170d01b17b90b7e59b8a9485bb2cdc53942d7965a1602169cb3509590b0e59582c285832cac16042d18d7e2c7a166c831165100be0178b1c83e32c9c0f8c4ed03e306340f8c1f104890b2e59182cb84a20b2e59282cb964e0b2e3c487a8859316fc58e407d87f201f603e83fc857f2cbc15fc2a7057f0cbc17942b995862bca15ac1e1038d0006774800180023baa14dcd950537096c6cb401d85320076666801d803a0a6a14cc29305330a6415a401d8532007600e8ca485273204149c293190d0a6614982998532322a15acca3056b32ac659429385260ad61468c7685270a4c15ac25718cd0a4e14482938526315a144c07305130a246224073987a01ce61f806f80e601be590806f8bf201be0378b1c803f0ab400fc01f1a3d0ab668882ad84be344a00fc01d003f0a6400fccab003f007c156ccb5055b3294156cc811911007e12c801f803e0ab614482ad85260ab612b82ad85320ab614682ad9a1a0ab665582ad9a1e0ab667b82ad856e0ab667182ad99960ab615682b5988a0ad662b82b5856a0ae663382b998ee322a15bccfd056f33ec15bccd1056f2dd466942b585120ad614982b584ae0ad614682b599960ad666682b599660ad665182b5855a0ad662282b598ae0ad663382b598ee0ad66408c86855b32ec156ccb9055b33f4156ccfb055b30f4156cc3f055b0344156c67f1641007e12c801f803e33e212ccceb04b30964676401f803e0ab614c82ad803a0ab667382ad99d20ab666882ad99a6)) (q (ReplayFast.packedGroup 6 0x128c253cb25094f1eb4253c78d094f0924253c157094f1394253c561094f2cf4253ca8d0aed055e24b8156894729b41ed42df84760b7e10e82df8b660b7e59882df8a620b7e29d82df84620b7e11c82df83f60b7e0fb82df839e0b7e0e882df80de0b7e03482df8aae0b7e29e82df91420b7e58e82df93be0b7e1cf82df92660b7e4a382df93c20b7e4f282df93ce0b7e2c182df8b0e0b7e2c582df952e0b7e36382df922a0b7e16f838994da0e26290836885bf2ce416fc10f05bf0b7c1c4c56107130ffc1c4c4e5071314d41c4c547071312741c4cb1f07132c941c4c54107131f341c4c78907131e3c122c245164d0b7e59e82df8a320b7e2bb82df824e0b7e0e182df898a0b7e36182df92260b7e12482df85be0e263c683898c3e0e263d683898b26193a17bc64f163d07763bd81dd8eee077659c81bf965206fe2b685ae81fb03f459141ab8a8e06ae2a281dc829f04ec0a7c137167d03f611d80fd843a03f659980fd866603f659d80fd8a6203f611880fd8a4a03f63a480fd83ca03f60df80fd873a03f608780fd94ae03f65e380fd888e03f629d80fd847203f60fd80fd83ee03f60a780fd965203f641180fd967203f62b380fd81fa06ae16e81ab80de06ae03881ab8aae06ae29e81ab966206ae4ef81ab914206ae4f181ab83560bde2c282f792b20bde4aa82f783c60bde0ec82f7882e0bde28c82f789da0bde253852c85bb074416ec12f0f5906fe34481bf8b6606fe29e81bf88d6072a07ecb3b01fb2ce407ec56701fb08c407ec21d01fb2ccc07ec33301fb149407ec1e501fb1d2407ec53101fb0e7407ec23b01fb03f40dfcb97037f2cbc0dfc557037f07440dfc47d037f03c40dfc12f037f2db40dfc45b037f0d3c0dfc0890a5903f659d80fd967203f62b380fd846203f610e80fd966603f619980fd8a4a03f60f280fd8e9203f629880fd873a03f652b80fd888e03f611d80fd847203f600480fd87fe03f607e81bf965e06fe2ab81bf839606fe0e881bf88ce06fe09781bf824a06fe12581bf88b606fe29681bf89ca06fe29a8157894615da07ecb3b01fb0e7407ecb3901fb159c07ec3ff01fb016c07ec23101fb087407ecb3301fb0ccc07ec52501fb079407ec74901fb14c407eca5701fb2f1c07ec44701fb055c07ec23b01fb002407ec1ff01fb07dc07ec32f01fb0cd407ecb3101fb06fc07ec86101fb155c07ec8a101fb072c07ec1d101fb03f416ec46705bb04bc16ec12505bb0b7417bc24b05ef29d417bc45b05ef160c17bc52d05ef139417bc74505ef14d417bc4a305ef12b43a141bf966206fe59d81bf873a06fe29881bf843a06fe11881bf847606fe11c81bf83f606fe0fb81bf93be06fe4f181bf8b0a06fe4ac81bf94ee06fe16e81bf83a206fe03781bf8a7a06fe45081bf835606fe4aa81bf83b206fe28c81bf837e0bde3c48b2485bb04bc16ec12b05bb2c7416ec53905bb2ce416ecb3b05bb0e2416ec45b05bb06bc16e41bf964e06fe59781bf967606fe1ce81bf8aba06fe27681bf87fe06fe29581bf8a5a06fe1d881bf877606fe59281bf8f1e06fe12281bf847e06fe13381bf816a06fe27f81bf967e06fe03d81bf80ee06fe02281bf88fa06fe17b81bf837e16de00b817c8b671a242d9c6870a35129e24387a8829f043c0a7c829029f15ac0a7c295029f088459c413d827a053e0a7824a86670ccc253454383ca150e2a185248b63119c12545af84420a522d6c5670ae916ae64a85ab8c62325a2d4c8b714ad169e0e885a796c6073a2d2cd330b4b1c1c69a45078a0e073a2abc0710aad1686223857e8b3b2d54078459b9662166e44f859b979a22722cac38f0b2b0e5c11e458f8b362c722c6cb3d0b1b13142bb4447888e2ce22c0c25500e515fe52a8b328aef2c5c59e457586ee0fe22b8cb3f0ae301140be45659cde15964258e70859f3a04167ce83059f0b3c2b2c2db167d155e598855780de155e03485559142154e41d8b1c897f12fc599454d8a86149229cc5390a35150e19b85439666150e25f8b2e8a83187c2a0c62f049114ee10e853b847214ee4c2853b8a76148a29ec06f0a7b01c428d436b86d614f61b884fe8a7714ec29ec1e50a7b087429ec9870a7b08c4292453b847614ee10e853b930a14ee4c3853b8a7614f628d853d88d614f6298853d846214f629e8541964215060388541839615063a485248a7b1ac458f453b930e14ee4c2853b843a14ee11d853b8e9e14ee298853b8a7614f60f2853d80de14f60e5853d83a214f6235853d825614f629c8b1c8a77261c29dc21d0a7708c42924539966214e65df88a28a631d04298c197164d14a659e8529962614a65e58b188a4b2944599452395e62cea28dc89f166114665898b3c8a2b193458f450d8d5e2c82284caf51675141e5ab81ca8a0b0eac282c3b10479140e3e78b24821b20c4086c835021b043415042d185a2140e1ce80f289ff02c427fc0b9047913f645b84fd937e296227dcb2509f71fec3e744f58a562cea277c22109df135458f44dd96521376168882e89b321ec26cc8851681135e59884d783b2135e0f388a280a3192c028c05109af172c59744d596521356357882e89a71abc269c39d08f9097612e84d3965213464058b24899f01c407644cd91ea133647e82488997243c26e40c38182030e061823c8993200441744c7963a) (ReplayFast.packedGroup 6 0x26e04d824a8d3f170458f469d91362cc21b3c4b306cf0d9c59345d39666174e52685d38ba6294234dc26111bd131651684c5945e2d020a8c21702a111de23b84c4823f1a3408fc4bd023f066c08fc1e3023d10de132843684b3096460c45bb8b7636a234bc5bb1b551a462dd8dac8d1f380470246879c02381a342ce011c051a0e7148e2c8cff38a4717467d9c5238aa129c2531c7919ee1298e3e8cef094c71d45b98b723c9233ac5b91e4516de2db8f5c8cd316dc7ad45b38b663e3a2d7c5af1f45162e2c58fac822b04547ee44a7894e3f9a2c2c5851ff9199e2dd8dae8cc316ec6d8465d9c02382232dce011c1519667008e0c8caf38a471846559c5238ca329ce291c69193e1298e408c9b094c72146418b723c9a318c5b91e5118b62db8f5e8c5716dc7b046278b663e42312c5af1f4918762c58fae8c3716ec6d9461784a6391230ac5851ffd007600e8d2e8c2704547ef4611894e3fa200fc01f1a9112762bb849d877a2c6a23bc49d167111c6238847788ee092a307ca110c1f2834307c35903911836508860d941a18361ac81c68c1701a423f46099082182650589a48c0f01c4303c46b038d090e27f82428c0b2ccc302ca0f0c0b1ddc52646038dd6180e3748603963a180e03481348c032cf4300c1b90c0306f458a44e189c22ce22ffc6f90bff1b9c12645078df2141e37a85078a0e2c722fcc90f163d17be5268b328bd301bc2f4c5e30bd312f42f4c937023d179e49b85408bbf25342ef45e380de178e038868c8bc309342f0c78b1649127e24f84e6823f047c12445df941a2bea0a8c151049917765068b308bb72c8c2edc78d0f59176637585d98dd2176637785d9963a176603481c88baf19ac20b4337866e175e52b85d7978e15322eac78b0f4d174e4e5845c8b9f2cf42e7c4ed164d171e47983ea8b8b2c8c2e2c78d0f51170e08b85c38236105a2cfc7890f590c0633183018cd60922171c6ed05c71b8422e42b78b3e2c72156c81916490a0659c828184420a0622284da84fb088459c4255963a09560138255969600b205ec0bd047901ce6558cb0803f007c00ec2ad003b0074039c29300e70be4039c28d00e7095c039c28900e701cc12ac25504fb096413ecc1904fb305413ec27d05032c74140c04b182509f600e827d852609f617c827d851a09f612b827d851209f6039827d84aa09f612c827d983209f660a827d963e09f62e08c12803b007413ec29904fb32ac658401d803a09f6685827d861a09f6684827d856e337a12cc28104b309f412cc2e104b32f6c12ccbd904b30b8c12ccbeb04b32d345f6401d84b2007600e830185fe0c0665d830199720c0618085c399a2170e5b88cd28b7736942ddc1e51b4d094e2dd8253964e094e2e182539652094e71c825384a638da2ddc5bb0b8b2cf42e2ce390b8b205c71b45c39c72170e2688e368b7738e42ddc25d1c6d16e678e85b984c23c7a2dbc5b70b732c842dccf570b730e7c7aa45b79eae16de1d28f548b673e242d9c0071f1516be7cf85af888e3e722c5cfa70b1700247d445858b0a162e593858b8b1616be59d85af9ff216be1b38ff68b173fdc2c5cff90b1716142c3cacd164d16167fc858589663fda08acfd7022b04542c2cb3b0b0b0f9c7ec44a79fc2129e7f184a7894e13162628b3c894f129c59c4583873a160e1cf8522820304042c1c0f91681149e243852681db2c84076c0f101db03b42c1cb6d0aab0fe42aac3fd0aab01f42aac0750aab021c11e45458e1e2d020a0c14b0283050459f45439cde150e41e8e708a773a0429dce830a77216429dc84f168114c63e68b248a572c9c295c6730a571e4c20b452795d6149a0eecb2703bb1fec0ee44fb83aa0922256c78f1649129e7f084a7893a3f8a251cb2109472cc4251c0f1094703cc251c06f09472d542aa444b8f5a2c8a1efd00f20210e260598389817a0d3a1bdcb1f06f721ac1bdc8690c9d07763c4841682af112c59141138226055e35b8b28822b3f5c08ac4871fb1043e59d810f929a148a050cb390143028458f40fd8f1213ea050c0a101fb2c8407ec23101fb087407ec6b301fb1abc07ec543037d028611880a1843a028659980a18666028629280a194ae028622380a18476028611c80a18012028608780a181fa02860ee80a18a6202860f280a1967202860df80a19046028659180a1822a028659780a18aae02860e580a183a202860508157824a055e125815782ae0dee1c4837b86f60f7e2b083df89ca0f7e27183df86da0f7e1ef84a386e6128e27784a381e2128e16e84a3964a128e27f844c86f72ccc1bdc33306f714941bdc1e506f7072c1bdc38906f72ce41bdc1d106f704ac1bdcb1d06f715dc1bdc4a306f70dec253cb1f094f16fc253c2dd094f2c94253c7bb0c9d128e28c84a38aee128e0e184a39672128e0ab84a39666128e19984a38a4a128e0f284a394ae128e22384a389ca128e59284a38ace128e16e84a386d2128e29184a38f1a128e53582df83b2092208ac239022b08ec08ac231022b087408acb33022b0ccc08ac525022b295c08ac10f022b077408acbc7022b079408acb39022b06fc08ac823022b03f408acb23022b111c08ac11505bf002416fcb9705bf0cbc16fcb3105bf0b7c251c12b094704bc251c125094704b4251cb1d0947092c251c539094724cc251c9470947))) (q (q (ReplayFast.packedGroup 6 0x16dc135c26b04db09b4129c25305d716cc175c5af05d71624175c2eb0863112418ac43504b310cc12cc43104b3096418a43059392155212dc6af04b50966149830484af096412b42fb84b20bea039c25900e5195612c87168ba3096432b45b784b21952135c25904d509b612c826c84a7096412945b384b216da2d7c2590b65162612c85ae85d70964175444984b2112221ac259086910ce12c843288630964218431584b20c52182c25906090a4e12c82928a0325ec4bc44b192f61742257ca3913cd120651c8588867f120419f42c789620b1a14cc501095d01ce03982988e2f01cc66142fb85f61c5a12bc257197d1c5e12b8cc48527095c14946158c2a402a389c615201119d633a900884ef3f1413b467d9f8609da214c4291f7119a63348fb8884b109433e46678cce19f2386c4251ee11a5e3338f7080033b3400046619d9a1982348cecb0cc11a3e74c8eb08d0f3a5c75846539d323aca005c00b1cfd18963298e7e863f189418f46318c4a18c230ec61d0c611a166e58de28b17372c6f2429b9af60a6a217cd7b0b15007e00f8d60861b007c6af42ff85fe0c3214cc299085d095e12b8cae8d07403480842e197d60b8233fcbed05c109e65f582788cef2fb413c4427884e3eda1f4c3e90ced19f61f48f7286470fa47b6432186460c8233dc3231ed119de1918f6e86430c847b5425784ae326a039c25700e518567fa86148ceb3fcc30a45859fe2161213bcfcd04ed04567e5811488533e0421446699efe10a2212cf110849199e787842480033b9c00046619dca000219dcee306751976770833a86533b7c194465b9dba0ca2193cedb064d196676c8326864b3b5419246578cae3a8a32ac6551d11195e32a8e8484d709ac73b465584d639ca005ce5f0015194e72e800a84eb396c13a464f9cb209d2138ce5704e1193672a827084df394c13746419ca209ba136c64104d90a26726826c84d70a2413546418512393a18fce27063d18c6712831e863b388c18e462d9c420c7218dce1f063518ae70e831a8627386c18946279c320c4a129c62704a50c0e70a825285130a2418146278512385a312cdff0cb118766fe86588c3737ec32d46179bf2196a309cdf70cb918466fa865c8b7737cc34345b99be21a1a2dbc5b70d1d0be66f6868e85130a2417c45b79bde0a261448dd08b673754144c2891b7116be1448dbc8537364414d458b9b260a6a178cd8f05e1161e6c682f085df362c17745819b120bba176cd8705d9129e6c282ec85d7129c17542e99b020baa144c28905d1129e6c182898512359a224cd6b05130a246a644359aa20a261448d36886734ec144c2891a4910c61448d288633341c18c43179a0a0c5a18ac43106290b96680831485130a2417244318512340a186cce1061910be66f830c860f3374183442d99b60c1a182c42d06090a3666b830485130a24146442d99b20a261448cbc85270a246604073852601ca17dc2fb00e50a2665682898512326212cc2590b010d0680b834085c32f64170427997b60b8213bc2770c21045608a84a684ef09dc309411584f20452214c4290c39109e213858a885310a43124427884e16ba214c4290861109e213842c88533e1c31344279f0a16ca212c4250c550fa61f4862c86470c8c2db4321864219a2212c43308490fa6217842686470c8c1f44321864210a2219c4331e8910be2178f4286470c8c7a0432186423cfa219c5b9086510be2c3843486470c8c2174321864211222dccf1b0c61161e78c864086473c5c2dc43219e2a19d2135ce4b04d50c7e3298616863b1954326431b8cae193a189c67f0cf5094e3418252860719dc181ce130cf90be66f5868485370a6c30d42f186461982177c3210ccd0bb618f869085d70c7434b42e98b760ba66bf831a85cb33fc189428d99aa0c0a12bc25705f10a2614482f084af095c146428985ca0bba12bc28904ad0b9617682e598a60b9617582e5982e0ba2170c2e505c30b845f744b38966161a1bcc3790e0f17e459746f7890e2cea2f4c0710bd118263d48b22821b043414e442b88562c8a2aac6f70c11134e012855489771afc25d42d18d7e134a12dc2d1164101460288b1e8357096c0d5460d941e1832382c4c91651137608584dc88e711cc594445988b22ca21f2c00707c9102e2058b288e0715a459c434986922ce20aec44713bd04060ae8100848f091c593424184822c9a2a8c55116791bfe3fb8b268dfb20bc59446f194ae2cca36fc83316511b764168b288db71fc459342f585ea2cba26dc4db16711b665888b3c8d271a4c590402d805a2c72014c02916391b5e3e48b248dab1fd459346d38f4e2c8a368c7d116491b3e3e78b248d9b1f2c59246cb8f522c8a364caef16750b4e23b82d28d8f001449546c5913a2cc2361c00913f5186600186188d8321c4597423f847e2c9a2acc55916791ae64508b308d6f228c59846b3800e269214bc29716510a7614e8b2889cb139459c44df89be2ce2271c4e316710a5614a8b288a5f14bc59d468d8d1a2c8234ac6951641168e2d18b1c81e303c4590464b8c962c7a358c7a3164503ce0798b2086af09841ab40ef81de2c82328c651163d009e0138b1c8d5b21d459746a790de2cba352c873165d1a8e4368b2e82a308c40a846a18d6a1a4a1a8c19d06a1026e0e5809b838e026e0ca809b831a) (ReplayFast.packedGroup 6 0x436086874d86f21d3659c874d8ace1d361fc874d96661d36199874d86921d3622385ee86932c841a4c39d0693159c1a4c3f906932ccc1a4c33306930ffc1a4c74b06932ccc1a4c5ef069314941a4c2cd0693080c1a4c3490e9b08843a6c5350e9b136c3a6cb3d0e9b121c3a147478cf21b6a3a1c45d0e87051c30447359d5a1cd675487359d8e1cd676187358cba1c3632d870d9e161c36783870d8e1a1cd619187359ef619a2086c151021b1af4086c6af021b2c84086c39d021b1afc086cb39021b159c086c10d0e6b111c39ac4450e6b2ccc39acb2f0e6b17bc29bc74716410436592810d8d7e0436357810d82a204363a5810d8d760436354810d966604363a6810d967204362b3810d825e0436590810d873a04361b3810d859a0436110810d821a14de0bf853782ee14de38f85378c5214de3a7853782b614de06285378a2214de2358537827a14de26d853789c614de59885378e6a14de1bb85378a6e1d0e2c687438f121d0e5978743967a1d0e5938743916e1d0e5178743944a1d0e27987428e9f03343a7c2250e9f04f43a7cb270e9f1e2439a474d83c20b32281cb390a07159c281c3ff0a0714d4281c5030d951d2e59285cf8ff6173e40485ce8e93117459e474786661d1e45b874786b203b2274c4e90e8f13c43a3cb3d0e8f2004593473f834e1cfe11a80f08e731d640e347318f121b520adc1cf02b7074c0adc6f30799054609781518eaa05460f281518d5e054659081519046054635e81518d7e0546599815182a2056e322815b86f2056e00d815b8d7a056e59c815b8ace056e35f815b8d5e056e590815b873a056e1bc815b87f2056e199815b8c8a056e0f2815b8c0e056e411815b86ce056e592815b82b61cc65c187318e421cc63c487318f1a1cc6593873189da1cc630087318e5e1cc6037873181e21cc611a81d08e5f1a74397c6b90e5f066c397c1db04911c8629887218c121c8623b8503890e13920adcb2502b71af40adcb3902b7159c0adc6bf02b71abc0adcb2102b70e740adc37902b70fe40adc33302b719140adc1e502b7181c0adc82302b70d9c0adc17f02b71c740adc43b02b72cbc0adc15b0a071e24281c78d0a072c9c281c4cd0a0713b4281c3650a07135c281c5110a070f5c281c47709c1056e298815b88ee056e39884e080372ce400dc567003704bc00dc3e1003704f400dcb2500371b4400dc6d70037051c00dc789003711dc00dcb270037006c0adc15b0a0710ec281c4e10a0714441b241519672054659981518ee6054635781519642054609781518eaa05460f281518c0e054659881519046054635d81518d7e054635e81518d52054639781518e8a054602581518e4205465c181518e3e0546025815196660546411815186ce054659281518e72054659281518c52054659981518ee6054635781519642054609781518eaa05460f281518c0e054641181518d76054635f81518d5205461b381518c12054628181518416054609f81518f8a05460a882dd89da0b7659e82dd88ba15da0a8cb3302a32cc40a8cb2102a32c9c0a8c1dd02a31b540a8c10702a30d440a8c15105bb2d0416ec2dd0e7f22c439fc06f0e7f01a439fc6f10e7f1ae439fcb1d0e7f084c39f474582fa1d165c181808e5f2ce4397c5670e5f2c84397c12f0e5f1d54397c1e50e5f181c397cb310e5f0f84397c39d0e5f0d9c397c13d0e5f2c94397c72f0e8b014c3a2c6430e8b18a43a2c5030e8b051c3a2c7890e8b1eec3a2cb270e8b13b43a2c4f30e8b2cf43a2c5770e8b0f5c3a2ca450e8b11743a2ca250e8b1be43a2c7430e8b2c743a2c3ff0e8b0ed438b4503964a140e31485039672140e2b385039662140e5908503873a140e28187458c121d1623b8745890e1d16272874586ee1d165978745916e1d16351874584221d163a18745800a1d1604487458a821d160788745835e1a7a3a1c3770e872cbc3a1c36d0e872cc43a1cb210e870d3c3a1c7170e8700943a1cb1d0e87128c39fc4d90bfd1ce60a387398f121ce63dd8739964e1ce62768739967a1ce62bb8739948a1ce6521873988ba1ce635187398df21ce60248b1c8e6b140c39ac4770e6b138c398c4870c11014e097805387c2014e5928053827a014e59c80538da2014e36b8053828e014e3c4805388ee014e593805389e6014e17b80538036014e1b6805386ee014e38b805385922cba00dc4ed00372cf400dc12f00372c9400dcb390037159c00dc39d00370d9c00dc4e500370ffc00dc3f90037144400dc05b0037073c00dc1c700370d9400dc01b00a7014c398c0690e63019c398c14b0e632cfc398cb1d0e630efc398c6f90e631174294472f888e1cbe222872f88761cbe597872f8c161cbe45b872f963a1cb62df86a28e430794390c17f0e431c74390c4470e432cbc390c8b70d451c7e02582f68e3b079438ec4210e3b2d740bf469f80de1a72025c04b0d3f1a7c58e471992da146238bc0930e2f025411e46578a0a17ce1a783fe86fb0df459c45d18be62d02192c3251dfd10ce2198ec08b773a8476045b788663aea2d9cea11d750c0e73a8e8684d709ac74642899cea3a32137c30304dd094e12982888b5f0c0c14445899ba616ea17ccdd305f10ba61748dba8aab353c6b44315862a35ba224cd4f1add10d66938d3885cb349c69f428d851a0b92219c5d105d7)) (q (ReplayFast.packedGroup 6 0xed4163c45d0a310b0659882c1963a0b0642582c185ce0b0616082c786720b1e163833c86a3159c1a8c08906a30d9c1a8c4ed06a308d41a8c0b106a32cf41a8c1cf06a30d3c1a8c45d06a314441a8c46d06a314941a8c6f106a3208c1a8c44706a3163427240ab83c202ae0f280aa85af173c16640ab859a014a019cb1d00671be4019c6e700671abc019cb21006701c4019cb3100671af4019c567006701bc019c39d00671afc019c6a9006716b4019c3f9006701f4019cb2f00670de4019c37300670d3c019c389006722dc019c83b006716fc019c2f7006713fc019c003006700cc055c03501570774055c6ad01571a8c055c38301570754055c0e5015718f4055c9bf015718fc055c74d01570934055c4810157155c055c88505ad00e601c80ab815617ca0a0c14f028305041254349808a2cfa108c04b02f906d659381b586ce06d62e7873081ff25b412440538b9e2c9200dc12f00371af400dc6af00372c8400dc39d00371afc00dc367003703fc00dc20d00372ce400dc56700372ccc00dc50300372cf400dc21100371d5400dc8230037079400dc60700370f8400dcb31003706d400dcb2f00370ddc00dc4450037014c00dc3ff0037191400dc1a30037180400dcb250037006c1a4c72106930efc1a4c78d069311741a4c719049106d659081b5907606d641b81b5963a06d65aa81b581e206d60e881b5811206d611a81b58e2e06d659381b58a5606d613181b586a206d63a3824880a70844029c75500a70794029c82300a71abc029c6bd00a71afc029c0ff00a72ce4029cb3300a7140c029cb3d00a7159c029c20d00a72c84029c39d00a70d9c029c37700a71114029c3ff00a72c94029c053036b187c0dac62f036b0d240dac487036b06d41acc4e506b309241acc477075d0d263a183498c120d263dd849c80a704bc029c71f00a7014c3a242118d5e084635e82118d7e084607f82119672084659982118a06084659e82118ace08461068211964208461ce821186ce08461088349965e0d2629b834986b20d263968349897e0d262f7834988ba0d262238349828e0d260a2834986921cd63a587358daa1cd6279834e8e5b04bc396cb210e5b1d6c396c46d0e5b1d84396c2cd0e5b0784396c6070e5b071c396cb310e5b01a42a9421186ee0846222821184220d22281c4eb0a071abc281c6bd0a071afc281c0ff0a072ce4281c5670a0704bc281cb210a070e74281c72d0a071d54281c1e50a07181c281cb310a07140c39acb2f0e6b0d6439ac83b0e6b195c39ac0951639140e35e85038d5e140e5908503873a140e35f85028e5b13ac396c6af0e5b1af4396c6bf0e5b03fc396cb390e5b159c396c12f0e5b2c84396c39d0e5b1cb439acb2f0e6b0d6439ac6570e6b025439acb1d0e6b1bcc39ac83b0e6b2cc439ac6070e6b078439ac74f05990d66590835981260d660128359963a0d66078835990760d62396c6af0e5b1af4396c6bf0e5b2ce4396cb210e5b0e7428146db84421b6e0f082a0877f04bc1dfc25f077f1b9c1dfc24b077f2c741dfc43d077f01240be43b987720efe1df8b3e82b73adc0adc8831d69043674a810d9d220436348873481ff04bc07fc6bd01ff1abc07fcb2101ff0e7407fc6bb01ff1afc07fc6a901ff0d9c07fc10d01ff1d6c07fc46d01ff2ce407fc56701ff2ccc07fc72d01ff0de407fc64901ff0ffc07fc3f901ff0ccc07fc0ff02b72cf40adc15b0db7208c36dc1e50db728fc36dc1c70db715dc36dc74d0db72a2c592415b967a056e2b3815b9642056e1ce815b87f2056e199815b88da056e3ad815b825e056e108815b8ec2056e166815b965e056e0f0815b838e056e3a6815b944a056e4df83a881ff021407fc46d01ff081c07fc12f01ff2c8407fc39d01ff0d9c07fc4ed01ff140c07fc74f01ff0ec407fc75301ff1c5c07fc2cd01ff2cbc07fcb2701ff1d6c07fc20701ff079407fca4701ff1dcc07fc15b01ff071c07fc6a501ff0d4407fc06f01ff1d3407fc85501ff213407fc6db01ff0e0c07fc0ff16811cb6599872d96721cb6086872d88da1cb63ad872d825e1cb6357872d96421cb61b3872d8eae1cb659e872d8e5a1d8e411876383ca1d8e51f8763838e1d8e2bb87638e9a1d8e5458b248e5b2ccc396c10d0e5b2ce4396c7570e5b1af4396c5670e5b11b4396c75b0e5b04bc396c6af0e5b2c84396c39d0e5b1afc396c2110e5b2cbc396c5370e5b1d84396c2cd0e5b0784396c1c70e5b01a4396c74d0e5b2c74396c9bf0e591d862e78b2484232cf4108c567042311b4108c20704232c84108c39d04230d9c108c5ad04230cbc108c33304232cc4108c9ff04232834108c4110423121c108c6090423051c108c24d04231174108c3a9042308443b0c5770ec3173c59247578d7a1d5e2b3875788da1d5e3ad8757840e1d5e09787578d5e1d5e5908757873a1d5e35f875786ce1d5e27687578a061d5e59787578a6e1d5e3a787578ea61d5e1668757965e1d5e0f28757948e1d5e0e387578d461d5e03482c88ea72c9c3a9c12f0ea707843a9c15b0ea72c943a8c3510e611d3e2e78b248a0713b4281cb270a070ddc281c4450a07140c3a7c78916491d36034874d80e21d36598874d963a1d364ff85fe82a32c840a8c07102a3181c0a8c73f0391043635e810d8d5e0436590810d873a043635f810d82a2) (ReplayFast.packedGroup 6 0x10563578415964210561ce84158d7e105622d84158822105620a843d963a10f6019843d80d210f6358843d897610f604a843d812610f6044843d81da10f6574843d847a10f61a7843d866610f61ff843d810210f6272843d888e17ba20acb33082b1af420ac6af082b2c8420ac39d082b2ce420ac567082b006c20ac6bf082b116c20ac411082b105421ecb2f087b14dc21ec5bf087b0c3c21ec2d1087b03c421ec089087b009421ec34f087b10f4221ca0f08871814221c44708872724221c2c30887112c221cb3d08872c94221c78b007110f6357843d964210f61ce843d967210f635f843d803610f620a843d965e10f62df843d861e10f612d843d964e10f6225843d8f122c9220ac45b082b159c20ac377082b0a0420ac2cd082b173c59243e19ec60f8607f8f64877f16fc187c06f061f01c4187c069061d0cf659882d785ae2c72187c58f061f20ec59842d78b7e114a07fc97301fd0b4e22182d3887a092a162cfbd058b28c47dd429980960a662df840c84b703c412dc23504b7072412dcb7b039505465ea83a8810b16b4597407d847a01f61a7807d876a0ffa00dc6bd00371abc00dcb2100370e7400dc6bf0037006c03ec6eb00fb1b8403ec6ed00fb2c7403ec03300fb01a403ec4bb00fb022403ec09300fb025403ecb3900fb159c03ec0ed00fb195c03ecb3d00fb01f4042c46d010b2ccc042c77d010b0ccc01c407d8d5e01f635f807d8d7a01f600d807d964201f61ce807d967201f62b3807d8dd601f658e807d897601f6049807d806601f6044807d812a01f632b807d967a01f638b807d869e01f61ff807d876a01f6376807d8dc201f61b3807d8c0601f62ec807d8e7e01f6593807d900201f61638b3280371af400dc6af00372c8400dc39d00371afc00dc367003704bc00dc01b00fb001c03ecb3900fb159c03ec48300fb110403ecb3300fb01f4042c6f3010b1b8c042c777010b2c74042c033010b0224042c151010b027c042c25b010b2c9c042c2c5010b021459e425b8ace096e1ce825b8162096e1d7825b869e096e04a841482a302240a8c44102a3001c0a8c41b02a30af40a8c3af02a32c9c0a8c2c502a32cf4042c45d010b2004042c58d010b0b34042c22109c501f6599807d803601f6357807d964201f6233807d80fa02160348085856a0216249808585ae2c9203ec12f00fb006c03ecb3900fb2ccc03ec08500fb2cc403ec44100fb120c03ec46700fb106c03ec08b00fb001c03ecb1d00fb1b9c03e40858d7a02163578085964202161ce80858ace0216241808588ce021622080858836021635f80858c0e0216159808580e202160a880858f0602160f0808585a202160788085964e02161668085804a021604480859002021632b8b3c80fb2c7403ec6bd00fb1abc03ecb2100fb0e7403ec56700fb104403ec6bf00fb283403ec84b00fb0a6403ecb2700fb01f4042c333010b0c3c042c08504b72cbc12dc5bf04b7096c169cb3d05a71174169c47905a72c94169c1b505a72a2c19e425b8d7a096e2b3825b8d5e096e590825b873a096e35f825b86ce096e275825b84b60b1616182c587120b160ee8b2485870ffc161c53509c9096e597825b8d7a096e2b3825b8d5e096e590825b873a096e35f825b84b60b0e07882c380f20b0e03782c38cae0b0e34e82c380060b0e4a382c392660b0e26682c384920b0e24086ac810b0ddc042c2c1010b1394042c477010b14d4042c74908f101f6506807d8ace01f6590807d873a01f62d6807d87f201f61fe807d80fa02160768085965e02161bc808586e6021604282c3847a0b0e03782c380e20b0e29b82c38b7e0b0e35682c385ee0b0e00182c38d3a0b0e0ea82c3928e0b0e499824885332c7414cc84b05331af414cc6af05332c8414cc39d0533159c14cc4110533283414cc6bf05330d9c14cc4ed053313cc14cc15105332cf414cc45d05330efc14cc33305330f8414ccb2f05330a64161c2350587073c161c783097d0a6658e8299965e0a662df829990960a6635e82998ace0a66357829996420a661ce82998d7e0a6612d829981e20a6603c829980de0a6616182998d3a0a661628299928e0a66499829985320b4e169848786f2121e1a784878d5a121e0018487849212060ea82f685a70ffc169c4e505a7020416943e186ee0f862a683e189ca0f86411858c877f28341dfc567077f2c841dfc39d077f16b41dfc3f9077f01f41dfc0ed077f2cbc1dfc379077f0dcc1dfc34f077f13fc1dfc06f077f14dc1dfc5bf077f0bdc1dfc003077f128c1dfc69d077f1ab41dfc1db077f251c27d43af81620ebe27f83af869e0d661ff8359810213921a8c52b04910cf6050824c85cf0aac1ab42c187fe0b065cb83fc815722dc59840338d5e00ce5908033873a00ce35f80338b3a096a00dc01b006700cc055c6f3015712ec58e403988ba1492019cb3300671af4019cb3900671abc019cb2100670e74019c6bf0067006c019c0f3006711f4019c01900670224019c12f00670d9c019c4bb006701c4019c06700672c74019c6e700671be4019c03300730ccc01cc0ab00730f8401cc35100732c9401cc33300730e7401cc0890073159c01cc03905830d9c160c5cf05830774160c389058302cc160c3ff0583016c160c14105831d14160c2c105cf1054173c65705cf08f4173cb3d05cf)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2469942a985521d963b28b2e8f471724325479f900220d23cecb9909c514de45f85368f372cec3cdc3670a5d1e667378799856239c2121c243164d006623e8019803203ca3cbc4ff04811e563fd88348f1f2cec3c7c39d082111b6236878f94222cea339c32f0ce70e6c1fc4121997604863398cb8823b0474090c121082d1e1e2a082f687ab2c9c1eac3d50da91e162bc86ce855b0974156475788821d5a231c4630f0b06540e547838f1615ea3bfc4410eff10ec1b2477b83d21dee57f877b960a0e823bcc1a50ef30704180447188e20d4a1a5c7890695197e32f8cb88eeb2c843bac5f70d191dc62b683c3929a0f0e1e18b308edf0654122476d9d061db65ca8e808ed739bc3b5c2bb1ce119b665d866d8cda32e20e4c1c90ed70fbc3b5c18d04950f0e197876a87833d8c1e0cf6507830f0c1e0c3c104791dae39c876b92860fe23b4ceb70ed32e6c75a474f84ca1d3a377c6eb0ddf1bbc3b4cb1d0ed301b40e3457b967a15ee126857b88ba15ee545857684f309e42bdc57b05c11d9e50e858c8ecb39bc3b2c8431ce11d8e5998763849a1d8e22e8763937e1bc23b0c9c90ec3210435942f585ea1d865c9840c85730ae459d47578876092a3aac9c10eab272c12642d59d060b5616a8e808ea713fc59345738ae61d4e2b78b408e9f1e2c126468b80de1a2e39c868a8e9b3a2c752457d84f215f62be82e08d171a2c23e474b80b62cfa3a3c47d0e8f2dc407b474388ba15fa3a0c0630e8302d407a44cf8e72133e49f84cf9286133e2678b308e7f2b2439fcabf0c791cf61288b3c8e7722dc39a43099d6e0c261848eb48bcb17945a04635992a18d631a8c968e3f375c38f4739874a1ce64a7873996421cd61cd8b308e3f16e438fc6270c811c36144870d9d561c36764870d8cba1c36181870d9d4e1c36762870c860b001c18247119ec61c464b48f64855b0ab459e45798e221c7a263c579098d1cc608d873183820922396cabf0499096e69a825b827a34ca0f5c1eb04b51c867b187219eca1c861d68721876a08f238fc70904991c6641d869c8ccb3ef4332c4711f7518fe02581808c7b2cf431ec251164d181633786058cca09222f9c67d0ce91766072867c855339bc154c2a91ce1168e6b285a3832e358a118cb33046308c42d1c73d0b471bc42d1c8b116811676590859d89fe03ca2c7c2a5083515463a085518e760932285cb2f0a1717d4285c5fd0a172c74285cb31057f012415f4503967a140e12e855089e7012c279c5bd02f113ae14783428977304c25dc04b1829128e6da84a3895a36da20aceb7082b3ad420ac415094721f45a040e59f7a03962278fba81132c74044c5b5011312ac044c0e501110ede1db84a3865a100a24ec12f0d61123658e848d80de1236038848d8b1e12364258b30890f1234240c2ab08350b9e24682e688a716fc325439192c60e42221c3330bdd10f665d843d817632e220aceb7082b222475a42d99d060b6616c8e808037006c59143bf828e0efe0a286d4872b080c2f742b7828e0ade09f86ce82a305442bf425b822e0e52044cb1d01130adc044cbbf0b45014e037873880672cbc019c5bf006720ec351401b8d7a006e357801b9642006e1ce801b8d7e006e12d801b8a16006e288801b9672006e00d8033963a00ce019805380d2014e044805385a2014e01280538e2e014e1a7805386b2014e1ff80538102014e5c184e080371af400dcb330037105400dc3330037096c00dc46d00372ce400dc5110037142c00dc01b00a71abc029cb2100a70e74029c6bf00a7014c1dfc453077f110c1dfc823077f10f41dfc445077f0efc597443d86ce10f6161843d89ca10f659e843d8b1a10f6592843d889610f6358843d8bb610f63c5843d887a1206537845c80a71af4029cb3300a71054029c33300a7096c029c46d00a72ce4029c51100a7142c029c01b00a71abc029cb2100a70e74029c6bf00a70d9c029c2d100a703c4029c02500a70224029c34f00a70ffc029c44b00a7110c029c82300a71204029c44700a72e0c029c44500a71384029c47700a714d4029c3d700a711ac029c053090f2cbc243c5bf090f2cc4243c83b090f0adc243c6a3090f135c243c121099912061a7848186b2120611e8481964a120613084818bb610f2221c4430903111c2f7444389b6110e59284438442110e2e782cc882b096c20acb39082b142c20ac01b082b1af420ac6af082b2c8420ac39d082b1afc20ac3f9082b03b420ac069082b114c58e435986da0d62029c08900a70e74029c36700a7024c029c09500a701f4029c65700a70f5c029435188ba1bc212dc6af04b72c8412dc41504b72ccc12dc25b06a32c741a8c0690925096e35e825b8d5e096e590825b873a096e59c825b8ace096e20a825b8036096e35f825b9666096e3bb825b88b6096e208825b9046096e1b3825b8d62096e535825b88a6096e1ff825b8886096e5c1825b888a096e270825b965e096e23b825b8a6a096e2df825b87ae096e59e825b861e096e4b9825b92da096e078825b84b60d42229c6af08a72c84229c39d08a71afc229c37708a72cbc229c5bf08a70c3c229c2d108a703c4229c08908a700941a7444386ce110e21e84438bb62c9221ec3ff087b139421ec2c3087b11dc21ecb3d087b03fc1eb44159666105635e8415967210562b384158036) (ReplayFast.packedGroup 6 0x20cc2e9c12b0ba72c742e9c8470ba7174c34d483394e2136a418c22116511d56593875584a21d5627682448ba706940ab4151917205462e98151941205464ff815188ba05463aa8150905f2cc4417c949105f2cec417cb33105f2834417cb23105f29ac364482d941a1b22368cea50da33a9c368c6d11d3920ae767882b851220ae755882b9d9220ae32e882b966220ae218882b8fa620ae741882b9d0220ae783882b8cb620ae761882b82b620ae20a882b90ba0922410c5bf08a9075e59281d78ff6075a1a5c34b1649207e1f384e083af1e240eb481d888a20761bb84da9037206c59443d992c20f6240dc77d0685205e2fb868c902b04ac58e45438552150e2a18b3090271abc34648118d0e043204ec47f013b02740e3451387ce144e289881189660da2407cb29101f1af4406cb29101b1fec37e480b8cf63df2401c1e1100712740bb47ff967a1ffe12e834c8ffb2ca43fec8090df91fde1bb8b2e8da33a6c368c76d060513ee12684fb8fca13ee0a386d08233046427d46c1964a1b062a086cc8d4f1b04353cbcd0d4d02f63e287f8816702cc05e4213842609323fac33b0feb1f4c3facf070fe7196c3f9c3290fe71da475f47f184361f923f7cb250fdf1fec3f7c5410da10a7e59d829f92660a7a3f6c4010fdb2eb41fc475f970a1d7a1d6c3b5075b0eb43f6c0ff0fdb000c11e47eb964e1fae56186d48fd31abc32542bf857e2cba1d9cb31076720ec1d947e796661f9e2f7870d8e761c323f2c20b0fcb04fc12641d78d9e075e0eb86d08fc72cec3f1c9430a451f7605787dd814e0d4a35acb210d6b1ad43ee44bb89762cca3f0c4770d991f7e1f384e28fbb250c34644258d22109676384258cba109678584259d86109632d84259e0e109621287dd9d7e1f7632c87dd9e061f761f487dd88521f767be87dd884619ea061ccbb018732e4061c66d0187030c59347db9ef21f1e2138fc0862f0c5c3e342bb85762c72399cd650e671ccc6b147d39e161f4e21287d386461f4a3eace830fab215c740476b96461dae37986b085531dac154c2a916391f4e7bd86688fa334d43e8c5791a651f3e59287cf8da21f3e5e586cc8f9b3a0c3e6c8531d011f2e59287cb8f121b4229bc377050102ae23580ab81562cca07dcb3901f72c7c07dc0fb0a6f1abc29bc3a30a6f15b429bcb330a6f2c8429bc73b0a6d1e9e3d380f486bf2c9c1afc78906bd1f2659c87c986da1f2624c84a081f703ec3e4c7cb0f931f243e6cb390f9b20d43e6c56d0f9b0ab43e6c1e105411f2e3be8b328f93088459c47a9873611f23d3c39709fd1bbe3fd8b248be30ccc59945b1967a16c64048b2488df1fec592428f88c216c207dc28f01f72c7c07dc5c901f71e9c07dc10b01f723f407dc8f501f72c8407dc4ab01f71f2407dc83501f72ccc07dc8b701f7230407dc8b301f72cc407dc0fb08df11ac237c46f0be32cec2f8c5e50be31a4c2f8c9370be3150459245e591ea179647e85e5822e17963e285e5899a17960f9852282c71ea434640fb90ca03ee59180fb8be203ee37780fb825203ee59080fb889603ee39580fb823e03ee15a80fb81f6058e0b185e58bca2c722f8c1290be32c842f8c8650be32c8c2f8c6e90be3112c2f8c72b0be3047c2f8cb330be303ec2f8c1630be317c43e5c5eb0f9722cc5a047c98efa2cca3d4c7c509791e9e58f87a78b92192a3d2c2ad0541032e01f80ca8b372cc42cdc8b70b37166c3d2c69d0f4b07bc3d2c83704911c36461870d917e0fe2296c52d167516de59d85b78b9e101a1d5c3ab07fd114e2298b1e89770ccc25dc8b907f110c63d384318f521c32086c7a7021b1ea408643e98f520fa2190c7a906410bae3d282eb89760baa136c7a504db12ec136429b89760a6e3d2843084b31e9412cc4bb04b1007e00f829a885f007c217431989760c663d285b684af12ec12b42fb89760bea149c4bb05250c5625d83158f4a0c52172c7a505c901ce03983188cab12ec32a44338f4a10ce25d84328ccf1ea4333426b8f4a09ae25d826a884b1ea421244298f4e10a221ac7a5086919a63d38668884f1e9c21346978f521a5a191c7a9064519ee3d4867a84a712ec129c7a504a51f1e3d28d2a8bbb1e94696401d803a351a1cfc39b073f17741cf4735917e1cd21cfc39f0f8f0e74364473591861cd645b87358e6a0fe23e2c1170f8b078c12447c3941e1f0e23681c68f7f09743dfcb3d0f7f2024592474396661d0e507874288f70ab423dc47b0f7f1b443dfc4170f7f075c18047bd96421ef61808692856b01b415a47b78a720f1644083c590f22d02065c0cb07891ed603787b58bfa071a158c2b10f6b20f459747b3963e1ece09587b388a62c720e2ceb7038b221c75a4139838a04e609c87b384921ece4ae8b408f5f2cbc3d7c02f0f5f00a43d7c04b0f5f20f435147ad824a1eb6096824a8f5720dc34d45b3964616ce59085b3967616ce36585b38d6216ce3c485b380a616ce59385b38d1a16ce27685b3874a13d2186c659061b0c9c17fc7690b650a7e5658522803f007400fc30d003f352c00fc01f053f34cc14fcb7f1a6901ce25d807380e60a7e669829f99a20a7e14f82fe8ed33b3c3b4c7691da11ea679c87a986f23cea3d3cb330f4f3ecc3d3c46d1f61007600e87a59a421e960978d22803f351400f42ff8caa0bfa3b2cd350ecb)) (q (ReplayFast.packedGroup 6 0xc6218ac8c106290c9644e8324851b2304146400b8552002a219c2a90867128c219c8c108650c0e15483028ccf2274333426b894609ae460826a85130aa41444685913a1a5a129c4a304a72304129462585521892174c4a305d1007e00f868589461a122c5c4a30b17007c2c548e3894636fa470c2a91cf1237e44e8f02803b00746ba407380e6350a46ec01d1aed236e2518dc291b3128c6e348d7855239ea46ac2a91cf9234e44e8f0691a3227478548cf80e63502466cfc70be5216e741885b90b63a023e6cea90f9b3a2c2d2cec90b491d363e6874c91570dbc455479d8f3a1382456ccbb115b10f445648cb9f8e19f221fc497087f10e42724133890604ce21f8133855e04ce23381338266106a464c5671675229e59e88a78162229a463c09f06ad1e9e3d3847c91030d8c59347f596761fd6506886e8e67240c399c9090e670a045974131963a04c615781318262009a086c89d021b3a54086ce91021b3abc086cec7021b1974086c001021b1f4c086c10d0e673c1c399c84d1101130650584c08bbb3a2c2d2cea50a8722742a1430d8b760c322b2c0730acb23042b2c4a30acb0aa42b2c89d0acb35042b2cd570acb35c42b2c5810acb370c2b2cddb0acb18442b2c2fb0acb10b42b2c3170acb34f42b2cd530acb35b42b2c4a70acb36fc2b2cdd70acb16e42b2c31b0acb19342b2ce7b0acb2c9c2b2ce110acb10f42b2c6270acb095c2b2c6410acb0a342b2ce790acb10d42b2ce910acb15542b2cea90acb0ba42b2cec90acb0be42b2c0010acb16bc2b2c2890acb3a942a1cec50fe910be593842f8162125217ac2f5165d007e00e801f885e007e2a1801f964e007e00f85658e6635f22a1c01d0a87168c217401d964a0076039801d803a150e6a085438bba150e2d28d4a8947128c59142a98a860aa659782a9855215962b28b30885f35d421748c58aba231628282c0918717e427044c989922ca2207c77d06890cc659d83318aba103a195c32b06630cc459f413580da04d2039c073118333f4460c3a319f51e660e28799882a1e66514824c8acb15943ccc799163922f659188bd8f121b2a45dc5c710bd22ce570879a85bf2cec16fcac90a45070e0e182de8f0f05d43c3c18b0f0d22c61d184aa8cff2c9c33fc7890cff0c0420b40158cfe005600a867687b33d8c1ecc3d91ec922be1cd847c915b19e459348ab89321392454c2ef1153168c6b6476d9d2a1db6756876d9d5e1db674d876d8eda3a3a3c3cb1f0f0f13343c347db86461f6e33d87db9ef61f6a453c0b9114f1414453c23d069b12641a648a5892e0d8a31ecacb0c7b2b0431e48a388d20d8a066c1cb019b03343d648a18c3e13323b0ca690ec31be43b0460f8b7e183a421cb33108722dc421ca0d0bdd11c62388b3c8577210c15d4743888e1d0a44fcb21113f2534435489d9df622762f88ef8913711dc2504889888a222244cc3af11332b8c3cd488991122cca44bc77d1069222e2fb8426911322fc597488788ee221e22384e2835f1a340d7c1af02c502660528099838e026604c847e8b97172c58f488383ca220e3bb829491033a2c440c65b10ff3aac761441d888e136a060c47501831a34060c0c108391bde3bb883487cf0f9c37b46ff88c21bfe27884f484732c9c11cc7fb04731e2411cc1dd047308e437f402f805e21fe5a8802890fb0ebc43eca0d09e921ee1d2887b873a1fa2275c3a309d70794275487983ca21e60f086dc90bb06cc11f48198aba20661d883fe84bb097440ccb251033206459e433380921ce2042c333010b22e4042c8b701091efe42e813c85070a0c3dfc1e50f7f1efc1664877850621de0f2834290eb1f9c597428587460a1614286fc90e701bc439c0710d6921c6037887180e21a32437c93f0a4521b63538b2e8b831704255486b8bfa1a32434c6af1069219659c8865888a12822f9cb3d0be71a0c2f9c2c50be521861bb8861965e21862e48b1e8ba317b42e8446d875e11b21d3c6b1074f116c1d3c3e716750e961d283a7874e2c8242fcb1f10bf1504328485d801215e242cc1730d1903ae03780ea90af01b4598416582ca2d023c2c785164921560f2885583c20d0a075c3a501d703ac346485386c60742428c3a507030e04428c39d0d19213e123884f819a1252426ce9d109b1db474d43d5964e0f560fd83d595920f52424c849167521164228b3a909311ac422c3990821175e59385d79596175a420cac70a8120be259849487172cf41c5cb25071714c41c5c38b105f15041e5c45d079520862df88218b8220865978739888a05da35fc36304890e8e1d18b1e88db02ac2f7442788d62cc21d7c46d166508c61d78b38843b08741184277884e09da00ec01d1ab9177600e8d5a80e701cc2ee43a78e720e9e1d38b3a87471afc1d1c3a3165105460a88b3289f7082c27d408981122c7a1acc35916711c763be871c807300e4599411f823e2c82409c59f16451fa64098b208c1f1fa458f448d80d21232221c46d0885174e507860e80a704bc029457d8afa2c72089cb3902272cc4089c82f0227044c2e9c8210ba7174c420c379107f0ddc41fc7b3165d20c62568244905f20c4417c82f107f2ca441fc1e108e520860978821825620862228821963a2086597882190422c7a2e9c8310ba720bc2e9cb290ba715a42e9cb310ba725242e9cb230ba7) (ReplayFast.packedGroup 6 0x129e20a84a79266129e69a84a79d8e129e29184a79a7a129e32e84a783e6129e6a984a791a2129e6b684a7894e190647186419bae19062dc86418c4e1906320872b91c21cae086872b8e561da633e8769851a1da67de87699f761da6669876994661da62e886988e9b193c46a42118dae084617b82118f7e0842385cea5120109e613c8b1c8c670bdc319cbc50955151669a85459a66151638585448c4312cc121457d992a15f664b857d8c6615f63108248833f15f40cf43858b7a0e12355c8091069048665c8121824222b2251ce8f0945198635586618c461942000c661000300043a6c7691d8d18ee1f0874c898f131c58e46358c6a18ee124863b992a18ee31d8c968cb32ccc32cc45d097d18e61448639855218e675586399d8a18e675f86398fe618e632c863991a618e646f87da88af2ca422bc6bd08ad10262048b288c6f24b431bc939049110d6332843584be0392216c01d085b161c216c8d9085b377c216c01f085b185c216c31f085b1894216c8cf085b1954216c42d086b0c5c21acd3d086b356421acd71086b160421ac8db086b376c21ac611086b18ac21ac64d086b235c21ace95086b194c21acd53086b35b421ac4a7086b238c21acdd7086b16e421ac627086b190421ac8e1086b3a4421ac10d086b3abc21ac905086b16bc21ac2f9086b0ba421ac555086b10d431bc28d0c6f095c31bcc950c6f325c31bc6370c7318e420a491584ae2462287c4b30a1f143c1b442b385660d8a257c4af122925561ab859c86eb0aac1ba4921816a24860c98246921b24847bc415182a22cc2457c071115d13de1b184f7849613de27b8244810f0a3448640838106021e04380f28483034412049539a6a254e3df8d3292a310b418b494f9076253e499894f8d6e253e0f68522928b01c4466472b9d221cae00f872b8c3a1cae00e872b8b0e1cae46c872b9bbe1cae30b872b8c5a1cae005872b9d2a1cae329872b8a821cae3e0872b82b61cae69a872b821a1caa49ec95f07ad24c60e88931845e03da488c911120924ae767810c806f00dc21748f791ee10d2494c0690925244648885ae924f202459e474d8a861d363a682488edf13c43b7492580d220420bdc17902f72dec0bd49238876248e220890f8f5a214a395c90f0e5524863e5867a923f070c2bb491d9652247640486fc9237159433e44a39d52128e32e84a39d86128e32d84a287b32cf41ecc51907b31b641eccac107b32a3412443c187820f6600183d892330a3448743ab871e0eaa48bc363048d239e47385ae92230ba417c490f8b5e243621a88e791ce0be2485c317121710b4485c3071217334c336c66d04ad196e32d88d292130a3421a48cd874623361cd847c869b2cf41a6c4ed06990dd61ba83568a132b04284488991122302454cb2911531af43fe45a58b4a2ca238fc8cd16651016202871f976a13d22d2c6bd08ad10662d28b28862b1064594430d8e3e2382176c0ad167d0b6e1bc84a0853702bc271404d848201360268494833f233c0cfcd57033f23740cfc2fb033f10b40cfc317033f34f40cfcd53033f35cc0cfc2f1033f23640cfcddf033f185c0cfc8a9033f236c0cfcddb033f18440cfc31d033f193c0cfc8d5033f0c540cfc29b033f0bb40cfc8e3033f375c0cfc5b9033f0c6c0cfc64d033f235c0cfce95033f3ab40cfc627033f19040cfc8e1033f3a440cfcea9033f3b240cfc65d033f23440cfc01f033f0c7c0cfc625033f1a3c0cfc661033f0ba40cfc2f9033f16bc0cfc2bd033f0a240cfc2a9033f3b140cfc65b033f234c0cfc323033f3dec0cfc277033f3de40cfc67b033f237c0cfc30d033f0c0c0cfc2eb033f3a0c0cfce81033f0b6c0cf4797892e1e5e24c879786c61e5a198c39d0661241e086867c920b0a24482ceab120b0aa4480cec91201005600a8b1c920300042a148ad915a0922368c6d1164900fe01f89018082091247fc7fd0ffd1f2e32c88de843314c410cc2190f9522d632688d68a77359429dc5511ac510c659784319d3610c629d84308bbb240c2eec8b51311169635e8342816732ec059c0b3197110c675485dc857b10c415ec289057b213415eceab0b49068615e8356833f35940cfcd63033f06840cf48f9894e238a475c64d11d71904475c8d711d51d4659387518ff61d4247bc257051923c624b84e48c673254319c633192d23be32088e083ab09240eac4cd03a9067e0cf8b3e91db0d8c41840ef81ea03be5b980ee91d7238408648e9889223a625388e991c623a66eb88e98b7223a618d88e98c9a23a646b88e9821a23a647088e98c820c4e3138313862623a670788e985f223a62d188e78aaa0ba2017c02f1639239659288e595821b42460c4470bdd14de29b8b38913b2ce444ec37710c91a9e59286a78a821a9e548853083ab2cbc0eac51503ab0754353484390862cba395c2890e573aac395c2a90e573b0c395c7f30e573afc395c8d30e571964395c3230e57237c395cf7b0e5719ec395cf7910550e161c2872a90573f1c13b46d184921b462a086d090230794408c12b03a11b46546853085530aa4368431791820c5a3e9c89d0fa70aa44154697913a2042251c89d0fa5109644e842488630aa4218c89d08610bae25182eb91820bae15482ea84db128c136c8c104d90a6e460829a84b3230412c431989460c6615483199182))) (q (q (ReplayFast.packedGroup 6 0x2c7c3d4cb390f5328343d4c7a912372cc448dc221123701c448dc6a71237197448dc4d512372c9448dc8551237246c4aec80912bb255c4aec3e712bb23c459e495b90761a924abcb2312af28344abcb3112af01c44abc6a712af21544abc44d0c191ea650687a98f52255a4acc3e709b5255e591895790aa255e306895787b6136a226c12f089b1eb4226c44b089b118c2264099813206024a2c6eb074d144e2898945896e0d4a49cc1e50bdd24b610a87188693061c1a4492583da14e2490c1e50fcd069e0f281a783c2069e14181a787e6069a48dc1570c1924663c486ca8aa72cc42a9cb230aa718242a9c47d0aa71e342a9c06f0aa701a42a9c5530e5d1c6611585fe834f11f40d3c1a71061055659881558bf61c6204cc155013124362e786dc920f02bc04e48e191361b5a46fc39b11bf2cc446fca0d0b05237626d88dd8146138246dc4d90d71236622a8b3091572ce4455c36d11571284455c08107fd207640e8b388fef275c3fbc7f70651210e2238843888a210a3e4c3f90f930ffc3e4c5f10f93141438fc039167912963e484a5894a230218ac31516791a0e00d853286831c7c1a045f38be60d021efc3df0681193e341834088670074219cddf0867185c219c62d08671d34219cd4b08670bec219c25708670c1c219c587086735c4219c3170867376c219c611086718ac219c8b508673a54219cead08670a34219cd53086735b4219c8f90867375c219c5b90867189c219c8ef08673a44219cea908673b24219c6410867007c219c61d08671894219c65308670004219c2cf08672cfc219ce8b08670114219cea5086705f4219cec50867150c219c14d0867003c219c65b086734d4219c2e108670c8c219c4330c9f3dec4554571828215c22ecc2d30bb32cfc2ecc0450bb305f42ecc1410bb3005c2ecc09f0819067e00e819f9bbe067e30b819f8c5a067e3a6819f9f8e067e599819f833e17660fe85d983f6176607285d98fa2193a0cfc01d033f377c0cfc617033f18b40cfc74d033f007c0cfc61d033f18940cfc2fb033f25440cfc587033f35c40cfc317033f376c0cfc611033f18ac0cfc8b5033f3a540cfc653033f095c0cfc28d033f354c0cfcd6d033f23e40cfcdd7033f16e40cfc627033f23bc0cfcfc7033f2ccc0cfc8d3033f067c2ecc42d0bb307fc2ec47698ff61da246bc39b11af01c407b48d5966223564a683b291a73f1c469cb3311a71f44469c76511a51e9643487a58f4a0fca469c1c511a70394483419f849a067e3e8819e802b005414948d19ae20bc2467cd3d00e523360f78eb689231244599473f88c21cfe2788532893f02bc24fc4f30c950dbe1b7849e8e0f2cc4383c8cd0e0f1cfc383c9890e0f2efc383c69b0e0d233649688cd927223362a086508e7f262439fc73f0d3922ae486882a8f2b1ddc3ca42a985120aa2395cb1f0e571af439542c98592192a405c04102fd1ede025864a8f5f16fc32546798cf203c22bbcabf0aed1e5e12d89088ecf2cc43b3c8b90ecf24fc3b3c70713111cfe42387078a721c1e0f3885e8d0b2cc4342c8b90f6d19a64558b388653111c26d43278f2e2c9a17fc25105ff097417fc73f05ff1d9c59e42eb9d4a0bae17582ff9d8a0bfe2dd82ff86760bfe19482ff8cd20bfe7bd82ff87d20bfe3e582ff85fe0c9a192cb31064b3b3c192c41506490df61be87068ccf2b1c124427f89a209fe13f86dc864b196c192cebf064b0c8c192c7cb064b202c3424321864a0c82214c66708511a1634284288cd3199c33445818d0a19a2193c32711bd0bc646e82f0803b00742c0473791ba1602039c0731ab1161e0398d5685cb233c6ab428d851a0b92137c26f11c10cee19d88d086530ca4469427584ea2352138c27111ad0bc617888d88b03161c46c42ef85de236a18bc58111b50c1e183831688f711ec5934231817208c2017c02f0f5d087639b821c89ef13dc59340c181822c82353c6af1199062e0c586a68f9b1f3459447698ed22ca232ec65d164124062cf8b228cc3198458f48af915e2c82471c777124920463bb881091870f9c4614787831e1e1a21fc43f16710e9e1d38b228b83170458f486f90de2cea37fc6ff16750f560fb83d4904316f441046fb825e1bea1edc3e707b50ce62f883388c6718cc58f48ad92422c9a198c331167503be0778b20880b101459d4761940e1d823cec79d167110761f3841c850b13441424527874a149a416cb3b105b2534416419d9aca06760ce8d62912302bc1b1488f830e2cfa3e6c7fb059910863be84218eee10860f2842180961086410842182ee108621087cd963a1f36034809885ab2cbc16ace9d05ab0b543e647f3963a1fce75b87f3882a1fce2b787f3911e1fce44883828fdb15e40be47db9a961f6e21a87db92a6246a3dfcf630f7f0eb47b247a98d5e1ea64a28b3086232cc4188c39b06232cc4188c07106230cbc18847698d5e1bf2395cb1f0e5718cc395c64b0e5723ec2a043919d5a0e463b68e9c858f0e44163465d80e21ea2327c42d0cf919361cd864d865e1fb2320c65d11a1129e00f84a78c3a129e31284a7803a129e2c384a791b2129e6ef84a78c2e129e31684a78c9e129e46a84a780e6129e6ab84a79ae2129e2c084a791b6129e6ed84a78c22129e31584a78c9a129e46b84a79d2a129e32984a78c52129e2a084a78f82) (ReplayFast.packedGroup 6 0x16fc017c83b005f155c017c2f7005f1a74017c383005f1ab4017c1db005f251c08c4003965e000e1b680038bf2000e001802f805200be081802f8cba00be07a802f88fa00be223802f966200be39d802f8b2a00be019802f806a00be58e802f825600ba001c36d00070dcc001c2210007258c001cb250007000c0b8c47d02e303dc0b8c7690ea5000e591800394d6000e59280038986000e110800386da000e1b980038736000e46f8003873a000e1e380038b2a000e59880038966000e56e8003800605c60b8818b81ea062e1c4818b89fe062e108818b90da062e593818b8472062e411818b853e062e480818b8f12062e124818b8a82062e0c584fa82e32c940b8c22102e31abc0b8c8ff09dd040e1b681038bf2040e1b981039646040e01481038cba040e07a810388fa040e598810389fe040e1d28103873e040e1ce81038b2a040e5068103964e040e534810394d6040e3ef81038006040e2378103853e040e16f810388ee040e124810383ae040e59281038696040e2bc81038f0e040e025817a80531abc014c8550053192c014c7b3005310843d24027804e00a62238029965e00a63868029964600a658f80298052040e037810380e2040e03481039662040e58e8103941a040e16b81038b7e040e41d81038de2040e2ab8103925a1a92014c02700532ce4014c441005310ec014cb830053111c014cb2f00531c34014cb2300532c7c014cb250053255c014c8c1005324e4014c029020711f4081c74702071abc081c10302e310840b8c1d102e3192c0b8c4ab02e30d8c0b8c8fd02e315040b8cb2702e32b2c0ee4103825e040e3d981038256040e226810397822362014cb2f00531c34014cb2300530e94014c39f00530e6c014c8df00530e74014c397005329ac014c81f00532cc4014c477005300a4081c0f502071abc081c3b302072c74081c12b0207238c081c42102070d8c081c4ab02072c9c081c29f0a8100a62598029964600a65358029927200a659780298052040e43681038542040e31e81038a82040e4ae885e80532cc4014cb23005329ac014c8d700532c74014c12b0053238c014c4210d9d009e59780278e1a009e58f80279646009e3d48027804e00a6037802980e200a603480298aae00a65988029963a00a616b80298b7e00a641d80298d3a00a61c1802983b600a64a38029820600a659280298f0e00a62a08029849200a625580298b8a00a63c680298ade00a635480298d7600a61f3802989ca00a623b80298a6200a63608029900a00a64118029968200a626c802982e200a627e87e4804f2c7c013cb2f004f1ea4013c70d004f2ce4013c91b004f0884013cb25004f258c013c3e7004f1394013c037004f0acc013c1a1004f00a4013c9bf004f009c321c77d0bdd068623e81a181ee068635781a187e606863b481a191aa06863fe81a1964e068658e81a1967a068647181a18932068624b81a189fe06860d08362805311dc014cb2500530884014c8df00530e5c014c4b30053190c014c0f500531abc014c4ef00530fcc014c76900532354014c7fd00531344014cb1d00532cf4014c12b005300a449446438966190e591864394d6190e5348643964a190e43686438422190e41186438c86199e48086678bb6199e2258667964e199e3c5866789fe199e126866784c6199a321ca6b0c8729a4321cb250c871e84321c2b70c8714c4321c8410499084620482118f9a08463f882cc806f079401bc283006f0fcc01bc409006f1f3401bc0f5006f11f401bcb27006f237c01bc397006f12cc45340279646009e59c8027963e009e59780279236009e4b1802787ce009e272802788ee009e5358027964a009e11080278f52009e38680279272009e15980279662009e46b8027963a009e0958027838e009e0e88027804e00de23e803781ee00de357803789de00de3b480378ffa00de2688037964e00de59e8037926200de0c68037846a00de24b803789ee00de463886c804f2c74013c12b004f24e4013c477004f2cbc013c963004f2c94013c221004f237c013c397004f12cc013c5ef004f009c01bc0f5006f1abc01bc4ef006f1da401bc7fd006f134401bcb3d00531264014c32700531654014c09f005300dc01440278966009e591802794d2009e5928027965e009e43680279046009e36780278096009e5e080278c86009e0138211813e0842367cb230d9f29ac367cb250d9f2cbc367c7870d9f2594367c7a10d9d21b637e886d8ffa21b640687f189a21fc64538b268d9f2c94367c8230d9f1b3c3f8c5310fe319143f8c5410fe321b43f8cac70fe125962598965920225962ed8965964e259612489658446259656088a691af2cc446bcb2511af2cbc46bcb2311af16fc46bc03311af235446bc83b11af11f446bc6a511af0e9446bc8df11af14e446bc1ed11af08cc46bc54111af133446bc5db11af1e3446bc5ff11af086c36642b396460ace35382b391ae0ace1cd82b38ffa0ace40682b3967a0ace59382b389320ace24b82b389fe0ace22682b386ae0ace15981d092c72c944b1c39f12c71b2c4b1c47d12c71abc4b1c4ef12c71ec44b0c65112bb2f04255491b963e246e597891b9672246e4ac891b893a246e1cf891b88fa246e357891b90aa246e3d2891b8efa246e210891b82fe246e325891b8996246e48384da8f53)) (q (ReplayFast.packedGroup 6 0xa14067c0cf06b712541adc4ad0d950cf6591833d8ace0cf6364833d86d20cf60ef833d8ac20cf659e833d957e0cf62b6833d9c8e0cf6800833d8a1e0cf6358833d80d60cf658f833d893a0cf6655833d873e0cf66be833d964e0cf62d1833d803a0cf62c5833d887a0cf632a833d9c220cf67ba833d9b9e0cf6365833d9bbe0cf60a3833d895a0cf6318833d8c4a0cf67f6833d964a0cf66f3833d86820cf6204833d923a0cf62d5833d8b8a0cf6404833d8c2e0cf60f2833d8efa0cf6357833d84ae0cf6316833d9a960cf6669833d860e0cf63a6833d851a0cf62c3833d9aa60cf66b8833d9ada0cf618b833d91f20cf66ed833d9bae0cf6308833d8b720cf6315833d8c4e0cf645a833d91de0cf674a833d9d220cf6329833d9d5e0cf6187833d963a0cf6494833d91c60cf6034833d81260cf604a833d81920cf616f833d8e420cf6121833d920a0cf6131833d8b5e0cf6124833d85f20cf64a3833d85d20cf6598833d8aaa0cf62348796861f3844187cb27061f168c187c01d061f377c187c617061f18b4187c74d061f10f4187c655061f0c1c187c587061f35c4187c317061f376c187c611061f18ac187c8b5061f3a54187ccd3061f0a34187cd53061f35b4187c8f9061f375c187c5b9061f189c187c8ef061f3a44187ceaf061f162c187c631061f1894187c653061f2cf4187cf75061f2c8c187c6f9061f17fc187c45d061f1f44187ca8b061f2424187c6d9061f1554187c2e9061f0be4187c5af061f2414187cf63061f0f84187c3b5061f0984187c947061f13fc1ad42df89a20b7e1b082df89aa03c216bc07105af074416bc8a3038d068645b876281bf033c06fc0df034312540d0c1c7034312cc0d0c51706d105c61ff8171858205c61a7817186f205c6017821080d72ce4035c06b02e31ddc0b8c56d02e315840b8cb3d02e3102459240d791be035e06b882e81eb237c07ac3970c4101ae3bb806b868a01ae58f806b80d603d62d280f58d7a03d637b80f589a21b6a035c0f500d72c8c035c06b02e30e7c0b8ca0f02e31ddc0b8c17103431bd40d0c6e303431bcc0d0cb1d0343068416bc22105af0b5c16fc1e10f490b5e16b82df812a0b7e04987c885af01a423e41a18eee06861f981a182e2068650781a181ea068603581a1873e06863bb81a19646068637981a1963a068637181a18dea06860d082d7812a0b5e04987c883432c8c0d0c6f303432c740d0c06908f905c603586b082ab01bc0aac07102ab01a419e40f582e203d603580f5964603d636580f58f122c92035c77700d70d14035ca0f00d71ddc035c1a100d70464035c0f500d71ddc035c06b02ab11bc0aac83502ab1af458f406b834201ae07a806b964601ae534806b941e01ae3bb806b86ee01ae1b9806b965e01ae58f806b85ae01ae371806b8de601ae58e806b82aa01ae16f806b918201ae3a1806b908601ae2f8806b8e7601ae59e806b966201ae1fe806b8a0a01ae035830f81260c3e353830f8f2a2c9216fc22105bf0f9c16fc2df09c505560aa8b1e85bf11bc16fc47705bf1e8416fca0f05bf1ddc16fc3d505bf0dfc16fc03505bf085c25f42d781ea0b5e4808b24834303d40d0c7770343102c59240f58eee03d61a280f5834203d650780f58eee03d608c80f48567098c159cb23056729ac159c3e705671394159c359056719a4159c4770567237c159cb3d05672b04013411987ce046207ac0f5163d075e034829e81eb1ddc07acb2301eb0b3407acb2701eb0f9c07ac3f301eb03d40ebcb2f03af075c159c6f305672c74159c445056701a4159c239053f08440d841d78342075e2d281d781ea075e59781d78eee075e1f981d7859a075e1f381d7941e075e0eb844a847319a42d84211871e084605c80f083af2c8c0ebcb2703af12b40ebc67303af2cc40ebc4d103af11140ebc4e503af2c940ebc80903af2cf40ebc3ab03af12640ebc1b103af2c740ebc5fb03af1d7c0ebc24703af20c40ebc0b103af165416140f5964603d62d280f58eee03d61f980f5859a03d60d080f5964e03d61f380f5941e03d638680f5918203d627280f5964a03d640480f5967a03d61d580f5893203d624b80f5836203d658e80f58de603d622580f581ea075e3d881d786f61f9a0d8c06903ad03d659180f58b4a03d63bb80f5859a03d61f380f5964a03d640480f5967a03d61d580f587e603d626880f5868603d659380f5941e03d622580f58f6203d607e80f58c9203d610880f5963a03d618780f581ea06c63d381b189fe06c606b81b180f206c616181b1906206c60d88239836e08e620d8362842301a40ebc7170f4d03f601780fd85ee03f63d380fd8b7e03f20d0c77703430d140b8418b87da0d8a0b8cb1f02e32c9c0aac37902ab05540b8ca0f02e30ddc0b8c36d02e30dcc0b8cb2f02e300bc0b8c4ff02e308840b8c02901e9055658f81558eee05561bb8155965e05562fc8155941e05561f9815586da05561b98155805e055627f80f48233088408cc2810233107443a410389ca040e59281038a6a249a07ac0f5020703c4081c3a502071cec081c39b02070e3c081c15501fb1c5c58e403581fa2c92019c9191649009e1c38b2480072c7c001cb3900072cbc001c027000717e4001c003005f2cbc017c06f005f01c4017c069005f2cc4017cb1d005f2834017c8b7005f) (q (ReplayFast.packedGroup 6 0x16c007cd53001f0394007c6fd001f0e3c007cd6d001f1aa4007c24f001f23e4007c415001f375c007c5b9001f189c007c8ef001f3a44007c10d001f3abc007cec7001f1904007c023001f3f1c007c67d001d008e03880239662008e0348023963a008e0378023965e008e01780238b7e008e41d80238f0e1cba007cd4b001f15c4007c045001f1d14007c14d001f003c011cd3500470b84011c26d004718e4011407f963e01fe365807f801a01fe592807f844201fe48e807f80fe0206259808180360da203fcb2300ff2c7c03fc6cb00ff003403fc22100ff391c03fce1100ff01ac03fcd7d00ff2c9c03fc5a300ff007403fcdcf00ff377c03fcde700ff185c03fc62d00ff1d3403fc33d00ff1df403fcd4b00ff10f403fc65500ff32ac03fcb2500ff16ac03fc25700ff0c1c03fc58700ff35c403fc31700ff376c03fc61100ff18ac03fc8b500ff3a5403fc91d00ff1abc03fccd300ff0a3403fcd5300ff35b403fc8f900ff375c03fc5b900ff189c03fc8ef00ff3a4403fceaf00ff1aa403fc80900ff0b1403fc58b00ff18c403fc62500ff194c03fc5c500ff2e0c03fc78100ff1dcc03fc1e500ff12b403fc6b100ff051c03fc0cf00ff127403fc39f00ff3dd403fc27300ff03b403fc1d100ff0b7c03fc21100ff03c403fc5f100ff065403fc18700ff064c03fc42f00ff02b403fcfc700ff05c403fc05b00ff09ec03fc00700ff080c03fc6f900ff096c03fc36300ff1bc403fcb1d00ff242403fca3100ff025403fc71700ff155403fc65700ff1c8403fc08100ff01fc08ac2e9022b193c08ace81022b10dc08ac2f9022b3a2c08ac14b022b050408ac5af022b3aac08ac32b022b0cd408ac2a9022b0c0c08ac905022b3b2408acecf022b3a6c08acec5022b16ec08ac67d022b190408ac65b022b1f2c08ac323022b19ec08acf7b022b3de408ac7c7022b045418cc615063316147f6427b869e09ee22e827b80fa09ee2a4827b8cae09ee03d84e480fb09dc03ec26100fb01f413dc6d904f7146413dca8b0e5909ce1628273964a09ce2d5827383ca09ce6558273964e09ce2d18273887a09ce708827380d209ce038827381aa09ce033827380c609ce24a8273847e09ce02a8273832a09ce0d98273872a09ca13bc0ff07b109ce7e382739d9e09ce59882739c8e09ce00e82739bbe09ce6f382738c2e09ce31682738e9a09ce2c582738c6209ce31282739a9609ce32a827384ae09ce18382738b0e09ce6b88273862e09ce6ed82738c2209ce3158273916a09ce74a82738ca609ce14682739aa609ce6b6827391f209ce6eb82738b7209ce313827391de09ce74882739d5e09ce00082739eea09ce1ff827387f209ce1c7827380b609ce2a78273807609ce12782738c9e09ce1398277882a09de13d82779d8e09de19f82778c8209de19c8277859e09de2b88277808a09de74582778e8a09de7558277801e09de0a682779d8609de17082779a6a09de32d827784da09de18c8277855209de75f82778f9609de1f48277864209de7bd82779ef209de214827784ee0d6e3e38023822a008e3898023a002008e2418532801b0cf4006c1e5001b2c8c006c4ad001b033c006c06b001b2c7c006c49d001b0e7c006c421001b0034011c4b300470da4011cafb0047181c011c01b00472cc4011c64b004712ac011c9330047251c398400d80d60036593800d884200363be800d83ca00361cb800d86b600360e8800d832a00360c6800d830e00360c9800d8eae00360bb800d82fe0036011800d801a0ece1d983c7892a0f1e21783c781b20f1e05683c78e9605c21d9c1e5076707441d9c1930767061c1d9c2df07670e3c1d9c82907670de43254397964e0e5e06a839780ce0e5e0318397892a0e5e11f839780aa0e5e0ca8397831a0e5e3ab839782ee0e5e0bf8397801a0e5e1c7839586ee0e561bc802e871f0ffc1c7c3f9071f016c1c7c03b167d0cf6591833d964e0cf6256833d8d620cf60a3833d819e0cf624e833d873e0cf619e838f84420e3e5c1838f859a0e3e592838f89a20e3e204838f967a0e3e1c3838f892a0e3e418838f89a60e3e453838f831a0e3e2f8838f80f60e3e04a838f80f20e3e58e838f8df20e3e2f7838f8a4a0e3e107838f89520e3e126838f892e0e3e10f838f89ee0e3e1b4838f88ce106a19ecb23067b2c9c19ec4ad067b033c19ec33d071f2cf41c7c37f071f0e1c1c7c245071f12541c7c42f071f06541c7c18d071f02e41c7c8a7071f1d5c1c7c34f071f01ec26d438789660e1e276836886ff13441bfc25105990cf6358833d828e0cf6067833d963e0cf61cf833d867a0dfe034837f86b60dfe2f8830f872a0c3a1adc3f906b703b41adc37706b70de41adc029165d0cf6358833d828e0cf6067833d96460cf61cf833d963a0cf637c830f80720c3e32c830f8be20c3e2ba8b2e819f1584067c56d019f2cf4067c0cf061f0e8c187c91d1649033e067830f8ace0c3e1b4830f8ac20c3e59e830f957e0c3e2b6830f9c8e0c3e364830fa0020c3e358830f99560c3e58f830f873e0c3e593830f887a0c3e035830f9afa0c3e6e7830f8d960c3e0a3830f9fda0c3e592830f9bce0c3e1a0830f88120c3e48e830f8b560c3e2e2830f90120c3e3be830f8d5e0c3e12b830f9a960c3e23e830f861e0f32067cb23019f143c067c33d019f) (ReplayFast.packedGroup 6 0x15e59180578896015e256805781ae015e00680579672015e2b08057967a015e2b38057974e015e535805794d2015e59280578bb6015e3c580579012015e22e805787b2015e13b80578802015e2f880578de2015e02b8077923e148a02bca6b00af29a402bcabf00af084c3bd4055964e01561228055848601561b180558352015603c83e4807708d401dc1d10077072c01dc0c50f59003e591800f801a003e59c800f8ada003e723800f9c22003e035800f9afa003e593800f8b46003e00e800f9b9e003e6ef800f801e00ee3be803b9a9600ee21e803b8caa00ee58f803b89a200ee26a803b99a600ee4a8803b8b0e00ee6b8803b862e00ee6ed803b8c3600ee316803b8e9a00ee2c5803b8c6200ee312803b9fda00ee2b0803b8ace00ee800803b868200ee59e803b889600ee535803b94d200ee7ba803b995600ee592803b9bce00ee2d5803b8bb600ee3c5803b8c2200ee12b803b87c200ee22e803b8c5600ee146803b916a00ee6a9803b9d2a00ee6b6803b8ca600ee47c803b9bae00ee2dc803b8c4e00ee477803b9d2200ee757803b920a00ee2d7803b85f200ee174803b8aaa00ee48480239a6a008e3e880238f7215da00ccb2f0033042400cc10500332c9c00cc8ad0033125400cc2450033034400cc36b0033065400cc1870033071c00cc3b70bb100360068b38801f1344007c2870599003658f800d819e0036006800f8d96003e085800f9646003e207800f89ba003e142800f89d6003e1d1800f80d6003e24e800f873e003e593800f895a003e06f800f801e00665c18019964a006648e80198f62006659e8019895600663288019870e00660258019978200664188019892a00660be8019965e00660ca8019831a00660688019914e00663ee8019813a00661ba824a801f0d14007c4dd001f0e8c007c49d001f1084007c4ab001f1ec4592400d819e0036358800d80d60036591800d963e003624e800d873e0036593800d8d9600360a3800d895a0036006800f8006003e1bb800f888a003e339800f8582003e1fc800f9662003e02d800f866a003e00c800f8046003e0d3800f801e00ee110803b964a00ee2e2803b80ae00ee3be803b8076015624a8055906201562178055817201560568055832a01560c380558ae2015602a8077967a01de4538077876201de1738077891201de1558077905a255202ac00700ab0b0402ac91d00ab202402ac45d00ab1abc02ac07d00ab11f402ac65700ab06cc02ac489090100ee591803b80d600ee593803b873e00ee58f803b8d6200ee067803b8d9600ee006803b800600ee24e803b86ee00ee339803b966200ee011803b801e00ee110803b80ae00ee3be803b964a00ee2e2803b834e00ee00c803b87f200ee19a803b8be200ee160803b80b600ee222803b828e00ee268803b80760156277805588fa015607980558106015603480558162015658e80558df2015602a807780fe01de59e80778a8e01de13380778cae01de59f807784c201de02280778a8201de12480778e8a01de00b8077829a01de36b8077837a01de272807785ee01de03b829880ff153c03fc45d00f9015e1bb805787f2015e2f88057828e015e2a68057861e015e2f78057859a015e1f98057841e015e101805789a2015e23e8057849a015e22780579062015e0d98057843e015e28980578a660da2011c4b300470da4011c5df0047006c011c517004703cc011c855004708d40e7400f80d6003e593800f8032003e001800f86ee003e1fc800f866a003e160800f80b6003e222800f9646003e256800f834e003e00780238efa008e38e802382ee008e02280238046015e24a80579062015e056888e8047015c1c7401980c6006605a80f6801f069c007c377001f0fe4007c335001f17c4007c2c1001f016c007c445001f051c007cb27001f0c3c007c5ef001f1e94007cb3d001f1c94007c019001f0dfc007c3bb001f05dc007c34910610036591800d964e003658f800d8d960036256800d8d6200360a3800d9b9e0036067800d80d6003624e800d873e003619e800d83ca00363be800d8ee600363c0800d801a003e110800f9706003e592800f9bce003e2e2800f80fe003e59e800f87be003e1c3800f801e008e0e88023838e008e16f8023832a008e0c380238326008e24a8023885e008e06c802389a6008e05c8023815a008e453802382e2008e1a780238be2008e1308023812a008e03c802380b6008e58e80238046020659780818b7e02063c380818492020602a808188d60206364808183be0da202acb3100ab24cc02ac92515f5008e24e80238ce6008e19a80238ae2008e5988023967e008e2338023808a008e36480238e8a008e4998023802e008e1248023881a008e14c8786801f108c007ce47001f3844007c06b001f35f4007cb27001f168c007c01d001f377c007c617001f18b4007c74d001f162c007c631001f1894007cd4b001f10f4007c655001f32ac007c5ab001f095c007c307001f161c007cd71001f0c5c007cddb001f1844007c62b001f22d4007ce95001f194c007cf75001f2c8c007c0e9001f01a4007c071001f0354007c067001f018c007c395001f334c007cb1d001f2cc4007cecf001f1254007c23f001f0ffc007c3f9001f12ec007c28d001f1be4007c4d1001f0154007c269001f0654007c1b3001f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e0aa805b89a2016e592805b801a016e59c805b94d6016e534805b87ce016e593805b92b2016e272805b89de016e23b805b8422016e02d8077874a01de46f8077873601de03b807f958201fe0f6807f967a01fe29c807f893201fe0eb8b1c80ef2cbc03bcb2500ef2c8c03bc54100ef009c03bc4cd00ef098c07e405b80b60ffa015c4d1005716ac015cb2300572ce4015ca6b005729a4015c3e700572c9c015c44500572074015c53700571394015c0b5005713bc015c2cd00571bf4015c1d700571df4015c77300571e04015c6a90057352c015c02b00ef039c03bc2c100ef151c03bcb3d00ef117413b402b9c2200ae035802b9afa00ae593802b8b4600ae00e802b9bbe00ae30b802b8c5a00ae1f3802b964600ae29b802b9c8e00ae3a6802b8b1600ae318802b801600ae21e802b8caa00ae268802b967200ae40e802b89de00ae669802b92a200ae655802b84ae00ae146802b80e600ae6b8802b862e00ae6ed802b8c2200ae315802b916a00ae74a802b8ca600ae6a9802b9ada00ae47c802b9bae00ae2dc802b8c4e00ae477802b9d2200ae757802b800200ae222802b89ca00ae339802b94d200ae072802b9fda00ae535802b9eea00ae108802b80ee00ae1ce802b8b2a00ae800802b805601fe170807f84b201fe2aa807f85d201fe17c807f8b5e01fe03f809d967a02761ef809d8846027633a809d8fa602767e3867c80ff3dd403fc3e100ff152c03fc7d3068101de160805b81e2016e2a3805b804a015e03f8b3c806f2c8c01bcb1f006f112c01bc00f006f2c9401bc5db006f2c9c01bc4ad006f2ce401bc06b006f1b6c01bc03700af2cbc02bc00300af055402bc0d700af015c02dc07500b70de402dc36d00b713fc02dc0f100b7135402dc6af00b71ec4328405780d6015e59380579646015e256805781ae015e00680579672015e36d80578f16015e535805794d2015e1f380578e6a015e03b805787fe015e5c18057813a015e272805786b2015e12280578486015e0ca8057812a015e03c8057963a015e2df80578f0e015e12480578076015e02a8057967a015e24b80578f5a015e1b18057838e015e1f6805788ce015e4a78b3080ab11dc02ac54900ab20241e5403b964e00ee0c6803b970600ee0f2803b82be00ee0d4803b881200ee20d803b967a00ee24b84f6806f2c8c01bcb27006f2c7c01bc44b006f12b401bc8ad006f003401bcb39006f003c01bc6db006f2c9401bc78b006f176c01bcde7006f373c01bca69006f0f9c01bc377006f111401bc055006f02d401bc0f5006f015c01bc2c1006f0fe401bc05b006f027401bc335006f00dc01dc4950077091401dc1a70077090c01dc0ad0077065401dc187007706b401dc35700770aac2b8403780d600de593803781ea00de59c803786ee00de1f38037888a00de27280378db600de01b803b8f4e00ee01d80b989aa02e624b8926816b2ce405ac377016b0f9c05ac239056501565918055801a015659c8055888a01561bb805594d201561f3805581ae0156160805586b2015604e8055892a0156121805581b2015606a8055812a015204ec4e5013b12cc04ec103013b0b0c04ec7490b19015658e805599a60156591805580d60156006805587ce015659380559672015636d805586ee015640e805581ae01561608055888a01561ac805580aa02767e3809d87f2027602d809d8ce60276598809d89760276655809d9d9e0276456809d94d20276072809d8b5602767f6809d94d602762d1809d887a0276708809d9afa0276108809d81e20276012809d815a0276118809d80f2027604e80b5967a02d61ef80b5858602d621f80b5848a02d60ca80b5830e02d61b180b58f5a02d61f280b588ce02d680080b58cea02d633e80b5816a02e674e80b98b7e02e63c380b9849202e649980b9924a148a05ac01d016b377c05ac617016b18b405ace47016b1d3405ac58b016b18c405ac00b016b195405ac257016b0c1c05ac28d016b01cc05acd71016b0c5c05acddb016b184405ac62b016b22d405ace95016b194c05ac335016b0b3c05ace8f016b3abc05ac001016b2cfc05ac24f016b108c05acf75016b3aa405ac433016b3b2405ac77d016b206c05ac337016b190405ac2cd016b048c05ac6bb016b1e6405ac581016b3b0c05acf7b016b196c191409d901209ea02acb3900ab111402ac1e500ab057c02ac2cd00ab102402ac10300ab2cf402ac43f00a9020627f807d805203c203bcb2300ef2ce403bcb2700ef256403bc41d00ef10ec03bc44100ef248403bc09b00ef0d8c03bc92300ef0314418400f9646003e006800f94d2003e58f800f8896003e59c800f8ac2003e592800f967a003e404800f8f16003e22e800f8046003e2b6800f9c8e003e708800f80d6003e6be800f964e003e2d1800f803a003e6e7800f9bbe003e204800f8efa003e6a5800f887a003e32a800f89aa003e669800f92a2003e2c3800f9ae2003e18b800f9bb6003e30d800f8c5a003e3a6800f801e01de45780779d9e01de59880778bb601de53580778f0201de3b9807787c201de7f680778ace01de8008077868201de7ba80779bce01de655842c8047008c59e403b964e00ee07b803b89fe00ee01d807786ae01de15586be80af1df402bc41300af1e9c02bc1d700af255402bcb1d00af16f4246400f801e) (ReplayFast.packedGroup 6 0x1fe6f3807f8c2201fe315807f916a01fe3b6807f8b5601fe12b807f851a01fe6a9807f9ada01fe47c807f9bae01fe2dc807f8c4e01fe477807f9d2201fe754807f9d9201fe2c5807f8c6201fe312807f9d2a01fe329807f800201fe59e807f825e01fe7ba807f964601fe010807f871601fe545807f8bfe01fe55f807f8d8601fe2c1807f8a4601fe28c807f81e201fe0ed807f82de01fe05d807f8a8201fe03f863a80433844010cb27004310f4010c65500432544010cd4b0043161c010cd7100430c5c010cddb00431844010c62b004322d4010c25700430a34010cd53004335b4010c8f90043375c010c5b90043189c010c8ef00433a44010cea900433b24010c01d0043377c010c61b004318b4010c74d0043162c010c63100431894010ce950043194c010c001004334cc010c17d00431594010c02101b30f8406cc27901b309ac175405783ca015e09780579646015e22380578876015a02dc4df00b7016c0bf40d7915e035e59880d79d9e035e06780d79ec6035e7b280d787c2035e1e480d78106035e4ba80d7876a035e30f80d781e6035e0d880d78176035e03f8b1c819f0074067cddf019f1954067c951019f161c067cd71019f0c5c067cddb019f186c067c62d019f1d34067c58b019f18c4067c625019f1844067c62b019f22d4067ce95019f194c067c8d30859031603780c580e2031659880c5916e031641d80c58342031635c80c583f6031611d80c481732cf405cc45d017335f405cc5a30173007405ccddf017310f405cc6550173254405ccd4b0173161c05ccd7101730c5c05ccddb0173186c05cc62d01731d3405ccde70173184405cc62b017322d405cce95017316ac05cccab0173095c05cc28d0173354c05ccd6d017323e405ccdd7017316e405cc627017323bc05cce9101733abc05cc58b017318c405cc6250173194c05cc12f01732c8c05cc1870173065c05cc193017302e4067c38b019f2a2c067c0c5019f2a34067c24d019f2c74067c6fb019f2afc067c6c3019f0254067c701019f148c067c519019f0eb4067c501019f076c067c16f12ed03162df80c58bfe031655f80c58d86031629180c583b603162a080c586f6031617b80c590ce1bc205ccd4b01733dd405ccd33017305f405cc9090173011405cc04f0173155405cc037122102b63df82d4813b3d8c04ec7bf013b0f4c04ec07905e501d66f3807599a601d62d58075967a01d60978075964e01d62d180759afa01d6591807583a201d60c38075832e01d60c9807580ea02761c5809d951602762ff809d957e0276361809d8b060276291809d8a320276078809d83b602760b7809d817602762a0809d8da201fe2b9861880eb384403ac01d00eb377c03acb2700eb10f403ac65500eb254403acd4b00eb161c03acd7100eb0c5c03acddb00eb186c03ac62d00eb1d3403ac61100eb18ac03ac8b500eb3a5403ac25700eb0a3403acd5300eb35b403ac8f900eb375c03ac5b900eb189c03ac8ef00eb3a4403aceaf00eb162c03ac63100eb189403ac65300eb3dd403acd3300eb05f403ac56500eb011403ac04f006d017e6f3805f8b56017e6e7805f83fa017e0ff805f8dce017e0a4805f8eca017e27d805f8cee017e30f805f84a6017e1f0890480b711dc1c540578882015e1b1805791c6015e0e88057963a015e03880578dce015e598805788ba16a201bcf63006f0ee47b2402b80d200ae108871680471c94011c2e30afd003e591800f964e003e58f800f8896003e256800f9b9e003e006800f9fda003e59c800f94d2003e1f3800f80d6003e2d1800f887a003e708800f9eea003e6be800f801e008e59280239bce008e2d580238bb6008e3c58023806e008e26880238506008e01580238006008e1bb8023888a008e3398023903a008e29b802389ca008e05a80239d9e008e27780239c8e008e16680239956008e66980238f4e008e0eb80238e82008e3be802380ce008e0aa80239a96008e74e802380ae008e46f8023873a008e06d80238966008e8008023847e008e0c38023835a008e011805b967a016e1ef805b8846016e134805b8a8e016e33a805b8866016e19683fa80473844011c01d0047377c011c617004718b4011c74d00472c9c011c43d00471954011c9510047095c011c28d004701cc011cd7100470c5c011cddb00471844011c62b004722d4011ce9500473ab4011c58b004718c4011c00b00471a3c011cb2300471e2c011cfed004729ac011ca6900473dd4011c3e100471174011c54b0047008c02dc5650681015e16080578b3a015e2a380578106015e02f8056805700dc015c4d100570034015cb1f00572c8c015c00f00572c94015cb39005729ac015cb27005700ac02dc37700b701d402dc37900b70db402dc39500b72cbc02dc4ff00b7016c03fc21100ff075c03bc0f100ef03f403bcb1d00ef0e9403bc8df00ef0e6c03bc73b00ef24942a0405b89de00a2015cb23005700dc015c28300572c7c015c44b00570034015c00f00572c94015c78b0057176c015cde700572c9c015cdcf00572ce4015ca69005701ac015c02b00b72cbc02dc15500b71cd402dc05b00ef111c03bc43b00ef110403bc92300ef230403bc6f100ef0d8c03bc00900ef118c03bc8e300ef093403bcb3100ef2c7403bc21500ef16fc4ad405b965e016e39a805b9646)) (q (ReplayFast.packedGroup 6 0x400403fc67500eb3f1c03ac0cf0cf9017e598805f963e017e591805f9672017e1f3805f95d6017e1ce805f8d06017e2d6805f810a017e29c805f8886017e2a6805f841e1c6202dc06b00b72c7c02dcb2300b72ce402dca6900b7016c02fc37700bf0de402fc36d00bf0dcc02fc39500bf2cbc02fc00300bf13fc02fc02900bf00ac02fc0f100bf2c7402fc8df00bf0e6c02fc6e700bf2afc02fcb3100bf117402fc4fd0bfd00a658f80298052017e110841280b72ce402dc11900b710245924023964e008e0108023963e008e00780239646008e00680239672008e1f380238efa008e3758023963a008e03480238046016e59e805b86fe016e36d805b8826016e108805b8362016e1b6805b894a016e24c803797061392011c00f00472c8c011c77d0045008658f80219646008600680219fda008659c80218ac2008632780218ace008680080218cea00867e380218be600862b680219c8e008659e8021801e00866e780218f420086535802194d200865938021887a008632a802180d600862d180219c2200867ba80219afa008659280218b56008648e80218812008635480218d5e008635d80218efa00863b9802199a600866a5802192a200866f380219956008612b8021851a00866a980219ada008647c80219bae00862dc80218c4e0086477802181ae00865918021801a008659c80218ada008672380219c22008603580219afa008659380218b46008600e8021801e00866e780219bbe008621e80218caa00862b08021967a00865928021923a0086357802199a600864a88021881200863be80219a9600862c380219ae2008618b80219bb6008630d80218c5a00863a680218b16008631880218c4a00861f3802194d200865d380219bce008630880218c56008645a80219d2a008632980218b560086404802183ca008601b80219956008612b8021851a00866a980219ada008647c80219bae00862dc80218c4e008647780219d2200867578021800200867ba802194d600867f680218ace008680080219f8e00862f9802180be008609780218f420086222802180b600863b980218d76008635480218c9e008633a8021804201d658e807591c601d604a8075805601d605c80ac80432cf4010c45d004332ac010ccd3004304bc010cb2700433844010cb230043008403ac0b900eb03140e840219c2200866be8021964e00862d18021803a00866ef8021887a008632a802199a600864a880219a9600862c380219ae2008618b80219bb6008630d80218c5a00863a680219bce008630880218c56008645a80219d2a00862d5802184ae008614680219aa600866b6802191f200866eb80218b720086313802191de008674880219d5e008659e8021825e00867ba80219d3a008603a8021804201fe038807f82b201fe598807f9d9e01fe04e80ce806f2c8c01bc00d006f2ce401bc56d006f391c01bce11006f01ac01bcd7d006f2c9c01bc5a3006f007401bc00f006f373c01bcddf006f10f401bc655006f158401bcb3d006f2c9401bc91d006f1abc01bccd3006f254401bc409006f1df401bcd4b006f161c01bcd71006f0c5c01bcddb006f186c01bc62d006f1d3401bc58b006f18c401bc625006f0f9c01bca69006f2e9c01bcde7006f184401bc62b006f22d401bce95006f194c01bc773006f079401bc6bb006f1aa401bc809006f16ac01bcfed006f193c01bc567006f400401bc675006f3f1c01bc5f3006f1e8401bca6b006f3dd401bcb2f006f1db401bc057006f32ac01bc257006f0a3401bcd53006f35b401bc8f9006f375c01bc5b9006f189c01bc8ef006f3a4401bc05f006f117401bc03700ff22bc03fcb3100ff3b3c03fc8b700ff068403fc0cf00ff2afc03fcf6300ff3d9403fc3e100ff1efc03fc58300ff148c03fc08300ff0ed403fc61f00ff0d5c03fc47d00ff1a2c03fc1b100ff03f403fc83d00ff155c03fcb1d00ff192403fc38300ff15bc26c40379c2200de6f380379afa00de59380378b4600de6a58037887a00de32a803799a600de4a880378b5600de655803784ae00de14680379aa600de6b6803791f200de6eb80378b7200de313803791de00de00e80379bbe00de2c380379ae200de18b80379bb600de30d80378c5a00de3a680378c2200de3158037916a00de59780378eda00de74d8037967a00de09780379eea00de03f803780d200de038803780ce00de0318037805e00de58e8037966200de76780378c8a00de0108037819e00de3e78037828600de0a6803680ff384403fcd7d00ff2c9c03fc5a300ff007403fcddf00ff10f403fc65500ff334c03fc95100ff352c03fc58700ff35c403fc31700ff376c03fc61b00ff18b403fc74d00ff379c03fc61100ff18ac03fc8b500ff2cbc03fc76d00ff3a6c03fc5ab00ff095c03fc28d00ff354c03fcd6d00ff23e403fcdd700ff16e403fc62700ff23bc03fce9100ff3aa403fcec900ff162c03fc63100ff189403fce9500ff194c03fc00100ff2cf403fc12f00ff3dd403fc1c700ff074403fc19700ff01fc06ccb1d01b3025406cc7bf01b310c406cc56501b3254c06cc7d101b311a406ccabf01b31b0c06cc885166101fe708807f803a01fe6ef807f964e01fe21e807f8caa01fe669807f92a201fe6a5807f8b0e01fe6b8807f862e01fe6ed807f8c3601fe316807f8e9a) (ReplayFast.packedGroup 6 0x16e6a5805b9956016e3c0805b8ee6016e084805b820a016e275805b9fda016e534805b8b46016e21e805b9c22016e7ba805b9afa016e16b805b8e8a016e598805b9d9e016e0a7805b8032016e259805b8b9e016e087805ba002016e669805b833e19d202bc00f00af042c02bc3a300af2ce402bc56100af2cf402bc91d164900ae095833280432c9c010c0d300431254010c84f004312cc010c7ad0043043c010c2d71661003e035800f964e003e010800f963e003e591800f801a003e59c800f94d6003e007802b86ee00ae1bc802b86da00ae1b9802b872a00ae597802b800600ae27f802b964a00ae011802b8d5e00ae307802b90be00ae58e802b800a1c5a011cb2f004700ac011c21100ed003e02d800f8f02003e3b9800f83ca003e011800f9a96003e035800f964e003e010800f963e003e0078057825e015e5918057801a015e59c805794d2015e02f8057965e015e00180578e6a015e03f80579706015e21d80578882015e02b807586c601d659e807587be01d6471807583a201d6232807581d201d6723807599a601d203fc02100ff017c03fcb2f00ff1cd403fc06b00ff2c9c03fc00300ff016c03fc78100ff1dcc03fc1e500ff008c03fcd4b00ff2c7c03fc00d00ff2c8c03fc00f00ff1e8403fc12f00ff2ce403fca6b00ff29a403fc3e700ff139403fc95900ff088403fc05500ff391c03fcb3d00ff0f7c03fc3ab00ff125c03fc49900ff1c5c03fcb1d00ff0b5c03fc07500ff23546694075965e01d658e8075964e01d6097807583ca01d616b80759c2201d66be80758b4601d659180759b9e01d66f38075887a01d632a8075995601d659280758b5601d612b8075860e01d653480758dce01d60728075851a01d66a980759ada01d647c80759bae01d62dc80758c4e01d64778075884601d659180759fda01d6534807587ce01d659380758b4601d621e80759c2201d67ba80759afa01d659880759d9e01d641d807580ea01fe33a807fa00201fe575807f873a01fe276807f8d3a01fe299807f80de01fe233885280bf016c02fc78100bf1dcc02fc1e500bf008c02fcd4b00bf01ac02fcb2700bf008402fcb1f00bf003402fcb2300bf003c02fcdcf00bf1e8402fc12f00bf3fb402fcb3900bf29ac02fca6900bf0f9c02fc43d00bf35f402fc44500bf19cc02fc81d00bf14dc02fc0b500bf139402fcb3100bf3b3c02fccab00bf391c02fc47700bf2c9402fcde700bf16ac02fc25700bf015402fcb3d00bf0f7c02fc42300bf0eac02fc43f00bf017c03fd00100ff19d403fc07f013b0f0c04ec6af013b13bc04ec10f013b201c04ec083013b2c7404ec8e3013b01a404ec717013b012404ec13106c5020e59280839662020e09780838bee020e34c808383e6020e2a080838d82020e25580838b82020e2c980838b6a020e3a280838d8a020e26c857880ff2c9c03fc43d00ff195403fc30700ff168c03fce1100ff3dd403fcb2300ff334c03fc1b100ff0a3403fcb1d00ff354c03fc6e700ff35b403fc0e500ff23e403fc30d00e9017e593805f873a017e39f805f8b5a017e276805f8582017e1db805f866a017e299805f8a8e017e1dd805f88ce017e1b1805f8496017e0e8805f807e017e031805f835615c202acb2500ab11dc02ac80900ab0adc02ac53100ab187c02ac54100ab239402ac05500bf160c1ff405b80d6016e593805b8042016e58f805b801e016e006805b9672016e02d805f967a017e1bf805f8db6017e209805f80be01fe1bb807f86da01fe1b9807f872a01fe001807f89fe01fe108807f81e201fe1a7807f806203d202fc06b00bf2c9c02fc00d00bf2ce402fc02100bf2c7c02fc00f00bf016c02fcb3d00bf0dfc02fc6db00bf391c02fc02300bf104c02fc34300bf0f7c02fccab00bf017c03fcb2f00ff3a6c03fc00300ff1cd403fc8c100ff2c9403fcde700ff384403fc00d00ff2c8c03fc00f00ff373c03fc06b00ff35f403fcb2700ff168c03fcd4b00ff10f403fc65500ff334c03fc95100ff008403fcb1f00ff16ac03fc25700ff0a3403fcd5300ff35b403fc8f900ff375c03fc5b900ff189c03fc8ef00ff29a403fc3ab00ff2ce403fc3e700ff139403fc49900ff06c403fcb1d00ff1b9c03fc0e500ff007403fcddf00ff161c03fcd7100ff0c5c03fcddb00ff186c03fc62d00ff1d3403fc61100ff18ac03fc8b500ff1db403fc58b00ff18c403fc62500ff1a3c03fc73500ff108c03fc12f00ff3fb403fcf7500ff3f1c03fc7e700ff12fc03fc9bf00ff17fc03fc22b00ff087c03fceb700ff155c03fc58300ff03c403fc23100ff01e403fc07f01074004041c67501071f6c041c67d01070fb4495407f87ce01fe575807f8d0601fe235853880bf2c8c02fc00d00bf2ce402fc3e700bf008402fccab00bf2c9c02fc00f00bf016c02fcb3d00bf0eac02fc43d00bf195402fc06b00bf2c7c02fc37f00bf1b6c02fc41300bf334c02fc95100bf0d0c02fc6bb00bf0b3402fce4700bf108c02fc3df00bf008c02fcd4b00bf373c02fcfed00bf29a402fc5a300bf384402fcf7500bf35f402fc44500bf19cc02fc66900bf2cc402fcecf00bf2c9402fcde700bf06c402fc5ab00bf201402fcb1d00bf095c02fc6e700bf0a3402fc0e500bf354c02fcd6d00bf23e402fcdd700bf16e402fc62700bf23bc02fc05f00ff))) (q (q (ReplayFast.packedGroup 6 0x9612680258f162c92007c00d001f2834007cb31001f0e6c007c071001f0ebc007cb27001f003c012cb3900330de400cc37700332e9c00cc36d00330dcc00ccb1f00332cbc00cc4ff003303c400cc60f00332c7400cc9290051003e006800f941a003e598800f8736003e035800f80e2003e593800f801e006600c80259672009658f80258006009602b8025825e009630680258ba600961f7802583ca00961418025831a00963ab802583c20096592802588260096204802581e200961088025967a0096012803b845e00ee32b803b80f600ee03c803b89ca00ee01d84da80af2c8c02bc06b00af2c9c02bc00d00af283402bcb3100af01c402bca0700af27f402bc05700eb079403ac60d00eb118c03ac44b00eb1eb403ac2650bc1015e358805780d6015e5918057801a015e50680579662015e0388057940e015e4fe8057964a015e02b80758c1a01d622680758e9e112a02bc3e700af01ac02bc00f00af2c9c02bc01900af000c02bcb1f00af2ce402bc00d00af283402bcb3100af0e6c02bc07100af078402bc28300af2dec02bc41300af102402bc5d300af0fbc02bc0f100af084402bcb3d00af063402bc02500af08bc02bc75700af195c02bc4e500af256402bc0790075006659c8019801a006600c8057825e015e30680578522015e0f28057859a015e2b08057967a015e4048b248033003400ccb2500332ce400cca07003327f400ccb230033158400ccb3d0033202400cc6b10033112c00ccadd0f05003e006800f941a003e598800f8736003e035800f80e2003e4fe800f875e003e593800f9646003e339800f8622003e245800f865e003e326800f854a003e58e800f8802003e0078019825e00662ff801984ca0722007cb3d001f2c94007c809001f003c00cc2cd003315b459c400f967a003e404800f9646003e51f800f8d62003e225800f94d6003e3c68276801b01ac006cf75001b2c8c006c00d001f0f9c007ca6b001f2ce4007cfed001f003c00cc3a300330d1400cc4eb00330a1400ccb730033137400cc40f0033042c00cc77300331e0400ccb1f0033352c00cce470033015c00cc01900eb0ddc03ac37900eb0f4403acb2f00eb1ecc03ac64b00eb014403acf6300eb108403ac74500eb130c03acb2500eb379c03acdcf00eb202403acb3d00eb0f7c03ac50300eb029c03b401980ae00665918019801e006608580199c8e006620780199a9600661a280198f0200663b9801989ba00665b98019850a006627580198746006600680199fda006659c801994d600661f380199eea00660358019803201d6597807580b601d603a807f825e01fe6e7807f964a01fe6f3807f901201fe59e807f87be01fe211807f80ee01fe21d88f080ef384403bcd7d00ef2c9c03bc5a300ef007403bcddf00ef185c03bc62d00ef1d3403bcb2f00ef0e8c03bcb1f00ef016c03bc7c100ef34d403bc2e500ef35c403bc31700ef376c03bc61100ef18ac03bc8b500ef1db403bc43d00ef195403bccab00ef16ac03bc25700ef0c1c03bc12900ef0b5c03bc02100ef2cc403bcecf00ef400403bc67500ef3f1c2534075964a01d63d8844a80b7258458f401980ae00665918019801e006658f8019821600667238019881e00666a58019995600661a280198f0200663b9801989ba00660848019820a00665b98019850a006627580198746006600680199fda006659c801994d60066534801987ce006603580199afa006659380198b46006600e8019887a006632a80199c2200667ba8019888a0066272801988ee006659280199bce00666e780198b5600664048019900e00666ef801984ae006659e801987be006630b8019860e00662118019887e00661db80198c5a00662c380198e9a00666b88019862e00666ed80198c2200663158019916a006674a80198032016e097805b8f42016e16b805b9662016e767805b9f8e016e010805ba002016e33a805b80b601d64718075809201d60c38075832601d63a28075859e01d659f80759d1e01d60a680759d5e01d625386cc80b73f1c02dcecf00b72cc402dcde700b72c9402dcd4b00b72c7c02dcb1d00b71b9c02dc0e500b719f402dc05b00eb334c03ac94d00eb020c087405b963a016e00e805b9bbe016e30b805b8c5a016e3a6805b963e016e2d5805b9956016e0cf805b885a016e74e805b9a6a016e2df805b8f8212aa010cb27004313b4010c5330043119c010c363004309040e8401980ae0066007801996e60066591801989ba0066006801987ce006659c8019881e00662228019964a00664048019967a00661db8019887e00661a280198472006658f8019821200660828019850a00662758019874600660358019964e00662258019895a00663d88019915a006625580198ca2006602580199782006602f80198e8a006602d8019829e0066494801991c6006603480198c16006600c802188ce008611a802189f2008601080758e2e03ba02fc12d00bf049427b405b801e016e58f805b8746016e591805b89ba016e02b805b801a016e1f3805b9672016e207805b964a016e3d8805b8956016e328805b9782016e74e805b8096016e142805b80d6016e593805b895a016e456805b96e6016e404805b967a016e1db805b887e016e211805b87be016e2d5805b868a016e6e7805b9bce016e085805b9c8e) (ReplayFast.packedGroup 6 0x35cc00ccddf00330c5c00cc6170033376c00cc31f0033184400cc62500330c7400cc74d00331a3c00cc03b00330f7c00cc02300330ebc00cca0d003327f400ccae9003328fc00cc01900ab073402aced100ab1f4402ad00100ab3f1c02acfbd00ab077402ac6d500ab154402ac90900ab19d402ac67d00ab086402ac8e900ab23342a040239646008e007802386f2008e1bb8023963e008e592802391be008e5358023805e008e1b9802386da008e011805583ba01561c480f080772c8c01dc00f00770de401dc37700772c7c01dc00d00772c9401dc59f00771e2401dc7fb0077237c01dca6b007729a401dc02f00770dcc01dc36d007700ec02ac45d00ab015402bc3af00af27f402bc01900af093402bc1dd00af086402bca8b00af07ac58d405596460156007805586da01561b9805586f201561bb8055963e01560178055964a015646f805594d60156011805583ba01561c480f080472c7c011c02f004500d646f8035801e00d61bc803586ee00d65d38035963e00d60178035965e00d61b9803586da00d601a805580ae015603b8055882e01561c4805480ef003403bc7fb1649015e5918057801a015e3c48b2480ab01f458f4025804a01565918055801a00ca012cb23004b0034012cb3d004b2b0c012c8df004b2004012c00f004b0de4012c377004b2c7c012c02f004b0dcc012c36d004b2e9c012ca69004b29ac012c02500ab1e8402acb2500ab00ec02ac45d00ab15ec02ac47900ab146402ac9fd00ab0eb402ac3fd00ab17c402ac05500af088402bc4ef00af203402bc0a100af1fac011c4ff0047008c23e405587ce015644386f080772c9401dc2b70077051401dc3bf00772a3401dc7f9007713fc01dc30101e100d60408b1e804b2c8c012c00d004b167c592400f801a003e012800f964a003e591800f8f12003e506800f9662003e1cd800f801e00d601d80358ce600d61fc80358be200d63658035825e00d65978035964600d63c480358ff600d60358035941a00d6598803580e200d6503803593fa00d61d7803587ce00d656e8035806e00d623b803580aa00d624b80358f0a00d601a80578696015e3f28057937e015e10b80578436015e1d4805783ca015e0e6805785ae015e3a280578ea2015e2e580578882015e20d805785761a9202ac47700ab281c02ac9fd00ab15ec15b403b964a00ee591803b8b3e0032007c00d001f1fec007ca0d001f2cc4007ca07001f27f4007c3af001f01ac007cb23001f1584007c00f00772cf401dc1e500772b0c01dc57b0077167c01dc6e7005304d458e4025801a00965918025804a00a659280298f121b2a012cb23004b0034012cb25004b1e24012c7fb004b0094014c029007700dc01dc477007714c401dc03b00ab04bc02aca6b00ab29a402ac78100ab1dcc02ac1e500ab01ac02acb1f00ab015402bcb3d00af18a402bc54100af188c02bc49700af2b2c02bc58300af0fe402bc3ff00af17c402bc54700af0ef402bc6db00af1da402bc05700ef2cc403bc07100ef0b5c03bc35f01e1015e56580579266015e1e280578a7a015e33c86c6806f0f9c01bc037103d00ee591803b801a00ee592803b8f12112a014c02500530034014c06b00532c8c014c567005315b4014c56100532cf4014c80100532b0c014c4c900530ae4014c369005329a4014ca6b005300a401dc44b00772c9401dc03b00af117402bc47900af2a3402bcb2300af159c02bc56100af2cf402bc2b900af2c9402bc80100af0da402bc44b00af00ec02bc45d00af14a402bc1d900af092402bc57b00af04bc02bcdcf00af400402bcfed00af0d0402bc68900af160c02bc56d00af391c02bc1e500af35f402bc07500af01c402bcb3100af01a402bc06f00af379c02bc1fb00af14ec02bc01d00af377c02bc61700af1df402bcd4b00af1a2402bccd300af048402bc65500af254402bc58700af35c402bc31700af376c02bc61100af0c7402bc74d00af007c02bc31f00af189402bcb2500af076402bc63500af092402bc12700af160c02bc80100af1e0402bc77300af3dd402bcb1f00af32ac02bc54100af1fbc02bc25700af0a3402bcd5300af35b402bc8f900af375c02bc5b900af0c6c02bc8b500af3a5402bc65300af015c03bc40100ef25d403bc07700f3292c03cc89300f3223403cc6c300f3087403cc10100f3038c1c14077963e01de0388077966201de0348077963a01de037807783f601de378807780ee01e617b807980f201ee41d807b8aae01ee1c1807b81f2136203cc15d00f312bc4894077966201de2c980778b6a236a03ac1d100eb03c403ac2370a55015e09380578d12015e66980578b06015e1e980578142015e7b180578daa015e3fc80578d86015e05d80578ce2015e0b7805781e2015e2a280579682015e034805780e2015e484805781c6015e59880579d9e015e3f988e880772c9401dc1fd007707fc01dc2b70077051401dc4fb00772a3405e4029967a00a65618029900200a63c880298f2600a622e802988f200a60e18518804b0034012c00f004b2c8c012c02500532c94014c7890d95009608c80258f9a2c92007c56d001f158418a400d80d60036591800d964e0036006800f941a003e4fe800f940e003e598800f80e2003e007802589d60096306802588c6009609780258f5a0096225802584ca)) (q (ReplayFast.packedGroup 6 0x160018005966200161f88005806e00162758005874600160358005801e00165938005851600165c18005964a00161a18005923a001659e8005892e00160108005965e00160028079825601e60248079925201e603c807b80d2214a03cc09f00f30fd41794005966200160108005965e00165918005967200160068005800600161f8800580f2001601b8005964a00161d180058516001648e8005967a001624c8005892e00161a180058f02001637e8005900e001640280059706001623b8005927e00165068005801e0016593800594d60016534800580d6001658e80058ece00164798005800a01ee044807b8bb601ee342824880432c8c010cb3900430034010c00300430fc4010c03700432c94010c3a300430a2c010c91d00432cf4010c497004324fc010c285004313ac010c00f004329ac010c3e7004301ac010c90300431ecc010c5dd0043217c010cb73004307a4010c0210fe901e6207800380062c7a03ac78b00eb1b9c225407380e201ce231807480070034001c00300e72ce4039c07300f32cf403ccb2500f315b44544077964e01de096807791da00d203ac7ad05ad01ce59c807380e601d602f8075965e01d62228075800601d61f38075976e01d61bb84de80e70034039c00300e72ce4039c22100e72c94039c8a900e7158459e40258b2200962c9869c80072ce4001c003004b01cc012c445004b00944ac4073800601ce58f8073965e017e006805f9206017e35e805f90aa017e59c805f8f66017e028805f8c96017e01d805f8c1a017e2e48055911205da01dc7b3002f1084325400380d6000e0068003801e000e5938003963e000e35e800390aa000e59c800387ce000e1108003964a000e4548003967a000e0018017802e00ee01d805586ee10fa01dc07100772c8c01dc44d05ad005e0358017801e005e5938017963e005e5918017801a005e59c80178442005e59280179152005e59e80179706005e1f380178006005e33480178d7a005e1a180178f02005e37e801789a2005e4028017900e005e40d801790aa005e535801794d2005e5988017941a005e45c8017927e005e1bb80178076005e01b8017887e005e23b801780aa005e4798017800a005e2ed80178896005e1248017895a005e3d8801780be005e45680178c66005e025801782fa005e00b807380d201ce29e807381120f1200bcb23002f071c00bc1d1002f214c00bc019002f061c00bc09f002f148c00bc2f3002f103400bc4b3002f016400bc01700e7126c039c33505d900165988005917200165928005964600163d08005800a01ce037807380d201ce34e8073963a01ce2c980738c6601ce39580738c521a12002c12f000b1af4002cb25000b00ec002c855000b071c002c853000b119c002c523000b0014039cb1d00e714e4039c1ed00e708cc039c54100e71b04039c5c10fd9001600280738b3201ce2cb869c800b0124002cb25000b04c4002c717000b0014039c72b00e71b04039c13f00e7038c039c6fb00e7173402bc4b10e01015600680559662015649f80559172015650680558d7a01565918055801e0156593805594d60156328805590be01561aa80558ece01564c480558c5201560028055963a01560f38055827201560d880558bda146a01dcb310077240c01dc5dd0077192c01dc85f0077218c26b400380d6000e0078003964e000e58f80039646000e00680039672000e1108003964a000e4548003967a000e35e80038dfa000e268800390aa000e5358003965e000e001803b917e00ee481803b8f6600ee42f803b88a600ee306803b800a00ee497803b963a00ee4c4803b812a00ee049803b8e2e00ee282803b83d200ee1a68522804b0ddc59c400f801e009623784dc801f2c7c007cb23001f2ce4007ca6b001f29a4007c3e7001f0034007c06b001f1af4007c855001f0094007cb3d001f2004007cac3001f1324007c00f007700d401dc60d007700ec02ac73300ab15a402ac2b900ab1f8c02ac3a500ab171c02ac4cf00ab0d7402ac0d500e900ee006803b8d7a00ee012803b967a00ee264803b964600ee59c803b8f3e00ee110803b94d200ee535803b900200ee561803b801e00ee01a803b8842192a01ac12f089500be2228b2e804b2ce4012c561004b2c8c012cb39004b0094017c00d005f1af4017c3e7005f00bc01ac221006b1ccc01acb25006b00d401dc4210c9500d6097859e805f0034017c80f1649009600680258d7a009620c8025906a00962b1802389a21b6a007cb3d001f1e44007c793058d0036007800d801a008e26e80238ff62c92007cb39001f2c8c007c00f004700340194019838e0066233847e801f2c8c007cb1f001f29ac007c00d001f003c00ccac900332b2c00cc0190047112c011cb2500471fbc011c7fb00471504011c2190fc900660068019964600663c48b24801f2c8c007c00f00330de400cc37700332c7c00ccdcf0033007c00ccfed003329ac00cca690033009400cc42300330db400cc373003302cc00cc655003301ac00cc02f003332ac00cce9b0033003400ccf75003335f400cc8df003300d400cc22100332c9400ccde70033391c00cc7fb00331e2400cc5ab0033167c00cc7cd00331da400cc2570033242c00cc12f0033079400cc77d0033334c00cc28d0033352c00cc0730033354c00cc7370033) (q (ReplayFast.packedGroup 6 0x27e137809f9d22027e757809f8002027e7ba809f80be027e723809f8b5e027e15e809f9662027e7e3809f8fb6027e33e809f8406027e37c809f8cca027e04e809f963a027e0c688e28133064c0e84095967602562b380958906104203fccab00ff2c7c03fc5b900ff162403fcde900ff0ba403fc5ab00ff23dc2aa407b8cf601ee2dd87ca80672ccc019cb390067000c019cb3b0067159c019c77d006700cc03dc39d00f72c7c03dc46b00f713d403d403380662cca039c01d00e7162c039c61d00e71894039cddf00e7185c039c62d00e71d34039c68f00e71954039c95100e7233c039cd7100e70c5c039cddb00e71844039c62b00e722d4039ce9500e73ab4039c00100e734f4039cecf00e72cc4039ccab00e72c7c039ce8f00e73aa4039cec900e71904039c54300e71604039cea500e73dec039ce8b00e70c8c039c8ef00e7196c039c62700e73b0c039c5b900e7056c039cdd700e715f4039c8f900e7095c039cd6d00e724246aa4033967200ce0018033967600ce03f8033964600ce019807388b601ce0b680728067000c019cb3b006701fc019c1e500670e74019cb2300672c7c019c6ed00671b84019c6eb00672c74019c099006700cc04ac877012b01cc04ac3e7012b1b2c04ac07b012b101404ac1a9012b20c404ac83508dd01ee001807b967601ee03e8b2480e701fc039c00300e72cec039c56700e70794039cb3100e70e74039c7f700e71044039c3af00f500ce03f803380d200ce0018033967600ce2b3803383ca00ce5988033873a00ce5918033963e00ce00d803385a200ce296803390fa00ce04a803387ce00ce03980338d9600ce01984b8813305b403fcb3300ff2ce403fc07f01330264598409d8746027600d809d810a027643e85ee8133000c04ccb3b0133159c04cc77d01332c8c04ccb1f0133026404ec3e7013b121404ec945013b116c04ec6cb013b2c7404ec6ed013b1b8404ec603013b01a404ec3af013b144404ecb25013b1e2404ecb27013b00cc04ec073013b1aac04ecb3d013b020c04ec4d1013b094436f40998006026659d80998ace02663be8099873a026620880998fee02661d7807a81272c9c049c4ed01270e74049c819011313fc043c85d01e1020e5918083914e126a040c01b121901fe592807f966201fe59c807f966601fe3be807f800601fe59d807f873a01fe591807f963e01fe2b3807f844201fe03f808188b6020629680818b6e020600d86de80ff2c8c03fc00300ff2cec03fcb3300ff1df403fc72500ff180c03fc3af00f501f600d807d8b9e20d203dc39d00f70d1403dc0850bdd01e64eb846c80e7000c039cb3b00e70e74039c3a300e70b44039c0930f91000e0018b3280e3046c225406b963e01ae48187a280bf042c02fc2510db5015600e80559bbe015630b80558c5a01562c380559ae2015618b80559bb6015630880558c56015613a8055803e015630e80558016015645a80559d2a01563298055851a01566a980559ada015647c80559bae01562dc80558c4e015647780559d22015608680559d5e01564828055838a01562d780558fa2021a019c00f00670e8c019c06900672c7c019c37900672184019c36d0067192c019c6af053d009659280258f12009653580259592009656580258a82009610c84fa801f0de4007c8610c95003658f800d8c960036028800d88420152001cb390007003c001c00d00070fdc001c00f0007042c001401980960082001c00300331b2c00cc6b10033003c00cc025003313ac00cc06b0033127400cc60d00330a1400cc00d00330e8c00cc6fd00332c8c00ccb1f00331b2c00cc49d003300cc00ccb2500332c9c00cc91d0033171400cc7b100332cf400cc6330033194400cc3870033012c00cc5c70033126c00cc74500331b2400cc0d100331f7400c402596460096007802589d600960018025963e009624e80258c1a00961d18025801a00963be80258e4a009639180258c06009624880258c96009631980258d92009608d85c6801f003c59c4021813205da007c00f0043000c010c00d00430084012c855004b1274012c60d004b017c012c5670d910086007802190aa00860018021963e008624e80218d9600863068021801a008601080258442009636d802589a2009641a80258842009632580258c66009647d802591e6009608d8025849200961f580258c7a2bea010c06b0043003c010c00300431b2c010c021004b2154012c49d004b1834012c6b1004b0034012c6fd004b1344012c05f004b1b24012cafb004b181c012c4b3004b1f64012cb31004b2c9c012c8b9004b2c94012c7b1004b0094038c05b165d017e58f805f925e017e49d805f964a017e2e288ba804b1114012c6fd004b2154012c91d004b1ec4012c633004b012c012c02500bf05f402fcb1d00bf1f7402fc06900bf04cc42940218efa008640d8021804620d2007c00d001f1af458f4005854a0fb2001c00d0007000c002c3f7000b000c002c4eb000b01ac002c00f000b2c9c002c005004301c4010c46300430e8c010cb390043008402fc03700bf01cc02fc92300bf125c02fc95900bf2cf402fcb2500bf0a2c48e4021800600861f8800c800b000c002c00d000b0fdc002cb1f000b0034002c003000b0fc4002cb39000b0014010c95900431114010c05f165d001659c8005801a) (ReplayFast.packedGroup 6 0xc01ccb3b00730e7401cc6af007303b401cc5f1007101fe59c807f805e01fe3bb807f963e01fe001807f967601fe59e807f8aba01fe1ce807f964601fe592807f80fa01fe296807f814e01fe593807f86fe020a017cb33005f000c017cb3b005f0e74017c02f00ff119c03fc095167100ce0018033967600ce1ce8033964600ce2ae8033866200ce2088033814e2c9a017cb39005f01fc017c09f005f2c94017c809005f04bc017c003005f2cec017c39d005f2c8c017cb1f005f159c017c033005f21e4017c607005f2cc4017c089005f14b4017c4f5005f21f4017c3e7005f1214017c093005f0274017c773005f0284017c10b005f0884017c6db005f0214017c5c5005f1b2c017c421005f051c017c4ad005f192c017c4ab005f0de4017c1c1005f188c017c629005f1eec017c3ff005f00bc056cb31015b02b4058c6d9016328b4058c45d01631744058c20d0e5d02b659880ad92ea02b607f80ad8ba202b60d1872e805f2c9c017c087005f13fc017c361005f22ac017c553005d028648e8b24813b2c9404ec8091069024e03f8093813e024e5938093964a024e00180939676024e2b380938066024e02f891c8113000c044cb3b011304bc044cb2301132c7c044cb25011301fc044c809011300cc044c8790113181c044cb310113159c044c09f01132c9c044c39d01130d9c044c4ed01130224049c093013b042c04ec221013b1b6c04ec085013b108404ec225013b192c04ec4ab013b073c04ec1d1013b238c04ec379013b180404ec61f013b0ebc04ec06f013b2c7404ec3ff013b1cbc04ec6f9013b1b9c04ec847013b117404ec0ff0a51024e592809380fe024e019891c8113000c044cb3b011304bc044c60701132cc4044c56701130e74044cb2301130204044c10b01131b6c044c08501130894044c1cf01130744044c3af011301a4044c525011317bc044cb1d0113083c044ca1d0bfd00ce03f8033813e00ce70880339bce00ce6be8033964e00ce2d18033803a00ce01980899a9602266558089963e022659280898b56022617d8089887a022612b8089860e02262c380899ae2022618b80899bc2022630b80898c5a02260018089967602261ce80898ace022637f808984b6022669e80899aa602266b6808991f202266ee80898c220226315808984ea02267ba80899646022680180898746022635780898d76022600d808999a60226296808989ea02261f38089890a02261d7808988d602266e780899662022676780898112024e049809d8ee60276414809d8c120276723809d895a0276043809d81620276390809d885a02761a08fec8127379c049c01d012732ac049cb1f01272c94049c5ab01270bec049c25701270c1c049c587012735c4049c31701273784049c617012718b4049cd3d0127354c049cd6d012723e4049cddd01271844049c62b012709d4049c58b01271874049c00b0127375c049c6af0127334c049c90901271554049c2e901271624049c627012709c4049ce950127194c049c2f9012709bc049ce9101273abc049c00101270e8c049c08501272024049c09d01271494049c2030127083c049ca1d01271174049c5ff01270524049c2b7012719dc049cb07012709b4049cfed01273d94049c2bd068102260018089967602262b38089873a022600d808989ea02262968089890a0226591808987ce022635780898746022659380898c1202262568089812602261b68088813f2c9404fcb39013f2c8c04fc003013f2cec04fcb1f013f029c04fc809013f137404fc12f013f0e7404fc567013f212404fc407013f104404fcb31013f0d9c04fc01b013f01f404fc3af013f021404fc705013f1e0404fc09f01430884050c6db01431084050c22d014312ac050c1b501430774050c623014318a4050c10701430584050c4c50143221c378407f967201fe050807f964e01fe001807f967601fe59e807f8aba01fe592807f80fe02b602f80ad810602b626886fc8107000c041cb3b01070e74041cb3d01071574041cb27010713b4041c52d01071214041c3e70107020c36540a787ce2462050cb2501432cf4050c07f01432034050c7fb01431374050c83501432ce404fc003013f2cec04fc55d013f04bc04fc39d013f2c8c04fcb1f013f088404fc6db013f108404fc64b013f0de404fc3ff013f14fc04fc52d013f0f9c48c407f967201fe591807f963e01fe592807f800601fe59d807f873a01fe59e807f8aba01fe00d807f8a5a01fe1f3807f923201fe593807f89ea01fe357807f874601fe242807f80fe027e1bb809f918a027e40c809f8126027e018859c80ff000c03fcb3d00ff0f7c03fd00300ff3a6c03fc07f013f19d47f6407f800601fe59d807f8aba01fe1ce807f963e01fe00d807f89ea01fe235807f9d9e01fe211807f9bce01fe6be807f806601fe6a5807f995601fe592807f8b5601fe17d807f8d5e01fe669807f92a201fe2c3807f8e6e01fe591807f8a5a01fe6e7807f9bbe01fe30b807f88c201fe12d807f9a7a01fe6a9807f9ae601fe18b807f9bb601fe308807f863a01fe1f3807f923201fe708807f8c5601fe13a807f803e01fe18f807f801601fe593807f887a01fe2d1807f9ada01fe47c807f9bae01fe03f809f8c4e027e138809f9d2a027e329809f84ae027e484809f8aaa027e174809f85f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5e58f80178036005e35e80178442005e0198017875e005e00b803b888a00ee444803b80762cba00bc033002f00c400bcb23002f000c00bcb3b002f2c7c00bcb25002f006c00bc6bd002f018c00bc017007b017401ec0a7007b2ce401ec485007b120c01ecb3d007b2c9c01ec251007b088401ec1e1007b0c9c01ec461007b0d4c01ec2db007b014401e4033967a00ce0198b24802f2ce400bc031002f088400bc01b002f2c9400bcb3d002f2c7c00bc6bd002f2c8c00bc003002f2cec00bc4ed002f01f400bcb27002f1e2400bc0a7002f00d400bc733002d018e00d8063964a018e59e80638062018e59c8063963e018e35e806380c6019e593806784a2020a031c7fb112d017659d805d873a101a018cb1f0063006c018cb25006322a4018cb3300632cf4018cb2500630204018cb3900632c7c018c01b00631af4018c00300632cec018c80f00632c9c018c08500630224018c48300631214018c09300631184018c03100bb12dc02ec49900bb12d402ec49700bb0c9c02ec4ff00bb0d8c02ec24b00bb1eb402ec4d100bb08fc02ec879101500c60018031967600c658f8031803600c635e8031810200c622b8031964a00c64078031967a00c60428031811200c61f38031967200c62418031812600c604a803186fa00c64818031965e00c64328031813a00c60f2803188d600c676780319c8e00c670880319bce00c66be8031964e00c62d18031803a00c665580318b5600c617d8031887a00c612b8031860e00c66a580318b0e00c66b88031862e00c66f080318c2e00c631680318e9a00c66e780319bb600c630880318c5600c645a80319d2a00c6230803184b600c669e80319aa600c66b6803191f200c66eb80318b7200c6313803191de00c674880319d5e00c674e80319d5200c676480318c8200c62228031890a00c647d8031878200c62c580318c3a00c631280318ca600c60008031966200c645c80319f8e00c628f8031875e00c680180319fda00c61ef80318cea00c60418031930200c6268803184ce00c6134803189aa00c66698031921200c62aa803185d200c617c80318b5e00c615480319d8a00c632d8031806201762ac805d80f60176048805d824a01760c6805d90a60176471805d80de0176031805d80ce017658e805d8d3a01762b8805d90960176196805d80ba0bf203dc32300f7199403dc24b00f719f403dc2d900f710a403dc30300f701ec7be4031964e00c61ee8031876200c628280318b3a00c627f80318062021a04ec46b013b2cc404ec8b9013b0ebc04ecb3d013b124404ec525013b09fc04ec471013b097c04ec1f1013b12a404ec2030da5025600d8095963e0256001809596760256049809588d602565988095917202561d78095967202560408095967a02565928095810a02560448095890602561f380958d7a02561aa80958ca2025602880958e0e02563178095963a025631b8095825602564c48095877a02563ff80958ab2025636e809590f20256471809581961d12049c00301272cf4049cb1f0127006c049cb250127203c049c331164d02260018089967602261ce8406810b2c94042c01b010b2c7c042c80f010b2ce4042c6bd010b1df4042c6dd010b13440414081963e020600d8081964602060018081967602065928081810202160538085964e0216276808591522cf2040cb3301030224040cd4b010332ac040cb1f01032c94040c5ab01030bec040c00301032cec040c5cf01030d9c040ce4701033fb4040cb390103006c040c6bd0103400c040c457010335f4040c80f01030204042c4d5010b2c9c042ce11010b1dcc042c781010b334c042c43d010b168c042c4ed010b13c4042c951010b095c042c01d010b161c042c28d010b162c042cd71010b354c042c317010b35b4042cde1010b23e4042c631010b3774042c625010b186c042c62d010b1d34042c341010b024c042c46b010b119c042c25b010b2424042c555010b0ba4042cdd9010b184c042c62b010b22d4042ce95010b194c042c095010b1114042cb830109025659e80959646025658f80959bce02562dc80958c4e025647780959d22025675780958002025604a809d86fa027647d809d91e60276272809d88ee027649e8026812b3b3c04acb31012b1c4404ac661012b192c04ac651012b038404ac415012b3b1c04ac641012b373c04ac2f9012b16bc04ac2a9012b0a2404ac87f0649024e001878e81132c7c044c00301132cec044cb2501132ccc044c77d01010216597803b920600ea03fc0030f1d008e3d68364803701fc00dc01b0047000c011cb3b00472c7c011c023010b00e4042cb25010b0e74042cb39010b159c042c52d010b2124042c5b7010b13b4042cb33010b2cc4042cb3d010b1aac042c7fd010b2154042c4dd010b14dc042c221010b0a84042cb2f010b0894042c229010b0554042c03b010b238c042c0f1010b2f0422a407f964601fe011807f964a01fe2cf8b268037000c00dcb3b00372c7c00dc023003700e400dc39d0037006c03fc52d00ff159c59c403987ce1ac2017cb2f005f0dc4017c32f005f0a8c17940239666008e01780239646008e3798023963a008e37180238dea008e58f80238eb6008e034802380fe008e59c80238eee008e1a280238006008e59d80238ace008e01c80238dee008e01183428073) (ReplayFast.packedGroup 6 0x40608f81018a4e1b2a01fcb25007f134401fc5cf007f202401fc03f020103f602580fc8233003408cc0c50233047c08cc1af0ca104561f386ca821b0e8c3254109874a0e02083c36705b904161bc84da8207114459d41018496040659281018b9e1f7207fc16b02c902b674880ac81fb1c8c07b40f983c203e6110847281ef088439c40a381462c7a00dc01b164103a60748b2e817302e459d40f592322c8a079c0d1082503c600180f1964203c64a186a081df0ebc29140ed963a03b659780ed80921732040c0b30101028e051849e81d3075458f40e784422ce206bca0f01ad02260448b3a80eb01d459140838d02020a071c3e71165037e00186b481b71ac406dc1470d95036658f80d98ee2036602e88b080d301bc0e8404380d2010e03680439642010e4168b3080272c74009cb2f0027010c009c02d0027004c20640d7875e035e50680d7826a2cc206ac1e10055031e05980c7818e03567e380d59d6a0356040867c81633844058cb270163168c058c01d0163377c058c617016318b4058c74d01630b94058cd7101630c5c058c0b3016323e4058cddd01631844058c62b016322d4058c03b0163375c058c5b90163189c058c8ef01633a44058c0ad01633b24058ce8b01633a94058cec501630cec058c58b016318c4058c62501633a54058c653016302c406acb3101ab3b3c06ac65b01ab0c8c06acf7b01ab20ac06acf7901ab19ec06ac7cb01ab3afc06ac5bb01ab105406ac30301ab024c06ac90901ab095c06ac65f1975026658f809982ee026626587b680c3018404c40d38096034e22380d38e5205da068c7771665033e59080cf9646033e37980cf8bea033e08f844a81972c84065c5fd10b1031658f80c5801a1432061c88b017b01bc05ec5f5038d02ee65d80bb8c0a32e205cc9370a1102d658e80b58dca131a059c2fb01672544059cd3d0167354c059cd6d01671124059c5a301672424059c66d164d02c674980b19d1602c6756870a81030b94040c2fb01032544040cd3d0103354c040cd7301030bc4040cddf0103185c040c2ef0103376c040c61101030c74040c74d010323e4040cdd7010316e4040c31b0103020447540ad9d5602b675480ad909a3a2a053c42709e902860368492813f0e9404fc367013f2b94203401b964e006e00d809f8f7a027e49b8248802f0ebc00bcb33002f10ec00bc441002f092c00bc25f002f130400bc1e1002d006e593801b823a006e2e1801b8602006a04ec7b5012b17dc40a4093964e024e70880938b46239a048c19501230634048cb1f01231504048c4ab0123217c048c05b0123012c048c37901232cbc048c32f01230b4c048c17d01230bd4048c2f3012302dc048c2a506c502261cc845e810f1dbc593400185f600064a880018b0e00066b88001862e00066ed80018c2200063158001916a000669e80019aa600066b6800191f200066eb80018b720006313800191de00067488001803a00066ef80018c2e000631680018e9a000600f80018c62000631280019d2a0006329800180760006000808785aa021e48280878186245200cc05b00332c8400ccb1f003311d400cc94d003319ac00cc11700331a3400cc4cd003301bc00cc0190c95021647a80858c5e0bda041c4ab0107192c041c19b010707043e240818c4e020618980819c220206336890880ff2c8403fc94d102d01ee598807b929a1a32033c1c102c5018e59080638bee1a3202fc7d1164901764a585e6807b2cec01ec003007b20b4590403b9d2a0e42019c43906dd00c63578870804f003459440238942008e0bb80238306008e374890680371e4c30c400d8006003659d800d801a006e2b38b38802f10ec00bc44100450036599800d8066003600d800d802e0036018800d9672003658f800d96460036001800d9676003601d800d8442003602e800d964a0036404800d814e0036593800d83c20036006802786fa009e481802791f6009e4798027965e009e22280278056009e44d8027963a009e013803d833200f64af803d873a00f627a803d875e00f6235803d966200f645c803d8c6e00f629c803d80be00f60f683d6801b00ec006c031001b006c006cb1f001b1af4006cb23001b0784006c003001b2cec006c033001b0174006cb39001b0884006c39d001b13d4006c3af001b0f6c006403b806600ee00d803b802e00ee59c803b964600ee001803b967600ee3be803b964a00ee01e803b87ce00ee01d806380c6019e235815080c72cec031c39d080900f659d803d873a101a019cb3300672ce4019c03100670884019c00300672cec019c3670067006c019c01700672c7c019cb2300672c94019c809006700cc01ec37d007b1ccc01ec903007b23ec01ec8f3007b029c01ecb2f007b2c9c01ec445007b13b401ec89b007b009c01ec95f07ad00ce019803d806200f600d803d802e00f658f803d8d7a00f6591803d964a00f6404803d8dee00f60f0803d967200f6110803d800600f659d803d80a200f601e806387ce018e05380638906018e2888063964e018e27880638046018e21d8802807b2c7c01ec01b007b1af401ec031007b078401ecb39007b088401ec07f007b0ebc01ec00d007b1ecc01ec537165d00ee37085d480672ccc019c01700672c94019c8090067006c019cb1f00671af444b40179666005e01880179672)) (q (ReplayFast.packedGroup 6 0xa60fb8029803200a63588029967600a62ff80298dea00a623580288233003408cc1e50233078420940e9965e03a659380e981d2046608c8147828e0526594814983c205260df8b38828f00340a3c003028f012c0a3c14b028f2ca40a3c1e1028f001c0a3c3a3028f2c7c0a3c64b028f016c0a3c8f5028f2ce40a3c221028f2ddc0a3cb25028f187c0a3c173028f032c0a3c11f028f0d8c0a3c1d1028f01bc346411f9672047e21d811f82fe047e05784ca82332cbc08cc8390233012c08cc2030233046408fc6a3023f22dc599411984160466593811981d20466594811983c204660258119965e046658f811991fa046659c8119844204660df81198ada04661d1811988b2046614e811980b6046612e8119964a0466098811980060466365811988ea04663dd811983d604660f983d681d32cbc074c00701d32c9c074c0e902331eb408cc3630233046408fc147023f000c08fc00d023f082c08fcb2f023f2c8c08fc6f5023f1b2c08fc4ad023f2c7c08fc0c5023f23f408fc8f5023f11d408fc11f029318140a4c06f0291051e06280508233051c08cc0030233003408ccb230233112c08cc6b102332c7c08cc0c5023312b408cc1a5023323d408cc475023304640a6c605029b01bc0a6c5fd0293091c0a4c87703a103a600180e9801a03a659780e9907203a602580e9828e03a60a480e9829603a60a680e982d203a659180e9963e03a606280e991fa03a635880e991ea03a623a80e980b603a659c80e987ce03a610080e9840a03a653480e9835e03a604180e9822e03a659d80e980de03a62fe80e981d205462b38151838e05460f781519092054605586b6829b0de40a6cb23029b1ac40a6c3e7029b29a40a6cb39029b232446e414b801a052e09584548293081c0a4c203029305240a5cb33029722dc49c41498292052e105814b825e052e0a5814d88762ce20a5cb33029700f40a5c17f029705340a5414f976a137a0a6c5671671052e057814b86f212820a4c20b029303140a4c05b02931b2c0a4cb39029308840a4cb2502931ec437e41478096051e062864a804f000c668400d9642000e001800d9676003659c800d801a009a0a2c379028b191c470410b9652042e06882cc801b042c006c00d01f1050606286aa819b01bc066c46b019b030c066c399019b0334299400380060506594814183c2050600181419652050659c8141821605060018141965205062b68141852a09f2099c4b3026713b4291411d86a22cca079c0f3165103d659480f584a203d62af829c81cf2cbc073c37701cf111428540d580322c7a048c76b1639006600c8b2480c701bc031c0d500c7055c031cb1d00c71f0c031c0c30d91006600c806390d2018e36580638f62018e35880638826018e357806383c2018e09a8b3880332ce400cc01900c72c9c031c8bd1649006600c80639296018e49b806380c602463be809183ca024604880e7964a039e2a080e781ce03d622280f5965e03d62e284cc81cf055c073c6af01cf05dc073c04b0955024604880e78032039e4a580e7926e039e03180e78efa039e0ab80e783ca039e35780e7964a039e2a080e781ce03d60bb80f580961452073c0d101cf0794073c43b01cf1104073c36303a1024600c8091929a0246598809180c602460f280918d5e0246001809180de024625e8091810602460368091963a02460ab809190422ce200cc1570033034400cc1e500330064048c03d01231b24048cb3101230ebc048c031038d006600c8091964e024603180918efa02460ab809181a202460f280908033018c00cc77d0033055c00cc0e70033034400cc1e500331abc00cc00300331a3400cc06f0033030c00cc1c70033008400ccb1d003311ac00cc04900332cc400cc019165d039e0ab80e781a2039e0f280e7807a039e36480e79662039e1d780e78062071a048c6af0123000c048c7e9012301bc048c1d10123071c048c02101230654048c18d01231474048c46701231484048c0510123050412540639672018e3be8063964a018e07a80638d96018e0ab806383ca018e357806389de018e5c180638f62018e404806380b6018e2558063967a018e59780638096018e0be80639646018e277806389a2018e3658063895a018e35780638006018e04880639662018e4a68063807a018e03180e78ab6039e04380e7807e039e0998b1c81231df4048c6cb01231ac4048c15701230344048c1e501231abc048c0030123169c048c145012324dc048c94b0123039c048c6fd0123024408ec4bd023b01bc08ec053023b1f0c08ec46b023b0da408ec7d9023b047459240918fae0246593809181222c920a2c6b1028b055c0a2c1e5028b1abc0a2c003028b1fa40a2c5e3028b014c0a2c7c3028b11ac36440f7966203de58f80f78ca203de1aa80f780a203de31780f782e603de0bb80f7804203de07b81458efe05160378145965e05161d781458b361a520a0c37911b904e659d813989da04e62ad852e814b05dc052c0a5030104d6097813580b604d6255813581fa2cba098c64b026322842554085810a2c7a093c12f1025048e0f082a082432ca4090c1e1053904760488b2680e73dd4039411b91fa046e47a811b82c6046e037811b8d26046e3de811b8bca046e593811b875e046e1b181cc80e3058c038c24900e3014c03841018d1a) (ReplayFast.packedGroup 6 0x1fa4018c031013317bc04cc09b013303ec073407980f20e9a032c01700cb011c032c07900cb15ac032c00d00cb0784032c0650133059c3da4065800601960068065963e01963f4806590f6019601c806480f3011c03cc1e100f304bc03cc6eb00f31ba403cc05300f32c7403cc1c700f301b403ccb3100f32c7c03cc00300f3003403cc82700f31fa403cc0eb00f3253403cc56b00f313d403cc07d1649011e59c80479666011e3be804780f2011e5978047888a005a020c00d008301bc020c7b50083074c020cb310083163c1b14017808e005e2b580179672005e11080178082005e26d801787ce005e01c8017822a005e09780179666005e3be8017963e005e00b8099967a02660a08b24802f2c8c00bc1e1002f125c00bcb25002f005c04cc3cf051d01964a68410808f00f459c404184420106250803d86f200f6430803d818a192a014c1770053012c014c02b00532cbc014c64b00530264014c379029d005e00680178006005e3578017803216ca003cb39000f001c00bc119163d001e0068007802e001e0148007965e001e003803d964e00f6020803d80ca00f6021803d964600f60ab803d814a00f60bb803d966600f61b1803d849600f6223803d808e00f604f803d8dea00f601e80e98b4e03a659880e98ace20b204fc1f5013f07e404fc09f01d32cc4074c5a701d30c14074c4c101d32c74074c6b301d301b4074c2bb0059027e41c809f94121aca01ecb23007b003401ec029007b2cbc01ec017007b010401ec065007b010c01ec007007b04bc01ec0a5007b2c9c01ec363007b2ccc01ecb29007b1bd401ec5a7007b2cc401ec03d013f00fc04fc4d5163d01960068065965201960628065964a0196365806580b601963d884ee80830034020c01700832ca4020cb2f0083082c020c04100cb0314032cb2500cb112c032c05b00cb1ec42774041841601061048041840a010600b8041805201065978041800e0106591804194d2010653780419676010602180418ace0102021c745008705ec021c43b0f59010659d804196520106593804187ce01065918041827a010601f8041964a010604f80418082010e59980438086019603280e980de03a6085802080870034021cb3b008713b4021c139008714b4021c103008702ac021c3a500872cc4021c0e90d3901063d6804182a60a6a00bc029002f2cbc00bc007002f078400bcb39002f088400bc01700830f9c020c20500830824020c20b00832c8c020ca69008329bc020cb3b008315a4020c04100870494021c7ad00871d5c021c29b02f101060068041967601062b48041964e01060f08041844201065918041814a010620f8041966601061b180418496010609e80418082010e59280438eaa010e02180f781f203de01f80f7813e03de0a480f780ca03de59880e980de03a62fe8020813f063c04fc199085501960068065967a01965928065967601961f38065829201965988065916e019635c80658d3a01960ed8065813e01960b98065951a01961d083d680872c94021c22100872cec021c04300cb000c032c06f00cb0e8c032c4bd00cb1a34032c1e300cb2c7c030c54100b5010e00680438746010e0f080438042010e0e9804388d6010e05580439662010e2fe80438d3a010e49a8043963e010e2a0805a802f003400bcb39002f088400bcb27002f078400bc029002f2cbc00bc007002f07d400bc1f7002f2c8c00bc0e9002f1eb400bc363002f092c00bc41f002f05dc00bc137002f04ec00bcb33002f111c00bc01700872c94021c04300c3052c030cb3b00c315a4030c0f900c31b6c030c15100c311ac030c46d00c30534030cb3100c320a4030c88300c30e94030c94100c320e4030c02100c31acc030c5ff00c32c74030c06100cb019407bc38f01ef0de407bc00301ef03dc0064151888e05460a88b22829b05dc0a6c447029b11ac0a6c0ab029b11b40a6cb31029b220c0a6c839029b1a7c010414b801a052e0f0814b81aa06fa021c02900872ce4021c22100872cbc021cb27008703a4021c7ad0087001c021cb25008707d4021c1e1008705dc021c0170087111c021cb3300870d8c021cb2300870554021c76100872c74021c14d0087052c021c04302b700840adc6f50d610536283814d83a605360a686b282ab00a40aacb3902ab08840aacb2f02ab2c9c0aac0e902ab1eb40aac00702ab2c940aac1f502ab07840aac17702ab005c0aac44702ab0d8c0aacb2302ab2cec0aac14b02a31dfc0a8c50702a3074c0a8c76b02a31acc0a8cb1d029b20e442b414b801a052e001814b8746052e110814b83c2052e0bb814b888e052e599814b88d6052e055814b9662052e41c814b8d66052e37a814b8042052e037814b8d3a052e49a814b963e052e098814b978203da074c22101d30784074c157014900a60748029966200a659c802980522c7a0a4c3e7029311ac4224029964600a65978029829200a608c80298ace00a659d802994d200a62b68029966600a60148b2882932c8c0a4c14902970f9c0a5ca69109103e607c8b28829300340a4c04b02932c9c0a4cb33029304640a4c02902932ca40a4c1bf029308840a4c3a3029304340a4c459029323f40a4c8f5029312ac0a4cb3d02932c940a4c131029302e40a4c46b028f000c0a3c6b1028f014c0b14029801a00a6591802983ea))) (q (q (ReplayFast.packedGroup 6 0x10600c8041834a010607880418c0a01061808041928601064818041963a0106534804187ce010659c804189a201061bc8041802e010635780418082011e4ac804789ca011e13e8047964a011e07980478826011e40d80479012011e3c08047967a011e09580478092011e3a28047857e011e5988047941a011e43780478266011e0f98047892a011e21580478a82011e3958047895a011e3f08047827e011e38780478df6011e02b80ec80832ce4020cb2500832024020c561167900ae01580418ace2ce2015c02b167100fe0bb803f80a20412015c00d00572ccc015c01700571abc015c007005703cc015c6fd0057206c015c02b007f2e0c01fcb25007f173c01fc809007f203401fcb3d007f2c9c01fc041007f045401fc035007f011c01fc467007f013401fc461007f00fc0be404d80960136028804d80ce01361bc804d80de0136272804d914a0742023c00d008f071c023c0eb0a65010600680418006010659380419012010659e80418b9e010626880418d5e010625680418f62010624d8041810e0106328804180b601062558041965e01060258041807a01060be8041807e01063ee804188ce010624180418b1e010624380418082011e0608b30807b0de401ec3db007b1eb421f402b805600f63fd8b2480571344015cb27005700ac01ec08d007b023c01ec461007b13a401ec07706c900ae006802b8d5e00ae01e802b806a00ae092802b825600ae3ab802b963a00ae592802b8056011e3d885c0807b003401ecb27007b1abc01ec03d008f00fc023c467008f1104023c1c7008f00ac023c06f008f012c023c06700a100f6021803d82fe00f6025803d80a200f6491803d80de019a015c4d1005705ec015c177005700d4015c12d005712b4015c087007d005e006801783ca005e0f08412800f0034003c017000f011c003cb23000f001c015c37900570784015cb3900570884015c569005700ac01ec281007b2c7401ec3db007b00e401ec0c3007b03f403c40078006001e0068007800e00f6597803d808e00f603e803d8ad600f6038803d86f200f60f0803d818a00f601e804d87ce0136293804d91ba0136346804d96660136037804d81120136598804d906a013637b804d892601360668b1c807b003401ec0c5007b001c01ec56b007b078401ec157007b00f4026c04d00cb1044032c0eb00cb21440e3404d801a013606a8b32807b031401ec007007b2cbc01ec047007b078401ec039007b00c401ec053007b066c01ec06500b5001e0238007965e001e2b5800780fa001e1bc8007875e001e05580079666001e003803d874600f6414803d824600f6236803d939200f620e803d81b600f6165871e800f2cbc003c047000f001c01ec1c100b5001e0018007807a001e5938007802e001e003804d82ae0136235804d9662013623a804d88ce0136023804d965e01362b5804d80fa01360f0804d963e013602d804d91fa013608f804d822e0136032804d86c601360658068807b000c01ec00d007b11ac01ecb31007b11d401ecb2f007b011c01ec66b007b198c01ec4cd163d001e0018007801a001e23580079662001e23a8007965e001e0238007800e00f63bc805a800f000c003c00d000f1184003c017000f011c003c379000f2cbc003c56b000f2ce4003c07d000f0f9c003c4db000f1d5c003c41d000f00f4003c1a5000f11ac003cb31000f11d4003c0ab000f0ebc003c071000f001c026c04d0133181404cc1c100b50136593804d84be0136599804d820e013608e804d8e7a0132044c09d001901f61108b3880e3000c038c00d00e301f4038c82700e30ab4038cb2300e3011c038c37900e30784038c05b00e32c7c038cb3900e30704038c8fd00e30404038c0710113051c044c05301130f9c044c5270113112c044c4db01132374044c6ef01131a4c044c4ad01131104044cb27011319bc48b407d904a01f6023807d86f201f600b807d83c201f6233807d88c201f6236807d888e01f659c807d88de01f6110807d883a01f601f807d82ae05fa03cc0c500cf000c033c4ab00cf0704033c16300cf066c34640658006019a023c003008f0034023cb33008f005c023c1e1008f2c7c023c0c5008f011c032c07900cb055c032c01900cb2c94032cb3900cb1c0c032c64b00cb1944032c82100cb019403ec62f00fb187c03ecb1d00fb1a3403ec17300fb2cc403ec46b00fb028403ec07d011101e60018079801a01e659c80798ad201e600b8079818a01e658f8079808e01e61f380798c9601e602580798ca201e60f08079964a01e63178079835e01e6037807980ca01e604a8079825601e609680798f6601e60938079966201e658e8079965e01e6593807988d601e62fa8079888a01e63ce8079839601e6448817a80cb0034032c11100cb01bc032c0e100cb012c032cb3300cb034c032c17700cb0084032c0d100cb123c032c75d00cb17ac032c5a100cb17bc032c12901fd011e1108b38802f005c023c77d166500f61bc803d87ce00f623b84e0802f031400bc017106900c600180318d1a00c602986b0802f209400bcb23002f2ce400bc003002f003400bcb33002f019400bcb31002f011c00bc0170063111c018c1e100630884018c569006300f4018c07900631bbc018cb2700632114018cb1f00632374018c0190063149c018cae90063) (ReplayFast.packedGroup 6 0x6008800180fe00067688001966200061bc8001a002000600b80018b56000640480018ff6000659e800187be000659380019c22000633a8001806e00065978001887e0006222800192b20006272800184fa00066f380019c8e00060798001903600066be80019a96000601e8001800a00064a98001886a00066e780019956000600f8001919600060138001801a00067ba80018846000659780018b460006000801d803a00be151818a803f000c00fc00d003f004c00fc1a5003f1abc00fc02b003f2cec00fc011003f01fc00fcb31003f005c00fc8f3003f037c00fc0f1003f21cc00fc1c7003f0ebc00fc7e3003f07cc00fc42b003f1644395401d804e0076006801d9d3a007600f801d8c3a0076312801d803a00be6ef802f8c2e00be316802f8e9a00be347802f965e00be197802f884600be7ba802f800200be040802f805e00ee1c9803b9d6e00ee75a803b82b200ee022803b809e00ee1db803b880600ee185803b877600ee0d58b3e806f003401bc02b006f2cec01bc013006f202401bcb3d006f002c01bc02d006f2ce401bc6af006f004401bc379006f005c01bc0370077125c01dc7ad0077003401dc003007723d401dcbc100772cec01dc07f00772cc401dc0cf0077016c01dc0670077017401dc06f0077046c01dc469038d002e006800b8006002e013800b8056002e59d800b8026002e534800b8012002e02f800b8d5e002e008800b80fe002e598800b8612002e0ce800b812e002e046800b805a002e7f6800b9672002e0d2800b9da2002e1bc800ba002002e237800b9c22002e592800b8b56002e404800b967a002e1ef800b8cca002e33a800b9bce002e599800b808e002e6a5800b85ca002e6e7800b80ea002e468800b9ae2002e00f800b9bbe002e126800b8c3a002e30b800b8c5a002e005803b9f8e00ee33e803b807601364ac804d888a0136597804d9d36013647a804d920601363ea804d81760136067804d9eea0136211804d8d0e013632a804d9afa0136348804d92a2013618b804d9a7a01366ed804d9aa60136308804d9ada0136315804d91f2013613a804d9bae0136749804d8b720136756804d8c4e0136763804d84e2128a01dc0270077003401dce110077007c01dc61d0077002c01dc27d0077391c01dc0f3007732ac01dc74d007735f401dc0b300770c5c01dc8f90077376c01dcdd70077184401dc5b9007718ac01dc627007722d401dc8ef007700ec026ce95009b02b4026c653009b1094026c2a9009b024c026c909009b095c026c0bb009b23cc026c8f5009b06e4026c85b009b3dd4026ce9d009b3d9434b4047801a011e00880478dd6011e01580479676011e00980479672011e534804787ce011e1bc80478d5e011e3be80479036011e1c2804784420ca2016cb39005b1584016cb3d005b20245924013801a004e01580139676004e00c8b328023004c008c00d002300b4008cb3900231abc008c011008f1bf4023c379008f00ac023cb3b008f0f9c023c1a5008f0104023c8f5008f2cbc023c56d050101060018041964e01063de804195be006a016c00d005b2ce4016c6af005b00ac016cb3b005b2c74016c011005b20d4016c015005b1bf4016c379005b004c016cb33005b2044016c493005b0324016c18d005b0884016c757005b15b44ac4013801a004e01580139676004e00c8b3280232c74008c01100272cbc009c013166500560018015801a0056037801580da01ea009c00d0027000c009c02b00272cec009c01700271abc009cb250027016c009c7b100270174009c44b00271a4c009c0d70bc900460088013964e004e3fd8b2480230034008c003002300ac008cb3b00232ccc008c01900230f9c008cb1d00233fb4008cb3900230de4008d0010023005c008c6af00233f1c008c04100233dd4008c0470023391c008c0f30023104c008c81b00231dcc008c7810023352c008c12b00230124008c4450023373c008c74500232c94008c80900231fec008cb3d00230f7c008c561002310fc008c675002300dc008c47700230044009c2bf00270a9c009c05b00270fb4009c05d023500460068011800600460138011884600466558011964a00462d5801185f600464a880119c2200466f38011963a00460248011825600466be80118b46004601580119676004600c801194d200460d2801186f2004600b80118d5e004659880119d9e004623a8011941a00464a68011821e00463f4801183e6004603780118a82004602d80118956004674e8011802a00461578011881a0046016801180260046179801180b2004619a80118022013602a804d8cfa0136072804d8f16013638486c080230034008c02700232c74008c2930023095c008c677002332e4008c0bb00230374008c011009b02fc026c1bb009b2cfc026ce83009b050c026cd35016100560068015804e00562d180159afa005600e80159bbe005630b80158c5a00563a680158b16005618f80158c4a005617d801592a200562c380159ae2005618b80159bb6005630880158c56005645a80159d2a00563298015963a0056095801586c600564a98015886a00560e680158cfa0056063801580aa005600a824a808f0034023c02b008f2cec023c019008f0f9c023cb39008f15b41404041967201062228041801a010647980418056010659d80419666)) (q (ReplayFast.packedGroup 6 0x2c7c014c4ab00532cbc014ce9b0053187c014c8fd005301ac014c3e100e5008e003802381f2008e1d180238ad2008e0f080238442008e0148023801e128200fc007003f03e400fc3a3003f15a400fc43b003f078400fc221003f00fc00fc00f11b90076006801d80de00762fe81d0802f15a400bc01d002f2cc400bc46b002f149c00bc221002f001c00bc121002f0ab400bc1e1002f03e400bc3a3002f10ec00bc023002f005c00fc01f0057066c015c22500570084015c12b00572c7c015c64b00572c74015c04b005713cc015c5bf005702dc015cb2f00570ddc17a4023801a008e11080238876008e2b48023800e008e07c802383c2008e07a8023803a008e598802388d6008e2938023874a008e0908023855a008e1d18023926e008e0ef802383b2008e27a802387ae008e112802388ee008e44d80238042008e44e802386f2008e58f80238256008e1648b2e802f03e400bc3a3002d00860e98021839e00860368090803b003400ec221003b001c00ec569003b048400ec2ad003b078400ec0f9003b0e8c00ec949003b24d400bcb25002f2c7c00bc541002f10ec00bc08f002f022c00bc85f002f12ac00bc04b002f051400bc71b002f04f40214011800e0046110801183c2004607a801183d60046008801783e60f5a009c00d0027000c009c013002f0d9c00bc007002f03e400bc3a3002f088400bc569002f078400bc017003b03d400ecb3d003b0074010c021004711ac011c46700471184011cb310047008c015c40700570f8c015c02b005f21ac0e8402b86c62372011c00300472c94011c56900470884011cac10047227c011c9230047136c011c37910bd008600e8021800e00860f0802186ce008607c8021874600862b48021838e00860848532803b15a400ec01d0043038c0ab401d80060076006801d8256007658e801d800e007607c801d87460076445868c802f000c00bc1e1002f001c00bc0f9002f0e8c00bcb27002f004c00bc7bd002f2c9400bcb1f002f18bc00bc1351201004e001801386ce004e1108013800e004e2b4801381f2004e1d18013802e004e00f80138026007644c801d80460076570801d8d1a007634d801d82ae007600e8021801a00862b480218bfa0086598802188d600861cc8532803b003400ec1e1003b030c00ecb1d003b01bc00ec3a3003b0074010cb3100432254010c05100430434010c0210057034c015c7270bdd008e0018023801a008e2b4802386ce008e00f80238026008e00b802382ea008e0c48023800e008e07c80238746008e3cd80238206008e203802388ce008e59880238226008e5998023804600ae075802b819600ae591802b963e00ae0f0802b800e00ae07c802b874600ae110802b805600be23f802f805a00be223802f888a00be597802f916e00be41b802f8d4600be025802f8b920082016c051030500ae58e802b8ad200ae00f802b84c200ae003802b81f200ae110802b887600ae016802b8d3600ae3d5802b856200ae597802b809200ae12a802a805b15a4016c3e3106500ae2b4802b844200ae019802b871a08f2011c00300472cc4011c007004703e4011c3a30ee9007e006801f82ea007e0c4801f874a007e4a5801f82e6029a009c3e70027007c009c0230027004c58e4023803e008e011802b8eb200e2011c12b0047007c011c06f00470f9c011c01700471a6c011c48300470784011c22100470074011cb3100471eac011c2b100472cbc011c44500470124011c183004711fc011c0b700470ddc206401f8006007e003801f81f2007e1d1868c803b11ac15a40178006005e003801781f2005e1d180178336005e3468017830a005e0c48017963e005e2668017965e005e1bc80178ad2005e14080179646005e22280178442005e0d2801783c2005e03780178026005e58e80178256005e024801780460e9a009c00d0027222c009c00d00270784009c1570179004659280118a822c7a000c0011645002e5918001801a000600580018002004635780118022004e22580138ca2004e3d88b2480230034008c003002300ac008cb3b00230044009ca6b00270004009c01700271abc009c65100272c94009c85f00270174009c7e900271a4c009c053002707cc0774011801a004601580119676004600c8b3280170034005c02b00172cec005c00b00230064599400b8016004600680119672004635780118ada1bf2005c00d00172ce4005c4ef00170034005c6af0017002c008c0010023005c008c95900232ce4008c00f00230ddc008c64b00232cbc008c04b00231ecc0bb400b801a002e015800b9676002e59c800b8d5e002e000800b9666002e222800b965e002e41a800b8efa002e277800b81a2002e00b800b88a6002e58e800b80a2002e00a800b82560082002c00d000b29ac00540018006000600680018056000659d8001802e000635780018022000603f8001966200060098001834a000659c80018002001641a800581a20016002801d888a007621d801d88820076597801d91ea002e020800b86c6002e2d3800b8f5a002e01a800b8bd2118a002c00d000b1abc002c013000b0004002c6fd000b2ce4002c379000b13bc002c56d12b100065928001800600060068001966600060058001805a000601580019676000600980019fda000659c800194d200061f380018d5e) (q (ReplayFast.packedGroup 6 0x784002c221000b0064002cbc1000b0a54002c459000b0e8c002cb3d000b02e40984003800600162b68005966600160038005967600160f08005844200161f38005963e00160058005852a001614e8005874600161568005964a00160048005825600160968005963a0016591800580fe001659880058a6e001659780058f5e0016008800586f2001647a8005941e001646e80048013000c004c00d00130884004c00700132ccc004c56d00130024007c00f00270784009cb3b00272c7c009c00b00270a74009cb2500271164009c2ad00270a54009c3a300270f9c009c013002b005c00acb2f002b006c00ac379002b23d400ac8fd002b230c00ac4db002b237400ac2ff002b110400ac77f002b0d8c00ac89f002b074c00acb31002b01bc00ac015003b178c00ec937003b2b7c00ec249003b02d42bd401b963e006e3d7801b8c96006e58e801b8096006e2e4801b802a006e0bb801b814a006e0e9801b88820d8a00bc221002f15b400bc445002f0ddc4ac40138442004e2b6801387ce004e0098017965e2072009c3af00270784009c2210027001c009cb1f0027002c009c29d00272c94009c29500270e8c009cb2300230034008cb1f00232cec008ca6b0023016c008c05d00231504008c63d0a45003e59d800f94d22c8a004cb1f00132c8c004c00700132cec004cb2700130f9c004c56d001329ac004c53700132cbc004c009001f2c94007c05b001f0034007c003001f2cec007c05d001f18bc3de4009801a00262b68009844200261d1800983c200263578009852e0026156800987ce002600380099676002629b8009965e00265358009964e002659280098f1200264808009806a00262eb8009804a00262a0800988f6002633f80098a62002610c80098e2a002623b80098fca00263ef80098012003e220800f827a003e31f8084800f000c003c007001f03e4007c3a3001f0784007c011001f11d4007c013001f0f9c007c00f002f006c00bc49d002d006e006801b963e006e008801b801e006e49a801b9292006e003801b81f2006e1d1801b965e006e00d801d9782007642f8b248037003400dc93500372c7c00dc1311649003e001800f801a003e009800f8906003e1f3800f800e003e07c800f8746003e008800f801e006e0f0801b8d1a006e037801b8112006e2fe801b88c2006e487801b964e006e45e8b248027000c009c00d0027001c009c0f900270e8c009c0110027003c009c221002715a4009c12100270ab4009c1e10027006c009c68d002701bc009c09500270224009c5fd00270074009c013003f119c00fc461003f0a3c00fc90f003f064400fcb23003f2c9c00fc6d5003f1e24592401b801a006e008801b963e006e003801b81f2006e1d1801b9292006e49a801b8036007e597801f80c22c9200dc5690037088440e4011964600460068011966200462358011801e0046003801181f200461d18011844200462b480118022006e00f801b8bc6006e009801b964a006e006801b83c2006e235801b8bc6006e00d80219092008653580308037212400dc0070037048400dc2ad0037078400dc01b00432cbc40e401b8006006e58f801b88d6006e02d801b8732006e317801b8a66006e00d802189e2008611280218f5a074a00fc00d003f2c7c00fc007003f03e400fc3a3003f15a400fc3a5003f104400fc537003f2cbc00fcb25003f017402d4011966200462358011803e004601080118906004600780118ad200460f0801180222c92010c00d00432c7c010c007004303e4010c3a300430784010cb2500430174010c1350071007e1f3801f9662007e235801f800e007e07c801f8746007e0f08030802f003400bc039002f03f40414011909200461f3801187b6004645e801191020082007c011001f10ec007c221001f15a4007c00f002f0de426d400f8442003e008800f8876003e003800f81f2003e1d1800f8ad2003e0f0800f801e005e0958017963a005e0518017907e139a007c43b001f003c00bc0af0059003e21d800f89ce003e028800f801e0292008c1e10023001c008c0f900230e8c008c3e70023004400bcb1d002f007c00bcb27002f005c011c00300470034011c68d0047055c061401f9646007e592801f8f120452008cb230023004400fcb27003f2c9400fc78902290046001801183c200460038011802e0046095801187ce004607c801187460046008801f803e008e5988023803a1a32008c0070023005c008c12b00230f9c008c43b002303e4008c3a30023007c008c011004711dc011401f83c2007e23580308023000c008c00d00230884008c007002315a4008c12100230784008c12b0023005c008c43b00230ab4008c0f900230e8c008cb310023008c008c0af0023060c008c04b00230124008c05100232c7c008c4ab00232cbc008c8fd0023004400fc695003f1ed400fc00d003f06dc00fcd7d003f088400fc007003f15a400fc121003f089c00fce11003f088c00fccb9003f373c00fc1e1003f379c00fcb25003f03d400fc5a3003f030c00fcb1d003f007c013c521004f400c013c02700532cf4014c007005303e4014c3a300533924014c08b0053023c014c25b005310ec014c1e100530884014cfed00530d04014c023005302bc014c0a90053060c014c17f00533a04014c04b00530124014c0510053) (ReplayFast.packedGroup 3 0x80039652000e0018b388003000458f4003800600160028007964e001e45e8b24800b0034002c221000b0784002c007000b2cec002cb33000b15b4002c003000b2c94002c00500132cbc004c37700131114004c15700132c7c004c01900130a54004c82d00130e8c004cb3100130afc004cb1d00132084004c64b00130364004c06700130d1c0314005801a0016002800980060026003800982ae00262b680099666002659d800983c200261108009963e002600c8009852a002635880098746002600d8009826a00261d7800980ba1b22002cb1f000b0034002c003000b001c002c56d000b2ccc002cb3b000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10100000000000000110000000010000000010002000000001050220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10100000000000000110000000010000000010002000000001050220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10100000000000000110000000010000000010002000000001050220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 54, 60, 97, 112, 148, 184, 188, 248, 256] 0x10100000000000000110000000010000000010002000000001050220001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
