import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 112163609419970) (lf 8781695141208057757862)) (node (node (lf 117110136348821) (lf 1884262) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 7315497029) (lf 1135037413930401964)) (node (lf 2214830101) (lf 31339638497305) (lf 120960776315028) (lf 2023603)) (node (lf 95119098552483) (lf 69823216705591) (lf 139103053766861) (lf 3326223))) (node (node (node (lf 13423149193) (lf 102266661453876) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 15503777987) (lf 132506789159081)) (node (lf 10671546515) (lf 12282405043) (lf 7449747535) (lf 110620845065368920025317422)) (node (lf 1302559) (lf 34638710399027) (lf 729173) (lf 141304224522429)) (node (lf 56628540203047) (lf 105015911309471) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 8560262142083443769540) (lf 495454789460115498)) (node (lf 88520954929289) (lf 270245118056103956) (lf 8781650092566125297862) (lf 140203773452463)) (node (lf 14966579351) (lf 846779546229620890) (lf 423388948615282714) (lf 1153061708850118878)) (node (lf 1035927981531660455) (lf 17248493729) (lf 1859683) (lf 3227973))) (node (node (node (lf 46732801122323) (lf 128656283091016) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 129207314784459) (lf 68726792478765)) (node (lf 102814874558611) (lf 101717107957911) (lf 5704933443) (lf 141303419347177)) (node (lf 3422871587) (lf 103916399665325) (lf 8389369947) (lf 3293443)) (node (lf 128104984289445) (lf 13624713411) (lf 495453140528414758) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 1630279) (lf 1908841)) (node (node (lf 954862087519248530) (lf 2080894) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080961229026328744) (lf 14832738507) (lf 69826572574827)) (node (lf 6241624093) (lf 12416639157) (lf 16577716441) (lf 2089207)) (node (lf 94569275629730) (lf 69823216672799) (lf 1135028616763703500) (lf 3277077))) (node (node (node (lf 1679517) (lf 126455917625396) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 3837319128084159971396) (lf 131957033337000)) (node (lf 1253401) (lf 12550856883) (lf 7449731143) (lf 132507192090799)) (node (lf 4228112411) (lf 279256166205636634) (lf 729161) (lf 1153060608667254972)) (node (lf 100616656707747) (lf 140200551833775) (lf 140202699612367) (lf 3162411))) (node (node (node (lf 5570256915) (lf 116560715481146) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 8560262142083443769480) (lf 131407411962059)) (node (lf 7969822190145161576596) (lf 103916265447573) (lf 7583965263) (lf 9372026984762365821102)) (node (lf 2214846489) (lf 33539064504349) (lf 122610379350171) (lf 1148553160883421374)) (node (lf 2066251531580122365960) (lf 1153025970829459616) (lf 7181459523) (lf 3342663))) (node (node (node (lf 46732801187861) (lf 119860995244116) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 129207314768067) (lf 13429788193594314162220)) (node (lf 120407194820755) (lf 105015642742935) (lf 12470404363979179180050) (lf 141303419314353)) (node (lf 12013838499) (lf 139100906021021) (lf 68725718605901) (lf 3227913)) (node (lf 128104984289417) (lf 1017924579749298371) (lf 128108608643271) (lf 3252619)))) (node (node (node (node (lf 1122313) (lf 119858042454056) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 1468229558850871362) (lf 7047274537)) (node (node (lf 1252017190694215698) (lf 139653412798566) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3557187619) (lf 15906513101) (lf 69826572574799)) (node (lf 14832345243) (lf 12416639129) (lf 14966907031) (lf 2023607)) (node (lf 1368103) (lf 12819325087) (lf 1135028616360984732) (lf 3162395))) (node (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (lf 15906218155) (lf 128106595147973) (lf 59930565173323)) (node (lf 3246879176145877778452) (lf 12550824083) (lf 14966989007) (lf 140203907735759)) (node (lf 10805829787) (lf 105016045559963) (lf 14564368585) (lf 8523726942)) (node (lf 127005875314855) (lf 12819341489) (lf 1144036915530023070) (lf 3178801))) (node (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 58829979607107) (lf 1071986469458690218)) (node (lf 1269787) (lf 828761849185206420) (lf 12396716465226540220488) (lf 62129856946257)) (node (lf 10805829785) (lf 68723570810925) (lf 999920078253801626) (lf 17249050865)) (node (lf 3837174995301750308872) (lf 1597507) (lf 15504007363) (lf 3178833))) (node (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 1369155862660497452) (lf 1679437) (lf 139104127639757)) (node (lf 981871590655615122) (lf 9076626847213796245654) (lf 414379549934632980) (lf 9445818464107209818288)) (node (lf 15235080355) (lf 16980091053) (lf 6241820701) (lf 3260685)) (node (lf 8560118005452542083208) (lf 46734412161093) (lf 131407277777063) (lf 100065759117336)))) (node (node (node (node (lf 145140367032329) (lf 131952670539816) (lf 145140367032329) (lf 145140367032329)) (lf 3020251173) (lf 127007486189767) (lf 7047028777)) (node (node (lf 10268893331) (lf 138554572243056) (lf 10268893331) (lf 10268893331)) (lf 3691405331) (lf 8707854109071898132676) (lf 69826438324303)) (node (lf 12684861589) (lf 101716973658265) (lf 135254427353238) (lf 8389492796)) (node (lf 56628003282983) (lf 17114325175) (lf 6376087583) (lf 3178785))) (node (node (node (lf 1695919) (lf 119858981978166) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 128107132035269) (lf 495455339820105802)) (node (lf 88520954929301) (lf 33538661720085) (lf 16040714443) (lf 131407411994799)) (node (lf 10671579287) (lf 105015911211163) (lf 119311240331416) (lf 141304358953199)) (node (lf 127005875364007) (lf 17248542881) (lf 51683221241888) (lf 3178813))) (node (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 120410416455883) (lf 1941613)) (node (lf 10404224882845128286226) (lf 34638307680295) (lf 132505178579145) (lf 508966138500743216)) (node (lf 2617548835) (lf 12685107381) (lf 122060489179290) (lf 3195139)) (node (lf 128104447402149) (lf 5033746499) (lf 1053968771877191842) (lf 3318163))) (node (node (node (lf 117110136283283) (lf 126458467762266) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 5436448837) (lf 1135039063399416012)) (node (lf 2214830107) (lf 31339772813337) (lf 121510599237781) (lf 811059)) (node (lf 1351717) (lf 9298010295745849426076) (lf 68725718556701) (lf 3211535)) (node (lf 10994520702001000833058) (lf 117111478853827) (lf 135805726941351) (lf 119856968712216))))) (node (node (node (node (node (lf 548883) (lf 138548666662936) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 116561655931074) (lf 9076843046387410583718)) (node (node (lf 810733705035423890) (lf 1917034) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030833321) (lf 7315628109) (lf 1135039063399170220)) (node (lf 4093911069) (lf 3825639465) (lf 118761551593620) (lf 1859763)) (node (lf 99517145063587) (lf 69823216705583) (lf 139103053766813) (lf 3178773))) (node (node (node (lf 630813) (lf 109963242962996) (lf 630813) (lf 630813)) (lf 7315267629) (lf 15503843527) (lf 131957033582792)) (node (lf 12282159251) (lf 12550840499) (lf 6375989323) (lf 132507192090855)) (node (lf 4228128799) (lf 34638710399019) (lf 5973385241) (lf 140754468831452)) (node (lf 10846928735012546469922) (lf 140200551866551) (lf 14967070927) (lf 3309861))) (node (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 7969930299079227113608) (lf 131407546245323)) (node (lf 88520954912905) (lf 101716973740197) (lf 1712209) (lf 9372026984762366017742)) (node (lf 14966841503) (lf 855786745484361882) (lf 423388948615217178) (lf 1153061708850118846)) (node (lf 1035927981531652258) (lf 17248428193) (lf 7181492323) (lf 3342661))) (node (node (node (lf 29139004497941) (lf 131954818023496) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 120410416439491) (lf 68727060930637)) (node (lf 120407060603027) (lf 105015777091751) (lf 5704933395) (lf 132507057856689)) (node (lf 6644129827) (lf 103916399665309) (lf 6241869853) (lf 3326211)) (node (lf 128105521160357) (lf 15235326147) (lf 468430992672604198) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 56629748359235) (lf 7584161895)) (node (node (lf 1237015) (lf 128658296356966) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 15906480331) (lf 69826572574823)) (node (lf 10805813403) (lf 101717107974313) (lf 16577667271) (lf 17114783927)) (node (lf 98967322140834) (lf 11732412989545260630046) (lf 995415378645057692) (lf 3211543))) (node (node (node (lf 1679533) (lf 128654940913716) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 3837319128084159971336) (lf 1925227)) (node (lf 18143619768341) (lf 12282388643) (lf 7449862223) (lf 140203907735783)) (node (lf 4228112407) (lf 270248416591036442) (lf 5973286937) (lf 139104060407996)) (node (lf 127004935774371) (lf 140200551833759) (lf 140202699612319) (lf 3195179))) (node (node (node (lf 10134659219) (lf 119859250413626) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 8560262142083443753096) (lf 131407411765419)) (node (lf 7969822186296669536392) (lf 101716973625493) (lf 5436448841) (lf 9372026984762097385646)) (node (lf 2214830105) (lf 68723570860085) (lf 121510733373595) (lf 141304359002353)) (node (lf 3837174995301750325284) (lf 1153025970829394080) (lf 7181459491) (lf 3162443))) (node (node (node (lf 10182836931263069331474) (lf 1736788) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 62125695688745) (lf 981897982156300482) (lf 139104396091627)) (node (lf 120409073901723) (lf 7010591510958326464662) (lf 1744981) (lf 9445818464107210014928)) (node (lf 15235063971) (lf 12685058221) (lf 68725718605853) (lf 3178765)) (node (lf 6789194545579406164104) (lf 1613893) (lf 128108608643239) (lf 3187075)))) (node (node (node (node (lf 40134926082057) (lf 1376296) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204834) (lf 13490512067) (lf 7584161865)) (node (node (lf 1252030385236402194) (lf 131957099724906) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3557187603) (lf 14832738501) (lf 69826572574767)) (node (lf 10805813397) (lf 101717107875993) (lf 135254830153926) (lf 2072701)) (node (lf 30239321546787) (lf 17114325179) (lf 1826911) (lf 3195163))) (node (node (node (lf 148439304618014) (lf 102266795671606) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 128107668906183) (lf 59930565173291)) (node (lf 3246879172297385738248) (lf 6863008549520194945170) (lf 16040730831) (lf 140203907735727)) (node (lf 10805829783) (lf 103916399648923) (lf 14564368537) (lf 8523726910)) (node (lf 100617059360931) (lf 17248542909) (lf 6376104017) (lf 3211569))) (node (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (lf 50031738724379) (lf 846776247694688404) (lf 114912858317001) (lf 508967238281003088)) (node (lf 10805813401) (lf 68723570810909) (lf 122060556427418) (lf 141304291885296)) (node (lf 97318121824421) (lf 4765294659) (lf 15504007331) (lf 3342673))) (node (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 1369155862660481064) (lf 5167996997) (lf 139104127639725)) (node (lf 981886983952629915) (lf 9076653869361651826838) (lf 396363501956268052) (lf 9445818464106941382832)) (node (lf 12013887651) (lf 16980091037) (lf 8389369933) (lf 3293453)) (node (lf 8560118009301034123400) (lf 1459208065542299714) (lf 135805324288167) (lf 102264782405656)))) (node (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 15503794375) (lf 132506789404873)) (node (node (lf 100615985504407) (lf 139654083887216) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 1695823) (lf 69826438324271)) (node (lf 14832345237) (lf 12416524441) (lf 135254830006422) (lf 8389361724)) (node (lf 56628540153895) (lf 17114325167) (lf 8523604047) (lf 3211553))) (node (node (node (lf 13825851550) (lf 1490998) (lf 13825851550) (lf 13825851550)) (lf 15906349229) (lf 128107668906181) (lf 495455339820105770)) (node (lf 84122774184073) (lf 270246767524986916) (lf 14966972615) (lf 140203773485263)) (node (lf 12819095707) (lf 855787295844221098) (lf 1794139) (lf 141304358887647)) (node (lf 819750800968704162) (lf 17248526521) (lf 51683221176352) (lf 3277117))) (node (node (node (lf 29138736029715) (lf 119860189937736) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 129206509478091) (lf 68727060930667)) (node (lf 10404368998033204142098) (lf 279253966913945638) (lf 114912791199944) (lf 141303419363565)) (node (lf 2885984291) (lf 12685107373) (lf 1810525) (lf 3219847)) (node (lf 128104984289447) (lf 5570617411) (lf 1892455) (lf 3195235))) (node (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 11879702697) (lf 6241787981) (lf 1135039063399415980)) (node (lf 1946378261) (lf 3825655861) (lf 119311307415701) (lf 679987)) (node (lf 29139809902627) (lf 1564735) (lf 121510733455565) (lf 3244303)) (node (lf 10994736874783114616866) (lf 117111747289283) (lf 131407143297191) (lf 1245208))))) (node (node (node (node (node (lf 548899) (lf 139648178307096) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 116561924366530) (lf 9076870068535266164902)) (node (node (lf 954848893111279762) (lf 1966192) (lf 954848893111279762) (lf 954848893111279762)) (lf 16174686381) (lf 14027432139) (lf 1957999)) (node (lf 4093878293) (lf 3825639449) (lf 120960574849172) (lf 16510632114)) (node (lf 99517413499043) (lf 69823216705567) (lf 139103053717709) (lf 3195157))) (node (node (node (lf 147339658756124) (lf 119858847760436) (lf 147339658756124) (lf 147339658756124)) (lf 4094009381) (lf 1035941177416278210) (lf 131957033582760)) (node (lf 12282224791) (lf 12148170915) (lf 7449731147) (lf 140203907735787)) (node (lf 6375612447) (lf 33539064487963) (lf 5973385289) (lf 140754468831420)) (node (lf 10847144907794660253730) (lf 140200551866543) (lf 17114587355) (lf 3227943))) (node (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 8560226109437932765320) (lf 130307900334251)) (node (lf 119307817394325) (lf 103915996995749) (lf 5436465229) (lf 9372026984762366017710)) (node (lf 8191210140627843104918) (lf 1548349) (lf 414381199000682522) (lf 1153061708849987774)) (node (lf 1384489) (lf 855787295642878112) (lf 6913024067) (lf 3211591))) (node (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 129206509461699) (lf 68727060930605)) (node (lf 120409073885339) (lf 101717107859607) (lf 6107586627) (lf 141303419347153)) (node (lf 11208532131) (lf 139100906021045) (lf 51133398294605) (lf 3350935)) (node (lf 128104447385737) (lf 13624729795) (lf 495453140528185382) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 56630151028807) (lf 62129454243913)) (node (node (lf 30238247673875) (lf 131956831289446) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 14027432133) (lf 62129856897103)) (node (lf 10537361557) (lf 101717107974297) (lf 14564253847) (lf 2023655)) (node (lf 98967590576290) (lf 12819325111) (lf 1135028616763703452) (lf 3227927))) (node (node (node (lf 13691617436) (lf 131953475846196) (lf 13691617436) (lf 13691617436)) (lf 11611234469) (lf 3837319128084159954952) (lf 61030211084363)) (node (lf 18143619768329) (lf 12282388627) (lf 14027448523) (lf 132507192058063)) (node (lf 6375596055) (lf 279255615845777434) (lf 729113) (lf 2089087)) (node (lf 100617059377319) (lf 9371806279240076607646) (lf 17114587343) (lf 3244331))) (node (node (node (lf 10403094675) (lf 1523770) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 1663051) (lf 129207851638955)) (node (lf 7969822190145161576584) (lf 846777897163571364) (lf 7583965261) (lf 9372022478413690945710)) (node (lf 1297054836638056472) (lf 68723570860077) (lf 122610245001371) (lf 17249067261)) (node (lf 3837174991453258285064) (lf 1153025970560958624) (lf 13060772241828601151522) (lf 3195211))) (node (node (node (lf 10182981046451145187346) (lf 126458065109076) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 1053955576194228418) (lf 132507057873101)) (node (lf 120409073868947) (lf 9076653869361651925158) (lf 51132995624981) (lf 9445818464107210014896)) (node (lf 11476983971) (lf 12685058205) (lf 6241820749) (lf 3195149)) (node (lf 8560118009301034123428) (lf 46734143692867) (lf 135805726957799) (lf 3219847)))) (node (node (node (node (lf 145138219417609) (lf 126455112319016) (lf 145138219417609) (lf 145138219417609)) (lf 1053944579064422562) (lf 127007083520195) (lf 7584161833)) (node (node (lf 87421443301523) (lf 138554169589866) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 15906480325) (lf 69826438324327)) (node (lf 12684894365) (lf 12416622761) (lf 122060287819926) (lf 68726792364093)) (node (lf 56627600613411) (lf 12819292335) (lf 6376087631) (lf 3244315))) (node (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 128106595147913) (lf 59930564976683)) (node (lf 3246879176145877778440) (lf 1482805) (lf 13893198023) (lf 140203773485287)) (node (lf 12819112095) (lf 103916399583387) (lf 14564270233) (lf 8523595838)) (node (lf 127005338427555) (lf 17248542905) (lf 6376103969) (lf 3309873))) (node (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 12175328513094859710530) (lf 1062978719843958954)) (node (lf 50031738740763) (lf 846777897163456660) (lf 132505178595533) (lf 508967238281003056)) (node (lf 88521290514584) (lf 11658617006051033448476) (lf 999920078253801626) (lf 3162371)) (node (lf 101716168335525) (lf 5033730115) (lf 15772442819) (lf 3195219))) (node (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 6241755211) (lf 139104396091597)) (node (lf 981886983952621714) (lf 9076653868811560468630) (lf 414379549934518292) (lf 9445818463007429755056)) (node (lf 15235113123) (lf 139100905971885) (lf 8389369885) (lf 3326221)) (node (lf 8560118009301034107016) (lf 1459212463857246274) (lf 128108608413863) (lf 109961363914776)))) (node (node (node (node (lf 11275534473) (lf 139649252048936) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 13893165251) (lf 132506789404841)) (node (node (lf 10671562903) (lf 139654889193596) (lf 10671562903) (lf 10671562903)) (lf 3959840787) (lf 5436465227) (lf 69826438291535)) (node (lf 14832607389) (lf 833265998702641304) (lf 1777753) (lf 68726725247036)) (node (lf 56628003266595) (lf 17114325151) (lf 8523603999) (lf 3277089))) (node (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 128106595131529) (lf 495455339819909162)) (node (lf 101715094462613) (lf 270246767524986900) (lf 16040714439) (lf 140203773485231)) (node (lf 14966579355) (lf 855787295844221082) (lf 51133398278171) (lf 141304358887615)) (node (lf 1035923583082487970) (lf 17248526513) (lf 51682952740896) (lf 3277119))) (node (node (node (lf 46730922074131) (lf 1638472) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 120410282221763) (lf 62129722712109)) (node (lf 102815008792731) (lf 279253966913945622) (lf 131955422773452) (lf 141303419363561)) (node (lf 6644080675) (lf 12685107357) (lf 6241869909) (lf 3227907)) (node (lf 128105521160359) (lf 5570650179) (lf 57731273482279) (lf 3309923))) (node (node (node (lf 117108525703317) (lf 138553095848026) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 7315529805) (lf 1080994218401956012)) (node (lf 4093878299) (lf 3825655849) (lf 121510330671253) (lf 6577340466)) (node (lf 29140078370853) (lf 34638576148527) (lf 139103053766869) (lf 3260687)) (node (lf 102816082665643) (lf 117111747322053) (lf 9076870068535266394310) (lf 126454038577176))))) (node (node (node (node (node (lf 141841429446674) (lf 98967321215016) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 116561924391109) (lf 9076870067985174806694)) (node (node (lf 954862087250813074) (lf 2064508) (lf 954862087250813074) (lf 954862087250813074)) (lf 16174686377) (lf 13758980293) (lf 62129856929895)) (node (lf 6241361941) (lf 3825541145) (lf 14967054535) (lf 17114783975)) (node (lf 99517413531813) (lf 69823216672815) (lf 139103053717661) (lf 3227925))) (node (node (node (lf 1417373) (lf 1474612) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 1646665) (lf 128108541313192)) (node (lf 819742003801809042) (lf 12148170899) (lf 6375989319) (lf 132507192090831)) (node (lf 2080595991) (lf 279256166205636650) (lf 5973385241) (lf 140754468700348)) (node (lf 96218610196643) (lf 140200551866527) (lf 14967070879) (lf 3309863))) (node (node (node (lf 5570224147) (lf 109963645616186) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 8560262138234951729288) (lf 130307900137643)) (node (lf 6789122479188201341064) (lf 99517816152213) (lf 5436465225) (lf 8855513644349823500462)) (node (lf 1318945) (lf 33539064504365) (lf 122610379350219) (lf 1153061708313116862)) (node (lf 26940786647049) (lf 1153025970829459632) (lf 6913024035) (lf 3227975))) (node (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 129207314800843) (lf 13429734148749316948012)) (node (lf 102815008776339) (lf 100617327796375) (lf 6107586579) (lf 141303419314385)) (node (lf 11476967587) (lf 139100906021037) (lf 68725718605909) (lf 3178761)) (node (lf 128105521225897) (lf 15235342531) (lf 495452590436827174) (lf 3309935)))) (node (node (node (node (lf 13020446866) (lf 116559507521576) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 1468216364308684866) (lf 7047274569)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 14832771277) (lf 62129856897071)) (node (lf 12684861595) (lf 12416639145) (lf 16577716423) (lf 16577781943)) (node (lf 98967590600869) (lf 12819325103) (lf 1135028616763637916) (lf 3277079))) (node (node (node (lf 385055) (lf 138550545711156) (lf 385055) (lf 385055)) (lf 12684992683) (lf 119310502125765) (lf 61030211084331)) (node (lf 48929945346057) (lf 12550824099) (lf 14027448519) (lf 132507192058031)) (node (lf 6375858207) (lf 105016045559987) (lf 5973286937) (lf 69826438225983)) (node (lf 127005338443943) (lf 12819341497) (lf 17114587295) (lf 3309867))) (node (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 7449468967) (lf 58829979623499) (lf 1071986469458690250)) (node (lf 7969822190145161560200) (lf 846777897163571348) (lf 7583965257) (lf 1974385)) (node (lf 10805829789) (lf 68723570860061) (lf 122060556427466) (lf 17249067249)) (node (lf 3837174995301750325256) (lf 1153024871049330848) (lf 15772475619) (lf 3342667))) (node (node (node (lf 86321931657363) (lf 128657088397396) (lf 86321931657363) (lf 86321931657363)) (lf 1369121227842879528) (lf 1053962173398221003) (lf 132507057873069)) (node (lf 837756402579759250) (lf 9076653869361651925142) (lf 414379549934633028) (lf 8892402629997261095088)) (node (lf 12013854883) (lf 16980091061) (lf 8389369941) (lf 3244301)) (node (lf 8560081976655523119240) (lf 46734412128323) (lf 131407277777095) (lf 92369177608216)))) (node (node (node (node (lf 145140366901257) (lf 128654135607336) (lf 145140366901257) (lf 145140366901257)) (lf 1417261) (lf 13893181639) (lf 62129453998121)) (node (node (lf 100615582834835) (lf 139653681234026) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 15906611405) (lf 61030076833839)) (node (lf 14832378013) (lf 12416622745) (lf 135254830153878) (lf 8389492828)) (node (lf 30239724216359) (lf 12819292319) (lf 8523604059) (lf 3277083))) (node (node (node (lf 1695903) (lf 116560447045686) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 119311039013061) (lf 61030076801067)) (node (lf 3246879176145877762056) (lf 33538661834773) (lf 14966972619) (lf 131407411994831)) (node (lf 14966595743) (lf 105015911276715) (lf 119311307448473) (lf 69826371108926)) (node (lf 127005875298467) (lf 17248542897) (lf 51683221241936) (lf 3195187))) (node (node (node (lf 801725406134829203) (lf 139650460008506) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 113813212455107) (lf 1071985919098699946)) (node (lf 50031738707987) (lf 1499191) (lf 132505178595529) (lf 508967238012370992)) (node (lf 1335331) (lf 11658900734477227884572) (lf 120960977551514) (lf 3187075)) (node (lf 92919941079177) (lf 6644342851) (lf 15772442787) (lf 3277139))) (node (node (node (lf 117108525670547) (lf 1785946) (lf 117108525670547) (lf 117108525670547)) (lf 11879702701) (lf 7315497035) (lf 139104396091565)) (node (lf 1286173) (lf 1515577) (lf 121510599237829) (lf 811091)) (node (lf 8338730055520019054755) (lf 139100905971869) (lf 68725718556749) (lf 3162383)) (node (lf 1400875) (lf 112713432342723) (lf 131407143526567) (lf 116558433779736)))) (node (node (node (node (lf 13423018121) (lf 100067638165556) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 127007486173379) (lf 128108608430249)) (node (lf 12282175639) (lf 92484965266054652776169490) (lf 6376005711) (lf 69826438291503)) (node (lf 8117414157133615939732) (lf 1531963) (lf 5973385289) (lf 141304224653533)) (node (lf 56628540137507) (lf 105015911309487) (lf 69825364451407) (lf 3195173))) (node (node (node (lf 1812111379) (lf 128655075131446) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 128107668906121) (lf 486447590205374506)) (node (lf 119307280507029) (lf 252230719546621972) (lf 16040845519) (lf 140203773452495)) (node (lf 12819095703) (lf 855787295844155546) (lf 423388948615282762) (lf 141304358756543)) (node (lf 1035927981128999074) (lf 17248526497) (lf 50583441113120) (lf 3350935))) (node (node (node (lf 29139004465171) (lf 126457259802696) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 129206375243971) (lf 68726792478797)) (node (lf 120407194837147) (lf 252231819058266134) (lf 6107603027) (lf 132507192074417)) (node (lf 2886000675) (lf 16980091067) (lf 6241869901) (lf 3260675)) (node (lf 97318121808009) (lf 13356277955) (lf 495453140528414790) (lf 3178861))) (node (node (node (lf 117110136316053) (lf 139652607492186) (lf 117110136316053) (lf 117110136316053)) (lf 16174686383) (lf 6241755205) (lf 9298240007368015970476)) (node (lf 6241361947) (lf 3825655833) (lf 120960776315076) (lf 2023651)) (node (lf 1315075283132653602) (lf 34638576148511) (lf 121510733455517) (lf 3293455)) (node (lf 129204361732267) (lf 954875284611965122) (lf 9076870068535266394278) (lf 128653061865496))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ece2c9851a8eb709bc012875b0f6525764ae833a8f831fa43e042418486090416d4a8d84160cea545c35f0e490226026810d01112a260b3818c950f05bc0b6833a950b08b419d4a838d6a1d22540c13702a929fe28d8685124929f60cf85c70bc129ee2cb8a1294f3081419f4a77841a0cea53ac5930a2529ce209851294e316943a44a6f8262042c0aa4a6d868a1c62535c41d0a2529a62b0871694cf11941f44a6586860cec08788cc8cf7196432846798cf200ac33d4a6383620bb2530c29507020ca252fc1b705e9297601480270cf923ae2be872705e7154c2a7823b021e23ac01642eb85e61c0417549518e1e254252dc5750e36040c2dc49d98ba61c3c4ec4a598b0e16140164a5787760ecc1764a5585a20b3408c808494a70e5c04d82ee94a3124426d4a4f851e0a344194a4d8756292e2d78744949304fc28d47778fd61dda523c3e108d9291608c895494870e4c3a44a41851e0aea45ac531116928fe2e1869513d928f603c82ce94770a3417d82dc9473022c28d49d3801601444e94a378d5628d63a78a188c9b19341a14a338e9a1d12518c05501dd28be386800b0842029c28d4a2d85521c12515c31b078928a61bd8732941b1c2450648b58e1a22d250ac74b0d56285246cc70d11b1073600981cc944f0ecc1664a258b2e27f2511c68b143d28861538704943f165c3984a1d8812286e384851294331c243a0477b8ef600ca50bc5cb0df92856383874094271a543984a1187021cd2507c37b05b928363a6898294171c243a24a0985461c12503c00b01da274a502c55b0e2d280e38485169403106c31249ff8d0e170c2ef48f58bae23d24fec4cf0a5216da4fdc28d057527e6154833a93ef01e416949f5813e25f24f9c935067927c6345873093df019c15f49ed833617824f5c51f099e16da4f4c09f062203324dac5271369279e2e7864e8bb3002400585d893cb0f9c1f1844493c71a1437749e18d121cc24efc5930d0a1d024eec7090e09276e0db860693b306dc30149d789be27562ae84f093a711b42ac490f8e12243a4e8c5d90e09273e34a85de939b133c36949cb899e1b624e4c6950bc10a7614e86fc938f196439549c586de0b4a38ec56f0e39270e27084e3118127061bd82f48eb31fb43ac48c9919200ca4dfc6410c7611dc229406380c60af24dec70b13770e643a1476b8ed600924dcc3450e3526de1a5871a8eaf15bc38b47558eae1d524dac06709e126ce03382bc9363196c38b49af80661a843bf87d90fcd1f2e3f587ca935b0f8424384049357059417282d092471d444d489130cea248a4d4c7270e4a161c4aa49a7868a0f3a4d2c053014d268e18789a1836207ca489c3731225267e35781b50bfd267618782ec93371d043a2839d11f125b6211896c9333124c1ff4997814a00ea4cac00d084217f430186af0375264e24984049323221442e86171025263e4c586770cea2354016898d86e61c9a4c5c7230e4a0dc446a4989802602da4c3c133027e0f2a46ac58311a9261635884d70de5260e1cc874493030dbc167497f883217f24bec5330a3123ce35788f292f7106c28c4943822e125c4a14979850207d24bbc1a703e125d60b282cc92e706a41784971883e181c4b7c6850e6525b635685fc92d70644303496983220b6a4b3c5cf0bf91ef60c882f0871700cc1c5877d0fca1ef2250c1910bc9127e24f84a092cb0c544984915862a24524b1c2a306b20b323c0c315050e0f123b2c0330eca1e024b0c34b0651257e26785bc92bb1c0c328495b86be1c9a4acc69d0e61255e33a86f492ab19d44a149538e160e6448c492d871a24b24a8c1b10bfd253e2d6894d8d7e1d024a5c41b0bf9252634f8732928f098401d49458b3616f4250c4a10e61250e33b802c8bcf1a542f34941852a0b6a3c8c7eb0f2124fe2c98734927b0a8c19e493b8e6a12ac39947938fda1e4a49bc2a9126d24e622b83e8926f0d7c19e493586f61cd2499c36f0e4d24c614383cc925f0d9419e492d85520bba495c5c30bc124a62d184670ab1249e1fd84fe924b164c39849238b0a1c8a490c28d057d247e1c988b8923b165c39a491b8b26145a48cc2a106120bba48bc5a70a35245614383ce92270dc401649118d161cca487c5a50a3524362b0871a921710342ef47a58fd21e92484c74d0e45241e20d8900920b106c30147c78fd21f1a481c6950e652406298851891ff1d341b7872491fb0a3c1a582ba91f70dac01648eb891223aa47cc4bd11dd23de36084bd007523d6106865691e71ab401d48f18d46195a477c265007523b62458231005923ae245872291d307f419f48e7874e0e9401d48e58d621d2c3a048e38e120e9c2d7874891c30cf40a1855291bf03b42a948dd87220cf246dc19b05b523662e7870491af018427848d58b0200b2469c369117d234615788cf8562003a466c6510cae08ec245802c91971af435d803a91931de4463c0250eb71d6c3b648c58d0e17823aac755000d230e2ea84690ca9230600380250eaa1fac3b548bf8ce619c401648bd88ce22ee2d4854e91730a8c1ac833c914b1c0c38088a4916f0e0439948b58836144a459c46307d122c60cf81a1115f001c01987590fda1de2456c779006522ae1f183e10c9d22a618980cc914f027c28c48a58362180a451c07f0a052286436860b10e1227e440860b1109) (q (ReplayFast.packedGroup 6 0x1d9c3cc87b10ed62ddc0a685cb0b7e132c266801704e207240e88191169e182441d87111106220442e85cf1209093e2908b95029a2c8a0e5c28f0a420afc033806105762e2439987350b3a166c0e58b970eee22b43b387990f621dac3c98b77029a036c2df832d099613340af801704e207220e5c2450496093c0e4832d0396036c30c87950ed2005a5cfc2ab055a2e76209800e8efb092c464417d851e14ec0bd817d0a422e245cc8b9b0e5e0e141c18b23172a05340338b97093e256434c85b70ada2dbc3b983d78dfa13cc1eb877c972f14845cb4b9b8a421cd42cd859d0e662e240bd828f173605f40bd828f0ada2ddc5b78773115a1bf434d869f04961df41eb8327057213ca5cdc8d71736138427783d70df92e6e3af875d0f2e1dec06d824b06592e662908b890e621ccc2ce859b07062e5e3bb877b115a1dac5bb83ef0eba235e27188d687df13841f784ee965b0b745518b2d01212d663888b58972b1e643cd877716ee2e4e24f85b69723133c42e4b8f910a1a244414b8d8daa1b4c1358b129717175c101865097130a3c1a48069057923ae59288eb110d2e1e09b83ca96932d242dd47758eea1bf25c2c013039d172e23b85c90b9511de31d84770c812e0e009842c9703108430348eb911223ac4354b7f899a1b4a475c57d0e462dfc2c988ea96ff2cd44c78b7d91062dee4f0888485e71c9c179872296672cc42c0858316652de625b8a46964b2c944134b5d8b8a171c45745cb8b961d6445683830d361cca592c88916ba2d845924b778ae215b44634b7586060aee14782ba964b21ac29088770e6a0e0c1c28b6b16492dce2af88c696e31a2c45b4b6f82f605f44e14b6d8a32145c210841d0b6200d40de4b6b8aba137c4da4b6989c2138c3aa4b678ada2d2a295c4cf0a5616da273c4e70eb92d765ae8887166a220a5b2c3d30821229e38888a696bb22245ae888696c7133c34486d296bb2d745b0c59710ed2d7e30c885c96bb2784491888496b714cc5acc09f0a2d2d5e388851296ab17245a9c4e50df92d460a685be969f06640ca88ae969b157c5a5c4cb0b6d2d260a383ca968f22d4483894b097e05042d842bb868e05f415d4b459126133c4304b43898616da5a0c9b516492cfe1c088da967b0e0416e4b3b895e136a59cc26b0dad2cde1c283831191035e06b88c0966b2cc42c38585166722fc4898724800f0fcc00387c296631c8c3938b2f86e622fa596c78d0ef52cae15581bc965305343b1879c964f1e640a64b2589be15742db85b9093e1dc43ce814d01f21502591c5b9128a15b44644b2196420bf4181881e9643201c17d8808963f07fc3294b1d8a060f7c28c4b1b8b5a2c662d7803a962f12c425d8448962b003c1f3851894cb08345324b13899a13244644437886e10ec3774b1181020db41674b0f961e202418387f0961f0bfc17e87ee961b0f842ab4b0b8a522032584c30700260742583c56110fd2c160da86069607083455b865096032adc3274aff807212dc57ec6570faa083a57dc61b0bf92be625d84b707d12bde4288a11107d27262e189c895eb284442089e1107d2bce343863895e304f40774ae195c22212577c5d7054a1c12576c6dd0dc2193a575c5d50e092ba6294852d0fe92b9e2e885fc95cb0a94382816b05992b8e16782d5054a0622570c65b1105297e0778556932b14b43fd49378ac221da3f6c503023613fa3f5c0a305dd1fa61f083fb0fb51f6600482a70fb11f964db88268fbb17fc30384330c511f6e32787d50d051f6603c87d785a20b3c11b81888fab193c11886568f9b17444ca47bf8e1e297a3dbc38d126d00963df8024800f1efc00340338fb200ca3b0c7d90ec11dc63f287708ec71f943b1475f8fca1d7a3aec7e90eb91e863f487a08f1b1fa43c647878fd21e1a3b4c7e90ed117363f685cc8eeb1fb43ba429f8fda0a7a3d5c7ed0f991ea63f687aa8f3f1fb43cf47858fda1e123bfc7eb0f5117363ed85cc8efb1f742e644e98fae13a23bac7d509d10a7e3db829e80671dfc01947718efa00ca012c77500491dbe3b780248ec71dc401240078ec6001a3b0c761000d1d7e3af80068ebb1d74003498f8ea2263a4d5c2ab1355179e2e185e694bf0aac52f4adf8e1e2b7a531c70f14c5294e1888a52925f0a8c497499f8ba6267a478c5cf11e12a261168a88920f1c344834a47890e291a56fc2a914c52b7600d80cc95b71a243994ad988ce153a56bc4670ca92b56269844295a7168c2a74ad18846181a567c18700592b3633587249597119c3274ac982a60f3a563c6ed09661bd2562c4670b9e1adc3274ac38836146a560c1390a352afe1c38732957b006c067496d8e1a25b24a5c70d12952aee323855695731c343824aa582160f223bcc7070e851db6554869900661de43f6876d154a198432f802480b7016c05849438e4a250c3934ab78cda19bc0164ab5843e0aea559c8bf0e492ac6102833a8eef1ddc0194aaf84620842556c1470b7d2aae11382ba87eb10ac21683d307e92aa62ba8aa786a61c6a552c7190e2e0d4c1a8857300492a8e128824f05b52a861c48a9f8b3a1cd254ec28d05f60d4c38d8a9b820e0af254cc8d101ce0cf23b9c0250fb21dca073c0e7001d2a5e32d8718952b15844344a938dda12443794a918b2e278251cca3905bd1d663ac8006951f1b4c36b822304dd) (ReplayFast.packedGroup 6 0x2f043b88b770f3a1d440a6887b162616fa00ac0170a76005404487350e620e141c1824f1036203c3a888190d2222b43c98b77102a0c141eb48158e621a2c40a8a1110121cd41bd87ef06222f321ebc347051e29045d782190655093e127886b01f315c42b680670a460c0439a8383070a1cc41478b75057e05ec07c877312b21a645b783d6849f1cd41bd87311422093c43987f7106e1d4418888710d162f34436481786922a6a250c14d162616f2127c5710e6a0e0c1c28b75049d02262ad828f0b2616742cd8089101e154c06884a10fde0c1403382bd068e2ddc5e088168943166c2ce84a1102f1ccc19683290436092c5bb88ac89430e04250880881132e6c04441598e5e2f043698483118d02262cd859d0b26156c147815910e61fdc1818b750a9e154c06880890ea221c440b8837070222dc4a08aa3065a1a240c988ad0f5207ea40bc711013e145c28d853507ca12d40108425013e0c4406383b9179905662cd853b16ea2ddc5e081ca802b005c00a81591422202441b8ba717890566147859d0b36205c40788090a422c841c088b711ae2cb44a08aa300ce26d445682bf02b22c9240bc59b0b3a14ec1478b510602205c439883716ea0e0445b806305ba25045518751011a064c45688710f261ea434480db03f60cb25a8c59b0b3a0a3c5a88873106e0c0c1c088b7165a0b744a08aa30ea200040018047033622b443885cd8dfa1a242e64b518a7614845e581cb0606166c2ce83810706210c3a887770f3621043cc84cd16a100561478017002a2eac39a838507062e9c40d880f060a1484033875110322e2415e85b7068e2c4a5d3c73507060e141808bcf10e614b45ba875110e2018c5d34bcf8e6a0e0c1c28bce97a305ec15f4bcf8a462e4c07c4bab90262e6e40b886a80c70a3c1a48062902f14ec3cac79500ce0c041478b9b057d1e561c1859b0b3a03e60338301051e2dd415f817b1731005600b87951036203c29080150e6a1cc41c283830d0a1d4440c89e10d221a2c40b8777102a1e642e780f8802b1fbc2c9859d0b361c4404f85170a3614d4204880d09421ccc00a87511031005629084cf0c261a4c3bb8767002a10aa250c5930e22027c28d840906f61cbc1888bab179a0bac25088148f2b005c3ca8731178a21cc3fb875110e227f434588590b9621b25e6c70f013e0bbc17587bf055a06e400783230842245a07cc28f0b72053407b834901f222fc19581f70ca12f1639a8383070a2dd45e5824e8f2b21ac00b8bc50a76072e181879503952f165e28bcb86062e225e2cb7517892f265898b50978b14841c1859b0b3a164c5e08777118e1e640a685bf1626132c5e28bc790061d444004bc58e22027c28b853510ca263c4314bc3869a1c6410e832696731a4c59c4bc1870a0e0c45644a9893e12a42154b3d852a2cf25dfc3950075005e00b8826976b03a40074b238e6a0e0c1c2871b0e2e16dc5c9834d08fa2322583c48509b5005e00b8b23176a2c1c4db4bb59646005c5d6830317692db6388809f05d60bbc15582ad16da003a54ac56f15292ed65918017176a2eb65d68810976b005c15dc2bb175a2ed2593cb930b721ddc0808b2685772eb415d4bbd813e1c441774bbb8ff620ec42e85cb11012ee6436868b10e12eb62b089b6824f049c02280da96472c8c444412b8256048c05a4b23975a005c5918bb9101e1df439a8b9f96420c145cf87ee8efb1cd42cd859d15520d2c4db87190ae60a3c52083270e66089c3be4bb98a760c0c5dac28f069626dc55483290e6a15cc2ce8bb496472eb400b8bb916452d2e2b98b4a9647203c29d805b05ee0c141c08383070a0dec40788090fde2e7c1a5871916461cc25dbc53317752c8e32c88090fde1a143b68b23102d2e7e2c98b5a80b70e044048383070a0dec1a58b9f0a5a26dc5548719148215cc113805b118e1dcc39888ad0fc21db45db4b9f8fde0c445de8b0b0e22027c4be8b9f05dd2ef61a589b715521c645208573044e1e3e463878f11592ee600b830317712eee388809f05de25f415582ad09fe0f7c0074b2396b61c4404f85a70b460bbc17587030ca2096c01d478f8b362e4c24f8573165216f2319c63303f5016e1c18381070a0a3c2cd85b50ee222b43cb878f118e087419580db1646016a5adc71116b52ee629d82bb936e15cc5548383070a0a3c1a58a4105762ed40bd88c70ee60cac45687af0b3607ec3b687308f370e0c1c282bb118e22b42cd879a976f1a443334bb5851e0aec15e8763007e1e5c06d4bb380020014274479b8f3622b424f814d0b792ec631b81fa975f0a3c5c482bd00c2036a5d6cba9002d2eae2c98711013e0bbc28d851705560ab429a800f101a10843078814975315bc4db4b938b362e4a1f7c77707de22b200bc017104d2e9e58985b6974b20b4345882897472c942774b998a421ddc4568b7717322e8659284f09733019402e83ef8ed60fbc3ac4b958f5622b25a7c61b12952c9627084e30eb12c8e022809292f705b4107491b85ba1cd4475c08b12351e5615d8b8902f62e6c5cc838507061cbc127401791d62c9444480171025172e387809f0391005e181801686471c440be851b03a3168c01d41c98a6a25ea0bec4230075005e147853b102605f42908b890576290415f806100ce072c1c2838107060c8c127859b0e5e2e5c3bb88ad000a))) (q (q (ReplayFast.packedGroup 6 0x170c4e747f98e1a144a3f3c77d0f361dac3cec5730cc61c5a3cdc5750f2b0d3c38d4411855610423bec34d0eeb199438c46a18146003a319c5cf129517361cb8bbe899b14d45ac44cb8b8e06542f044a989fe12861f0847b890e1002180c301104d10be2a9842d87a614121ebc5b7024a16fa1a4c4cd09021b4a180c01511110aee29884fe849f14cc28041f78afa14020b1c1630c65072e18089b280b712d42364017802e153a00ac01500b60c0c0e58ba9101d072e02d801506062e7c1828b2105ee26dc39a837b0fde156c5db405b802a072c5d68ba9101e14ec02d877c83970aec00a417b855a1c120acc71113e903e615585d70e09017e0fb8326802b221c00a8812802f04f42ab4015802a017c39880170606056407c868b16ea28440e58529177503e600b801500be03e40ac873506f628445e3824f02f614cc1888b6c849705343b8879c82f72844127831f0afa092c28e852909fe14040bd83f900fa01cc2d18711001e2bc415585570e0a175c523424b8e6a0c0c1c1838514220d243cd824b0ee21e740a685bd08f616e2125c24f0e62126c2d3824a82b305641eb44298c32004c254424b8d0a256434c87510e22224c44685cf0e0a0ab4155800f084200ec0e3c1b90c0d0566181852d00c62dd439887350c2a1a4434581590afa018c1c18385051e2f0458988c70b6e11fc2418b830db22174298850100b2220415f8907038e022c05940f980be1cd400a801701f2092c2e68a1106062dd40e584290a522ba45ad883488531cc43458a110396147445a883d16b21ff2125c01704960f5a208c1b305d9092e181852d00c62dd439887350d2205661c1838516262f042db88c70abe21da07cc3030e621a14508828f063e15f42a78553049602a407c83d30a0a0f84243815913c21a2c200842f087620ec44088830e1e259a0acca110e6a093c181806316ea056439843d78ea222121e9c10d009a020a0acc52d0a6205ec30c801302b212a459b41cb8e621a4439a8383070a072a1a4c73507060e14147834907ae2c9c15e424b86061cd41c183850e620a3c18f85cd0d222dd407c851d0397072c3b883d70f3a128202fc88700be0c14031859b0b3a165c2c98015051e005c18f83d3102215f407c85530a62034440684110e660cb4194821b04960d1445680330e56231c3da86590ea2132c13788190c261b62208c59b0b3a0e0c39780330f6a1d4440c84cf0c262a3a1e9c05f060a14b4031859b0b3a165c2c98015002e2dd4214873307a61d4443d86150d161a4c58988790ef622d43e3885b002610ac5b2842c87a70c140318593051e0c7c2be80f90aa6034419685930afa154c125859b0b3a165c275853107a61a2445687a903f6000400281630ee90f4e0bd80130c3214b4182859b0b3a164c456877b00661d4446387c70f6a132c0ac8271085610b442081cf07a6066c208442996ea165c00b8877060a018c2c9828f063e03e429884290c2a15f4397859b0b3a2f045c688c70cb211c431bc9130e5510a62c9857d0aa60e042cd817b049e056459b424f8ea221020bdc75110c50566388852d0152186400984cb085610b420483eb0a361414051810d0105017e2c9801500be14a40ac881b100621941818b5b116a210c4478381033625020acc5290a3a165c2c9828f063e05644088b9f01f105661818593051e0c7c07c87f910b62d6c45a8839167e21e207cc57d09fe14042a9854f00b2043402680ef07c2121c15e8037068a11b4044c8bf0e55017e2cd859d0b260054147801700be206c3a9880306061b3c5ad8843070222dc5518b2d05ba0b6c0198047008a066c3f386fd065a18dc350405f80be166c2ce85970b260a3c00b8089049e2042044c55b0112164c2a980d10a9e0c7c3f78b5b0a66202427f850114c20f84243807d00e60d14077872b006e22fc236408986060f5c5ba85930ab6154c06885b30b361674275828f02b21ccc196824b115a1dec3c287a9118e1f1c23f875101121a240fd800102f601b415f4089811203e44a08b2d0c3210a40cd8003082105662c985cd0c2a05622e6c3810ea202221ebc28f102d017e2cd859d0b2e164c147801700be204443e824f8ff22d6c1818839070222dc59682dd12822a8c3a880010006011c0cd88ad0b9a21ea02fc593051e017c40d880306062d6c29988430702250416e819b0116223c386851680bf164c2be85530a9e03442cd859d0b260a3c02f8b9f0fde2d6c29988090a0213fc45b8aa314c201f42438771068a0d241a3802d0f3a1cac33b8bc91031017e1818b750b3616742c9828f00be1ccc194832d0692092c4568771118e1e740a68bc90b7e132c3a880f98112218c4a088b50336223202fc59b0b3a164c1c083830e5e2f043b8879d0f521134147875101122f241a48a41057a0cac0bd805900be07ec2828759090e172431c8913138d02265e38b5b1081005600b801501121cd41c2838301f2204440784df0aba14845a040f98e6a0e0c1c28731049e0c0407c887310d214b43a88b7510e21a440318bc1118e2c4c2af85b681f303e45e7424f8e6a1cc45e2887310d21d44438869117822dd4127856316e5093e50888370e621a2c43687f713fa172c42c41cb8e6a0e0c1c287310d221dc43ce828f09422c9c1a482bc8113165c2ce859b102221f443485210f2a2dd45e581cb0706) (ReplayFast.packedGroup 6 0x7c2697c0a101d2015a696c7350e6214fc12884a5135d34ae4108295103d34a6244846c9a4f15642a7811101dd349601385909a4701440774d218e8a342c3a04d1f9a3a15642a78111091e164268ec4ad090a137268dc9ad0ab2153c08884930b21346604e85169a2f06b41764d1587523442689c5ad0d761d02688c6bd0e85343e13286c69a1b111c224848d0809342e09f88f89a13006c0fa4d07803607ca682c263007530b6052851685b70a5416d4b15856a340a3f5c1c51859005615a80148d8b1bfc58a46c3855a1faa302c10d0059180630286008b1b1b0c01c86c48b131624014858c9a0707141804b678c2227b200ac72d00291fa61f187e88a3f147c5b34aff897e2bfa584c61916111f3638687cc929f1c244a74c638d5e318a0e4c70d03912c162e98b048fd71c443f54c778bae31da61cc6b518712f5e1878bd6974f0aa45d34163843a058a4bdc25b12f5330625a8cc0988b059c6224b7580a22dd2680c447095e112a4bfc97f007533fe2b884f099fb0c241cc82ec99f70e044a04cf98b4a153a5fbc36f17ed33de09184c699eb165c679c5610b6d32f61218cbc99e30a84388809f061a0bc2677c711013e0c445954b638012020a30bc61716c533b62cd895899d70c541664ce982de06ea673c167031133961b2872a99c7027c4a94ce1841a194266fc5370a0133760d482ec99b7002466d4cd586de335266dc16514a93366006840499af0a3416f4cd58e9a1c9a669c399133933461af872a999f132434886d2999b0a8438887049997002c0414cc9890611f42df4cc783120b32662c1650311330e0fa81f302ca0632660c3e5084932fe3358722997b1a4c36b4cbb838607aa516c711145915a62b58569118d32e600480ee996f15e438d4cb58aee0fc42774b2b85de2cac1754cb38a7e1c5c22686590c9d2afe3498abe99630c3c5314caf88d2153a656c1490b710f9e1f3842499571d444994ca981460bd2653c0ed068132962b487169947028c28d4ca18e061bfc18782ee993f159c38b4c9d8ade26c264dc3e30809326630689cc992f03b42ab4c9587c61002649c3e318a1324654381ba97a30a445e84c8f870e1a4c39b46058dfe1812646c307002602ca645c70f0e09322603f85008f4f00cc3d381a2990f0e34642810d1171321618482ce99070a1c3764c8186ca31fe151833a88f722ac23d4c7d9066215c51f885098f70bc460982ee98f3002c0424c77841a195263ac2a3059a203e1b083630059090e121880e98e71c5c38d8663069e1daa638c701067a0d0c08e822f005931be13283ad006e1b22636c5a701d2154a273c497023a00b2272c4e509cd31ae386841b120e2d3c5738c6981322dba633c29b0df9319645f83770e4d318e30e8c61835e17fa263cb4b0b6e16e426381031191317e3a6894f178a292e525803a978b1d343608bc498bb1d4414386f498b70a9c2e78701054a003c15082a315fa122c1f285fd0c0e06ec62cc61d0d05315e03f82ce92d700943f1866685b70e0445b82db0d0a25aa4ccc43b133131562e786b51295314e08e8111067d314624a8400989f1a1c4e64c4d8a6e020a625c10f01dd312608d858b09fa13e42214c478d0a22da622c22d041d310e29084f09883125c33e4c3f86de045c3934c3d8cee1c9261dc11702a927ee17d89fa9873173c3838606986f173c61ac70d0c0d2b7e187838d15bd30ce18782ea9863173c35c8bd292a318744a84bcf8b9e2f3a617c0a505e930b6396830097ff2ffc0de4c2b814a0bba5ffc26317fd30a61e483c50dd21d4a613c4c304d21bba3dec08b0f79260e3858982984b1a9c3274c238b8a30862e3875c983f153c25f864e983b1aec2d487488247048c092873498371d2436e874498330c4460bc09f125930561d18748982709840de42998532138c37e4c118ade1c6a607c36505a530362b3871a9817137c2b384f09813133c36b4c07874a0cea602c5330a05300e3d0817e9803129c2ef4bff84b619425fec20b0cad2fee10583a506852fe634c877697ef1d443924bf587120b7409687348eeb0d443ba4bf38712023c16e40d18b2e1cd42a0837b01a20cf25f8c5770e2d0ebe16883af05a52fbe1ea845297db1d8c3dd835497d700640594be986be0cea5f3c35906752f9612c8288953f0e1454f49b3860a26ca4cdc74d1335090612086d697c714d428b4be18d22166c3984bdf86362a025eec1af17b709ec1334bd986961c625dfcbbf0aa52f5e0d6839505d52f561c38aa30e652f4e105865094970e745254bcf8d462d3a5e6c4d1029616fa5e5c143027a0cfa5e4c13f018d2f1e3598bc587361d0a5e0c6b715f92efe25b8556977700a40138680975f0dd41bb802c975b03942ab4bab84620d02123c33d045e0d0a0fcc24702be07e2557c93d068209745574ba787460cea5cfc8c716d92e6e37e82dd05b61714046808f11612e3618b896297071c242d686bf0e912dd609c80a696e717445b7c5d3001d2db6253812f11592d9616e824d05bd2d4658888fa9683006c22348c58b86231257ec70315f92cfe1fe82ba8b3f167c4ac4b278d4617fa54dc59f0e612a3e26f854093eb0a14378421982b608640fd415d82ba05fa4e7c067016518be193862f0e65259e2b4856b166d21a65088840902f10c41ef840080bf017c32848158706203e34987329013)) (q (ReplayFast.packedGroup 6 0x20a272fc2fb0579395642282fb1061393e18487d69c773954727837b1c2a38ea72ec315059e396e1a28e449cb32f644154e558b4a395272bc319059d39567278e3b9bf604ec726854f090e0f8471d4e51831608f2727ce4f1ca1394e15089809ca326b452f837b1ca238542a74e51935a22ec01d4e4f935a153c1cd8e109c9b01347174e4b97361c340288dc49c93221c5708e478eae21aa722cae10e31390e21c848d080d38f624686f087ff10c41ef840286630cc469c803b1c7a0ffa71bc18504790ffe1ff8331148e38da1ffc3311a720ffc01d4e4195c2221a71fc719109a0d2c41343ff87fe38f62eb8e3487ff00d41ff800d001237ec0778e2f005238ee4b084009c73081c0bb43ff87fe0cc44d68e378a9e050c01d83a51c2138d6132825d0ca10ffe0068405135a00a41ff4e2d8a4221d21ffc3ff14bf050c09d855487ff002452f433186620ffc716843b006e00245df8e2f0a0138ce00a884c9c4f0aac71380811c6306140164e2f821a03ba716c037066200340048401005203bc5df4961887614022a8c28f12c105be383860702de1c120e0c70502ee1c2c0e043ff866200e401b800d0aa2116425a84b707fe10ec50d8b57075938ae3438e298b862d9a2a8c331006e00e445d83ad0b461542713c8fb1c4b0c241664551806e003400487110aa203bc01483ff1c4710ec21885129c4315bc4354e158b263832198c3311c2a384270fc31718ad0cc61988e15001a153c22c84670802186c70ec37b1c37222470cc7331c2f220c34a88809c2b00342d488bb08b212d4200843b14352b4e44185c311010cc65698bbf06720cc4709854d001a116420080e5005a22d43128181050208f2709c3930a9e38462c98e0f86f6383639a88888be7174c0c287050be605da569c9ad15a5382e16682d3063202124a6c70712992e6e386851896bb2e6c37e838716b938262d3803a9c0f03ac01d4d3f901e34fa1bfc02900560de21bec37d06fe22b2702c1490b7204b405a4e0383321a5c2f04e0184f60e541e64dff850e18740f94dfd878e0f2c1888154987b0dd461e4c0f8546303a6fdcbbf148e155a6fccbbf0aae291c2824df787ee111424283e89b2700b447d8d929a63060c6984df5892623ea6f9c70305a137c6050851a9bbf0a9c1528de09bbb14cc6444db98a66368403f8501092629645d78da3830e0b5206bc0990a35034e06980d69b4301fc6024d9f8836368a6cec2610375328e4d6844498d7186c6354b19855a37c23dfc7bf137716b44dd873f0e762c642d785ad194606e46ce8703055637726cec1b905ea377c2888b0499470ab401d81b9195126ee4dd87bf0b5a16bc6cf47bf99461efc4c14ca3994636741d483ab02f9367665182ad0e9217ec65447bf9b3a1d246d087bf1bc2146a6cec3a907561cf46dc817d001e17446ce82e90c0d37c6155800e9bdf027c18882ea9a7b14c469e4ded835a0bd23f6c5030fda020a6f5c09f16b60c4c58d8de9835a0baa6f3c61f082a22926f2c27b03d5367601d841d1b3935c635f8d709bc7196c5ec4de18842003a6d0c0a51b41377e6178ca91b422dcc6eecb81001d30be1d58c2e9bb734143014dd98ba623cc3034dd7814a0e5c17a4dd5872e0e540be4dd380260fd26e8c30f1b21373e1c6833c9b9306c4187861d1b9137364838dcb81462dca6e4cd0b1961371e2ae89b491df12fc0a188ee9b8b2dcc3034dc38d721adc01d47a18f421dba6e0c5af014a17ec28d4dbf8d561d3c3a34dbd88d235426ddc2a10616298a6dcc1b70ba600ec35f8ad09b6f0a841858d909b6b196c36a4db3837205f428d4db186da05526d7c11b010936b635d87489b570a841858d169b532a5438d4a5594aa02140138188839b0c1c0e64da78bfe06e44bf4da584660a226d1c61f0c01368635f8d9f8d8200ea6cecb1b0a35366e20b851493ab14844ea4d9984aa0a226cbc6530c9e05d41074bf98d362fe26cac3111259364e03d82ce9b2306c438782f08a8b159c2a24d8f8dd21b8411e48fb86da23ea6c6c191033633c441d4d8b8aa6153c0728461005936261b38ab09b0f1c943918585175d3106499823918812a6e0c182cc8b431c9c3918675175d15a640a85690b42259e3488a9a8b430e143be89670eee31ca2b4c8150efa1cd449d85a10eee22b42b48c728413082401d4d85868204ec0784d8386ba0d6c016436986d20d9c0164d8186ce29626bfc733127626ba6bec2010675353619c8d4c9af71a9c354803a99bf01cc66f4d79902618444404d7784522fb2458c4e109c622c26bac4810edd35ce30d86ad1ae310643004d6f8afe15ec0164d6d85a235ae0c1800e9ad301fc08b85009acf08e4169467f94b219fa6b2c495092e14125a8cb5118ad358e11d823905a92b8e03d831715c5358645f86509abf144c28d8535014d342e38782f10c06342c2ff4d5d8972356e2ac890f0a9e35660888d229aaf012c0534d5584c606ea6a9c57b0aad354632a864f04be083a6a7c64f0ca6175c6a6c25d041d319663287229a9712d41f2846a9a9300342328210920b187c4824d47855e003a6a2c6c10e91348e09c8d229a73050c69c4d43820a231a6a0c37b127d34fe07283409a7b105c2894d3b8d2a20aa683c6211a0d34e609d85529a6f1ac43a04d358142003a699c13f00ad2c1e2568b06933b06b44ce4d318356) (ReplayFast.packedGroup 6 0x4dc28a4eb39cc23b245c5800f054e028402b46df892623ec4c98d6f050a337c19886df0dba32861e583c7062e30ea36fc4930802264c6b784fd17161b7c23385471da2194437f8e228dbf2c7c3298afd188a39aa325c8ab19be328400b8461135a1284754843b1d661b7c3258e610a02020403c88fb005a38dc0074eb399be328400b84a10876118475489ad11561404730808100f23aca650c8ab19be0cc47668ea90c4200a401584871d5e155c2c98af100a200246a88ca11cf13b4e1a5832a9d9b337c6bd8cdf1d8210c421d8ecd07fa140476284671d9e3b4c32886ff1daf146476ac04b001d3b4e2808ec508ce3b3c7638ed183fe00ea767c5d704121942766c405135a00a42a785570c9e2bc40288ecb8dfe1462764c0df01d23ace759802c9d8f00b403b800e9d8b153c76185569d83128431386a313cd18162a98605009a3ace5c5800e9a5739341694a4f949e34aa6f6c381106d337e6f68ea31d623acc21d8ec5080a00ac4d6855700522bc400482130c36188421883311d8206fc09e85a300761c8c36e8cde9d833a8c7608ec59bf607dc761c13d1c993b067518ec09d6737b449184028bd71c3c38285eb05e937b6759859311560cc46f6861b0c4239e42c988891d8a38cc7614ec58b46169c38886c3007610440074ec38e620c2469d4ec1880a26b42ab80291a463af275fc3091cc13af638885189bdb164c2508401080622240148d5315e2348c09e80551d7e168c01d8ebd0e2237b275fce790c4e1c3c17a85eb1442398275eceb70e693aee75b8e0c9d7321541c088429d6f20ec75ac38110993ace4558eaf0c3618847578d1b1d66182444483fd086210ec71185150e02022c75a82f7161e2d445904eb598fa2cf441d4eb39d5e346c1fe8b191cc223ec1848e1d09fa0b3a758c54f1c3a26b2757c4a10802124c2a74ea38afa264a748c27f0de13a2e2d485ab007538762a78e7f19f300dc5234cdf8dd2099a455c8ab15af10ec2188e9e91571284200849319f11a26455868b0d12222a455c88d0d2a224a197c32f08730a8c751433784ba095c11e433188720cdc45583310ab62b5c70e857d1c2522ae1f183e10caa38d445583390ab2050c66f4e1d8662124c203843b1c862b5c19b83e307be0f8421c8e851c3a3a7c2c6838f0076168c2604e1d9d221fe256bc33707c60f8421c833115ae35bc74e843907263a2c70e4ead8a5220d2755c83b05f6209a745c33108720cdc74283e3001a124c30e8ea1071e06ec7454ea18552322a74ec2050ca92b5e4c78ad71a353846260803a95af10e419b83e107be390c70883a5074e00ec2d486b109810cde1988e9d1d42124c56b8ea90872100430f8d6f06b615f42ad8e13040a0cdc2eb8703194e003a754c62108012b5e21c83311d3a0e441c78ad70afa156c3128e13158a00ea742c1431d093a9e3868e1b91a21c1256bc3311d3a3a846b784fd133210e4249837b102e100430d838f07220e341ad82851d4e386c1028ad71ca13a9e6b7835b054611ec70f822d06821524752cb750a293a8e157818a9d430e4c21c4e9f8b4a286a23dc2a308f53a764c98330866f38d410286510caa119c365432f866e0cbc11e4e9b897e1b2a4ccc4f713313a6616682d5054e021274bc2fd11b53a4e3828aef1d2539f600584691cf93a460a1870d0b46251c01d82650c0d39a67488e690e2d3a561528e93854e003a748c9b7105a26c44154e8f823604741694e87806e3a1a731c30b1cc53a361868e62875f0a9c1d74ad7840600ec2eb8ad69c9f0a8472744398662124c40b84390e121694289843b1d1910e621c83311d1e050c2a385a31cea00ea747c4390662124c40b8e8d0876144c5ab85150dfe04fc71a83ac9d1b124c20384a10afe13dc4fa4e8391f60b3a70ac18711f60b5221cc37b087238547414e8b902e186c4798c9518693a260d886069d070cc47418493102e15fc27b843913ea2d5c28a8a47027e3a1e01c83ac93eb1454691855888731694198843900160f8473e44399d060cc46b7857d0926100421c839b1d0e156c709874f0d6227d2743c03b1d0b00dc09d8a470ab13a0e19889ad1326002c56c85590b4a384273ecad90ab139ce72087169c2739045dfc717110d2b66088813b01dd11ee40782d2866339f469c847b1d0a2b647398e1306623a0c69c84a1177e337e25f803a95b339f469c847b1c260cc4132839f1c6a2b645df86ff094210ec2188cdf0a02355c4804e8588f6384c1988caf1d03237c0074e7d88f6384c4d6854f11de2efe32983390aad2b6613288ab001d297e56c803a88f739f41988e1314be34e473f8e81001600ec5df84bf1c9a258423d4e818662384c52f8d391d023a0e1fc800e9d0312842ab80ef0052009c64a8d509cef22f401d447b88f639dc2004e7f8a9e154c2508e4d12c139f61988e1314be099471a8e75115611ec37f800f087610c4280804b120139ee41d82ff0ff539e6426883b1422222252fc9ad14be39d401d854f15fe12fc64d8e778056353a73ac265163e353a739c03b096e325a738c8df1cce153a4fbc2a713ed39be39a8de390ae378c44e4c7d909e31f44054e6d9a4615526f1c8971136378c4184e6b91f60b4a734c8510cb6214a71dc30110ad384e71d83311bf603b47098e6787c2003a732cde11735398e15082d09cc30c044264d3b9a76)))) (q (q (q (ReplayFast.packedGroup 6 0x33a4724454d831e0f841f181e71e110d7625884bf0de10b260fe825f1c7a00b20f3c017183e2c7c01d418f95ae0cc403b818f06ba079c63b854d0a11079e16481e70e06153432642c9950a121c542854d119e0d0c10282c895af063c03b833115ae29de1578a7695af0d7403b833103ce1534467833c950b155c19a86548a130abc284435d80ee063c6c5820511be0cc41ae8d4706750d760c7807706b6362a0c7cad706ba063c784435d80ee0d741578331150a2b1256bc35d00ee0cc476e80eb16f62b5c31084a1117600ec3598207034e09f41334ad7831e2b5c3134c978d661d3c7484b7b831e3b6a5b7c28d13652b162a78553090e03940164a8584020d6c19d435d80ee39c45bc81e6831f01dc198818f158a30c4542835d055e0834582c03b01d60d0a542c61b0c3a3b0236fc3670e550d7603b835d0c3e12840f3435d831e01dc2e783310c5210ec740835d0e0217b40f38651090e26b42a68205005a140408c833c86bb003c158870485930d7401641e7992e003a0c7c07703ce186c75784a1002e0b2430e8c97001e1004015818f1509100e398883b07121a6c413876d110d079e03b83310c12100c6fd80ed16de003c36f861f1d5e164c6688e411112221c3a98b0504d2396c0f383c6960b2dec43089cb1125079e0f38b049c9312ec25f86068dbf0abc6fd80e50c520ff4016820106760d141b386de96df1c1c724440380ee0b242028403135a00ac30f8c97002e153c0c7800f150b168c15785d31c7206d401d4177840205da0ecc1d904cd264e77c88708a1308341a142c980ee0cc415189930592124c27e8d6f101e2a1423d42c980ee264c164843b09f6128464b8b6f001e0a8c2e985089afb0a8c1ac8e1e96df0a8c3138d6b1d96189a164c0771326140403c82c916de3a9a164c9930a0201e4007807713260cc46448501010201e46be84870a9e0ff400f8627002e3c142d182c89afb0a8c6be4f058546188c1fe8d7d801e203c6be802c85930a8c0c1803b040e069c13e833b059207aa4c9c9931e0a10ec20145098a12153a785c56f10dd3c16202802b0052100c03b8331135a325c67282a31e16186c30f8f050ea6003c00b83590676081c14483c707960c5c0aa4f0b80ee26b464b800f18ee3c142a78f098b262224783ce170e613c161ff8e9e9c7338e401d4f038c9e2c7c36546178c2e220a780ce170bd53bfe0dc82ec9c330e0470c4efd9d8a37ec5238efb806e3932736ce6d0a2d3be62b788989def10244044ef5813600ea284c5090e0902f617680bd05e933ae47d8cea9de7214c00a882c9de3214400a882a9ddf01440074eed90aa15bc4244eeb993a214a774cc2903ce0f2a773c07d0a01307e2338c1e9dcb07fc771c277047920f641e87309dc30a8418582cc9dbb154c2ab85a9148d3b661938ed18252036a111c6d704461b4a75cc32b065209240fd4eb781be00b2759c03b01c639740164eb18d4a1d1a552c10f15493a8e0ed83c49aa7038c0074cdf878e2c161e5831b14dd192e5238ea90b521d1a218c03b160a003a03bc0771d4610c401b8017148e18de23086368863337c03b8ea30c96354c311843b08623ac41fe86369d633a8c4d68eb90a9d354e66f864b1aa63adc3144cdf80ee3a8c75885930c963acc2d28cde9d6701dc7518eb10b26192c1988ed11db21cac7598dfb021e10ec5188629196226644444ed99da201dc75184030c3e1cac1b78e609da301dc75185a51d613b2e18a82d0963f193c12f86548c0b0bec18287f08bd7213445b883a80ef18142d3864b0bd63b446a986230c0a3b743a98076907b20f434588411422214a41ec84f142220f203bc5a3007610ec2188eb907fa164c19880770a0235bc2a38ecb163d01de2d1803b00ee3b642c981ff0ca23b2e3428731111101de016811900ee044c7654ed98dfe175c76b4ecb8076003c767825907953ae64c98405135a00a401585571a462bc40048ecb1aa1181632585eb1da2354c76e86231a360ff4218843b0c0a156c27e8d6f0a262d5c3808ee11db23ae2770c1871cd53ae644c888f113a3ae448846058a9e119c2808e7f0c0a3b7e01a86ca9dbb192c2f58ed11aa63b6e56b86229db31f944264e5d8d7a07fc3284d538c3e2b142e78e5d09421004757864f1aa61ae409e803a95071c1c5414ed18bd6192c31486251d6f10ec21885cf158a1c343fc85a70076370c328860703fe25ea72ec5cf158a264c20289ad0056195400b82091aa1396672c88509c9316942f94e3f9c8238fc4434e1d8d8206bc30346df9c821c6444345f38e923aa42a745eb8c960cc42f988ab0dbe392470e8dfb1d66164c09e843b09f6100431180291a4628c42f58e5d111139be0c382cc9cbb221c72e8eb71cdd3b3616781e305a53a2e2c98cdf91122f6e34487308dbf1b7c455c55b1c251b7e7248e1d0dbe10ec2838e8b0802188c36081af00561c1c582821317b517ce32583310c5210ec21888ab19be3acc27e8d6f1cc2222431285f30ff22e6c007859301463aea2f9c2a50be606141174eb39c3a37ec76185009d5312e4523422f845e0b4a66fc625132610144d680290a9e155c00b85931a4628c42f58e7893332bd442648ab8c962b5c31446df9c3a37ec28085ab1c99192e66f83311156192c2498999132613f46b788171d520a1473088fb0dbe3acc36e83cb130e) (ReplayFast.packedGroup 6 0xdec1c18387109a20ec15183591172321c0758ab717be00ea002c86b0c56109c36786091c42166c2ce85210eae1c6c11481990d3e00cc3bd88ad0fc21f1c333800509022e8a0ccc4cb0bc206646c68b990ff50fbe443886b0c12209c1f786f70b8a171c6088e210a421d5c46b871b09de1d741a88d7498230d4c65b43ef90d6109c7108aa90b36167429088d70e360d44608869f0ef60fbc3e380049823132c2f0819907dd0a7e14f88828fa7009446387d3115a134458ac1230b792c2e1168ce68bc714843ab856f14b62c8c585419586f62ef2002c005032a103c2f1429f853e220223bc47707b2103c22987ab0f890c8625383db081d0a7e4c788130d2a2c5456986270c120a7c7658eda853f0ad4213886b110e1a5456987311012380c51f84cb1206129c5b6812f164a1dec37e87c71dc60a7c1908c109dc7000c2074edd86be1ca258ac609162a220a765c7311d96177a58ac8811dba0b5c56986951026209c39888091c06240c253812f162a0e2a76ec88115a61a5476dc81313da20ea765c4090b2614c45ab4ec18b9a0bba75fc0790a093aee4498b450da53ab642988b710813a863bb87e69d3f15e42bb876a914714dc4514097812e003a219c51b0866145a748c26f0dad10b669b8d6f085933de0408cf6824b04b40924e8b86960a3c1934125824a02d2740c80b05fa20ca73cc3011041396e6c18dce9c7b360c2ab864708d2351e1a08ca71a8d08c61ad82310675387624b854e9c2321944e688989c131d4c1e74dfb8d121cca6e7c2a91b9d364e38c889c9a6f35bc2a9485990ca15bc42c4439887222ea695c5a91a6d34961c9833a994f0ac46534cf79ade1412666cd6f04e9326e2a9854f01ca11740164c7181da237c123833d0ab235bc08e84890b2131362828c4d09fd05de1ad8a8702ed30a620983e8984b0c5c6c94bd38d522f4a546ce351519307e660851a97bf119c61242c9871e0b22585cd770e3527d61a8871a8dcf1cd439882510ab635bc38d85b9042e33da30bc69f0eed16363bb87b104e110e6231800e8667118c01d43318056349213ac5210871076649e834104ba08420e3c8fb0479063e01d80eb0ab101de0c78493102e01dc0e381d909ee1fe20ecc18f0926205c03b81c7080e10ec3fc407780ee063c24984070876205c74f8077135a063c24981c70dce160c203843b102e27d403b89ad031e124c0e386e70ab223547218c9b102e0cc41b38e9d01d60ccc312858d098200ec13a81d8866701dc4d6818f0926071c373855901d623541b384071c86205c19886210e4a1b7430b83328dcf01dc0e38d1a8bdb061c1684077831e15f42ad83310bda188c1fc80771c2635bc37387030bae091c467c0ed001d1b9e74e854b119d17b60c78d6f0afe13dc0e384930662205c28987010bda0f841fc855913ea189c07582831b06337c19d86e70dba185e0fe8e108bdb071c0c784f70926205c28987011ade0cc403b8c7101da003c1008d830675062e6c1820514ee062c2a4c2851b0608f2170c4cf10c909e6409861710b9071e61485a50662063c2a482e111aa307c57885ed04f20f8c1ef8e8b0e1a3a2c2c9888913321cc434281c68c9b097c32648e992260f2c5ef83c68bdb0d9c47442e19852063c2ad8e1304f3063c24982791852164c2d284071112186c78342799852063c2ad857d1c2634ac0c78d6f0afe13dc60f83f907c60f7c2c983311d3e2bc413c82e1199a39e2173cb0b05fa3ab2170c5931cf21c4475e809f0e0a0b84173801f150239840f582370bd934ae198818f0a9235bc2498af103fa33a66c1833e9853307c1f1818f0a8e2c7c5784c1f831e0cc403b8493080a15246b788cf96f6233c1234b7b855e08041a14af18b46382256bc4bf0d912a162b788368d5f0cec12983c6859309fc1e5418f831e0f84164854e8bdb0a1c18783c48807312c69542c9831e0f8400582c90806155c00b8c4b0e5510e62948858880716940c783e10aae0b241f181e71d8a005c198843900162bc408580271896164c00685ed03122224201899906120b522f6c7531dd110e6198818f05920f8400b85570016312c578810b0871153638781c68873164c61484390c42153221ccc29087218742a6c8891d7e3aea21cc627050e0f141878e7888073bcc4f08ef085930b241af872b0593169416443358e0e3872199c4391b1d0b260c783e10aae005c16484030b4600ec1f183310a9a0ccc19a8d8307ee18a438281af04f617b4133454d81ca168c01d83310a9a00b41fb862904f61aba2a6ca8503fa153421cc43906752a1614086af8ea6337a2a6c1fd1dc5100e164818f07c20f8c0f38e8a8593063c1f083e303ce005c2ab82c91e12100c1f0855706660f8c55c44039e121b7407283e307be0034198840305460cec2a6802b0422193612d8c3488070f8c75088890b26383420188828a9b153401641d983fa076411e454d83fa0742164c18f07c20f8c0f3855701ca005c198854d0c3a1abc151835907c60cec326825305911936006864d04211abe2a6818f07c2005c2d1803b0d5e2a142468e90950b15340c783e1002e155c07283e303ce18741988d83001a062c1f183df150a00b42468ea115ae1abc378825304aa0cec380860695af003401d821103760cec3808e48950b0f8c3268279059208f2326c03b06ba08ac19d87010552)) (q (ReplayFast.packedGroup 6 0x1cc41b7872b117e0c542c98caf1576154c0c18d5283330014312862302be2204442868b0036074445f81530ce61cc42c9853513d206642f541d1800a1894311815f110a220434581d11102221434587310b2618dc2a741d18636006c2c088d5122619cc1408c7100ee14d4614800f013231dc06681d10bd5234e46987269897154c21980511895329e10288c3194d32de68e84dd0966193a653c28118e2003c63bc205194d305e12d816d038507465ac815103a12ff629b84fe979b12e43654abb86de0b3416a82a506de1cac33888bf0ce62aec03a8ec508d2003a55dc0e51576339a5d0c31506de15f446a8583030e3a620afc15f11112e663ea8d7482bf0014311862502be209c443888511021a2c0e286090eea2aa43988be10e66164c2ce837b16ae2afc121883b1b6a0c3c38880e31106388c6144b5780662c4c3da8e9082bf221c002888511021a2c3a986230c4a182439887330b2616741bd8ba102be14c45ab85eb06b224f45378ee882bf221434588870e621d4c4358e210eae1c6c3328663068a057c7748b9910992e865f082b50d1614d44e18b5910d6388441d87570a421c6c55f8a7d116e198c6bb8105174222b25ccca6f12792e1e4f8888e938736844e183f91d29270e6d089c31bea387a5b4cb6910d52d5e5ab84130995038e38880e296d3149c3fd47a7834e37920b0c7330dfa09340b087a68227044c08a82ce94e71c045398e94969715f415d4a458ea21ca41e7815312a900160028888938714dc64449bf80f214c4281429d96d20a743aa49a9840206146c748fd855e0d023e8c143170d1eae12e833c8dcf07f419d410f8afa26a465f872312aa29140878df88d53348c28d466f8012021228fc315030e07aa0fcc7a90f5607e44df4005931e0012265c711061e038e1a186c3001d001600280e31e0d0d0e1558cdc800b132c07180050c42220442e88870a52296c398873512b22d2c373868506f60d0c4268a11166e20ec1a687190cb2089c03b830f109a2edc33787fb104e0c1447e4343910e038c002862110ba132c294873506f61cc434286e7065e0d0c28f800e8cdf377428280811d8a2adc2308bcd11f62a043c045e38e22305a28fc5d508d232bc5fe8af083a32f5c0e844cb81c6147c26588870d522132265c8870e621cd4342837b065e0d0c00785d508d21f54327865704162bc4265451f910e038c00282b50c422174435851f0bc5185e27a84ef00d2270a0d1c66f1731057e2cd859d0f361f443b586170e65038e0028621038a182429d80e315a6220470b885d1106221c4e48809120609342538b6d081604bc3bd87a90f561e944df815f03460e040fc866104361c622a4c02b030e0a8c67540e38b26001431080e30cb219bc55b85491c8e221a2a4cd6f1a6e153c0f1c10d038f128428240e38a92164c0e3896f03c635bc0718d3683c71524426888703c61aa64138e21136d078e2a481c712de164c0f1855301c7153c230802d01be038c1b5800e83c700144438e21062a1c6c1a286a9054e078a354c96f001e060c16a811b0d510dae2eb8bdf06d600ea0f1cc7708c200b408d81e31d1d31de1538559009a3b320f1c1e3059d25be00685d51b791aa615281831c150dae3548ece838f01dc2a4862b0b26001431086cf042e0a0c443884d0b361e6c0e3836b104e26dc5ec857312d50dae426802b042e368400f836b0ab615cc5e687d112dd0dae0c389b918e23b9477083151975071e42688871c421f941988caf000a0a0c015818706d6154c0748a5f03fe071a1b5c00f06d631c60c08203047915262c985490cde221c265c659099515262c980051a86221c6388d750a92156c46f85530a9e32dc0074c71910e00142c98d431c421c6c1a285491b1631dc106820b001e31c4076859108c2156263bcd47194e1644007846118ed152601582050e360d142a48ca70302003a65bc0eb08ce32da638c11b01ca1564233800f056231c4699803a9a8f039408e8d469a8717542348bdf17a6063a69fc0e50ab1339e1518d3f005932de2eb8bd300752e661b08283040a061c11e4a6581d6091c69b434381da0ac463889290686169c4b0c20b00750cbe2eb82af14c90a7e09185ba83170ac463840058c4e0a7c0028cb703161964335866f156e221c6b78961104e2f64673884c831701dc002829f0c4e350c180884d065e350c14f80050602213403b8627196e164c5cc86850e660dec0c58d759ade362a6a1c29f000a01dc3138cb711f614c415d85031ade01e41428c29001e080c71b4c298baa11a46144ce781ca38f24b0cd6f19ee02044b0432f8e621a141974c198e223062197ccb7065e0aea65bc66d08c213641fe857b09312e8e19082d90df92e666c1859317460cbc6c58285040a2e2c728432f9b0635bc5cc818b050a0cba5e6c553195e3afc2828ec91c5d2e8e40782a305762e666b782051732194a002c881131e00125ccc54b06811f4e5d7872a800b001431384270d9e21ac4438e210a42296c3ab871b0e6225642db82290d3e11f43e947d18f362cda268c7d109a11e562bc87948fc31f445e644cb8e2e156c6c543ef91f60a841c68c87067608140164005853e189c4408813131e00120ccc8d51b15001644383ef10d600142e086f7033238842cd859d0a421d5c38d84ef09e222b411484811a85066611f869f0e66) (ReplayFast.packedGroup 6 0x145c76f84171dc53ba62248447091a1372771cb751a53156469485529a2f111c1f18d0c873f0aa41cf8d169dbf144c28b83e516ea1562769c5131982153a4b9c09f12e53ace24a84069bd30f341e38cbb822a0552604c5ab00752fee407802d01ca07625bfc60d181123163318b7e8bb315c40a5c14b0b7105ee2ec817a8b570e9c2d542b1918a0ac40768bfa8b5703ac28480350b5632ec6f2c469031d231635e820b118a17542348656917716a460e84670d7622ec2ac83311bda0ce43294d3f8e6a1cc41bd8685065d2f7e2338d3f17bd36e61898de894a31bcc52886ec9a230e6c6884cff80160034159495789b2255a034c06919fd1db634d876c98e71df463947bf8e1a1efa4e9c0e913a532362978c8c839b18640e64ae386da2b8a689c3191b71151626f854499531b3c6f249db8e1e276a643c7091a250ab61568ca886c70d8c64344298a5e10a24e9c9d31d651abe1c786ae83b30a8c0ec4177855e05da0b7c5d302dd36ce3888db29b8b1c346e24ae3804e2b8a557c2a3155d1fae15a87ea833b171c0ce4e3989fa3bf26e0c2af1c7117e62fc8dc09c07170c7014d5b8b4a356a62fc70718bd0c8e0dc8322918b1af4462451f8502147a6f2c5db1bc939f63878efe9ca70a3c7694e019cfa32ba4edc5d313b530be3848c2e9baf0c3c7004cd38e16334a6a4c7111bad19fe24b867e9a8b1c1c6a24ca98e2232a2482c70d12092f461818bd0990f0a846434c3f877230fa684c1b902f92c0e2eb8b02997f1d3c65f4bef8612394a5e2c0391a9111ce2398bee92571c1c5e244e78476139a347c31b1a110676347819d0bc11a5e34b81a112553ae601f8eb89d9b122c33e4ead91361a247564ecb8dea2b1c26d4e9983ea07c413d81c280bb01743aa4e91963e311432a4e7f809a04340424e3d892e123c37a4e3786da046c16c4e2f8b0223545d782390e49388e13081c29c3b2264345889c9bf3221434588889beb00dc76f4ded892e1a0a2f6cebf054e01e42f68d6e8bd717ac4444de58d121a1c44b4db59b6a145a6decded109136d62898cc113f5363e70b88889abb21bc34a88749ab315f41794c4b8e1228643a28d431a1d27ee2a78d590ab1262e6578bb50aa51ce625c846c886715f41eb41818302001439c8b891aba188c0c080051316154c384843313f6348c6258a5d0e55262e0c0800513161c7c0e8498b830200143a6898a94e31c2c1d4874893f71c244fd8a709b1b00dc005846301de156239cc74d0e71362e050803a9abb06040028b338e9a2cca6a3c1871dc12b2e01b80350d8d274e35d8aca80a301444e985590912154a6a1c4bd1ab934ce198855295e7170c5794d1588ce1f5266ec70b07321d2239cc7090e721d120c0c0050e1206023edc4670fb506060c080050e8a1d0439cc26513f623e46ae803a841f04d409f80cc8303221c5c4820f03023904723420f910e2e24311820f0302001466e86bd0e72189468a803b0aa604e42194d158ab61c6c1a286bd0866388c614803b014204e4007855908c2164408d884d136e209c67bc31503060b52673c3151d05337610780050e1233740024181910e2e240c0820f19ee1b1c01a8ce699ef2e240c0867900ee39043118625000a33dc1ce87490e02391438b83450ab6154c28284ff026214dc1e98315078a07841664cf797120604673ce41140a2efa66ecb570e9106061078b890c4618940c08004999f0a041e24bbf9cfe0f5a5abc39b087f0e7401d41818e1210cc7118c29087e29c435e803b014204e400785530ab234dc10181810ab6190c140823d068a1c6c443443f87362d5a107cb89041e390431180050e1210cc20b8d5b0a2612e429a874907322dd42a9855b177d10f63848d3c841f2e240028467087a083c70e8683066222f2107cb8908ce001435d80390c46193c32986ff0bae083c2ac80271a4610ca21ec467000a1aec01c80370c46189445e85590afe35bc5188e4d01de1f5400482810dfe1d241cc83b50766070c1678ccf047207ac21f843d0a05333e03b86530a062a2421f81ea997f1acc1cd874699770e9c0c5800e994f04c401d4c8f8912156263bc5530a0a04ec7264b9988ce2e624d4c36113512f7e55b8bde983f1c245384b89800a1d3c5c442d18a0a1f5c16881851add306e7858894982b1c2c60a4b898b4a1c240e88d2b18361acc5abc9fb00752aee1d4874293f7169409f813b0ab21c242198c1e918b0e94197800e8c6f1c2c68a43d78aa6393428241e78baa11a40f34321804e33da16cc701059d0886380807b1cad079618c80cf03ca0b520e8c5a5143106661ce85ab0e8d058604c800e800b0014444415f8d1e1b441eb88ac800b001431184270c4a0714304888511021a2c0af8ad3110620244628a1312062f842ce824d0eca1f2419086fd05b205820afc0050c4a057c44088850d1607143048199132a1fec0e88827060a18dc55d86590ce222fc33986d5199e03dc110884d102a2a7c5ab821f868e087c520422181ee196436a830501ca362c72d859310760a345f98c8f16ae088410f89fa95771824002862502be2214440868b0c4606644ca81d1104e18dc3fd8305038a01dc668884d051e205454f806317c22d5c1a382bb136621aa31bc7fb104e0c142ad857d0b0223544358913042e19cc0338ca709ea21341a48be10e662e2459b41d19742))) (q (q (ReplayFast.packedGroup 6 0x384a324c89511322bcc44746398e0a0a9400741f783ee080471f41f7836a18e41008e390a6207da236c4b507ca34a20b7c00d08da1ce425a816e8c7319240da85a5085d11ee18d8adc885f2ff421742018c7216940da88df07f20ff41008d6f09fa3ca423d80ed030a003a100c1b507fa203c1518e71158a080469248df8c720a8c3e98d6f06c21b9c12385a5036a10f401d46e7874a1b9a3eccc9b180d1f4e15d81b48dbf2d2c0da4247874e03ac12346398c7219262be88aa8c7316942a781b511be154c0728c4d0c1f10f452344798fa6297433e8a3108f117be0a48b1288ff390431c8e59110d11e63e98baf1acd10ce23f84790b6d10b620a83e8855f189400e8444845f2e2c01c8467055e003c3298afd00f2311411741b5886617bc0da8b89085a1a942d28c1f1c02183c2128649027e243a307c6a5117a119c2bf8d6f1ab62adc257860e81bf32bc2a7855308c2037c55b8ec88c9310b42d286a50c9215fc2bd8ab709b61d3c3754649995e3abc1eb45ef836a10b42d28d75005617ba219c5a5085a06d44d88a070dbe1c246da8aef0a3a14cc4c584330fb200dc52b86490ab635bc0e1885d087e1c6c00f84eb109a0d3c38b8885042e198c3fd876f0a3e133c3e08dd3102510ce21685a50e122bbc2198886931706d444047d9885a16940da870915de36d401d8c87117a24a423382af183a003c2bf857b09f228c41da8ce70fb110ce2be898b086519262d2842d0e16337415080f915d63a4c007864901d215622d4c6bb08ce23d42d44a078dbe278c503888694cb26dc4234a57995e154c2128139121d281e21681b50e1216946da8533109a3c9c217855b0fc9278e2d282148dbf26c42d2842d1aea1b7c1c9835b0a1229dc2d4803a8dbf15f433986de936310b435e839b183d10ce2be8433195e3aba4c8c74d166923de768832a8c1f194c11586ee887f182c3078862885b16940da842d0ab615f4384843f10cb227c7208717111e219444a8c4f113110fe65f874f0e8a34ac21f45ed874617b2141c283030e07d2360c4c313c517be1c98b890e9e0a143a387450d621c0426d82310de917b61548c15048e1acc3588e068863183c42e442d885a06d42d2854f1982154c3848ed30a3614cc09c803b16ea12e466e442d836a16942a78cc10aa600e401a8a4707361c24769851b0a66307c3a28b751a0a097c1eb841f8552295c5d342158e9a35620e8c07f05a906d60da85a5150607447008eaf1e71074635a85cf0b4a3c7c5cc88e3007506d60da86ab0e9e07420dac5a5042a1afc360803b036a17445b9823d81d234a20dac1b5083e15f472082150d82169435f857b007635bc2ad86850e0e10b428984f91c2208f44c883151c2910b62be855b084234a4074800f0e0a0a9411e441f842a06d42d287070a9e154c25083d718da04e45b989170a2e108400785330e7200ac38282a5085908560da85ef0b4a307c2f68431083e3abc63b84330ab608546b744318b4a17b4799803a836b17bc2d287071e3e29947968ac10d7e281c5b981b50ab635bc2bd857d08620e9c075824716f6360c674828b1bc208ac28d8603011604cc0c883c505ee0b7c4208843136220fa218c6bf0e0e22cc47b8430836b1c1c2a98f1701d606d2560c5a50e0e290a2f7c6090bde156c2be8e4115823cd42be85a51e66156c3838c1f03a233741ce83b3076a00ec211851b0a2614cc27c89a5059e08f2560c5ef0afa1694720855b0c121c1c79a8a428bdf1694383854f0aa6128479d8f310bde2b045df4f318b4a3cc279dc5a50aa61c1c78f80eb00761afc5214f39950631dc79bc6b51506173c6b78d151e6610fa728c61310b917b638380371ca1085638387490e8219e4799839d07660ed41db88b3007617b410a8d27001e174c789421580121f6410a45ed8bda3c4c3818e6f047917b669385ed047b39a444341d585020f140ea823c9e6b1a14708c7171c213cce1cd8d449e631c1c63b87489e5f22144e6885c821f1d2c08748b38ba222cc01d4f2d9e3e3abc250818f083f1c1c2e8841e94cb3c7c60a83a305521afc532803a88731c1c78985d3087128ae0a88a2a93f727ec2368d290052348a795c1af0c013ca6151847b06c208b41a04e518e9204ec694855907ca2b9a10ac2151ca13c9e75784f7195d16a62d486bb08ce2e642ac85d5119d0ace005800d05662baa792cec50a013c8e2508c930cad25362d4894c98c31ae46304f219e260f9478a4a5594aa1f5a473c6b90cad0abe2ac854f022236320dac5d3055e00ec47386c103693c7e1d28d44883f1afc20f85fc933f267c01d4f1d8926101a78dc4bb097e17f25c7cb8f1111281e0768a0711bd323e25c84b513b5281e6478a0691f33c544a388f90bfd3c6613286c89e2f153c2a980eb1e2a0f9400748b3883e22ca199c039006e0ccc2a74ddb904e0a3441d4b058c0617f413186c88863376c21841b58bfe06d40b68b049e2b180c68285fc9e2712e425a85fc9e2317fc25e86029e1f12d42204f0d8b8618ea784c2390319326e46f820703fa326c0074de5803e07d2284cde501d6062c284800e9bcb00d401b8de49e0f0e4c3a24de984fe0e546f44f058052009c3414eff84c6195a6aecd5d10d90be617c89ee84fb09f40d681f29dfb1c0c17a47ab8f560d0277cc58312a93bc6710871a9dc709f40f94edf8a26) (ReplayFast.packedGroup 6 0x2394156824685a301743a6894c84fb0fac27a405d85a2107c13e85a500a200ec041839d075e10bc5b4827d0106107c2d28d1b00a21c2401d85ab05a20e741d7842f087230a460f8685113e347c435805d081237c46ad8917055e003c23081390aa6156c2c8811d023633dc2f9405d9102177c443884d0dee17142e388851c421fec1eb805d09e110e638480830a7236d2217c5ab0e12020c04e8403121e295c21283311bda25ba20fcb3304f9100e04e8be285a31694028827d00760e74541427d8b4a0144384803b04fa307c3a284030b4a0144384803b04fa107c1688dbf183e1a14170841b122e04e4455855285c322147208e511d761b4c64e82e084fb04fc09d827d121d107e2d287091465100e3a786c6855b169415643d988ce173c4788d1515da25ec2ff43d78efa3a7c63943af8e9e3ac21d2c16d03750de638583a3183a142401d422f95a6227c2f0822e85e71a3c0b281c285c7036c19542d1810621aa158c5d30fad0ab63a6839306be1d143928701046223544ad426d845a084212fc65d04da1b5211ec5d303563c42100c88503ef185440941c19ca222120dac00b047903a6290884880a316941d785a5197e169401c81f70106070438480351e66347c10086851a1e34140288def055a349c2268a4701d206d45698e41113e3cbc1578dab08fd03a601c89fb01d2003a028c8850382020c2d281f70e1208043428f3304be14ec01c82b1006a08bc3058ad305a2177c0288409121d0ac6436887310de228432d87e70e2e2bcc36989ff0f9615cc1ec849d08a5097e42488551dd621420e0c5a503822ccc12f41c1942a070212fc1f70b4a24ac123c74d189507de1d281f70d66307a0fbc3a5006a00e42d28709183e1d14682825f083e22140fb85a5074a020c15882470e12307c01a868503163c7c168c60b15a639042ef86d30812133c6af888710b239ca123c3a50b4a07dc0418f1f056221b460f86b3045d07de2d281f6847b104c6af422f911a223c64e888a83ef0e943a6835f0e8a1c040fb41c18d662e243a581c104ae1bb477c82f2842b347465141f78fb21b9c46a41c18d661d2c3a341b587ca349a08ac3c7079a360c47d823b022a0de20ccc70b1575043e218888081df187c79540df887e217c309888c8107020c07786a5036a060406f857f1ade2adc3a7810e81bf03bc2d280830d4a037c0fb8e76831f293c16e8843103e26dc419410f850a1bb2077c083021e06d40c085a5033232fc3a780ef07f20ff40c788fb048e153c2ac8d6f050a261411e8ca715b20f2a0bdcc3b079503be11781b503320f5c2d280830302070438580ef0d6610ba077c2a10e16020c0da8a710e920eac01d80ef02f601e46b8840305c60b42077c57f1b1a135c4518d6f1a4e03bc007846d042a061422284f91cc600720e0c1b50332228c0e0422f836a066445183d71ade1694117808287af06d42d2854f0c1e1f4a0ccc5a5036a020c0c0810f03320ff465f874f048e153c6b78285130a00ec7428a0a848f1d3c7548a4709ae261437582850d01063e041874f197e0e4c3a3864b0d62063a0ccc5a5036a020c0c081f7048e1d3c0cc86b100760e74505419981061d3c0da819907ae35bc1428985007508f611e803a885f1ac401d85311859100e0d88d70838316940e0427d88da1562123c1f70b4a06d4041874f07261d1c3a286b10e0210bc6b78247007508be2f681c0842b135c78741f78106169465f41c1836a1c242988ede836714dc5a041818c362e22074c70b075206cc15582f481430c4c00d827c810703a40da818107fa020c2d281c1054e01e44c88479014207dc697803b14be1aec1178d6e83ef06d40c083fd0106070407485a51322028435e86bf0dfe0802050c0a10d0507060da81810b4a18e404183fd07f203a40fb8215001e1b7c2eb82a50406061467581c0842b060404185a503ee03a421c803a83ef03a40da83f907fa085421c803505621af40078ecf054a1a0c11d823908060b4c27e8552814308ec11c89f68107169404180e9036a1c2421e85310a2e02840fb46bf93a6397469b4479856211e231cc1b507fa03a43838f371506173c35a88bd1a7216a64a388f9102e181a041c0e90b4a020c21cc5a90c71020e0da81810b4a0ff407489e3087216ac36f80270d7e020c29885010ab617ca35fc1b50872169429b86be8dbf3adc69b44398b4a03a438481f780761af41004181836a06044df818101d206d43848c2915de003a0c0c5a5087206d40c08709087a14c46c58516830306d40c081f68be721343f28886830316943e9843901d23cdc2be857b0be618e426e81808d7f1c2468c4639806e119c69345f381d211e62d48c08887303a41d7c6bd0e1208061cd874883ef14c43f64181830206d429b8503089602ec501416f94de0f12074c1b50dbe169410081f701d20ff423c88ab1c82153c2268883110a2bcc44040e98e0e03a415086bf0e0903a60da83fd08f23ccc383867900ee38e41fc84390afe13dc0748d1d0a963aa4523816f08da1d246b88e6708920ebc0eb81ba81d31c1c2ac85f301d22dcc31c45f38ab206d4693803b146200246b88ce7037510e6383854f0be63aa45238741087223ec1da8739854e0b3a23cce390afa154c2a78cf908f11afe66e870b1e661afc2e885f71a5227ec17a813b00751b7e3e9855b0dbe)) (q (ReplayFast.packedGroup 6 0x3c6c30e81ba8fcf03bc01d422b84560a221f1c3e3001a00ac24a8d508fcb0c345de47d991d62cf23e9c37b14751f0e0b281ba8f4f027448342518e62094439a477d863624c21d5c3ab00751d5604088be8e8f0a8c1b28d8519011b7e58b8ee886eb0dd43924433886613ba369c9590d3a129c2f246c58df61bdc30889ed0e5e3a5a35fc91906011aee5c9824b0b711a962b089f48d1f05242634681804e08146b0465d8ea22b32318c8750ade22722fcc09d0132267c00740d78e1a17f406b8b7287e71c3428881411e29019603284f085230a8415289a51bc217e211bcd550c0500960e48b4f013a23ca001c4df181a1c5c2778229020a12043b58763004a1e243e187e30c62000c03582b7046e0a4437e400380060fca318c4df09de12041f68667046e01ac020803f0dfa18c42a2423789de120446b82370ea9196e001803f0a8a2a3c251845480971f5c0258a548c972a144214649835a334a30ac597107117e60a085128a57165c295449d8a32144c0a0849c8bdb0da4468833c89e739bc01644b5908e14ac429449d9aae029c280800b0b0a100223dc1b112091036205840d115d052e2b1814a8523172433342378522285c33341d592f63bfa0c6c01b063612d41438dff0d1e00ec0a8818d047208b411b81d50a6a083a0c6c01b000a0a1c18d8dff0d1e06ac0c643eb89b2127435684950ddd0bce38183e8800b14d400240958636006c17981f2800b025418d801b019611ec0388151000a0fac2fc8b9d0a290fae00280951b35001604a801b0636032c03f8059000a2c5c25d84b10c3e169422183eb10d6148427984df10ed001604a847b02a2006c18d80cb00e217e45ce801b0636025423d81510bf2032c0388615000a17b22fcc1830f4e00ea2f6c01b06360254065846d80e2003a002c00d00761b145eb8b9b0a321c242d880051d3237dc56743ff830e3a6204ac31b003614d404a846d0b4a270c04c809f013a18541ff836f08fe003c209864914e6357c4c082cd0dfe02e40c381e1005a0f141fb85ed0bf2110a324c535012a11b42d289c30c2a0ffc04c847f001e104c324809d013e006c2d880390962070c221851f07ee00b2324c36f0e9a335431cc725092e162a1ffc3ff0c9217b604e8099012a11b42d285350c2a03c404f831b003618e4325827b04c207ac28f8183005a003c1fb845f082617b41f4464b80760eb420b835905460d04102820d005a003c1fb8ad48c730e6c01d84170c7119262368095138616943108e13152a221a31cc5ad1435185618d807b0c1f054c55e45f99c860fa424284ad08dd17b6209809d013e025423685a50a6a006c37f83e3036a110c258803b073616c21ffc46d012a270c04e80990b4a14d418d801b07fe17b420984430bf2134c242803b07d209ec30786050789183e38180b9059e18161a28da9110d17e629a831b0be62af40a9843e8be70c6c03d80b90a1117b674a800f03061e9c01d84170886134c47d82cc87ff027404f8099012a0c6c00d83ff0172054c2f6803b087e0fdc00781830f4d17b601c85ed001a0fdc0e1851f005917b674a8d6c8b57164c41e43ff938611b41ff83eb012a027c04e80990b4a188429a831b00362af402c807b0a120fdc76a815703061e9c01d85ab10d61d4c1e4852106b213cc42686f709be138443e887b053a1f9a2d5c7090b5a357a2d2c051000911fe0c182a506de382a236c09d0a6a11fc23685a5082e00ea2d2c53508da09ec347818301322e7223fc0950a6a0c6c00d807f00f602e42d28ed508fe104c22345a5801a060c4bb803b082e343223fced507ee23ec016828108fd025629a831b0036187c25a809500761064236844900fe12cc68b894a812b187c18d801b1a6214d404a813f02a2003c55e841500f61124223848d0a1323ec667802c896b06bc13d81f2893b1064269844488ff11e40f983c505d2070a23cc039006a09ec0f98947078911b618d801b157a11242238153091a10fe47d8da3005910e60c181a903e110be75a8734883f010408288c0875f137c43f43a385460b3c63a8081047200b21bcc7010e063a2219cc57d0b2e212a170c2e1103a22442e18ca916cd0b8634488b7109e38a440542d181761452156c8850b260ab4157c05111110ab64f08882848f2e3c2f5423b9332225a117c23504760f2a0ccc65f0cc21dba0c7c66317e1062e3898e7281db1acc0cc40838bf230ba02ec0eb1a51014602885a500ba350c60f83990b4a01740288d4314321d3c60f8247010603b423388bd066237b46a740ed8b4a01740288d4314321d3c04182471c8203b46ad844d031622043248e7318362bcc4c9418b80ba01442d28d4314321d3c0768d5b08c61c24289890f0116307c1d983b506f6091c01b818b0a6a2dd46ab89a50aa6156c167818f0c0a39a4417418b8e12144c48780830a7202645b98dc5001e17f40d5862881db091c02e85a5082e12d4211854f0ab62192028c083048e017438480510b4a03b41bc83a3182a2e0c35884b9097a12cc2a78559121e144c072809f0b2214e42498c150d0a0aa443582af045e064466940ed848e0174384808303161aec2338929183a22ec47a80e501da0ce40078ab71185062e123805d006e1c242d28083055a0e4c60f818b10d61a143588d5f05c10ab602e87090b4a12f4521424796660b4402e87090b4a) (ReplayFast.packedGroup 6 0x62208bcf1b1e29031e5b0888880e30c540638071022e003c1528a9a822f108406380710216001403a8eb30b9e0c5408b86b7029e078430381ab001e11940e9c2f30599045e06380710216001403a8eb30b9e0c5408b814f03c217f430381af03b6074c01d8151073a38220f0c7010599053e11c81830d06003c24583e8822f031c038810b000a3acc2e783150c86045c38083e91ad60b3208bc5cf062a045c16682f31d25045e2e782c70e0903d61c8833a818f0c5403a8f05087e122c08580051d660c5439c831519ee20e416740a7872200ea03ac31506de01d40518117014e19c445f867302a6088403d8c2505aa33dc5f782a3054e003c0a7874d0e3e047c06383c51a9a04ec1d680f508d2239a063c27b03c2077c2378139018d053e1e783c904f607840ef8bc908dd045e1b78315050e1d444aa8915022e2912053c31500ea00141b7810b014e358c1678cf71d9a3acc1538e951bc20bca053c10b00ea001403d8eb300e211fc00780a70e9a0c54051836f029e1c346f083e9091614242f980c50a31074e0d781db145600ea0a7c071029e0c540e98963059a31bc74387011bc230d4257894683a70b1c55c414f813e36da053c31500ea028c1b7810b029e029c15081b11b6e36ec5f78ee10172342c0f083ce829f014466a849714ba162a053c07506de0c5452e80a7054624cc24b843f005a0a041e783c70186054474389470a3d029e18a836f18820b32051c7030ba2174c2368980810b04d474388f880eb042c03a82a1036236dc6dd8bef1baa0f640518b73010a30d435b8dc914b901d60858075029e187c29c80a6829f1c340a7836f02160c5449984971b5e0b541678cf7087e1c0c6f081170c06074c1e74075829e0dbc18a82a713020b3403a8239005a125c4994291900a0bfc422414f82160c540a7861f0a721c3436480a70012002c15389810e0a17a476b40a786de0c540538291059a060c73242918e1a0a946f08518814f1c341b78315014e04fc09983c503c20a4416646c98e1a0a846db80a316e61c120a7c70d0ea21d341b78315029e2b94364870305420a9c74a8de1160a00dc78d8a2e8d930dbc18a8ae50ea21d3408589810e0a39fc2e88aaf1daa374412346a98a36145c20d8538829f173c38288bf0e3e053c03a85cf0e9a0a9415182a11bc217f42f8c6850bd512be0a18a48829f173c63088bf06de0c5416a82cf19ee0a8c153800f1bc211bc301814f03a612ba237c5cf00763c845e0410b82160a0c24a84971d7e11bc2e98ab88b53187414381ec88df042c14184950916003c2e8883087b317346dd4283862a2c4447d84f282170c5415282a70216003c1ec846f050612545dd843f00fe0b1c2d4428388de042c1ec82a7054a1c0c00783150cf20a1c141848b092e10b4282807f058e3792141c46f02160f6433c828717761c0415382a50e06003c18a88fb087e00b403f8283003e105421685fd1e421b6c3f6446f82160f6438082a7054a1c0c0078315124617c452e88730cfa10fc11c807f0cfa0a040fa81ed003e06bc20a842d0bfa3c4c364805108dd17c618a849514ba19f421f823900fe16a2085c2a10e020c5430e861f0d52125440b85f10216297421f807f09f61272085c755021517c630f84950802187433c8c590fd2042c2f8807f003e147a354c6a910e7122c15382a510731c0c00788319bc20fa2354c61f0c3a0a9c15082a3054a1c0418a88fb106219e452e867d001e10fc140807f003e147c2fa85f105e620e4439846f055a2e84354855290e700dc7438155078920e6380870300a21d342378af90e8120c647d861f0c3a0a9c15283150216020403f88bf005a007c140851f035e17d400782f308ca00ec3f68753073a2a0c54083c48fdb0f3c09a811487b3042c16382a50e02020445f807f00f2173c18a800f0b520f64016828103ea007c20a842d0c8617f22d4c49507f200b400f897887b31c042e78c610056122c62d83e9085a17ec00f81f08217173c08583d90e0231842d48d650fd90f6618a82cf19ce139c1ec47ed862a358c67386830d46316a2d4c10b062a358c2e788bf165e19c452c898105aa0b6467b83a3054e003c622850507f20f7c79186030d6e074c682814f095f047c09d83c482170c546b184af02161fb44c888bf165e19c452c8bef05aa047c1d181e1078a04ec1d644af8c3a0c546b186b9035e16a46b185cf165e19c452c82d90c0e205c282410b8c3a12bc18a803b0d6e1fb445f8b2f187e26040858cf7127a0a9c007846515f91fb630e83151ac616a66f683d90d0512be18a8d63029e22fc21f8ded07b3125428243218b9e1a8c42c83d90fda1964335866d156e2274257885714d22f6438c871710fe20c41a28631050e245418a83c716220c840a78e870e0216a2257c7ed07b2187435182870de619ac44e8ab70cb2173c534887f01ca12bc44e8a6910fe20e42ad855690731c5c44e47ed8d4618741ec86eb0b9e193c257cb4f160d0f663a883d8844300a45d7822087b31c3444e84af0cb2187442c86a30b9e318c41c85fd035629a443f88730fda2f7c1ec487394d221fc01d8de1140a31b2257c61d050e21b435185cf0dde1c342fe84af169e136a436c6a30b9e19b437784850c9d219621083e890b31c3c0d8861d1071106620c8afa90ab38cc71d48398b9e2c9a3f6c0391c92))))) (q (q (q (ReplayFast.packedGroup 6 0x102403c801d1632029417a819105de0bdc57086590026294c3fd40138c3214bc00981cf184e10aa02ec05d05ca02cc2108b190846102400e870f15c2342401d82f505da08fc0458a17013e0bdc304861d0ff6204c2978013191a10ac05a812b08fa127c080405d85ca02cc2108b190846102400e870f15c20174684803b05ea0bb411f808b142e027c17b86090c3a1fec409852f00263234215893b0e6a02d423e8125020304044ff405d8166108421187350b260de402e8b6086f302cc2108b190e1e0b9405282f503621cb448c8e6085cb375405941b993b61c3c35082e90ba2181a059c07913b600743878ae10e2606e404580a5013e1a843fd85d111762544303854d0c12204c191819105ca0ba401d8013093614bc0e780b3016a09a40a38101079a0f143a7834511121c6c0a484830b6a09f612889fe83731c3c28d81b906f617341cc85a3140d06e638780790a36146428e85931232209c0dc8af110ee09f401d85af111210a41bc82a910a910a6090870f003a374452988130ff61cc452d8429110609442fd427d8e1e01e428d85190e2606e457888770ac22464413851d0b26007424d85ad111209f46e882ef10260c8c18887fb0026296c44182511c0a17ee5a683b084fb0de41548e3283731c3c0dc8efd0a9901e657086ab111223cc05286850e1e01e450f8877122e1ccc2fd89c080f302943878b190842245c50f8876803b2174570861b0e1e106c4ec801d014a295200ec65915c2251c03c861b0836172c00e87fb0e1e241c28d8ebd10d6164c28e856f123216dc41384c300ce09f24a3c61b08361c3c25788f30c02251c50584d7076e1bba03cc70f15c206c403c8a5f014a106c25782f494bf06c44798d9e8ddb2b8414386590dde188442e85610b2e14a452d82510b72048c4ff46cd8dda2b1c3664a57873a36fa52ac8f311761a82526c8f3007609fc3764a178842108c38680a5133e1a8214bc297142d29260c185a881331c345cd8513013a026408b45f98842108c38685f8944f0a1c37749ff91060ec633088c8864728c44098a4305fa20ec07083b11462204c17e883b14860dec1cc8889064627fa1d8ca4310260bf441d82a114620bdc720865901c233c46098165144e33c40708c1302ca28cc04f82a114920ec41664a49958e0d744bf8626948b0ff42814a4390260c0c4134a3d85fa20ea51bc2a11d8128ce2e680e09463204c18387fa945f0a140164a218b5a36fa50ac74f0d561bac2588a369417186c26b86ea8ef31d3c35583930ef1281e44489ff96c21cd24fdc597142127de4fb8139130927de7778139001527d6350851692b3124c200469d92b21a7460049ed9a160bb2419c8211066293c72f49e385f60a345fa490b8d3a242a4e9c61d050e26fe58386ee936f164c45a49b195de003a46dc8db0df227b24b2c2870e9e0e644a9898b12ca04cc6d8498b87320c3c1e340658af201924b9c05900ad257e2ce81230b710afe2ce8cac8007000c60542938526018415f48738ba2174c76a47e58282370a170c6cf05c11766294895e85570aac4b945238a461762078c2a110e5038615087e480f3379c58c400f80f2003a043c0e1001d01be037800e80e701cc007405580aa003a027c04f001d014e029800e807b00f4007400b801603c2004c009010d261600480f092ff105c29a85149153006c454497990fe21ec43c885b12ef1a2c64c496f9636144a4a6ca2115d6003a499c59710f124b6630892c926327c4284c59b102a1422496c03b0d6e25fa3a3c11b14b215f403c822d0e8d1bee37d8c428cff0dbc4998725023638bc11c88bf092e19fc2c5492b99aa125c3924737870e2a8c39b492980fe335418b8d871ac62962487c2fb051a24161a88aab0e3123f603e857f0a0123e603f8e8c8fd312843f48c510c9d23d60b281be91d71c9c2c38ab291cb0e4c1e4409981322dca0edc42103b5237e3818a3d16e523062a780170a0e22f64798600854f1c0c15282a6826b0f3c1e38135187522ee2108ae6915716b43588a18914b06ac48248a396362b5a153c2a1054e378411b48a19b1e3b6a44ac03b01360e5c595449d8a26146424e81411aae140a43ecdbd10e9204601b80350d99015e02b800e900f0444629833d02e608421d7c3af10e901361518365181e0d04026810d0e8d0c8e38682a119e2027c52983228fdf00d46f446c395c625522f1c807060a1fbc59086c30bc6202c180874f073203b43df8cee8bc7201c18287ef16420bdc2f1480d8dde0ef437546c3900e0c143f78b2105ee21f4361805106022252361c80710fa2064408809f0e222ef43618def1b2a0aac007880b06021efc595826314e21d0c2c9874d103615844fe880d112f104c29a88a6912b202c1548bbc90fb0e641c6881d002a202a31cc5cf191508de11b85fc85130a9414445ef8b7217bc2db46378c721c9a2f4c3770bd111166438637149a00ea13ec27d088921ce03d830d059d20e673f82ce85130a8c1538e671aa1095e1e483cf04ae0a22418c1b10c3a298c6c88dcb1a15205e15183408fdb194425c86548eab1adc568473987a60cf236dc30f12591b2624985028be722946c845e994ba1c9217cc28d05f114262ce8ea08227044c0aa448b841a23f223fc69f07061cca237c5c516a50bce099811e84430fe422041db97360fcc3fc414f8472) (q (ReplayFast.packedGroup 6 0x157c26285b681ab174c38240b58b9e3a9a03cc5d10d41000e2b3800280ef1c2458d843d080600ea020c413044100c66908512802f0c3462b401395c202d42c980130d0a28d406a4013816a164c018801315a6010403b843110ba177c20480790ff60144384801710d614cc28940b580621fec02080770862004c5698ae101aa014405a80170d0a1acc43585df163614cc50e40d5808201dc218885d00f301e444440b580ee2174294801315c21964028874f10ee15842db84c30dd61bc4143862680bb06844a04031808201dc218885d0a52220c33080791112014443b85610e3602d402e80310b2a131a05ac883008201dc218885d00f2222402888770ac21c6c1a28ae10e9e380c34b881310760a1c4c5405d9106010403b843110ba14a403c888900a221dc2b0871b0cc2017434785b880bb01dc42e8041086201e4444805d00a221dc3848ae10e9e164c2cc8f07016901e644186610082004c569805d1216385c4e488091426240c50f824d08162e7c5b6879b03f101de020801315a6109c03b88891106363c6768a131206165c2ce80790ff6265406a824d0492179c23b864081ab017457086cf13fe1ddc2ba87e080f301dc444804100f2220c509859d19da004c6bc860900ba2b8400280a1104e3aac6ed883b15522f541d840d380e6032a059c41307f206ca050c535003602844f4815116b22c5c01d407980ee2224213804100262b4c02e8ced1106198450989c9120620242ce824d173e1d943cd87c917460e2a03bcae10e9e01dc455870915c21d3c5ab874480ef014443b856115c21d3c2c98077098612c45ab8b1b04fe1c6c1a28b4880ef2b8432c8c97163501ae2b58aa68083004c440401790ba14940098ad310ee303426f8c0b0dfa041402082b700d6220c3c38198802701e4009852d0a4214a43fd886b0f4e2172009cae1002e1aac444868500f2004c41d812100ba034c43b88b70e621ccc426859b06f60e1c05989ff1552209a00bc07900ee2b8432c812b002e2224028874f14ae21dc37585930ac22d0a00bc07915c2196406a88770202156c2b7886b025a169c45a812513a6005a096c03501d62bc42a9410181aa21dc03c8077025a1c6c0808345072203ac19e870111762342096c079006e01dc389801310762b8432c832305fe0a1c3fd86ef031a2c1c26d848f002d035609580131076034e2cb856114b62e4c069407982ee00ec24d8ae111e6196403b812b01aa222403c887700260174211896d0c02174c0dd812d0dd905de57088f30cb201dc09580d5111201e443b827f0dde04b62618cf482572b8429685210a521fec4358c6b10b903563a78a15149901e632c8ae100ee23cc028888900f20354092828713a61bbc0288889024a1c34009883b109a0e0457088f30e6a164c08082ff0ff6035c21185f90076136c28b81af091e2302080c0131076213414a83810201049638980131076213414a8381064604065ea810081ab004c32c8ae100ee014403c884d0e2620ec444838111e6106c300819101aa0c8c4a040d591e60a1c07786ef0163135c01d40798cb22b8403b801301620e3c01d88f300f22bc4211896d0ab218042e984ad144e06ea058c65915c201dc479870d117601e4468833d1b06203426c8b07091e155a03cc8f30e1a22ec46785d312da267a03bc883024a004c41d807900a2222409680b100ba01dc09080d50b3627fa06ac05111122a7441380b3109a0e0414a834f0c5d02ce07588b880ef004c41d8ae10c3a02cc03c8051111204b432c80770162017401d88b3093603544ff8a9d0f361c342118827109a0d64151833d192237644674125802620ec570861b0c3a02cc03c8051111204b432c807701620174398873514220e2442688830cc21a6446480f7153a209c1ac82a311720cec0758b0b007622cc46785d302ee00b426a84590932333452d407981622b840598125007601e444485af1b7d01e609580b3024a00ec090887700ba0944398827d00f227fa13ec56b0e3603f42a1854107ba12943168197972a1152095c877016204ac570412d870e1ccc34d8882824b21dc0588ae1024a04ae2c985971b7e2222092cae10c362174294849b0162004c41d8a5b01a6288444440d380ba2a8413e40b195c2187438983230c36217405980d30ef2004c41d8889072200ec24d888306f61cd406a805d0e661a6c1d88a9d104e164c29485750e1a108c38d851b0206041404580b105ba1fec37d8d7d10d503560098aa11075034e570861d10261c4c19180b30026220c41d884d052a0dec02e8125111201441ce88770076126c06980d505ba0ca4196812d0e2a18d42a140d38cc20a545aa8941032e064c1d880d3069e0ca2092c29506f61cb41d681210c5e24ec5ea834f076102ce3898ae10c3a0c8c009883b0bb60174367823f01660dec1c7839b111224ec426829517ea27fc1a7862f1afd040649d873500ba167405ac9ff0f362132059c0b50166222205acae10c36217432c80511b7e325c43b8593098614a467940b3802620ec550870d15c208fc30d885d002620ec02e8529016627fc54e8a5b0aea1e6c41385970e3621dc1a2884d054624f419d8705040e174446740b38b361cc403cc6991105017632f888280272b841728013111236fc00ec70f1375004e059842116321c3c172805d014a0bd40d888130bea) (ReplayFast.packedGroup 6 0x2e40e485a5064e29cc4bf82cd007619fc47a83b907862c2c63f8176864f14d436f84130a1e2b9423642ad931e0dbc16a82d913022b9474a8a731616053c46182ac85c3263c29a8005062e0c9c4c08a73055a0b842c1865e864f263c1b78535000a0c5c03d82e114e60b34193872b0cbe153c11c8ecc864f0dbc18b853514e60b340028b0b131e0dd402888d50e3e08cc0c283c508da0dec20988c30ff237ec44442e1931e0dbc18b82ad15e2197c45f864111aa151c13b8e750789028e1b789c3000a0c9c00289c30c5e20ec2f9823b05c20dbc29a8005062e260416680c30172124401c841712fe1f0c58b84bf0c4a028c61a449185c20c5c4c080b906de0b340a88153000a270c3178535107616c401d85150c6e106c20983b9078623d42368167190205de133868502ed0b863478317000a0dd44e1862f06de14d438f865f05c21c0c38082a31d2a29cc2098519013a16c457c8e87092a0f1411a867c85c3001418b83750e3e197c4e1862f06de26041668239184a1acc662849509220b84354841b0d0e30d2347c005138618bc1b7883b0be60c5c395823b13020b3403d858b0056123c249848905c21a3c35586b382d60622355cf030d5322245b08bda8d1f0dbc00283170146106c3868cc51616181c32a868797ca3c641e242e18a6a00e420b87c30882110c05d897f097e0624312816b186908ee29a870305161c0415182a51d2a29cc20985930a32022c04e82df0b62064457f8e4904760b84756437586de095c2fd83748c5f0dbc18b862e8cc31d3c028831706b20a8c48f83930cc22a940a8800b130a11b4167422b84a608aa330c35911c9197e1b78ae301110c9e3a88ae30c6d049e1288a5b0d7503f6193832d01fa049a320c38f18fe094c1e2463589be2752317c74d0c6e1c940a986c30bf518b60c2846c8c0724d41e442199d2a14dc10c45f3947a17ca300c65914d117ee1e7823504ad086603f82188be7001440945e98ba61c3420d89750c05179e65f803a8b73004c53445b58c26273203cc41b0c3e0c3c23d85f313b201e22b5c70f14a623cc6d340998c3e106c29a80988557260c076c0ed163508be38883130555039e1cd822e81bb083410280e701ba117c01645518c42320a29eca891e121942276c35f0cb913963a6874289070a1c18d8d06870b021c016434b89761732195c2a106de3892194c70b054233f2171c59717b50b061fc84fe854f1c04153426f80261c5a127c2a11915089e489865c843b0a8431c421987f2140a0f3c5cf0842181c28987e50a31058e121826e82bb3a5455c412b85423212083ce95050503fe18a896281b711a44684049856a179c180879b038a01241a5828f121a2f6438d822709061d8c3cb80ff01b600040ad88f681ff0124745815b01b701245ec822706961c6c2418c030edd0126147834b05821c6c0838a41009213b402180db060a01b206dc34b0e362f6424185e7051e1e0c3c487910ec608745e1888906560e1429e80da80930d2c5208305051e1bf45ec80130c560d2c160871b020e120c07f8a410092179c15a888912d60c0c755821d1786178c42c832b110200fc2e385c50ebe1d843cb87890f5e058c606806c81ff01241a58a41060a200414782c10e261c6c2ad8059049e264a024c34b051e2f6438d8a970eea120c07f84eb009215ac0958a4105821d8c3b987890f5e1392095c0490696179c54b87750e362f64241856b0ee61ebc10c853d0f460a3c15a86fd1a060572024c5e7056a340c095834b0e361dd454b804881ff0ca42f3877506962a5c38d812b03ce21d43f58049809203fc729821902b6300c3d6404997b20d2c38d84830eea2a5c14787630ee616e43cb87a30f5e1bf40bf821900920b8a0f3c12b17b20d2c38d84830eea2a5c1478c1107ae1dcc3c8877f0f4608640f382bd060605fc00082e382b63b620f3cc1106961c6c5ec828f09da018437e80db02521542095c34b0bce1c4c367871b0ab62f6424186590eea2a5c14782b5063e290416082f706060c1408385e30ec61dcc3b787970f121ebc09584ed00c21bf42a8837b02c6378c43f8e5503ce2c645318c231121058e1c1838502c60b8a2a8ce8b0aa216d40b143298696179c38d8bd909061dd454b828f181a15ac43a87630ee61dbc3c487af0fd60ca452082c109cb0c14095432986961c6c2b58bd909060a3c27285e884330d2c14783291ca6092410c45e98b721bf22f3c051069624dc38d44e58a7a13940ad8e528b73089c3d0815c8b6b00bc06d455f8c3a320a2a6c2a119e2304c5de454187f2332c28144c995d6003a263cc310075131642282fd10390ade15b86fa86670cc419944c381d62372256c4c90b2a16da252cb750855126674a870488ef1c444804455967e244a215c70d0d5110a629a84430896106c2d2440b85423892204c70d0bf90f761ee8d8111d50f764698722879b1c3c73e8ef505dd02de0818105016d0ec60398502873b00342eb827c872315f439543798bd218da191c59710f50bd654686ca85cb0a8c4a6820d119a122a13ec6510caa12e42354221801e0b3a0fcc7030ba6174400782b0837717442e9800e8367296427382350269066644088830d0e22120c6ce1d111d05de44488b7109904b609687ab0aa6155c25b803a825b03ac470412b80da000475c4125991a1ef40e641018b2a))) (q (q (ReplayFast.packedGroup 6 0x7265af8812837f188422041b5907a22220c0c05106de1d341bc41778c3e173c49640c38ba2174c69a40c1911202ee3988a1f0c2a22dc42540a39386028c0bb8605062e030c05d8413036902ee18b80c303c20b5406085350a3202ec0c081b59d2a0b320c0c3f7088612140e940c3818200ac00280c3031105ae0a8809d0191030e0b58167054a277415280c1005205dc41d85f3018626141a082ac818702a407a8206818305dc29a8317030206d40e4823f037e05442d88b170182030c16c8518837f08fc0e48177030206d429a8317037e032428c807b0e0207840168233045a06141e2832d0286002c12b85b0837f08fc0e48177030206d44e18535000a0c5c04e85b1162e12c425f80bb08820b540df831705aa05dc41d85f3000a009c1198d63045a27dc1e286ef0476095e1a08e86847f07240bb8181036a270c29a831714e60b843fc8515013a0b3c1668c2500f602ec1168239046627dc22383c5068226b41d68e751e0222220e4c177030206d40518535107617cc18b8413082e072411f8153005a095c28b82d90c5a078212bc0b902c2061416a423f862e02a41968207047e027401d838f07920f1413f8752847f032428b807b1c6207820e4c3170b6214440a8814301920f241e2807b145e1d4a0dac53513860c5c38481b50b5a2c6c2d7839b0392054c0168277078e1d3c26e823f0826144474a86e701e6095c06184050895095e74a82d5030a015a11fc5350a32030436f41c996360e6c2d685351386001418b83c9078a1d3c13b84dd005a01ec06482d50a2211040dfccd9031106d638485351386001418b8a1b080606d428b8417007632fc1cd840509ba112c06083c504ee2f943a4418182ee14d441d85f3000a0c5c0c0815302a200b40df81c9143608fc20b85e683931c240a9802d000a0c5c58d827707360f1c3a7873b140209dc18b81530a6a072428c822d011627dc13388b903220b7c14a884c837f05440bb80a30a6a001418b81bf11121d4c11f85930b621cd420b837b039208cc1e3423f94020b820dfc151107617cc18b80a9050a06fc1e3823f00760e3c103423f8a6a105c17081c904720d720dfc2850c3617cc4e1860902ee054429a883b000a0c5c05486e107721b740df82e10b2616c425b81c9045a194c569823f18fe31f211fc29514220ebc37e41c985aa078405c8518837f1b7430d8417040e00ec4d481fd037e099a0c0c0a30a6a0c5c0c08413082e10d419680cd019e027403d803b005a09dc0c283c5079e0cdc1cd86e10ea5060630481770146270c29a883b0be6001418b818114e6286c3fc85150a26022c16782cd184a1bfc03d822d047208cc4fb8625078a0f3c1a0837b0dba0b74328829518f906062c483170b26060458d839b07920f140e4873b04ee3664016807b023e392c31241818302383c0e4c3c90dd20f120c0c8890ea6180a0bbc53504ae23ec11f81770b4a06040e487f882ef14d4051817704ae23ec11f8429107617cc18b8327065a0ccc01d836b05161c0453985190392022c13f8a0f07890dae18b817704ae23ec29a80a3047e10a4193832d066600ec32089c306d6164c0e4827f078a0dec0288e0c86d710a447d8317059e30947268d32866714d44e185a314e60ccc61243278a6a028c028817704ae23ec11f8429138620ec2f98005062e02a40068157054a17a42028441064e0dd42eb83bf06d510a604e85a70a290efe26b84b30fb50dae26e803b06d609fc37283ce86eb35e463e804511110c9e261864115e200ec26b8d1e847f014441d85f30152104c74a8207098608fa12bc1770146014441d85f3000a0c5c054802b064e1d4c12b8359040d0cb6236816101910c9e0158535062e060426c832706b20a8c2618641047e2bc422084931589009629a802508361f346348b9a864f014441d85f3055b02a4103c889109a0a5445b8a11070201145fa84ab008f00045964045852a22dc5088381167a2f545fa84ab165a00cc02380450f5e1bf4530832d04362ec20bbc0a300a220ec002831702a605440bb8181040e0ab420d8413082e3a5401d827f064e030c2368d7911120dd426c8429092a0dac3778c4718f90dd647d802d030a0b32193c4131d2a0c5c7418151082e00ec13f84131d2a060410381530a6a001418b84d9064e0dd42c98517018210a424384931cd90dd61678051068a0efc37a8a930cb21a143988d92864f105c01d827f08263a5416c850f0fae0efc65c8e3d0aa50ab60c0820702a214d418b82ad04fe0c9c26c84490882030406184950a321bd41df82d8864f054c29a89c3062e23ec2c8802d064e0b5416c81850a3203046918161161a111a193c5350186111c4d68ec485c314d4539851501720b3a103c151047e081c156caf10076135c156420785460d6418b838f0f5631fc0fe820b040e2fec16788cf09b2030c4f28df6847f0a8c1ac8413082e00ec1c787ab18fe081c467417782a20144051853513860c5c3a981c914e6347c1568417047e05dc01d42ad8a6a1fe428a85a50182112211fc0a302a2014441d8147138602a420d8417007608fc444883d10d621342f585210b3a0a541c0818d0eae33243cd8bc30f1d0726578859300a2028c3a9883b062e07241ac82a30d5d0726028842f111105de1ac86ae814714d441d8005062e0dbc0518051131e0b840a882ad0186) (ReplayFast.packedGroup 6 0x199a196c35905460b4c1678315031102e6384874f01722f1c58d40b98e9e1c2405c423f8ea20dbc11f432385420c2438880e112320f14052811285eb0dbc32e42d986120a8417642d18e221d342224083810600ea165cddf0a250b0e297898885830aa431c41ff858207fa159c2c1066d0ac673f8c0e855f0a345ea427d8c22380c2e1869d147e240c509812f07150926399824904f90376105820501ba00ec22d8bc5070909f631d863d0b9211d4251837908a5029e1c780a684b70a1c18a83c684670164095422d86120a842e683c5022604cc01a8a3705d61c3c05d4131924e0cda069c8150eee0f5a04dc5370262034c0a8809a820b04145f6421f855e21da10bc6a30ddd07fe27f850107fa3b1a0f8c95f17260e2a093c95f024d07462b089fc839b3a544a641bd94b616dc38b871b164611f46bb41b5860e2e120b9c6bd163505961468b64806700cc3da414b889e159429f413986362b2207dc5d30ba211b415840d9807e03ec06c412d98f2274206dc49f0eee1342064c0d5001d030612d83a4817705940de40b98e8a1d043588b568103248c59a899101720dbc02680bb0e3e22fc338867301022fbc0608d130cbd03060408623003e03042828c9308020f7c1f0800d029e0c5414182d901920f0c0f981d50385032608f847916ea2bf474d851a8183020473582d50a0a1c0474a83c107be047c0da8b750f6502ee05c804d06de264449183910e562964060822d0656222441e80c90175031e18b81d0818302e41b7872b14b2264449180c10e063a5432886551bea0f8425c803b1c6a3b9412c82c70586140c1e285331875030605c836f0e56161452c8587132201341c881391246387c14180c701b639ac5f78179018209f42e0812d029620f4064c0c90645052e4338891100a2074422819b039904b605d8891103a2d9c42240c18172248c4c8836f0e5604e42c38a591c3e031c06d8bef072201342ea86510d0a030206dc00f0baa194432a8df50972055401d8ee504b20b2c1e240c786de1cac09c8991166a248c1da8981001e175432886551c6a2f32026c36f166a0a8c06d80c719a229641028d89009a0ed43a38980818f0a8c59a88bf0ce22c440408283076a303c5858c808173248c4c881ff046607c40b9835f01b6031c2ad8a59042e02e443b8a2505a102e64318801111a0c8c43d80b9169a0afc2cf814b0d3e2322063c92302e60d7c06d899119a219644bc80c71109036e2be808901ca2eb406d812c82e7248c442817303e2087c063832c843f07c4119801f02e6248c2be82f50e56196419c821f056620b219cc84710a625dc427421f910a087c18287f512ee1ff210fc7eb102a2a7c5f087770f62087c36a86d90d16133c42f421f843e058a196c85b10f2209442584cf0d161fac39889110b3a166c1c1877704461b5c3d8816285eb2cd44c885a505ea3982063c1f11322031a17ac371077a0eec66142d19446217a159c823174a16d2063c8810a76031c4f84233924601ca101c123049507fe491807315d107c64c8888882e7248c0e040c98d1624ca05cc87b143e226a039cb35132214cc1968073046605cc52c85850afa1c8406480b91c763bcc2ad8301108e0ce44fe40c9840a3a74340827d1a9611941ba85130ff21c0417a4073966a14cc196899103e233441af8a590b0a15f409c820503fe2344039816106760ee41da80c883ff14cc1fc84130baa0a946028cb706ea0b4422141f18a66080c4c881f110a6212c42b8597073a104c45382b30e1a07fa1cecb350a660cb41d8807d00e604e41ce43b19322215c29981f11096165c59a832d0a0204e40b0890703ff27c44274173966a0cb44c8872b0a0233441a283b30776016405c8bb7060220ca05cc31b04662cd405c872b09fe14041de891307f6121c03986551d2205b40b981ed0e0a1c3431140b9863608cc0f88991166a161c52c858502721c8414081ff09fa01cc15283b1007616c471a8b1f199e352c05c851487630274515839702860acc28a870d075d0a9620e8a6683ff0a0418d8c0502d603cc0ff83df07c2229c32a8e9105661c343118c1703d907fe0b0827d00ae07fc380803b15fe145a119c5d50bae01cc15283b084070c7c0f882030636006c09888bf073a04e411985d5079301cc0b080ca873b115404442338b0a04e465b8233180a032c1fc8160846701cc2098c4884072644180413180fa04c20f8c57d11fa3c940448461122506b645a870d0836169c08b41a986de01d439541398b0a29642be8203073904c618d860e819b04c409c80cc81a7006c18980d3007606b40f8802d07fa112c24784fe8137026c45440d380360c4c1e4802d1a020fe40f881a9012e034a0f8c1f1046607ca1e4c3fd09a6112a1dfc69111590ebe1f2841d1e050dde1518be68237046c1bb82ce875b2d3c45a89070c361ab41f943ab96321a8463d43798f961daa1bacbcb0b610d7603f8a590e420d721b5c5ad08790a9664a85850a01035615280d4802f0a8400b435d8632368a19bc00f0a010cce2e786b70cad0cb638f8ee7117d0c9e2e8842c826b25543948a59050a04d2170c3a907550b7648487250b0a244a0a0c14113490ab62ec885c84ff175c32a4277942220ea133c18301fd095e4508880847f250c48a423b8e02322403f86c916a1081e75d888b0c1a21820e9c35901e9)) (q (ReplayFast.packedGroup 6 0x130c3958511088e0e8c0448461021a100a1d1c8b51bf504ee261837b07461cd42c984470a2204ec72681c68747130c66880a7071e256c1da84c30aa6111c288845908c603941d1858116c6100a0f6c5d7198d07ae0f581ed0c42007a2f1ce951536003a110c7030bae175411045e19d220ea416a45d386b2163c61880a7007603ac49e444581ca170c58184fc8287054414386f51d961df42478143027611122e4c9d313cd170e23085d50c9d169e21185a68b630bec781457186821fb426443418e06175427e83408413163c17d8d510a2a111c09e82088993081474e80a7099233a2206c5710ada0d5c3b187ba869315b41a484f4834329f42f085df034210321e0cc310b9e0f04327846708c20bec053803b1b062a621dfc693077d16b655f8aa1077e1cc22d3c4b101ad163e2e786b70b1d168e2d1864e8b4b1d943f187770eae08a419c86670f36092c66445a385f600b2175c7310d8216da09cc28712aa1d4409c420980760824175406f82a61344072848b023e01bc230851489c7029c1e3422388ce111a09cc3730271058e0728510806716742cd872f0dae088c121803302c5129e2cb8561024d083e2a9814585f6111a066c09d02a2083c06684b302890676345860b0bbe1bf44f884e109c6129c2ce819c8b1f119c32740778e9a01dc227827b073623a22c5c751050e317433a8955122604e22c4c0e50a29160e4db89e086070ad418185e285df1c4473e899705dd160627e8510853b319c14e43e58ba2219202dc3e500b515fe2c9851088ab1d345068399137a11546f7456589a215922bece7f01e915ee2cb81bc8ad7044428c81850acb12e4016455f8016146423640f5902e1eac0894035806a044c07a45598ea2153a0fec70d19ca0a8c06a870509a212e42e8802d09fa12340fe846d10e6154c215455797f21cca2aac7511db9154e25984690075153e39287230972244a2a6c7510abd13962e68dfc819314cc386851b07a6108406443a9888e3b0c28a42e196f2291c77d8510825b174c753401d803a02e43858827025a0ea4170826305b10b86170870b07521392170c70b075236ac01a80390cb2390435e8ecf06520c245ff85d5075504b605c8827025a390458d8cdd12a60294465412d96362832041c30b05421cac77082cf0236060c0c38a590259007641382a1010600744a782e08107020c39e873f05c21c2c21181b90a350c362e985d105420c3404b8d9101f5020e41382a1003b1c2c00e8b830e923514041440f8b2615320cec40f0f8a1f243ac819d0ec903b63a580ed141915362b384df1965009630d80248a971c3c2e981b713d909ce0d788bc84c333c413080e082c7058c13943af88420eba0a0c531028100962e58024823b009c08e436187820d820f3c70d03cd0b763a682dc890b1c3424244658e9a119229dc53b0b1d151e29d85b08a5f14ec2c545198a762612005c53b001511ae29d846a81e714ec07945158aae21da288c55310ed143e5da887689fb233c43b44f39aa621da26ec54710ed118e231887689b715ec43b44d38afe21da268c58310ed13262a5887681cb039443b40eb81d621da261c57d10ed117622e88768973160443b44b38b4e21da233c46710ed11a62d1887688b3116443b446188d221da17dc46110ed08de2e8870d001a108411b42078d9e081a157c2fb055d07762e881dc875f17541d742198ace196a0a0c219028106b60d68b4683671c7c0d944ab863e20f2012c0990049128e30d856a893f0c4444a40658a4e019208ec11d100d052e26f814a836b18640da42c3860e0b0a11dc31704750eae38883aa89230c342a640a18c4202821f5c61b07d512360158f28872b0e544ce4047861a011a152c5d5054912162e88b8085571d3c15541d38546074a020c531008111d61848a3688730c2c21c446586de24aa22dc70912dd115613188a288a71d3449442898e060a2220cc6ad08310f8e24383e2887f0c5421f43138b9e3182175c5cf11cd083618982ea81bb083406e444f8b0a2cfa225c5d31149112638688ba864302e419042eb813e0baa223c54f10ed11162aa887685d71c440d88d9105d61c0c58c8421170223bc28d443d8ab221da21bc703106110d604f8db8885b2e1c44c44098b9e1022214c2ed06120c3c180440597ae0e5435f4337801e0cdc4ac850280fb14cc03e8b1c88071404282853118a110060b0851a80a3014443b85b9110d0fde534888687e7123421b84da86c3194406e864e83fb0d840fe881687c3165c2ae89ea858f014443b41419d2a29cc2098141120109b616384c882cf1fe40a08b9a81f71c0c07d411382ce09b2062c0c502250cfe0608d9d067d0f3e38183ce87bb0f743908a7914b10f5e24b84890ca5055609981548747203c1d143cf8baa1914043834083ff29640ff43c385420bc466d8c7a8783175c670404785422ebc07884f2808b24ec14a8047008907ee07082e1013e16b44bf40fd83f603f21dec72b12ba081452c43bb874a166c45643b187262a0a1d2c76d0e610776210870d0c0e22ec0ee8ea2873b1c342e781b10eaa17346588c33163202946e18b8087231c342e7837b014e25a43aa43858bc217942e2840e87071d341bcc709190e34445254375937e193a1b8c3510cca1c720afc68d02bd02360468b5c86ab0e1c4a4433984521ee43ef83550046) (ReplayFast.packedGroup 6 0xb463c866f1daa0a040c3842b08b100a60d4802880ab0dbc15189630afa2602029c009048e044c0a480090a72007c029805b09a212e40168055050237ec2c9837b023e1c045f48a89090d016e014859316f9014e29c8053097201542c9842b0ff22dd402d843c80ab2e3c398405396fa164c2528510809f0c541b785cf00ea06a42e184d11d2a39bc2d1400980aa014c0048315022614e400f81a50c46013c26884b9087e00b433783fe834b173c03a81a90e1a3c7438281571d29015602980090c56044c02a855b0352077202ac84d16d224742cb887d032e28444fe883480a7002418a81130a72007c15189630562260473f867f11720edc05a86231c4607ca004c113029207fc00484d1097222fc0168913050231c402981130292002425c84d1005a22fc489828118e2156c00f81ff0a7201542c9811f0dfe188c755884d107622dc67d8685032214f40f7415788c20ebc1f4411f8a26145c6608b750879015625584b50fe5014e2e7870d0e0a33fc029842b0aa6137458f4009822605240ff800900a903de50888b70702164c30640558a72013e2d58029888e14446608ea480132cc4089814903fe293c7558539038a176c2e7870d00521c144898cff0e56022407b884d057a013c0ab800905e610ac02a859310d1015654f8eab102a209c5f0877b0f4a2e5c0d2834719f626cc3f8404f8ce60154027856d0a2a047c2a986470c860ee45ee41ff83c60d7c26884b9117e00b4102828118e215c20f1c35f0e5602242c4846108ce191c46880a717d105260a4886a82c721f448e414982922dac40083e10fe9052641683e1104502d638685cf016a1c1421081668227044c28e8ae9055a05240b184c302320b820b1c253089e244c0b1414982262ba415681e30292130c08c82e2829304ec0ee4113822605240ff84c3069614c4170434b83fe130c0a48113055a0b8e29881e30a0220f41e9857e855b113c25b828283ff05240ff82538b2e26620ffc149022607740f1c61f0b9e06b20eec597107905261af8149062a01342a480ff04ce0a8c4c08a5906d203d401a800f162206a40058689124a111a0a4c11302920774261811883bb0d7c2988163889e0d2c013854111a20b8c48388b516ea164c4f941198a620464280414986be052426181e302c602220a4c11302772cd41af853103fe1c7c2cb83bc8227044c129814903ba04ec26180810b9e071c1d484b30a0e154c6e1864d17b9077641d8597085d052608980810e1a173c59a835f1c36108424e81490e3e13dc1de82a50b26029c28d8b7507b9052608980810b9e094c3868e1b06be0c7c382828b1d56100c28f896703ba1fc441a80c90b2e17641288149071507762e7870d1c360a2c1c885970e621a140ee81470559147e75585db0c562104416880117e60e441578a1f135e1a144a2814703b9100e1af81e3038d0ea627f83a90a01094e0898081003e0dbc18a81a914b2161c2c282810a3e39bc0c3843f0e0207d427c85f50939044e089888504a626642c985970986071a129c2530ab6130c54888610a561ffa129c35f038207146688659040e2d1475d80c9006616f4342868906f6051c0ee840311a21ce2103c9e10b26165c0e341138226091c18a836f0a9203fc13382a314b203d401a832d001e2c4466881a9001619643448231040d044e18a836f108203241bd838110a603fc1bb892f0226094c0b7462590e2149443142bd90fa246c41b42938ff6026442e40618e26018414982bd044a0d5a118c9e115b6164c1bd844704623b3230cc7590f1622b4048816488df11bc61086fc86cb376c37e42b186ca122c0c182b08b43173c2cac2a70e090e8e2ca83a28b3f2dd476a848d03b10fb62d0836505460fb44aa8e8f022203d2219c55d032f165c26f895f1a5a10cc277853f04a2167c1ea81968adb181c28884d1005910ce2b684328c2b1e4c06cc4df01b113c66ae8a1e81b313c406c8a8e81b716dc4af80da8c1f2da42e582748c1b2cf4022808b015210aa305c5a1187a1592303c4b90289181663284d109722ebc5594603915a17ce5cb8b2500d10fb61b28724853b0fc41f6829c8bdb2f546bf45e9883630da14ec29d0ed50b2e38682ca8b4722fc2d145e78cde39fc55745e59196286c2098a988b03118419343bd8e6a1cc41bd868507790ea625083a8825b1c343fc8517084204b40b043699d9a33420e3c3690a22111c29983d3038d111617d851506cf11140758d7a823313fc1fc83fd02320f4c1b344a98a0a128428a43698952111a1b3c36911a20d2c5d5872a83ff140408cc3d30b0204641b38b6303fd1606044848b0a1b009c0ff40d58e1a0352170c2e10a010cce6478332896f1c040a042e187520b8427f44878c46305c0f742d395d626c416942f396ea0bcc4d240318062280a231c131001e13ec286893888b3007c31181f487471664456434b8cfa0d2a1b9c04f13a10d2e0168a590a0204643954029805600a404488bf0b9e0d7c104410d96b62edc1a5815881932474261810d12260d7c1b987350e66164c2238511090e0bec69184ff0a0a0324344410d821a1cd2193c3f9064d078e261872b011219c40728589096e118405385ec821b2474261872b0b26111c288810d03c6130c288844714ba128447684ff0a0a14cc09d83d31902348c0648dfa83c7130c0f18088821b)))) (q (q (q (ReplayFast.packedGroup 6 0x18fa000c8850012000415083090066001c441819515b5001e019800900020c2419582a106de001c4418adb06f61c4419182ed04aa3692003c033001200041958bef03062e3c023888111060a841b78d470656060c38883950422004444f8bef143e001c2a980a50cfe020c726871f0a21011e3878dbb1b6e0f640d8837b10e625c476a4033800200cc004832b17de0a841b780f1002e22fc04480471616013c0c2827f09123092027cb0b08da06242ea802b0caa14bc230404d84c202ec6784045808a17341e6404786de00240788089117e0cac5f78d47008e060c244846d0baa30646a8403380120004195836f0066013418482a10e22013c1e18aef0095013e388832b17de02042278e2704d9013618482a1008a17341168e7d1b4901162e78b0b0fda0ccc0a74033801200045f7832b03060e741b78d4700b20c24150871100660e541368bb91cfe18d42a9856c80670a8438887050baa28a40714011871a2fa2003ca1f0aa63bdc28d4001801200044138007109a0c043f5820d113e220434589f10b261c4404f87330a2e00cc29a8b90800f000460c80088003002416b801116d21fec413886b00ce18d4000884d008a2e3c44189e115b62f842ce838b04860934026820110260d2436b825f17a206d42d988d7136a185c2708006809b013456f889e80030c1403387eb102a2a7c031828f17c222b43bb877b136627bc3cf87670f1a0d1c0bf88c916ee000427a809307e22faa022c35f071a1edc1548a771b122fa410580dd00890136187835f071a1edc53780e5078a333c01682690972271c36a404581d6039427e803b117e00b42ea864f097e181a014c71114e900460048011110627842c9859709861c440e382bb088e34f45234011801200a4180884d0f6e0f4c008402981920dec004839d01020c3c388853101c60d0c286854080230aa43db838d06be29dc6c48a5905820224282808107f2021a004c8850052091c41d8029109a0e0400480a900d2028c02680110e6a16742f58b710d0a0114440804f05fa204a034c83b005221341c080091d56244444080731422167407b40538c521c342d0404d86de387c040804d0c520a9a026cb3501020d740d440118b2e2474508801110f900a6442835f001200a45c7804d01460c5c6be82750382217426785b50dae1964399826919ca0dec1e2855b15590136014888310762e3c00480a91d56376c413804d0402204c3988abf0b2616742cd88ad0ef6097c715878d1102014c435852116ee235c0488cd7032617ca029c533025901364418b8f0152071450f804d10d61ccc4f080530c260186267803280a70a4c569808a809b220c1af84c30e5619642da885d0a6e13fc1fc88d1046100a6004804d01b620ec026881305fa080418f80090152376c41381130052014c037886b1102047c290868b11b629f40cd86f70b8a0e1c1c486d300d218643bb87b900c1044e18f8073002221aa026c04d1075036e1af8ae30cbe2e3445f8b0b06ee074c40b837b014e15ac48e83410fd901be45f85cf19a2163c25c84c90059014e1af806e809b07fc18f8009002221ac0268072802314842cb80528013004412380110012036c420881910a60a541c0830114223a5c2cb80d91119036e00880091cc220ec42683811222220448e80d98b9e1c343828e95054e1184210862907ca10ec0b340538aba2a8430a85ac80230024100835f0022014c15180d91082224c40c8a3f111a044c06d88708227080440c8a3f111a0a8c064837b02260dda06cc83b00a60a8c0088009171e220c4098e2b0e662784440837b0b2e0ddc06c8113961601544e240db816a0366151835f03fa297406a85e7029e271205ac4df0aba034202ac1bb1571014e442883b00120804008831f00a62da443580db0b3a166c5c788830ff6209c409873300ce097c1c38bd10c05014e0088b8f1106287c2618119040d0046008805300aa165c0894055907600440048597063a2c3c18f871300aa376c3fd8827102602d40e589ef1102089436280d880ab21ac029c0110b2e00a2008c01100a6044c02a888482270d7c151860503c6134425c802d040a362440b83b510710156004801100a60d7c435811300a9047e440868b1db5036620689b4816b0d7c58785cf072202d43868a7701b21f7435c8dc30aa603ac0a48a9882270c7469f87310e6a27c4342837b01b217a444040d9992209540b7833e80ab078c2ad89eb10b9014e008862b063e014c435401186be0044014c4c303c5004669f83bd117e0f3c0268009027618a404082371d4d0026014824700120c5408982a300aa260473f88b906f624740ff40098052091c442882702262da4014831f10d6047c2c98009084e03640088ad31bb6022e0ce888080233aac5b4861f083610ac0458b75087a085400889cf0ff5047e44280db9d561c4c4f0883f0ffe20ac1468737136627bc2918225081a17ba06ccb6900a6165c2ae89e104a2052c06d402981b2002408f80290b2605dc0d2c8850bd61a2c440417788961c34561817716ea34d40a4c461087900a606c80290011047e2cb8029907a1cc4342802881b318ac089831f10d6014c0ff40758aa6016e111851101d600ea029cb690aba165c4af819701b21cc43c983be8053187c3194009822614e40048053062a01544cc85930b2e00a426884b9087e) (ReplayFast.packedGroup 6 0x20ec05880cf0e322f641a88353109a1c5c55082af0ab615cc03188c70776220a058c61d075a22d420d8907018609cc2a9404f88c2195a017c067016a209c4098301109a00044438885009e1c5c2ad85730aea1c641a887730f6a036c42e8063110601a401789e301ca09c441d82b9161202c2034c001110e1c641a887170aea15cc03483a50eda092446440e58246278c16180b11075013e32c804f0025018e02780750cda2adc1c7820b00c502d600080b5110a1874444888700ce0a1c2cb80dd10ba14a406440dd8a6200045e781ad116a241c06188730a02140c47985470926135c29d8bbb0ddd036e5e783ad0a62241c13788730ab61402067c6590026085c351886d16761022064ca690ac2196417540b5904e222405a80bb80020fda05ac001110e004c2e78659110a1a8c024884d0c9e1134328806b06c218ac2ed85610b2e287c352891d0e36150c128896b068a04a44d784711b9e126c080846b018214740f34093820635da045c38117ea17b2041c08300e5019e435800100ce022c44f88871c42209c44288810a420dc460888d70e36063c15b876f01420b1c04940b198321fea050c4df08dd024e0008885110e1c5c463815f0f8a22244af891117c22324126824301232dfc1c2408b90d6019c4138001110e38842908885175221346088775031e09bc2e7808b1112087c1d886b5081d022e000888704de2f844af88c9157e0b0441d4083861e020a033c06710d501de0248c191099019e000807704ea1b3c4438e21104e21745d4884d182209bc38d87170c5602e41a283510cb225ac44483f11992257c5c9819709ea0d9c0338dcf04960abc41d4073850e1874039408981422da2041c43708f501de43580010d9e209c4438e21175214844268c110e3609bc38b834506a218ac05c865912d611f44448481199233d44af8b9309ea0d9c5e780671b9e220412583551075013e35183c0807f004c3ab403181ca2adc1b3401188c20f92003c2870c3a268a000c031000202e400880070102000402782f500ee222441d8597123a284457b803f10f902065b480a304e9013e17a875107d9001e0278923009e001c03b40698b361a64398402595a6095a003c04f00d2001c5b4802504e9001e02780b91112013c05c8751000e0c04040866b15162132040c04f0d9e0204219886e810321ac01fc5970e621a64128891d0aba137c31a81f1151e14fc4af8297007e1144457406980de013c05c8889009e02e4034862b0d9e10cc43540699112363c50f401180020044150830900d21d443058cab17ee046c24b852e80d30dbc3a88e1f162204d2008c0010ea203b4034808106be0e343db82a90022306403b892314de2a2416483cb050a08440ba8a871a92370428c811d0aaa1b8c4b68889016a13c2040c00101da001c73c800101da22240038e3280d300042768001124603b400380691cf2222431586cf002a03a4219884880d301dc000403192460002003c001047e000449180010172222400080070272020401887511c2e287c2a74031800202e44448001000e020c018862b0d9e01a4435408382721562034c2750865001e00080b91112000405c8081000e00c40418677050e18843a88957122601a42b28726810f386441d4083850e18843a88957122615443668729102209940bd4031850e18843a88957044d001e00080b9111214e45b480810002020c0348031000e21aa018c7510e220c3c01887ef0aa6145c2898cc1088e10f42688d22800f02040878ad3000e208c40f88291a760a6455081a0800f02040878eab00021b3c440883b11061fec6ed8e1705f22dbc5f98697116e001a034c0830102000405c806909e1020e00087510cd6153c435806989be01a441340818002248c000861d050e1d4404080990836255c489808311e61bcc07780b08107261c3e8842a810321ac000861d18be1d4404081390b161534583868511e6050c50f88888103020403bc75100ed02063fd8b6b104d01de2a7867712aa15944c64073861e083400f89a080c703946744031861e0d7c1c687b705520e7c1a18be914de333c1084001809e00043a6803106f20602018c04f0002018c18488ff19aa296411c823508a62644232836f0e9a317c38480731432266c018851b159613e44d28e6a80e72c6c2d7839b1941018e47f8cd508a606ca027c0730002018c0278827058e115403b886b09be01a203bc70b0e9a0e643a18acb141a115425f86c704b20b7452e84e51226139c24a850516c6332c1b9407380020b44027406990d6371c3fd404f80c601a4569804f040222040cc8eda809f00040278a0d0e161d341cc8743097e317c1688acb0d8e10d413d8dd71976262a027c04f110901a61c18000809f013c031806880df1484435406980020e0c56982c710d6137c1b2404f8002018c0e2804f13220b7452e874d0e1214c422780310cfa2c6c03b8a8101cd013e027852910b9013e000889f05ba196442e8709104e1d3416385b513be013a031cc5f0001013e75584cf13fa16d45a686d90ab6158c122895b0e4e1d6c52783451569011e18b815300f6033a019c0c71c3e05a40a7400180022222011c5cf02ee187c20d870d0966045a004c5cd05dd001e112806716d61c4c20689b511ae2e4c27a86f709c21ddc3bd87650f721f7c3ae87cf06ae056c23980230cd2)) (q (ReplayFast.packedGroup 6 0x2320a5c01508c217820a3c569108104d603e8134820b0dec2e687350b26088a046c08d01d902b603e8c0d020a302a046c01500fa051c056808111022224426883b0bd621ac710847f154224c4676829519f62cf434a871b0b4a22c40464147828e03b20a4c01506121c4415085c30756175c327865108ce05b42e68428828f222400a80ad109a22044358e2108fe1d5c290879b153e33b438d88ad068a0d344638481046613d207ec467098102b607680ad109a03f444489fb1075050e26d8b3e81fb02b407e8087810e222207ec8890c56220441d847f19da2a7c14a8cfb167a0e04456819f17861e4c3d480fc8277005403f8ddd09a6136c21f40ad815a03b2097c4db041d02b60568711025d04e603e8889132a04d62b0857a825f04a4097404d802a013447c41299af203e40098ad304de1c64440888911060d3c1a6869d0ae604a207cc015054203e2097c0150542213c42b880b04fa214407cc0f915d6003c72740ad802a02b4087830b054204b448683451dc20b3c2dc801503061c44136412d909a02d600a871105420a0c1ca847109b6154c0a2801315a61c64440888911060d3c1a6869d025102b600a80050a620c2c38882a105062c44086809107fa11dc28982bb014a151c2588a810ab606fc2218441013607a44d3871a81230054298871105420e5408685530a2501f615a801480ef0d6c558401b9546090200ac0150035019e5f088ad0f3a231a00dc827015a019c03b80910606006a03bc06700ee2c8400d40779832019c03b807d104e02d4163856107321c2c1888cef1bde2ef41318b190e92164c4fe889714c9019e0338eab0035019e03b83991bd6019a03bc88901da01dc414807d105a3064498882080ef01dc076407d80fa006c7558083148501f603e801b05563aaa086c413082e1734265407d904e019c03e80ad80360c143fd407d80363aac38882f7013e2d6c60c810d02b212ec2e68bbd163201f40968553093e00ec0008287015a28aa096ceab17ae10141818820823b0e8461540eb835e3b8a034c70d18c6154c4b680a7007603ac21e8511023a12240344129966e240a091c4d309b600b2090c38d13f103761c682a91832373c19d8a6f04560f2a058c0dd0161047e15487110db60e544cb4001800214ea08dc00108590146000805082330004782411580020632081c0010fd103c6000863081df000432540c980020452059c001066102be0008eec815b00041bf40ab80022eea04dc0010ea50256000884281230004417406d8002200a035c001113901a60008590809300043414043800219e201ec0011035006e00088870036221400a889f007a0b1c41388810092213403384eb0176158432c80130e360e4c1a2806900862172034c001110e158438d83450eea03a4035876f0f82231c0e884cf0a5216641d1815f07ea16fc5bf8147165202b4134826b078a0594409830f1075010e53b853106d6010c0b985e48087238c4b0895c807b209c00a88810036221444f88891bf2000448888870e6204bc3ba8ced15522314464876f048609343e38090803702e40008887111200544408067007a18246bc8431050e006c4ca80430b2e0322021c0011112221c00a888100ce00f43048d790862006c6768827009221343fd861100d2010c07786f70df2177441d8bf3011a0b7a00dc531050e006c18d8483013602cc04a40438002221c00a8881104e019c2758049109a044c01880ef1b0620ec6ed86fd120a00044438aa919da0d545fa88ad0ee223243c2879f176615cc0bf87171242010c03684e90a5a0f4466488d101561f4c19e403d8002221c44486cf002a22044138aa919da00f450f85970ac229a43528a7b0d3e25ac23e8cf50b7614b4101403d800222244438015110233b44138049109a019c3678069022600c40778d83091620ec6ed80af06aa2fd42e085c50b8e22b43ac803d020603c2034c001110e22246c7888300261cc42ce806881df044c0188e5a815f000444380151102209c03384eb1076376c4878001110e1bf4676835517ea1dc45d987770f3222b43cf8785155223242c685730e2e11f4057817f1242010c03684e90a5a0f6c2db8cc901de177a057c6c50336073c2dd85b705be02bc0a6411389b619b4222410388c2164c21e410180620cf43d580a70aa6119c21e4095812a069c1e440f18e6234fc342803d08c2195c21e820b0aa503be055872f14750056000801501de0b1c4438561104e1c5c0248659005e2132077c00100a20052072c5cf0e0e30e419a8191163628e2017cc3116360ec200ac889005e209c03380ef01da00540e280f10b9e039430481ad1ca103960248775155221345f0810310ba133c65e80e50e2e272c2b9875a81e300043678e4111062e3c2da858310b9005607680ef005e209c03381f7002a1dd40808813109a2aa45f0810310ba133c59c80e50e2e15cc07888c881cb196433180e48207160446889b704a21cd469f837b09fa0cf41a2871b0e3215cc32c80e5919204840724101800200bc36780671c82220c2c1827881e3133c294859d162903be017882701da01ac3ba80e9118e15842cb8a1f14d20efc368829e81db000444340e98cc63292073c3810fb21cd2017c02f111103962c784c6816b0124429406389a601d2017c001016a209c033802f110e221430e82870106) (ReplayFast.packedGroup 6 0x5414184db028a164c13b404b8a62017a022c0010d9e0114026804a811f04d443a404d802a04e4054804d01c2000c1bd891d10e9012e022884d000e0bdc047804a812f11a4535404b802a1c4415081290096126c23480430d4e119c0a48223087a044455b404b88ea173404484110095023e00a80450e222134026826119e2027c51984910142154c0b8816d0936146c66084bd0cae010a022c0010d9e011409c8015054202a4001886b0117005429982831912124c6d04045802a001c4268045021e0a84388839501120a1c17b8553025a00ac29c85130a2e107407186a105d2060c0f5402b802a0a8438883950aa6022424d8cf1013e08bc28d841d097a11b402b84f3087e00ac4bd804300e70f5c0a24045802a0a84388839501120a1c31080450ac209bc300807281130054388899708e901ce26b86a70ddd011600a810d05421c441ca80910aa6146c052803b0936135c022804380261e6c137871901e23c2c2b9834d153e010a022c6a701f9000600a8007008a000458780a305cd000600a80810a3a001c17b805f15d208ec09d8c8900fe36840b5849311f6041c00083df1ad2144c3c08e870a8d017e00a82f70c42016414184d907fa010415d85030ab626e42f14059896e0052022c053008a265400a8053009a038404f8a3312fe35047164053802a1c445748275013e28cc5ad84bb12f9011600a82a10a3a18840868089050613641fe8440800f001c076401780e6005a021c76b166e155a00dc70f080a154c00d401783f2005a004c71b015e03bc45b8381052a1a1402f4007800e014c16340078012001c0a0401b802a0c24150870d05e2246428d83971a11005e1278014800f00240038043109a39141a2801b1112016400b80450a122bd202cc0070012004c38b855b1c8a0d1400d8247002a0c5446f82a11ba20f64205812b0506060c2314007800e00240a04053801216e2022c0090026014c38b4017802a1c3c00b8044800f005400d870d0d9e0024009804304de1c642ad83451bba001c42680451112014e1a680090212006c2ed8053107617ac55086990d3615cc4644053811620fa022c01505420c24205812b02f2016442e8813024a1fea003c0150086007c00d8315000e37fc0c88889109a33ec41d4009802a006c004808f0086014a004c01500360e7438685cf0012277406a81cd05161084072883a8013023c00d839d001218ac00d85db111221342b48044811f0024300801b0d46010c04780150e1a173c06a821d0ca207340608484808b022c4204009802a0114021801b0b9e1c3400486590e2e156c04b80150e1a042c07c8ddd01b1002600a801b0e1a011402185cf001218a42ca4009802a006c38680450086173c0048099093103a600a85cf02b90266163815707c6101a004c015062a002438682c70b9e04ec0a6870511f6041c2108157029613dc0b340979d66004424c4045808a006a047c6a30b91022e14a808a808b005438686a30b9e011457781cd090a1124230861d018223c2011c0990045011610e80148087006c02187bf058e106c02285b9058e173c35a8c3914d2030433d4045858e187c62a85b88087010c30080968087025c0478043002a03a402280a302ca006a022c08f012e046400d85cf0cb211ec38b855b0e320d1402280150b9e11ec184870f1112026c08285fb02aa2462022c01506120a8402282cc81d3005404b808f0036042c021821d0146036204bc09701d20506710826e81d3025c00d801301ce0054386853102820154502850081cf0054150870f1b9a1c1204bc09702be039c5b480f681cf057c074808f00362224426870d0a62039c0a3415f812e006c0af80e902cb173c00d8b69011e2224426870d08360b6c54288371082257c5c980d282bf005400d85cf0b0205720a6c5cf0056136c10440e98036025c0748b69001203de09a88888013005418482a10b1e0022074c01b0b9e11ec38780f8812f005404b80a2814311a426640978b96006a047c0b9002a025c00d807901462f3c00d826f002603c40578a85167a028404780f680f3005430d82a10612152c046870f179e01e40098a6900962b0c234847481431d5c3fb409781b6006a046c01505420c34251405d9b9a0eb2013c625012d00762b386650e2d006e076801b011a0b1c42680a1003a009c574885d011a0b1c2b0879b14d22434114814d01d212b40e888c7110220ec1be805d074505360a68884814321345b4888114d2004c31585610f362434435822909be302c27784810ed61dbc3e5821901420a6c20f832507aa1512013c08d003a0b1c2b0890d04de0d1400a82c70e1214c40a082d30e0a2bbc11082b304da0c54281818907fa009c000401d80fa0b1c00e8a688037006c076415b8b7e16645944097800621c200dc07d012e02a404682c71af221340a7885d02b609d4534801d0035056e00a808d029a053c18b810282b30ca40ac8952829f00540a780a282b3005403f89ab1c9d025e00a814d02b2037c18c80a9011a025c426810304ea217400dc08d058e1584486879b10d60d3426f8003196a13bc14e89eb099e231c41d86f900360e8a081c01500fe14cc6ee8da102d6156c249826f192a232c0814097802a0c6416382a10e160e644a98a530c920d0c04b803b14d2004c6d685d515fd05660028014829f07ec00a414d8172))) (q (q (ReplayFast.packedGroup 6 0x337a006c86b04ea1b3c01f800300130004003c01506b20a8c0804001800e0024518801500120004003800d19c6005a006c001002202a4006814f0041004600a800900020044051800705ee02e4081401182b20052004c0070022002473d401181da0054002800d01520044010c001058e09d44268561004e29a443586630cca217426781d10f2a056a008c009000e39ec00a807f0002001c17b85331bba368404584931d2a23ec21f83df018e054c023845b03be0e6c1e2400d81720002004c0ed002a000415086490e160e640448b1b1b5a00244b282c70ac2062a004c01519c6000600480071462005405480110002213404d88890012001c17b80210c5209d40068017026a050402685930bd61a146fc888101f61c342ff80c100e6194447d8049046a17ec04280c8801b00540008021001218a4444800705ee0a843888bbd06f61ccc342800d01f637542fe400d802a0004444800705ee0a845de837b0019008600a8889000e0bdc05182a1177a027c519837b127e25fa008c009000e28c400a80010012001c17b8011004201fc2998ddd1b42032c2ad84a10926027c47d8c95002e00cc0638e91031500464e18014801300ac0038e7b01da00540008023000e0bdc00480390056020407b8141002200ec32c8a6d00e100ee17d85cf0be2193a008c407002203a201cc0150e1a01fc2998ddd1b42022c0b584930e063a5416588fb087e108408b815303c9008e00a802b0012001c05180450072020407b8023028100e600a861f0a6201640d681bb148a0a0a015c015001222241508dbb1ba20dec39986851baa06e2004c007001239ec004802b0002213400a801f0c4610e44448ae901be00a41508711072a02242a980390a72025c4fa4039816a03b2015c0150002222400487fb0a5a00a442682a10e220e54044849b012221ac0768a9f01a62212014c597026a046a004c00900020694444400d910237e43994009802a0a8400080051112001c17b8bbd00a60dec0458733022a03dc015884c80030054003800d0012005c58780a300020bdc07d80a9098a3a0438680290102013409a85930b36010c351805f08c21262014c015000e005c17b8b0f01f601fc2998ddd1b422b8c0b5855b094223cc580826e802f00f417e809480130054003800d002e011400082f700360a1c30e8029003e033c6ff80eb03ea00e429c8009009e00ec02b8b9b1bbe012a02bcd350186076a027c4230ff2327c2a9404b8a722ba42158b9b0aa610840be89d7027a25ca01cc015009600e416289a5027e04cc3c0404b802a187438680390e063a54162896d084200ec28d84af026e1e0201cc01502160a1c30e870d050600e42fb87048073005401b84490dde003c19b848f07e6141201bc6ad09aa1bba014c015000e003400b804500020a44143861d0e1a106c05880290e06252c4b68f150d0a12bc492804b085500a600a80070012106c02282f70e1a00a401b8039027e012e0998781068a3bc201bc015050e00dc20c8d731aae37cc67381d707d500a6014842a808b025417f806c80532f3c20d8013005200e464f84b2807323cc3f34029979e004c64f8468802f000444480150c3a001c17b801b00721c3400b80291d2900e6386809d0bf205844798ae6802f001c17b801b002e03b200dc0150356292200bc015050e001430e80cf002e1c3400382f7003623cc01d844914a20c4c0d7846d0b520b3c0c383b304262f7200dc70d003600a62108a7f0891006e00a846d00ae29a42874017802a187438680370d5a108c4b685a7047a112420480d70e061bbc0b0846d00ae11a405580f2801b00043678007002e020c307802900d6215c40e800d10ea0c1c04f8003003500a6000800705ee020c02280390002001c00b82f7008a2da40258539026a013c1bd8dd500521cd2027c01505421c3c17782d91232025c0db86a08097001c000801700f1011600a82a10e1e2ef45298cf1013e0dec39a85931b65005e00a82f700ba005a01cc03d060e01b2000c00101d9003640e83071009002641b82ff0fed00060038001008a002458780a9098a129c00a8009008a001c58780a30002189c17b804b01522134444804d0b26166c02185eb0d0a003437f805f15c60bec0168ab7050a0dd2006c039009e0034212851b013a3b3c32c8e46809f021c027805e8097005401085331912368457180cd0ab6136c2508c95005a09bc6bd87d48013005402280010d9e001c73d80a901460024001804b02c62222025c015000e0bdc0458533191201fc6d087030ab605ac250826f0e2e35ec3ea86590511002600080450152012c4268889009a166c0218015109a0004022804b015222240268593000e0bdc04c86ff0142060c0f0834506da2adc00440a1802a1c0437f80a1088e38dc0598ab71aa1028600a82fb08c211b46734099802a011405180010152012c426804d0b2602642f880150bae003401c805f084a0bec289851b11f602fc67b4099802a021c21e84470ab602cc088871b156e0d146a887030baa11b472b408788c23304200405f887a111c0888b00809f17541f38400809b049c50880ee807300e42348467087a088c0598111156e365a025c015008a213400382f702760a44025801f010e01343808aef0be2005474a84610e060a1c57e804f0c9e1f540ea825d0cda032437081f2809b) (ReplayFast.packedGroup 5 0xfc08f838d0072132c6e7839f054a002c2498074803f00f40158031000600040118017000a01ac026805f00c6020c38b80bb0ab6050c22e807b006a007c311844700fa11e42a9403d8062000438b855b0e320d14011800500d6013402f8063010e003c03d807f09f6117c28583e8805700c40008017000a01ac0318083008602ec000804b0046013403580170006136c22e803d14de111c0158469014d010e0008023009a19b402140318062220436780130cb2000403988891bf2287c02d4031802600c4039c0010046277438485d50bae01cc031c04b00e100c601880791112000c0318800811f29bc01540798026196402140638a5a04d2021c0010086000c0118017000a0a1c035804d00e2021c0418a2d17a60fec22f83e903860a9420980a7003e01e457681f28063004c32c80010062016e0118017000a01ac026804b00e2021c26d80830b622a3402d83fb15f100c600080230086044c0188d83005a1eac0314047808e048c254408d8bae0d0200ac59f0029015602a8014811703d400a408985a60052043c2210029021606a80148107178c00a4081929a005203fc26d002901f6062801480f704c400a407984b60052039c9b1002901c6196801480db01f40de406b84ce0052030c3770029017e07f801480bb102c00a405985ca005202bc91f0029003e007801480a7237c00a404f82160052026c2830029012e2a480148093282400a4047891a0052022c07d17d9010e0d18014807f0fbc00a403d83b2005201dc07d1aed00e61b180148067258c00a402b8f020052013c2cf0029008e1518014802f0d6400a4005862a0052001c00100060014011801701d9008e00a831706b20b1c48f839306ee2c2c11582d5078a01ec0a8855e802f00540018005000235f404d801701460204435885d003b01f4000831f1c4222143ab84cf0e36063c04985be802f005418b8359071a0f1c1158120800b03b400a80011afa21ac00280030152005c1638027003a149442e401d8ace137c000831f09de21741f8801d0159005e00a8003000a00046be82750282008c07b80168047005403e80011afa001400181c1028218ac13a888910d6071442e856f0eae06f44af8c190e3620ec010806112222202010c07d0ade2e4c000831f111a0ce41aa8776802f00541ac80710ba5003600a84df00020d6415180d10641000e0768015000219846be80a9001a005c36781410012000c0474017802a00046be8274801b0054000800d062e35f41ac82a301460e341b1808d028201dc53b8ab7031207b416781e117fe02f2006c015000235f40548005001a03b2008c015050e0d6448f83930e9e)) (q (ReplayFast.packedGroup 4 0xcbc02c83a70a31002e005801d0281002e012801d00160004001870d0042021402480e7120e050c2e88d830029009600e85b88033006400040218e1a008c0248055010a174427e8046803f000400b8003004618740268287009e00dc053808f06790076000800b0033008c46c400b803e0074163800b10d601bc00c400b8016000400e8023002e0e4c53b807703121c24044401f80a20076000801d0016007c012401d80620074013802911110076018800b005621ac000862b003a01d42ad871b00061c5c44482290002005c3fd85270136037415f806d1076008455f881300ce22043628064805700040118017003a00ac09780750cb2134c0168077040a029c04687ec8063000c00080078272001a013c0031329007e00b812116160172005c01f001600040018023002e001402b8e7f004d00662b380190e2d002e00f886b0016004c000831f0e2e15e42bb8719008a086c44088891106385c786400b803e21ac0058c9f0057000400e8a0500e900761c7820b00c1002e00f886b0006002c5b4801989be159c000831f0e3613bc11484810159002e000800b0c56007c43581c500060c7c00388890ff620ec73d85271c4200ac15f8be10e36198c55f877b003a00ec3b48019016d00ae2938e21057e008438d400b800a005c0118711023a) (ReplayFast.packedGroup 3 0xed000a004c72380010016072410080db00050016000800b039200641004001800e00140018001058e00542dc400580220504003800b0382000c30480010046005c035800500be01340318053001e026c20a83271bee115c0ef84e2800f001c43580090ace09bc2b3800d000500665e780028013000c00080090035004600c8002800f007c001c00b1af2227c0008011000603b400e81408007000c07680010016001c44f401d8016043c6bc889f0c120004011804b00d6013403884d90082003a005c00b01d9006e00b80230c3a0014034801b0ba200cc27e808a802b1c1c16380230b9e00bc35a80810232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h50 h58 h59 h60 h61 h64 h96 h105 h107 h114 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R (R Z1742 u66 66) u114 114),Z2643⟩,⟨⟨Z466,(R (R Z4147 u50 50) u114 114),Z466,Z466⟩,(R u96 Z1200 96),(R u6 Z1924 6),(R Z2804 u114 114)⟩,⟨(R u6 Z644 6),Z1389,(R (R Z2166 u105 105) u122 122),(R u121 Z2938 121)⟩,⟨Z872,Z1547,Z2363,Z3390⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4049,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R u107 Z1786 107),Z2692⟩,⟨(R u107 Z513 107),(R u121 Z1246 121),(R u7 Z1968 7),Z2829⟩,⟨Z686,Z1429,(R u60 (R u48 Z2235 48) 60),Z3200⟩,⟨Z916,Z1572,Z2398,Z3491⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4073,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1846,(R (R Z2726 u61 61) u181 181)⟩,⟨Z558,(R (R Z1294 u58 58) u154 154),Z2005,Z2850⟩,⟨(R u71 Z730 71),(R Z1479 u125 125),(R (R Z2299 u61 61) u173 173),(R Z3258 u125 125)⟩,⟨(R Z949 u67 67),(R u96 Z1632 96),Z2488,Z3635⟩⟩,⟨⟨⟨Z431,Z4108,Z431,Z431⟩,(R u71 Z1153 71),Z1886,Z2762⟩,⟨Z612,Z1351,(R u57 Z2072 57),Z2896⟩,⟨(R u1 Z806 1),Z1512,(R u48 Z2332 48),Z3325⟩,⟨Z990,(R u65 Z1673 65),(R (R Z2616 u59 59) u179 179),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z1746,Z2647⟩,⟨⟨(R Z472 u66 66),(R (R Z4152 u50 50) u114 114),(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1212 u72 72),(R u70 Z1940 70),Z2808⟩,⟨(R u6 Z653 6),(R u96 Z1402 96),(R u107 Z2202 107),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R (R Z894 u66 66) u114 114),Z1553,(R Z2376 u112 112),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4057,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),(R Z1820 u164 164),(R (R Z2699 u114 114) u124 124)⟩,⟨Z527,(R u121 Z1255 121),(R u7 Z1977 7),Z2836⟩,⟨(R u7 Z700 7),(R (R Z1451 u61 61) u157 157),(R u60 (R u48 Z2240 48) 60),(R Z3208 u125 125)⟩,⟨Z926,Z1578,Z2422,Z3517⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4079,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),Z1850,Z2738⟩,⟨Z576,Z1307,(R u48 Z2019 48),Z2856⟩,⟨(R u48 Z746 48),Z1487,Z2306,(R Z3263 u125 125)⟩,⟨(R Z972 u148 148),(R u96 Z1636 96),(R u57 Z2505 57),Z3651⟩⟩,⟨⟨⟨Z440,Z4114,Z440,Z440⟩,Z1163,Z1895,(R Z2779 u50 50)⟩,⟨Z619,Z1365,(R Z2086 u43 43),Z2903⟩,⟨(R u65 Z826 65),Z1517,Z2337,Z3353⟩,⟨Z996,(R Z1687 u105 105),Z2623,Z3854⟩⟩⟩,⟨⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R Z1053 u69 69),(R (R Z1772 u3 3) u43 43),(R u60 Z2656 60)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4157,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2814⟩,⟨(R u70 Z668 70),(R u96 Z1407 96),(R u107 Z2214 107),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z898,(R u96 Z1563 96),(R Z2381 u112 112),Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4062,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1093 70),Z1828,Z2706⟩,⟨(R Z550 u140 140),(R u121 Z1261 121),(R u71 Z1993 71),Z2840⟩,⟨(R u71 Z714 71),Z1457,(R u107 Z2251 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z933,(R u96 Z1615 96),(R Z2432 u112 112),Z3545⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4085,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1869,(R Z2748 u125 125)⟩,⟨Z580,(R Z1319 u122 122),(R Z2034 u8 8),Z2862⟩,⟨(R u96 Z771 96),Z1499,(R Z2324 u105 105),(R u96 Z3305 96)⟩,⟨(R Z977 u148 148),Z1640,(R u121 Z2528 121),Z3689⟩⟩,⟨⟨⟨Z450,Z4119,Z450,Z450⟩,(R (R Z1187 u8 8) u32 32),Z1905,Z2787⟩,⟨(R Z628 u69 69),Z1372,(R (R Z2140 u58 58) u170 170),Z2909⟩,⟨(R u65 Z834 65),(R u96 Z1522 96),(R u48 Z2342 48),Z3376⟩,⟨Z1001,Z1704,Z2627,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4044,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1778,(R u60 Z2667 60)⟩,⟨⟨(R u107 Z504 107),Z4163,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1232 57),Z1952,Z2820⟩,⟨(R u70 Z676 70),Z1415,(R u107 (R Z2220 u105 105) 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z905,(R u96 Z1567 96),(R u48 Z2386 48),Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4068,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1837,(R (R Z2721 u61 61) u181 181)⟩,⟨Z554,Z1286,(R u71 Z2000 71),Z2845⟩,⟨(R u71 Z723 71),Z1468,(R (R Z2275 u112 112) u124 124),Z3242⟩,⟨Z942,(R u96 Z1623 96),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3598⟩⟩,⟨⟨⟨Z421,Z4102,Z421,Z421⟩,(R u71 Z1146 71),Z1880,Z2753⟩,⟨(R Z601 u5 5),Z1333,Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z795 1),(R u96 Z1508 96),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨Z981,(R u1 Z1653 1),(R Z2537 u114 114),Z3756⟩⟩,⟨⟨⟨Z457,Z4134,Z457,Z457⟩,Z1193,(R u6 Z1918 6),(R Z2800 u114 114)⟩,⟨(R u6 Z635 6),Z1378,Z2156,(R u57 Z2927 57)⟩,⟨Z845,Z1532,Z2348,Z3384⟩,⟨(R Z1025 u5 5),Z1721,Z2638,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R (R Z1743 u66 66) u114 114),Z2644⟩,⟨⟨(R Z468 u66 66),(R (R Z4148 u50 50) u114 114),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1202,(R u6 Z1925 6),(R Z2805 u114 114)⟩,⟨(R u6 Z647 6),(R u60 Z1390 60),(R (R Z2167 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨Z873,Z1549,Z2365,Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4051,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),(R u107 Z1789 107),(R (R Z2694 u114 114) u124 124)⟩,⟨(R u107 Z516 107),(R u121 Z1249 121),(R u7 Z1973 7),Z2833⟩,⟨(R u7 Z694 7),Z1430,(R u48 Z2236 48),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z919 u3 3),Z1573,(R u107 Z2419 107),Z3495⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4075,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1847,Z2729⟩,⟨Z564,Z1297,Z2011,Z2853⟩,⟨(R u71 Z732 71),(R Z1480 u125 125),(R (R Z2300 u61 61) u173 173),(R Z3259 u125 125)⟩,⟨(R Z950 u67 67),(R u96 Z1633 96),(R u57 Z2499 57),Z3641⟩⟩,⟨⟨⟨Z433,Z4109,Z433,Z433⟩,(R u71 Z1155 71),Z1889,Z2767⟩,⟨Z613,Z1353,(R u57 Z2074 57),Z2898⟩,⟨(R u1 Z811 1),Z1513,(R u48 Z2333 48),Z3327⟩,⟨Z992,(R u65 Z1676 65),(R (R Z2618 u59 59) u179 179),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,Z1749,(R u60 Z2652 60)⟩,⟨⟨Z474,Z4153,Z474,Z474⟩,Z1216,(R u70 Z1941 70),Z2811⟩,⟨(R u70 Z661 70),Z1403,(R u107 Z2204 107),(R u121 Z3038 121)⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1555 u32 32),(R Z2377 u112 112),Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4058,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R Z1824 u164 164),Z2700⟩,⟨Z528,(R u121 Z1257 121),(R u7 Z1978 7),Z2837⟩,⟨(R u7 Z703 7),(R (R Z1453 u61 61) u157 157),(R u48 Z2241 48),(R (R Z3209 u122 122) u125 125)⟩,⟨Z928,Z1579,Z2424,Z3519⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4081,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),Z1851,Z2742⟩,⟨Z577,Z1309,(R u48 Z2022 48),Z2857⟩,⟨(R u48 Z752 48),Z1488,Z2311,Z3292⟩,⟨(R Z973 u148 148),(R u96 Z1637 96),(R u57 Z2506 57),Z3661⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z4116 u50 50) u114 114),(R Z442 u2 2),(R Z442 u2 2)⟩,Z1170,(R Z1900 u69 69),Z2781⟩,⟨Z622,Z1369,Z2117,Z2906⟩,⟨(R u65 Z828 65),(R u96 Z1518 96),Z2339,Z3372⟩,⟨Z998,Z1693,Z2624,Z3866⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4041 u50 50) u114 114),Z161,Z161⟩,(R Z1055 u69 69),(R u107 Z1774 107),(R u60 Z2664 60)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4158,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2815⟩,⟨(R u70 Z670 70),Z1409,(R u107 (R Z2217 u105 105) 107),Z3158⟩,⟨Z900,(R u96 Z1564 96),Z2382,Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4063,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),Z1833,Z2707⟩,⟨(R Z551 u140 140),Z1263,(R u71 Z1994 71),Z2841⟩,⟨(R u71 Z717 71),Z1460,(R u107 Z2253 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z935,(R u96 Z1617 96),(R u48 Z2437 48),Z3546⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4086,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨Z590,(R Z1320 u122 122),Z2038,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u96 Z777 96),Z1500,(R (R Z2325 u105 105) u125 125),(R (R Z3311 u112 112) u124 124)⟩,⟨Z978,(R u1 Z1644 1),(R u121 Z2529 121),Z3696⟩⟩,⟨⟨⟨Z451,Z4121,Z451,Z451⟩,(R (R Z1189 u8 8) u32 32),(R u6 Z1912 6),Z2788⟩,⟨(R Z630 u69 69),Z1373,(R (R Z2141 u58 58) u170 170),Z2910⟩,⟨(R u65 Z835 65),(R u96 Z1523 96),(R u48 Z2343 48),Z3378⟩,⟨Z1002,(R (R Z1716 u2 2) u50 50),Z2629,Z4018⟩⟩⟩,⟨⟨⟨⟨Z187,Z4046,Z187,Z187⟩,(R u6 Z1065 6),(R u107 Z1780 107),Z2679⟩,⟨⟨Z506,Z4164,Z506,Z506⟩,(R u57 Z1234 57),Z1958,Z2821⟩,⟨(R u70 Z677 70),(R u96 Z1418 96),(R u107 (R Z2222 u105 105) 107),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z907,(R u96 Z1569 96),(R u48 Z2390 48),Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4070 u50 50) u114 114),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1103 70),Z1839,(R (R Z2722 u61 61) u181 181)⟩,⟨Z555,(R (R Z1291 u58 58) u154 154),(R u71 Z2002 71),Z2846⟩,⟨(R u71 Z726 71),(R Z1476 u125 125),Z2276,Z3245⟩,⟨(R Z945 u67 67),(R u96 Z1626 96),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3602⟩⟩,⟨⟨⟨Z424,Z4104,Z424,Z424⟩,(R u71 Z1148 71),Z1881,Z2755⟩,⟨(R Z602 u5 5),(R (R Z1344 u59 59) u155 155),(R (R Z2059 u72 72) u112 112),Z2887⟩,⟨(R u1 Z798 1),(R u96 Z1509 96),Z2329,Z3320⟩,⟨Z984,(R u1 Z1655 1),Z2594,Z3767⟩⟩,⟨⟨⟨Z459,Z4136,Z459,Z459⟩,(R u96 Z1194 96),(R u6 Z1920 6),(R Z2801 u114 114)⟩,⟨(R u6 Z638 6),(R u60 Z1379 60),Z2158,(R u57 Z2928 57)⟩,⟨Z847,Z1534,Z2360,Z3385⟩,⟨(R Z1027 u5 5),Z1724,Z2639,(R (R Z4025 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4031,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R (R Z1744 u66 66) u114 114),Z2645⟩,⟨⟨(R Z469 u66 66),(R (R Z4149 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u96 Z1204 96),(R u70 Z1935 70),Z2806⟩,⟨(R u6 Z650 6),(R u60 Z1391 60),(R (R Z2168 u105 105) u122 122),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨Z876,Z1550,Z2372,Z3413⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4054,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1074 6),(R Z1795 u67 67),(R (R Z2695 u114 114) u124 124)⟩,⟨(R u107 Z519 107),(R u121 Z1251 121),(R u7 Z1974 7),Z2834⟩,⟨(R u7 Z695 7),Z1434,(R u60 Z2237 60),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z921 u3 3),Z1575,(R u107 Z2420 107),Z3501⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4076,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1848,Z2733⟩,⟨Z566,Z1300,(R u48 Z2013 48),Z2854⟩,⟨Z735,Z1481,(R (R Z2301 u61 61) u173 173),(R Z3260 u125 125)⟩,⟨Z951,(R u96 Z1634 96),(R u57 Z2502 57),Z3644⟩⟩,⟨⟨⟨Z434,Z4111,Z434,Z434⟩,(R u71 Z1156 71),Z1890,Z2768⟩,⟨Z616,Z1356,(R u57 Z2081 57),Z2899⟩,⟨(R u65 Z821 65),Z1514,Z2334,Z3328⟩,⟨Z993,(R u65 Z1679 65),(R (R Z2619 u59 59) u179 179),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4036,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1752,Z2653⟩,⟨⟨Z477,Z4154,Z477,Z477⟩,(R u57 Z1220 57),(R u70 Z1944 70),Z2812⟩,⟨(R u70 Z664 70),Z1404,(R u107 Z2205 107),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R (R Z896 u66 66) u114 114),(R u96 Z1561 96),(R Z2378 u112 112),Z3425⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4059,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1089 70),(R Z1825 u164 164),Z2703⟩,⟨Z532,(R u121 Z1258 121),(R u71 Z1988 71),Z2838⟩,⟨(R u7 Z704 7),(R (R Z1454 u61 61) u157 157),(R u60 (R u48 Z2242 48) 60),Z3211⟩,⟨Z929,Z1586,(R u107 Z2425 107),Z3521⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4083 u50 50) u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),Z1852,Z2745⟩,⟨Z578,(R Z1317 u122 122),(R u48 Z2025 48),Z2858⟩,⟨(R (R Z760 u8 8) u32 32),Z1490,Z2317,(R u96 Z3294 96)⟩,⟨(R Z975 u148 148),(R u96 Z1638 96),(R Z2511 u50 50),Z3663⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4117,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,(R Z1901 u69 69),Z2782⟩,⟨Z625,Z1370,Z2124,Z2907⟩,⟨(R u65 Z830 65),(R u96 Z1519 96),(R u48 Z2340 48),Z3373⟩,⟨Z999,Z1695,Z2625,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4042,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1056 u69 69),Z1775,(R u60 Z2665 60)⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,(R u57 Z1229 57),(R u70 Z1950 70),Z2817⟩,⟨(R u70 Z673 70),(R u96 Z1412 96),(R u107 (R Z2218 u105 105) 107),Z3178⟩,⟨Z902,(R u96 Z1565 96),(R u48 Z2384 48),Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4065,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1835,Z2710⟩,⟨(R Z552 u140 140),Z1269,(R u71 Z1997 71),Z2843⟩,⟨(R u71 Z720 71),Z1462,(R u107 Z2258 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z937,(R u96 Z1620 96),(R u48 Z2439 48),Z3550⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4088,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R Z2751 u125 125)⟩,⟨Z596,(R Z1321 u122 122),Z2040,(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1502 u32 32),(R Z2326 u125 125),Z3317⟩,⟨Z979,(R u1 Z1647 1),(R u121 Z2531 121),Z3699⟩⟩,⟨⟨⟨Z453,Z4122,Z453,Z453⟩,Z1190,(R u6 Z1914 6),Z2793⟩,⟨(R Z632 u69 69),Z1374,(R (R Z2143 u58 58) u170 170),Z2911⟩,⟨(R u65 Z837 65),Z1525,(R u48 Z2345 48),Z3380⟩,⟨Z1003,(R (R Z1718 u2 2) u50 50),Z2630,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4047,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),(R u107 Z1783 107),Z2680⟩,⟨⟨(R u107 Z507 107),Z4167,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1235 57),(R u7 Z1962 7),Z2823⟩,⟨(R u70 Z679 70),(R Z1425 u124 124),Z2223,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z911,(R u96 Z1570 96),(R u48 Z2392 48),Z3472⟩⟩,⟨⟨⟨Z368,Z4071,Z368,Z368⟩,Z1105,Z1841,(R (R Z2724 u61 61) u181 181)⟩,⟨Z556,(R (R Z1292 u58 58) u154 154),(R u71 Z2003 71),Z2847⟩,⟨(R u71 Z727 71),(R Z1477 u125 125),Z2283,Z3246⟩,⟨(R Z947 u67 67),(R u96 Z1628 96),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨Z425,(R (R Z4106 u50 50) u114 114),Z425,Z425⟩,(R u71 Z1150 71),Z1883,Z2757⟩,⟨Z609,(R (R Z1345 u59 59) u155 155),(R (R Z2061 u72 72) u112 112),Z2890⟩,⟨(R u1 Z802 1),(R u96 Z1510 96),(R u48 Z2330 48),Z3321⟩,⟨Z986,(R u1 Z1658 1),Z2598,Z3773⟩⟩,⟨⟨⟨Z460,Z4138,Z460,Z460⟩,Z1196,(R u6 Z1921 6),(R Z2802 u114 114)⟩,⟨(R u6 Z641 6),(R u60 Z1384 60),Z2161,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z856,Z1545,Z2361,Z3386⟩,⟨Z1032,Z1730,Z2641,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4032,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,(R (R Z1745 u66 66) u114 114),Z2646⟩,⟨⟨(R Z471 u66 66),(R (R Z4151 u50 50) u114 114),(R Z471 u66 66),(R Z471 u66 66)⟩,(R u96 Z1207 96),(R u70 Z1938 70),Z2807⟩,⟨(R u6 Z651 6),(R u60 Z1395 60),(R u107 Z2201 107),(R u121 Z3036 121)⟩,⟨Z882,Z1552,Z2374,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4056 u50 50) u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1799,(R (R Z2697 u114 114) u124 124)⟩,⟨(R Z521 u67 67),(R u121 Z1252 121),(R u7 Z1976 7),Z2835⟩,⟨(R u7 Z697 7),(R (R Z1450 u61 61) u157 157),(R u60 Z2239 60),(R (R Z3207 u122 122) u125 125)⟩,⟨Z925,Z1576,(R u107 Z2421 107),Z3505⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4078,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1849,Z2736⟩,⟨Z574,Z1303,(R u48 Z2016 48),Z2855⟩,⟨Z739,Z1486,Z2304,(R Z3261 u125 125)⟩,⟨Z963,(R u96 Z1635 96),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨Z437,Z4112,Z437,Z437⟩,Z1158,Z1892,(R Z2776 u50 50)⟩,⟨Z618,Z1362,(R u57 Z2083 57),Z2902⟩,⟨(R u65 Z824 65),Z1516,Z2335,Z3351⟩,⟨Z995,(R u65 Z1682 65),(R (R Z2620 u59 59) u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4037,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),(R (R Z1768 u3 3) u43 43),(R u60 Z2655 60)⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,(R u57 Z1223 57),(R u70 Z1946 70),Z2813⟩,⟨(R u70 Z667 70),(R u96 Z1406 96),(R u107 Z2213 107),(R u121 Z3040 121)⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1562 96),(R Z2379 u112 112),Z3427⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4061,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1827,Z2704⟩,⟨Z536,(R u121 Z1260 121),(R u71 Z1991 71),Z2839⟩,⟨(R u7 Z706 7),Z1455,(R u60 Z2243 60),Z3231⟩,⟨Z931,(R u96 Z1614 96),(R u107 Z2427 107),Z3524⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4084,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1129 7),Z1860,(R Z2747 u125 125)⟩,⟨Z579,(R Z1318 u122 122),(R u48 Z2028 48),Z2859⟩,⟨(R u96 Z768 96),Z1491,(R (R Z2323 u105 105) u125 125),(R u96 Z3299 96)⟩,⟨(R Z976 u148 148),(R u96 Z1639 96),(R u121 Z2525 121),Z3670⟩⟩,⟨⟨⟨Z448,Z4118,Z448,Z448⟩,(R (R Z1184 u8 8) u32 32),(R Z1902 u69 69),Z2783⟩,⟨(R Z627 u69 69),Z1371,(R (R Z2138 u58 58) u170 170),Z2908⟩,⟨(R u65 Z832 65),(R u96 Z1520 96),(R u48 Z2341 48),Z3375⟩,⟨Z1000,Z1698,Z2626,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4043,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1057,(R u107 Z1777 107),Z2666⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,(R u57 Z1231 57),(R u70 Z1951 70),Z2819⟩,⟨(R u70 Z674 70),(R u96 Z1413 96),(R u107 (R Z2219 u105 105) 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z903,(R u96 Z1566 96),(R u48 Z2385 48),Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4066,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1836,Z2713⟩,⟨(R Z553 u140 140),Z1275,(R u71 Z1999 71),Z2844⟩,⟨(R u71 Z721 71),Z1465,Z2264,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z939,(R u96 Z1622 96),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3555⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4089,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),Z1879,(R Z2752 u125 125)⟩,⟨Z599,Z1322,Z2043,(R (R Z2884 u64 64) u184 184)⟩,⟨Z792,(R Z1505 u32 32),(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨Z980,(R u1 Z1650 1),(R u121 Z2532 121),Z3703⟩⟩,⟨⟨⟨Z454,(R (R Z4133 u50 50) u114 114),Z454,Z454⟩,(R u96 Z1191 96),(R u6 Z1915 6),Z2794⟩,⟨Z633,Z1375,Z2154,(R u57 Z2926 57)⟩,⟨Z840,Z1526,Z2346,Z3382⟩,⟨Z1004,Z1720,Z2633,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4048,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1784,Z2683⟩,⟨(R u107 Z510 107),Z1237,(R u7 Z1967 7),Z2824⟩,⟨Z682,Z1428,(R u48 Z2234 48),Z3198⟩,⟨Z913,Z1571,Z2396,Z3489⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4072,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1845,(R (R Z2725 u61 61) u181 181)⟩,⟨Z557,(R (R Z1293 u58 58) u154 154),(R u71 Z2004 71),Z2849⟩,⟨(R u71 Z729 71),(R Z1478 u125 125),(R (R Z2297 u61 61) u173 173),Z3247⟩,⟨(R Z948 u67 67),(R u96 Z1629 96),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨Z427,Z4107,Z427,Z427⟩,(R u71 Z1152 71),Z1884,Z2761⟩,⟨Z610,(R (R Z1346 u59 59) u155 155),(R u57 Z2070 57),Z2892⟩,⟨(R u1 Z804 1),(R u96 Z1511 96),(R u48 Z2331 48),Z3323⟩,⟨Z989,(R u65 Z1670 65),(R (R Z2615 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z463,Z4139,Z463,Z463⟩,(R u96 Z1198 96),(R u6 Z1923 6),Z2803⟩,⟨(R u6 Z642 6),(R u60 Z1385 60),(R (R Z2164 u105 105) u122 122),(R u121 Z2936 121)⟩,⟨(R (R Z868 u2 2) u50 50),Z1546,Z2362,Z3388⟩,⟨Z1034,(R Z1741 u66 66),Z2642,Z4027⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
