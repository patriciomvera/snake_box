import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2227518 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (lf 56628003266595) (lf 15638143113) (lf 13503584177088541343790)) (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 5839167571) (lf 208915598884924)) (node (node (lf 100615985504407) (lf 11274616849) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 122610379350219) (lf 3244303)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (lf 69823216672799) (lf 1603340847750348836) (lf 3473719))) (node (node (node (lf 565253) (lf 3309933) (lf 565253) (lf 565253)) (lf 10920940892388331913224) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 186922681532436) (lf 1720444884831944766)) (node (node (lf 1261021641035644936) (lf 16107044881) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 94905178124558541550665770) (lf 1135028616763703500) (lf 3375385)) (node (node (lf 10805829783) (lf 139652339056726) (lf 10805829783) (lf 10805829783)) (lf 4228259873) (lf 66528037642341) (lf 3391811))) (node (node (node (lf 9740061023700435124228) (lf 3539315) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 32438747504683) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 1080961229026295952) (lf 1540282755446358086) (lf 141304291885304)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 8389107771) (lf 69825364451415) (lf 3195173)) (node (node (lf 270365) (lf 136355548954736) (lf 270365) (lf 270365)) (lf 55531042021443) (lf 1958059) (lf 3342667))) (node (node (node (lf 1679493) (lf 3375485) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 13893198023) (lf 140754200363192)) (node (node (lf 954848893111279748) (lf 14630469639) (lf 954848893111279748) (lf 954848893111279748)) (lf 169328146415636) (lf 16711885015) (lf 3482023)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (lf 138551150198940) (lf 1144036915530088606) (lf 3309867)) (node (lf 55528357404707) (lf 15637995717) (lf 16175177933) (lf 3424599)))) (node (node (node (node (lf 548871) (lf 3424613) (lf 548871) (lf 548871)) (lf 88859811084653856798556166) (lf 1044953874094915720) (lf 16175194287)) (node (node (lf 1433759) (lf 1089553) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 6107619411) (lf 140754468831452)) (node (node (lf 118208171532435) (lf 12482723857) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 122060556427466) (lf 3391763)) (node (node (lf 2214846491) (lf 14227898452) (lf 2214846491) (lf 2214846491)) (lf 140200551866551) (lf 1612349146718330918) (lf 3391803))) (node (node (node (lf 1613957) (lf 3309935) (lf 1613957) (lf 1613957)) (lf 101716168319113) (lf 5436448837) (lf 141303419363561)) (node (node (lf 3422724115) (lf 819205) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 121510330671253) (lf 141304358887615)) (node (node (lf 101715094462601) (lf 16912449553) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559979) (lf 1135028616360984732) (lf 3490073)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 1441185969645944864) (lf 16712081641) (lf 3195205))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 11745468587) (lf 5436465223) (lf 203417839091762)) (node (node (lf 5704425491) (lf 10200743943) (lf 5704425491) (lf 5704425491)) (lf 417811) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 69825364418639) (lf 3227943)) (node (node (lf 88521156264080) (lf 139654620758136) (lf 88521156264080) (lf 88521156264080)) (lf 14295867589) (lf 1941613) (lf 3260753))) (node (node (node (lf 918828892453732484) (lf 3473789) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 30238650343447) (lf 835591) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 14564368537) (lf 3178761)) (node (node (lf 2214830101) (lf 12214648886) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 23623090256) (lf 3244337)) (node (lf 6778331173) (lf 14027382921) (lf 139104396091597) (lf 3359067)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100067236438150) (lf 43435877294147) (lf 17114718383)) (node (node (lf 1187857) (lf 11274616837) (lf 1187857) (lf 1187857)) (lf 91277957943850287122169894) (lf 6107586579) (lf 1153060608667254972)) (node (node (lf 7895918115861830975622) (lf 14362001425) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136351858475160) (lf 122060489179290) (lf 3227925)) (node (node (lf 2080595991) (lf 138552693194836) (lf 2080595991) (lf 2080595991)) (lf 140200551833759) (lf 1612349146650951718) (lf 3309887))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 14027432139) (lf 141303419347121)) (node (node (lf 5570224147) (lf 16107044869) (lf 5570224147) (lf 5570224147)) (lf 7583703081) (lf 118761551593620) (lf 140754603065534)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637226) (lf 8523604059) (lf 3244315)) (node (node (lf 14966841503) (lf 16107044964) (lf 14966841503) (lf 14966841503)) (lf 5033730115) (lf 136355549880488) (lf 3211591))) (node (node (node (lf 630813) (lf 3539321) (lf 630813) (lf 630813)) (lf 1417261) (lf 7449731147) (lf 3080313)) (node (node (lf 5704491029) (lf 12214255623) (lf 5704491029) (lf 5704491029)) (lf 3959840803) (lf 122060287959238) (lf 3227907)) (node (node (lf 120407060603027) (lf 119858042454056) (lf 120407060603027) (lf 120407060603027)) (lf 8389107757) (lf 140202699612375) (lf 3424553)) (node (lf 2886000675) (lf 56630151012419) (lf 68727060930637) (lf 3375445))) (node (node (node (lf 385031) (lf 3383707) (lf 385031) (lf 385031)) (lf 15906250925) (lf 5436465229) (lf 8523833435)) (node (node (lf 47832446984211) (lf 16643981319) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 1794139) (lf 3178765)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 4228309023) (lf 193520355377184) (lf 3391797)) (node (lf 11544076420) (lf 14564335813) (lf 69826572574823) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 13893214411) (lf 62129856946225)) (node (node (lf 663569) (lf 12482723845) (lf 663569) (lf 663569)) (lf 11745452199) (lf 186922681647172) (lf 69827243532351)) (node (node (lf 18143619768341) (lf 819217) (lf 18143619768341) (lf 18143619768341)) (lf 67624193466427) (lf 139103053766861) (lf 3211543)) (node (node (lf 6375596055) (lf 14362132566) (lf 6375596055) (lf 6375596055)) (lf 1144019321196232862) (lf 57731273498665) (lf 3440961))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 52232641470535) (lf 141304359002361)) (node (node (lf 7969822190145161576584) (lf 117657945423896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466155389082) (lf 6376054815) (lf 3359011)) (node (node (lf 2214846489) (lf 16107044966) (lf 2214846489) (lf 2214846489)) (lf 11880072519325024026691) (lf 1941707) (lf 3195211))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 7315234859) (lf 14027448523) (lf 141303956185273)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 3422855189) (lf 122060220711062) (lf 3326211)) (node (node (lf 120409073901723) (lf 136350717116456) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021037) (lf 140202699579599) (lf 3162411)) (node (lf 1351717) (lf 12027736546106338197510) (lf 13429734148748914294828) (lf 3490133))) (node (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 14027448525) (lf 2072701)) (node (node (lf 84023517546408279781031942) (lf 17046683655) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015642742935) (lf 12765696389844703002650) (lf 3293453)) (node (node (lf 10805813397) (lf 12483067962) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 59930162274341) (lf 3522869)) (node (lf 30239724216359) (lf 14564237449) (lf 69826572574767) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (lf 56628540137507) (lf 1044953874766020804) (lf 13503584176538181550126)) (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 6107603027) (lf 208915598770236)) (node (node (lf 118208171548823) (lf 11275477032) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 122610379350171) (lf 3260687)) (node (node (lf 14832607389) (lf 139650460008506) (lf 14832607389) (lf 14832607389)) (lf 96114251522628260181950494) (lf 13134568226422339960868) (lf 3506487))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (lf 128104447402149) (lf 5436448843) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 121510599237829) (lf 1720444884026638398)) (node (node (lf 1261025489527685128) (lf 16107315312) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 94905178124558541550665754) (lf 995415378645057692) (lf 3408153)) (node (node (lf 12819112095) (lf 14630551642) (lf 12819112095) (lf 12819112095)) (lf 4094042145) (lf 62129454227497) (lf 3424579))) (node (node (node (lf 11342651529) (lf 3252619) (lf 11342651529) (lf 11342651529)) (lf 1342097980676988962) (lf 8707854109071898132676) (lf 1007699)) (node (node (lf 1677893651) (lf 1187847) (lf 1677893651) (lf 1677893651)) (lf 450611) (lf 1540282755446358038) (lf 141304291885296)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 4094124077) (lf 52232909938719) (lf 3227941)) (node (node (lf 270361) (lf 138554572243056) (lf 270361) (lf 270361)) (lf 55531042086981) (lf 16040681643) (lf 3391821))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 14966972619) (lf 140754200232120)) (node (node (lf 1237015) (lf 14630838362) (lf 1237015) (lf 1237015)) (lf 1387141673934684180) (lf 14564384921) (lf 3514795)) (node (node (lf 2214830107) (lf 117659958689846) (lf 2214830107) (lf 2214830107)) (lf 138551150084252) (lf 1144036915530023070) (lf 3457327)) (node (lf 6778298403) (lf 13356277897) (lf 16175177901) (lf 3473751)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 1044953874766020744) (lf 140203907735759)) (node (node (lf 1695903) (lf 1187973) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 5839151171) (lf 140754468831420)) (node (node (lf 118209782145171) (lf 12483436602) (lf 118209782145171) (lf 118209782145171)) (lf 136901614182553) (lf 122060556427418) (lf 3522835)) (node (node (lf 2214846487) (lf 14227914836) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 13208364209916567142438) (lf 3440955))) (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 7315529805) (lf 132507192074449)) (node (node (lf 5570207763) (lf 1089636) (lf 5570207763) (lf 5570207763)) (lf 7583703087) (lf 120960776315076) (lf 141304358756543)) (node (node (lf 119307280490633) (lf 16912621692) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559963) (lf 1826911) (lf 3522841)) (node (node (lf 14966579355) (lf 138553095848026) (lf 14966579355) (lf 14966579355)) (lf 175926021586976) (lf 136905372803241) (lf 3227973))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 12550774955) (lf 6376005711) (lf 2039929)) (node (node (lf 1946361877) (lf 10201653272) (lf 1946361877) (lf 1946361877)) (lf 3959873587) (lf 122610110881943) (lf 3187075)) (node (node (lf 10404369013426501156891) (lf 102265856147496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 499757) (lf 69825364418591) (lf 3309863)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 116561924366468) (lf 68727060930661) (lf 3342673))) (node (node (node (lf 253969) (lf 3506557) (lf 253969) (lf 253969)) (lf 12684992683) (lf 16040845519) (lf 8523849851)) (node (node (lf 47830836387863) (lf 1106022) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 136903762026649) (lf 3211529)) (node (node (lf 4093911069) (lf 131953610063926) (lf 4093911069) (lf 4093911069)) (lf 4228341791) (lf 193520355377184) (lf 3260721)) (node (lf 6778363941) (lf 15638143175) (lf 139104396091565) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 50033081294923) (lf 1144046262788145326)) (node (node (lf 139273) (lf 11275378728) (lf 139273) (lf 139273)) (lf 11879702695) (lf 102157552558725185994768402) (lf 2089087)) (node (node (lf 7896026205551489900678) (lf 14362484822) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136351858360472) (lf 121510733455565) (lf 3277077)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 860289795624386718) (lf 1908841) (lf 3350935))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 13758980293) (lf 141303419314385)) (node (node (lf 3422773267) (lf 16107217008) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 120960574849172) (lf 140754602934462)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466222637210) (lf 6376087583) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 16643981412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5570601027) (lf 1958125) (lf 3227975))) (node (node (node (lf 630829) (lf 3162491) (lf 630829) (lf 630829)) (lf 3288703019) (lf 6375989319) (lf 25233924200)) (node (node (lf 83418980732527781374738436) (lf 12214919222) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 122060287959190) (lf 3260675)) (node (node (lf 120409073885339) (lf 11275108392) (lf 120409073885339) (lf 120409073885339)) (lf 8389107741) (lf 122610245099679) (lf 3457321)) (node (lf 3422871587) (lf 56630687883331) (lf 68727060930605) (lf 3391829))) (node (node (node (lf 647175) (lf 3408255) (lf 647175) (lf 647175)) (lf 12684992677) (lf 7583965263) (lf 8523833403)) (node (node (lf 47832447049751) (lf 16644104312) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 52232909905947) (lf 3195149)) (node (node (lf 10537361557) (lf 116560715481146) (lf 10537361557) (lf 10537361557)) (lf 8523341879) (lf 23622975520) (lf 3424565)) (node (lf 1368103) (lf 15638077637) (lf 62129856897103) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3539303) (lf 73733) (lf 73733)) (lf 10920940892388331929636) (lf 14698520779) (lf 62129856716849)) (node (node (lf 1187977) (lf 12483338298) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 186922681647124) (lf 69826438225983)) (node (node (lf 13745439023113) (lf 1187940) (lf 13745439023113) (lf 13745439023113)) (lf 33539064487963) (lf 139103053766813) (lf 3227927)) (node (node (lf 6375858207) (lf 131955757547606) (lf 6375858207) (lf 6375858207)) (lf 1144019320927797406) (lf 66528037642343) (lf 3473729))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 52232641470487) (lf 141304359002353)) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 8523604047) (lf 3391779)) (node (node (lf 270367) (lf 16643981414) (lf 270367) (lf 270367)) (lf 1613893) (lf 1941675) (lf 3244363))) (node (node (node (lf 1679505) (lf 3277179) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 14027448519) (lf 141303956054201)) (node (node (lf 117108525703317) (lf 14228185172) (lf 117108525703317) (lf 117108525703317)) (lf 4093943829) (lf 14564384981) (lf 3350935)) (node (node (lf 120409073868947) (lf 138549740404776) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 140202699579551) (lf 3195179)) (node (lf 2751766563) (lf 14430101703) (lf 13429788193594314162220) (lf 3539285))) (node (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 16174948559) (lf 68727732019261)) (node (node (lf 87421443301523) (lf 17046757502) (lf 87421443301523) (lf 87421443301523)) (lf 104465954168998) (lf 12765696389844702937114) (lf 3326221)) (node (node (lf 12684894365) (lf 12483084346) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 1603340847951945796) (lf 3359031)) (node (lf 56628003282983) (lf 15637979273) (lf 69826438291535) (lf 3440993))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 972891882010476680) (lf 17114734831)) (node (node (lf 1433735) (lf 139269) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 5704933443) (lf 141304224653533)) (node (node (lf 118209782161559) (lf 12214255633) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 121510733373595) (lf 3293455)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309487) (lf 61029808136231) (lf 3522871))) (node (node (node (lf 1220741) (lf 3211631) (lf 1220741) (lf 1220741)) (lf 101716705222823) (lf 5167996997) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 121510599237781) (lf 14093884496544365527102)) (node (node (lf 1261025489527668744) (lf 16643981329) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 94905178115550791936065562) (lf 1135028616763703452) (lf 3424537)) (node (node (lf 14966595743) (lf 14630568026) (lf 14966595743) (lf 14966595743)) (lf 175926021685296) (lf 66527500738601) (lf 3490115))) (node (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1342104577880981547) (lf 1695823) (lf 1007667)) (node (node (lf 46730922074131) (lf 1105937) (lf 46730922074131) (lf 46730922074131)) (lf 483379) (lf 1540278906820018198) (lf 141304291852528)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 4094124061) (lf 69825364451407) (lf 3162407)) (node (node (lf 88521290514576) (lf 139654083887216) (lf 88521290514576) (lf 88521290514576)) (lf 11953868503918561476612) (lf 1663147) (lf 3178833))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 16040714443) (lf 136904768684216)) (node (node (lf 30238247673875) (lf 819207) (lf 30238247673875) (lf 30238247673875)) (lf 169328817504276) (lf 136903762043033) (lf 3547567)) (node (node (lf 1946378261) (lf 119858981978166) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 1144036915261587614) (lf 3178801)) (node (lf 3020234789) (lf 14564335815) (lf 16980484301) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 1044953874766004360) (lf 140203907735727)) (node (node (lf 1695919) (lf 10200743941) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 5839151123) (lf 140754468700348)) (node (node (lf 118209782210711) (lf 14227767313) (lf 118209782210711) (lf 118209782210711)) (lf 101717040758936) (lf 999920078253801626) (lf 3178773)) (node (node (lf 4228128799) (lf 131955623329876) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 1612345848116068390) (lf 3522875))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (lf 101716705222793) (lf 7315497029) (lf 141303419347177)) (node (node (lf 1812127763) (lf 835589) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 990910679573102740) (lf 140203773386943)) (node (node (lf 119309428007061) (lf 17046683665) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 6376087639) (lf 3162395)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (lf 175925887369248) (lf 16175145129) (lf 3342661))) (node (node (node (lf 237573) (lf 3473785) (lf 237573) (lf 237573)) (lf 12550791339) (lf 7449747535) (lf 25233924200)) (node (node (lf 46731190542357) (lf 11274616839) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 119311441649815) (lf 3195139)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 499741) (lf 105785658223678075989245982) (lf 3375401)) (node (lf 2885984291) (lf 1630279) (lf 62129722662989) (lf 3195219))) (node (node (node (lf 385041) (lf 3539325) (lf 385041) (lf 385041)) (lf 11879686309) (lf 8781650092566125297862) (lf 8389615707)) (node (node (lf 47832447000599) (lf 16107044871) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036711974) (lf 16711884953) (lf 3227913)) (node (node (lf 4093878293) (lf 136351656640566) (lf 4093878293) (lf 4093878293)) (lf 8523341883) (lf 23623090208) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 14564253833) (lf 1135039063399170220) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1486230763086635074) (lf 1974385)) (node (node (lf 270353) (lf 12214255621) (lf 270353) (lf 270353)) (lf 12819243183) (lf 1744981) (lf 69827243663455)) (node (node (lf 7896026205551422750854) (lf 14630469649) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 139103053766869) (lf 3293461)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 1144019321196298414) (lf 62129454243941) (lf 3375425))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 14832738507) (lf 141303419314353)) (node (node (lf 5570256915) (lf 16643981317) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 990910679573102740) (lf 1153061708313116862)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 6376054863) (lf 3490077)) (node (node (lf 1318945) (lf 16912449636) (lf 1318945) (lf 1318945)) (lf 5033746499) (lf 16040960203) (lf 3342663))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 7449731143) (lf 25233924200)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 4094058533) (lf 118761685827734) (lf 3285391)) (node (node (lf 102815008776339) (lf 11275124776) (lf 102815008776339) (lf 102815008776339)) (lf 8389107757) (lf 140202699612367) (lf 3506473)) (node (lf 3422904355) (lf 56630687948871) (lf 68726792429645) (lf 3424597))) (node (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (lf 15906218149) (lf 7583965261) (lf 8255135803)) (node (node (lf 84022336846697872777953286) (lf 16912449543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579116744491030) (lf 12765696389844703002698) (lf 3244301)) (node (node (lf 12684861595) (lf 117660227125306) (lf 12684861595) (lf 12684861595)) (lf 8523341871) (lf 59930430971941) (lf 3473717)) (node (lf 30239321546787) (lf 14027366537) (lf 62129856897071) (lf 3342687)))) (node (node (node (node (lf 172037) (lf 3178861) (lf 172037) (lf 172037)) (lf 10920940888539839889416) (lf 14698537163) (lf 62129722499121)) (node (node (lf 1319057) (lf 14227767301) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 1531270608053633044) (lf 1720444884832075870)) (node (node (lf 10330320810210796666888) (lf 835601) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638576115739) (lf 139103053717709) (lf 3277079)) (node (node (lf 86441664369572614550798358) (lf 136353804124246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358193) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 47834326425623) (lf 141304358969585)) (node (node (lf 1269787) (lf 10201366552) (lf 1269787) (lf 1269787)) (lf 499771) (lf 8523603999) (lf 3522851)) (node (node (lf 2214830105) (lf 16912449638) (lf 2214830105) (lf 2214830105)) (lf 46734412128323) (lf 15906463915) (lf 3260747))) (node (node (node (lf 1286277) (lf 3309947) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 14966989007) (lf 136904835801273)) (node (node (lf 702645114753925252) (lf 14362001415) (lf 702645114753925252) (lf 702645114753925252)) (lf 169328817618980) (lf 136903762043093) (lf 3416479)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916332482716) (lf 1144036915530088654) (lf 3244331)) (node (lf 55528088969251) (lf 117661570228358) (lf 13429788191944442740780) (lf 3359063))) (node (node (node (lf 1302673) (lf 57349) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 16174948557) (lf 208915598884972)) (node (node (lf 100615582834835) (lf 10200743953) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168982) (lf 12765696388194831515674) (lf 3162383)) (node (node (lf 14832378013) (lf 131953878499386) (lf 14832378013) (lf 14832378013)) (lf 69823216705567) (lf 1603340847951945764) (lf 3408183)) (node (lf 56628540153895) (lf 15638143185) (lf 69826438291503) (lf 3473761))))) (node (node (node (node (node (lf 286727) (lf 3391845) (lf 286727) (lf 286727)) (lf 88858040197222780681601030) (lf 1044949476048404616) (lf 16175194319)) (node (node (lf 1695879) (lf 1187845) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 5704933395) (lf 141304224522429)) (node (node (lf 100615985488019) (lf 12215001142) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 122610245001371) (lf 3326223)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 1612349146718330950) (lf 3359035))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 7315497035) (lf 13577312604388730732592)) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 119311307415701) (lf 141304358887647)) (node (node (lf 119307817394327) (lf 16644186232) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124557991190806554) (lf 1135028616763637916) (lf 3473689)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 175926021685280) (lf 66528037642281) (lf 3178821))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 102816082665643) (lf 5436465227) (lf 679987)) (node (node (lf 46731190509587) (lf 1187975) (lf 46731190509587) (lf 46731190509587)) (lf 417827) (lf 1540282755446259734) (lf 141304157634800)) (node (node (lf 10404224882845128286226) (lf 139648178307096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107771) (lf 69825364451359) (lf 3211559)) (node (node (lf 88521290481808) (lf 138555109113976) (lf 88521290481808) (lf 88521290481808)) (lf 11953940561512599404548) (lf 130857723052202) (lf 3211601))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 14966972615) (lf 1153058409375531192)) (node (node (lf 47830433718291) (lf 1106020) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 16711885013) (lf 3383707)) (node (node (lf 4093878299) (lf 12214632502) (lf 4093878299) (lf 4093878299)) (lf 4228341815) (lf 6376005665) (lf 3211569)) (node (lf 55528357437477) (lf 15638077639) (lf 16980484269) (lf 3539287)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (lf 95668787273862) (lf 1663051) (lf 17114718415)) (node (node (lf 927837191354318982) (lf 10201636888) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 6107586627) (lf 139104060407996)) (node (node (lf 6715326495144419672198) (lf 14228267092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136351858475176) (lf 120960977551514) (lf 3195157)) (node (node (lf 6375612447) (lf 136353669906516) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 13208364209916567142438) (lf 3277119))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (lf 128105521225897) (lf 12249124497688531386436) (lf 141303419347153)) (node (node (lf 3422740499) (lf 1089638) (lf 3422740499) (lf 3422740499)) (lf 7583703085) (lf 120960776315028) (lf 140754603065566)) (node (node (lf 119309428072601) (lf 17046839422) (lf 119309428072601) (lf 119309428072601)) (lf 105015911211163) (lf 6376087631) (lf 3195163)) (node (node (lf 14966579351) (lf 835684) (lf 14966579351) (lf 14966579351)) (lf 4765294659) (lf 16712016041) (lf 3162439))) (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 102266259734699) (lf 5302214727) (lf 25233924200)) (node (node (lf 5704458261) (lf 11275395112) (lf 5704458261) (lf 5704458261)) (lf 3691405331) (lf 122609976533143) (lf 3219847)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 1024061) (lf 122610245099727) (lf 3408169)) (node (lf 3422855203) (lf 47834057990211) (lf 62129722662957) (lf 3342675))) (node (node (node (lf 647185) (lf 3359103) (lf 647185) (lf 647185)) (lf 12685025453) (lf 1712209) (lf 8389615675)) (node (node (lf 47830836371475) (lf 16107233392) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036711958) (lf 1117012018962530456) (lf 3326217)) (node (node (lf 10478020867438799962132) (lf 138550679928886) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228309039) (lf 193520355377184) (lf 3375413)) (node (lf 11275640964) (lf 15637995657) (lf 1957999) (lf 3490139)))) (node (node (node (node (lf 9798992004) (lf 3457383) (lf 9798992004) (lf 9798992004)) (lf 57727649128485) (lf 1486237360290627659) (lf 62129856946257)) (node (node (lf 401425) (lf 12214902838) (lf 401425) (lf 401425)) (lf 16040468655) (lf 46734814781461) (lf 69827243663423)) (node (node (lf 1253401) (lf 14630920282) (lf 1253401) (lf 1253401)) (lf 34638710399003) (lf 121510733455517) (lf 3162391)) (node (node (lf 4228112407) (lf 14362116182) (lf 4228112407) (lf 4228112407)) (lf 1144019321196298398) (lf 66527500755045) (lf 3408193))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 15906480331) (lf 9445818464107210014928)) (node (node (lf 82814444134824463330082835) (lf 16644087928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849709) (lf 1761367) (lf 140203706269886)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643761306) (lf 8523604055) (lf 3408159)) (node (node (lf 2214846489) (lf 17046683748) (lf 2214846489) (lf 2214846489)) (lf 5570617411) (lf 16040960171) (lf 3162443))) (node (node (node (lf 1286289) (lf 3195259) (lf 1286289) (lf 1286289)) (lf 4094009387) (lf 7449862223) (lf 141303956185305)) (node (node (lf 117108257235091) (lf 12483354682) (lf 117108257235091) (lf 117108257235091)) (lf 4094058517) (lf 999917878962077846) (lf 3293443)) (node (node (lf 120407194820755) (lf 131952670539816) (lf 120407194820755) (lf 120407194820755)) (lf 8389107741) (lf 140202699612319) (lf 3522857)) (node (lf 10699336765825203077155) (lf 12027664488512300269574) (lf 68726792429613) (lf 3473749))) (node (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (lf 15906349229) (lf 12396716465226540220432) (lf 13946306041455445753914)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091735) (lf 12765570287405265141786) (lf 3260685)) (node (node (lf 14832345243) (lf 119859250413626) (lf 14832345243) (lf 14832345243)) (lf 8523341855) (lf 57731139018789) (lf 3506485)) (node (lf 56627600613411) (lf 15638143173) (lf 69826572574799) (lf 3375457)))) (node (node (node (node (lf 303109) (lf 3195245) (lf 303109) (lf 303109)) (lf 10920940892388331929608) (lf 119860593524939) (lf 62129454063665)) (node (node (lf 1450129) (lf 14228168788) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 1531270608053633044) (lf 1720444884832075838)) (node (node (lf 1261025489527685140) (lf 1187942) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 94902964506261946789871642) (lf 139103053717661) (lf 3326231)) (node (node (lf 10805829787) (lf 138552827412566) (lf 10805829787) (lf 10805829787)) (lf 4228358177) (lf 66527500754985) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 3506547) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 25841543503907) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 84672462880915) (lf 17046741118) (lf 84672462880915) (lf 84672462880915)) (lf 1080961229026328720) (lf 52232641372183) (lf 141304224751857)) (node (node (lf 32437539397651) (lf 10201382936) (lf 32437539397651) (lf 32437539397651)) (lf 4094124077) (lf 52232909938767) (lf 3178789)) (node (node (lf 2214830105) (lf 17046683750) (lf 2214830105) (lf 2214830105)) (lf 55530505150531) (lf 1958091) (lf 3293515))) (node (node (node (lf 1417349) (lf 3342715) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 16040730831) (lf 140754200363224)) (node (node (lf 954848892909928580) (lf 14362402902) (lf 954848892909928580) (lf 954848892909928580)) (lf 169328817618964) (lf 119311441764505) (lf 3449251)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 138551150198956) (lf 1004422578034032798) (lf 3260715)) (node (lf 3020202019) (lf 14027382981) (lf 16980517101) (lf 3408215))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1080978823360118928) (lf 1711436586065690684)) (node (node (lf 118207768879251) (lf 10201735192) (lf 118207768879251) (lf 118207768879251)) (lf 101167352037526) (lf 104576584825607806998102042) (lf 3211535)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 69823216672815) (lf 1603338648727093284) (lf 3424567)) (node (lf 30239724199971) (lf 14564335753) (lf 13503521126143398363182) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2227518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a34250889d0a2a229459cc4890a5a13e256cc34f14091c9e0e1801b003a049439386e10ea61c9436f87fb0e421b9c4378895003e28141a788b90d7e1ae445888bd0a6e1a842b8869d06ca0dd41ce84730be20bf41058ad8966f056c2884b358dba1c8c5964b338fa621943fc4b318ee21f4c170864709392b8645080e30042007400d81c3024a1c8c39286dd0dbe1f4c3fd8b3114922b82598c52b0ad92cbe36e87d309412cb60e1812496572c742f44b2982b60ce23abc6e50ead2c9e2fd869c8ea3212c3a84a998e5e1a02000c1c30002191400f801d0036049454c8722961314ec35145e98042007c2bf43178bd22c22000c1c3062e0002397c9db0ee50c5e1b2813d140a0cec18b83331131000639780ed112a070c0c88000964b276c3ea4b238be2161a590cad311392c7e2f885950b1100065028001117a04f419d8885067a2262442c3890665000600d801d024a1c84373886f0e4a1b7c3cc80010755013629b86a080030134442800110fa1a8434f85490a820a0c5774b1d96161d3a58dc3db14b12c5653f87f6940b007c00e801b024a0b9458687228e5f01340c8800110fa281417380f90e321b3c397814703862c5258cc29f011d2c5e36f87fa962b007400d81250e461b743b88a6896270f342c34b11961a1e5a587c44d0d392b5e00f801b0b2616bc56b4b0d90ca1dc257bcaf70d392c2e4328806961317ac0344b0793ea1d32582c8010e512a0e4e885f11505281650288a096072bac3274b018b52197a57fc3c909552bf63bd8afb90e21e5257cc6df10912bde54089d095e71d94396c8550e592bae424884b0f3128e645685af03fa2242502c8950386038c010801d0036049439087230e521b9c36e86e30ef621bc3e9884f140a0d945758651116a28e445e86a105da14ac3238af294730d94176888710fe008400e8647059628e257ac1b1073528e624e8899113a28e42ac8a4895d70ba45754ae38d42115c34f4ae189422272502c7290dc6213c39286df0f321c84373886f0ef606445718a0511721c8c36e877115c12bce24e8a4911392b8600f801d069e0b92502cae1140a22f4578c37315cb0b0c1764ae195c222f41b9869f07560a0c5724ae383220bac57188b90e4a1b7c3cc8ae7869e0e9a571c7290dc6213c39286df0f321c84373886f009a2214000887d15ce281445e83ab0d421a7c13f8ae295df01ec0a486ff15db21643974aeb8e461b743b88a6695d307f44564a05910e21fc35886b30ab62812573c3ab04fe2b9457088bc95cb0134442800110fa1a8434f8ae388ae01ec37f86cf0e5e14c40a44ae18d72194445a4adf8b9616542be4adb95b61dba56ec4c108aa1a7256dc6e710de1a8256cc3070432224256bc21d11212b4e010801d15a52b5630786ae95a7120424e4ad1893a2272567c6e10ea52b362a78acb883a1442564c653158f1a044238ac590ca218a561c6dd10c61a02560c4dd0cc92afe26e8662957b087451d886e94b7008400e8a5a9577007c00e82c305c20bb455cc9f50edd2ade29886a0956b14ac2694ab38aa61362558caad0ef52abe55282dc955b1b9c42286509557181435747798dca1de2554caa30fa52a9e1708aa58ee22a8e36e8aa1908e194254fca810ca12a7635088bc9537194c4238a9990ca1dc41704a978dc61f6254ac3cd09a92a4e24e8a91901620d43eb4a8f85c22a363ec8a8b90021dda544c8650fa52a1e2bf8a8594421dd2541c69f1503211453fc87110dd29f62c38a7b9496211253cc57f14ef28cc3294a759092212c4184a738aa21362538c6d5029129be36587590485082e442800310fa01ec10587010e93210c3a447878dce1e1a536c88710fe0e1c1c2808e94d71b9c422865294d30b14533c01f003a0b82532c2210ea61b84426865294c7139c32f4a6187aa130422b858694bf1f84425887494bb1c043d9c8430f6514fe244853f07aa130252dc4830939296626d84d494af194c518ca310ee11d7e241889c8dab1ccc36a875f048529563998a53904e1d7a528c2c5068e0b72527c2c303fa0b842c68a4d8ede292e4388810886f10d421b4a4989ba134a523c2c310de21d437386df0ede1e543bf82df074e04641774a4588d20a8c0474a438d7a1aba520c595056207f40f48589147f086c51ec811147721c43a64437886e1a2251cc38d0716023a51bc60b146b1aec3574a33900e28c64328846945f03cc07889e2945b0bb42c48a2b8f0228a641a8816944f0e342ad86b6944b060c1994a2382b6142a510c6e11015287e07682ee943b07f41764a1b81da033c261849b141b28343ee4a198b6e1a9c3454a178dba1dc416f4a158c0a1ac2509c6cd0021284636e87d30935283e064849a941b1b9c3e84a0b8ede1b9c3ee84c093f700440f589fa941314640344a0786b627ba502c6110c1e023a501c6ff1403015436786f293ff1b2400849fd802227ee02a86c910aa1bc24fcc2ed13ef21144fac8710ef527ce2d0857c93e31bf442a87c493df179c2f2806893db10744f5c5550a1127a61bc869e93cf172c4f2c34f0cfd278e101820513c3004403d86cd10b21bfa4efc6ff00f5277633e89db8dbe219a4ecc83710e221124ebc3050271275608284d493a7168432749d18b3619324e7c98b0b3626324e6c9cd136626ec2ca89c0939b27344d7859b136127362cb85a11371) (q (ReplayFast.packedGroup 6 0x70c602c4c318071f7437387f70ad91b8e487809d0136300447f813306120c2c060890712062f5c16187d90dc61ddc17081e9123530060678bd70fa61b743fc8bff838615b25fcc913121e14ac0718bff124e2fe447f80cf17ae1f4c0e186dd0e46047a5ffc91301c62ff62408bfb89862ab655687dc97f3027404d805711162fe407e830901be04ea5fcc0e3121e244c240809d013601f44638907022a0b0c05c813b0616240c5fc87830dc61f942614bf985e207f448f4bf78b26194a5fac59308192fce5a7884497e31f94076836705961b8c3c182ee97df2aa45eb4bed81da130a5b3cb670fc92f765ee82de97d701fc02c86b10d5e1a2c3448beb0652093a5f5c08100b6171c280841e97d3028404f860517cf177c31e4be58562188a5f1c33b05b92f86240849897bf17bc2c34bdd969e1dba5edc3cd080d2f6618382fe97af120424d4bd594ee15f24ecc64913b2194a5e9c36d156d2f4635d868a979f0db45e6c1c3074d2f2e35d86888dcb1b943ce4bc9867603041724bc78a6e1a724edc9db10112f162cb864c97870bb410a83a49783122c3654bbf81da2ef61b382ee97770eec2594bb98b921a3a5dbc1fd0b192ed6242848713f92ece177812317631dec4388720975f06f4065811e975b0d941814bab80221d1c5d4c8590d99284e0e183ac8d9f1b3c1e08a12974f0704501ca0300f52e96130825b07592e8e04f809b00fe231c2d7823504760c1c1084ba185860bba5cfc1bb06e20eaa5cec0cb05bd2e6e0e1857097330cf41d34b979186221c04880e501d2278a5cac2350bde07cc2c44b93858a0cf416e4b91945e241a5c7c6f100a92e3611a890293bb27744244b8b89c213b448988ff171312045c3c0cf09352a4e16486ca93ff2a4c2bd46cb8d9627fa5c2c64d019e2e0e4278b81952e126a5bfc0cf05bd2df603d85ff0e0a1fcc4144b7b90aa1eda1b0c43307950d7e1b0806306bd2de6346868b0a3e0c5a5bbc437083d2dd621e83ca96e7265c2ca8998967f144428484d9017a146c0ae4b3589a60f9426c4a098a3628223b8cb5d0ee12c3e26f84d4841708641058021003e007432888470dba1dc440382e506760d3c45c868b0b922cfa570c179166a134a56bcb0f11292a9e3388b56953b1f4c36e87f90ad929b6423864e94cb21d43a9caf90c99082e10c801f003a082c3228aa684170864105889d15462b5a105c20b04322c3c44a80e30ea622843288845108e1b9c36e886f0ee229a444c82fd06ca0e2402688bc8ea7086458788950002223407184df09aa134c2338aa501c629b2105c219161e2254000888d003e007400d830511222b84450865114ca2114423884d11621b9c36e86e10fba21bc3b8875305c20b94323834f11721aec45e8537009a1a7454e84c1032e0dd41ce859f08aa082a570c2190002223407184df15c2134c2958a9d8432038c00f801d0036193c4228847109a1b9c36e86e110de1dc43a982e114d20874161889903e62254181836507122a725b8cb6915a52dbe296856c96db0de40264b6b9512211a5b4c7d916cf193c371884e968f04dc25883e309a92ba61b9869e94cb007c00d85a705622992568c68d0d162aee28d89ee94731b8c4064219947222d4000888d0432191400f801d157613b417087710dba198c3a78309061622545a38890957719143218021003e007417087770dc6197c3ec8ad0843328e43228021003e007410c859305c21dd4370880b0afe22a210cc21915752b462758ad0957722d40008b4b1119086645a8a390c8a0004446801f003a0c24185889511220b843b886dd0e9e1e5c10c88bd06e62ba455d4b6583e60bfa5b1c67d169329fc4304b2189ca199251cc8b5147200044468b4911422d3400f801d06120c2c44a889105860b843b887770dba1b8c3a787d9168e197c2758b2096b718145214b4980022234272866300022234272801f003a0c24185889511220b0c17087710dba1d3c32f8b47803e006c2c98b48966b06940e24a39916a28e4000888d09da2d6c44a8b35168e19925b0c6e710de01325a3c0e3168e0bfa5adc01f003a0b0c170876f0ee61b9c36f886f10ce2cc45ad4b5d90ca1d3a59ac001111a007c00e83090616225444882c305c21dbc3b886e70dba20dc437874f0f2e086445e8b570976192210cc01f00361af445882b104320bac35c8b3507492cc629b8b56947322d4000888d01c622842728b5d14712b5e010801f003a2cc251cc66515ae07cc51c82ff112929b6534889914da0bf25afca8505c92d76000888d09ca038c00f801d0612225416182e10ede1dcc37386df10de219c269852b16ae2d6e45e86b911722d661a7868096af0dcc3504b5594be13025a9c84b0fc12d4650684c0969f21c43ee4b4d89da198a5a5c4ed0cc92d26574821c968f07cc56b4b2b9496201256bc59316562b5a5a2c59316812cae59588a8968716ac3614b418bd222a259fc58111512cf638188270f1d082e10582189677177c3444b35869e22e2587c01f003a0b0c5534ae18b3e22b256cc44b161d1c1e010801d0941000600088b5003a006c328884f0dc61ca459646db80f61b6c38340018002191400f801d00360b8459a8770940b0eac30d85708e4f0d1c191400181c62b84076800101d61c9c0e18021003a006c09287210e461b9c36e87e90fa6281456c833b1172) (ReplayFast.packedGroup 6 0x1b8630286c68dbb1b844838c6d192e016c02c805706c61b7448588850a06149a36ecc9712560d3c3708907195a249c371852b194a0b1443188670dba1b7c3fc8773013a026c2b681c311fe139c184813b16bb030416f46e18dc632b44938c9b1246325c63686e1122614ac040807d18121aac2af85031256028404e809b00b2015c1b1834f05862d74653886110c6219c37386dd0dbe1f743fc87730ada0b7c0e180c111fe139c2058133079a038c2634c098dc2244c65689270dc6325c495852b1962197c2758c0911fe190c63b4cb58ff232ce36e886316b132c664b892b195a249c64d892316bb0d3c2d7890305622d72657c64309852d762c9891f123607f42e581e90d06086c5ae8862981313ac6044c5b98b604ca656caa3192e24ac64d8923195232ae1a786829953172c48d4c9b992e31b4370808100fa326c35586bd0abe249c2818651108e1b74431892b00b2015c1b18ca796b219bc6254ca58cde2d62650c3890d61326e6368c971256028404f8ca1124e181431f8bf7108e1b74431834f193532863028ca099472d3c3fb4ca18142027c2d4863e993f19141764c9d8b5a240a64dc0a1013e326c3414aa39546218a64dc5c90c0a18f264cc6dd10c619f264bc6e10dc6020403e85150abd32562f8869c93bb274c2e589dc9927292c4304c918d0207a4647c86d0ef20b72416c871105932365ab8c8b90de1b9c4308b5899132d243404c8796921a72642c845108e1b9c36e886f10c61a7433e85ef0b92320e360863c97eb028404d8bf4990327743274af78be22bda63fca650d3931f633286630b521b0a63dc10b002d1b863708c6d925e31b4495866b0a56020403e805900ae0d8c1a7868110c21b9c43786a106ca0db448585630a060cca63cc5f1123d31de0e18c75869e31ce2b6868118e32b143fc4c6f861204e2636c6e3010201f428a856298b712a42024c578c2e15a2370c6e309b614ac62b86e300ae016c2a885270dc2249c62d8c6b982a23fa62dc6e3118e222c62d8a5918d303fc00b4c6786ce242a62dc09d0136231c44584cf0266035c00b46e18d72137432f86e1152b16bc48146e189ba154448b86e1123528ee0718a948dc3247c35c865f0b26198c49186e103d2316c35882b11476241c1c48b931215316e48f89230a561ab462d4c6585860b7262dc6b90562319447f8309120e28ee0fe82c3043628ec62d4c658386319416e83ad0c8a191c162879512161b9c2e083390fd204f427c4c6586760cf4345890b0b6e0cc2631c33b18c3172434546e18b261b825f5c3650d611b863ba86e110161dbc37388110d72028404d81e9187a15fc2e483bb080a2fac5efc3cd17bd317e0608c4c98bb0d9462c862298b71dec40882ed0b120d9462cc5ef0d61315e02b805b0aa2149c62ac6bb17d131460828b0e989f070c47f4c4d877612c261ec1e90af91b8e02d80570dc630f42a88522987b3084371890f0a56016c02b892f0a4614042818c3d1246313c04f80a10bbe18f42f78c4d18a21b9c43786a306ca0db44858c538b820ce2628c593108a19342d48926989f31342c985df00fe231c02c888b0d0e18a435f85c7124e005c3268c15049e211442388ff06661b9c36e80ff06ca21bc3e980bf0d420304321849a989b177c050809f188e17bc32086870d7e249c54f869d0d4619cc1b28c4a988f028404f863f0d0a18ea622cc490c7930f6371805b00ae148c2818c3d120e3114493891b0b42193442286e7102221bc6234c4b8666242a623c92f0a56028404d805b1116247c2f885890d46161c0f983cb06ca0f3420284cb06053116497852b0142026c03f88c700b6222c270891f0be2246c2ca83cb080a0f342678587102a1b7c43a86a306ca0bf41818307041d30f6497890f0a5630f46228927125e190c487891f0be2311a624c5c90af5311e48f84e10142026c624840508160eec61c8c4709313126463888b079a133c00b80bf123603042ca849b0b0e311e52587d0988b194461e8643096e230c0488845108e212437386dd0dbe204443787d30ff612642b48473123e17c42cd86a30b12161c1458381075e0f5c52eca5d00f5310e58b864c987b247c2f8869d10de21d437386df108a205461e89d1124e30e4620c4e10cc930fe5ff88fe987b17c434e88750dbe205443786e7108a1dbc04f809b058627444938c39186607cc0fe8903061608d447f81d91877033c1704c398b2616bc61bc903186b07f42c44c3386e62d5c618c2ed185f21d43bfc84b0efd30b643a8c2b90962052614c0a1013e177c3204aa99552126a5c1cb830ca5309e3388837906e1922612c6e710de2d5a611c1050271308602d80570a51305e3f288010f051b8e03e80810abe140c371852b182d307e3ef88651071305e60b8927183b243c48984ed180223fa60dc6dd0fa62e2260cc0a101360204463805b11160f741e58406982f243c48986510902231c4458845108e1b9c36e87dd0fa6130c5eb80e3018202fc00b4bf9923e2fbe2cb891a8dc7243c48986e3124e2fe4295809d0136305447f813301822fba60ac1c30ca215b458bcb1710911b8e040807d00b6015c37185650d7214a2371c6e30cc5304e19d868096a32d445eb4c1183d20b92607c593079a028404d840512360eec606c1e90afd302e1e684048dc72fe4489852b0dc5302647f8c0781da))) (q (q (ReplayFast.packedGroup 6 0x316e0b5856c988f192c3604bef90ce1dfc177472992261ca42668923167e24bc48386dd17de13640718ce900fe01f444588c7188e1a1c1cd8651108a21c43bd82ef0596242c00b80ff18b5311e4978c2917ce164c3268849108a212c43888750ef633ba5fcc79f0f092fbe2668bef124529f653e8bc497df247c1e68bf90bde1944426883517dd2fe662385930c9a213441a88170b26247c1e6858d03fa3272394c9130dba1ca426c84d3099a248c48f83cd0ca20fac4268c47106a17bc5f7c81717de161a394c31d0a2a243c48980e3020a23fc32881c3109e200439484a2967f13344918c5512562fe4326884710ca218c3f0cca519ed133626684db0fc1133659f87e11842133465b884d106a205c30a864b00fe01f44e68c670735325e2e2833698cf231c03f8211123e241c32586dd013e026c63384d9079a163427183eb19f1319e44588c7002e0c7436e807f00fa02f428883930b7e17143578687066d2cfe18e8c21099a241c65b8849109621d44268835102e319c36e807d19fe24bc35b8c970bde246c2d085bf123e2c4c59f4cff9116231c63c869f0ce6242c00b815b19fb144467dc5c50671319e67d8365192e319a67dc373125d325e36e8c970d6533e60fe890319eb0c4411c44cd8fc21b7448f89d1109a212441a884b102e1e643fd891f0b36222c46384cd18f61362266c91f079a13342c6858703e6138c18188ff06ca070c2b98cf38c360eaa66ec34f05bd2ba63218b588fc31b743f084d3021630223f0c91f120e33cc07187e11256337436e84d115d224bc327884519ea21c42f7877b0d6e0d9417782cb19ef32b44854cf5879a29f2574c9070cd617c43268849109621d45744cf38dba134a3f0c7e1125e1b7466e864d109a20d440b84d1079a2c8c48f4cef85de191434f4ce986e6241a62dc07d118e043c627c0bd06651f8636e831d0a2a243c66e864d109e2004394884510e21dec26980e30fc2041448382c305de0d941b386b3187f325c48547e191fe038c373c1c30947033c08f431d80ae016c291891b0946245c050809d01361f84493831d124616843738913091214b43268cc3108a23fc43887dd0982316c26146e7923e1b74251891712361f84493831d124630fc49784d1079a134c2d0888b118e27444268835102e161c2f786b718f61b9a61fc5a10a62247c2f88a6b8ce231fa18ec4a3063a29ac6134c398982161c61bca290fc5309e050809b118e02041ee840a94d733a418e8c470bde1f84493891f1236165c25186dd09a20f34660486f94d6204218ec91f10de1f84493891b0b2e33a425189170dba1a1c35d892f0a62309c489831d17ed309e48b8671184e2fa653286a090df1f84493891f1236165c674891710de2fa4497486f8ce214c45f38c7e8fc333a425186dd0fc221bc49786af0c0a1abc35986630cbe247c49185ef06ca016402b8c370b921a2c19d835d19e20e243cc89071096205461c4c379246197c2c9891b0b5e240c61b884b10622f9261bc5af1206164c4048c3c90df33a448b85310ce21f842518c4f12462f9c48f869d10ea21bc4258871102a1fdc6148c37120e30fc3314c378b2616ac61b4c3f861230fa5f3c0a1013e2f9a627c9170a6219c4627833b19de241c1b98b5710de21c43ca866319e30e9c1d281c3056223fc185890299df198c184830711fe240c676c1c3056233ae1d6879d8f3a1e7c401856c989f245c298867112361a2c2e48c4f06ca0db448585bb0661313e050809b123e16542f88c4f0d420f3443b88351066188c1588cdb920616bc20547e199d2246c25189170dba1a1c35c86bf125e248c33885310fc2244c61384d1079a247c627c595164630b435047e199d2245c35c892f0a6219c435f89230d0e128c2448ceb10ea21cc437884b10ca21c43f087eb0f2a13e409e8c4b19b6028404e809b080a102c25485af12060ac41d586590276313a675c9170a6219c463c869c99d3015c02d852699cf038c09988fe99cb32cc4234ce3909621243284ce1994a1d4c4334cdf8be2248a625c36506da312a66ec59b123d0c762a08489108e21244228865109621c43f588750639309e1b2807d00ae0db4485833302be02f4269431d8ce2309c27c86a1027a0d9418e8c4a99b70f342604cd990ee189466bc83510652a2e3ec8a8b05bd33561dd849899a70db434f4cd196d21262667c0ed17da0dcc60b82ee999b0cf416282de99970cec3454cc985de28bc17647018e0201ea660ca7d0c9932fe21284148f6f21543db84148947245c02b805b0a4613a42514be78bde2f9a251c4a309ce249a251c8ff0946136c48984890a5a32fc4258cc0998f070c2b94cc58d762aaa661c84910961fec2968bfe99831fec5ff4cbf8142026c3f0884909820f345fb8406997b2c542b64c438386310c2b64cbb85862ac655882ee8fff20043ff46e7920e0d9436e8651108a1b9c3bd87dd1976244c26980e3174132ee050809d013612242968c150986130447f8c5b81c60f3462d4cb98a5a3052656c05b00ae32b42934cb793a2247a658c6dd118e222c00b815b123614442e585c50d060cec19b4cad80ae1b7446380591116005c0ad85110b8a0d8c19b46df8dbe03043b982de992f325c36e86b7194f17041984c9b82b6302264bc05900ae1a1c1b14c6d8b9615ea604c8c71116005a371c6050d6d) (ReplayFast.packedGroup 6 0x34662378404905b172c68a4811905a204268bc5af188132be2d78664909312244c347dd908a21c43ee8849109621d4657869c9a2b188c689c67f1a232b1441747af90aa1eba687c5a317c9343616583790645342e28a868d1a13142c284827702ea10dc0344397835a06c45244395872e02241ca4afb83862fb41d38afb0fb9327e43387fb18b61a0240bc54b0d41205640a8817109620d443a8781193e1a7a683c38714892abe3228aae9a0b28c416e4d038a3e14740344229845608a42064d018a6a15c422484c099ff0194033835c95c30c240828ae1027233f61f784d494f7165c3278a7b0b1933c635e8a1499df0b2c673c36705d920e641c8648945b07f45164cdf8d7a308258cc039163131ee306838b0d6130fe0128029096130862708b00983f0b14161895e983b13742574b9188761a225b3c3910ab61aca405c1e90ef630f2403c8f3011d1f4e58e821c8dfb215437e477b950a0b7237fc4e713511bce012817f062d1bc63248c1f09811b76012802909651b3636386ae847f08fc48f431d90b21bcc3668055002207941a582c705b908fe266831d0a2a243c24084b70fb2249c48d88c30122221c2cb880b09de045c11f8bc519a2211c42688450782219441a88710fa6205c3ee849b0b0e29842c684c509820a3451780a50a721b2603d80f50e06209c38e423f8fb2249c48d859716ce13341e6831d0a2a1f6425b8927101613bc48d8597121e1204050809b178a334442383bb0786219420387d3093608fc4978c55099a1f6418e8515096e243c24086dd124e202c27783cd1236165c66883c3013602841dd8407178a211c43287d3093608fc497884510e21dec424884b0ff61e644268835102e20cc40383d307aa230c04f8091110e248c2d886c9098614e437f858903e6034460e823103b215f42e780550de2215437e807b055618942b38b90983b230c0488887060a241c06489e2972307cc2cb88c3013e026c0488887046207642be85cf0c3a015437888550dfa01ec14583aa8dff2f14424884b0ff61e6442688351066211c43288070b2e230c04888870bde17d403d86ff10b21bcc5c885730c2e186c2be8c1d00aa05b41d64c1d84c20ea4607c3650d6d2e4604888870ace070402a85cf055e189a364c0c1099a0f4c1ea86dd1186027404d8091110e038c25f80a5026215b418281bb120e0b0c4f1858905da17bc1b28367187e1ad211fc0c1124e246c5e2884910961fec4268835102e211c432873b07a60f542cb88c3013a026c04888870a6e130c2b4856d01c602940dd81c1026208fc49185b10be20c145c88588847f230c04888870c2a16b423b89030f8a1f1c42a88590d921bf4379801100f601540fb81e3058e08fc0eb4a39858a0b72463c499152215fa405c91b121e165c24084b70142026c463808119a20eec1ee840490130e2418147d99842248c48f880b099a0c7440485150dba246c2ca890f0902027404d888b00b61f6449786b918f60f2c60585871026205c43288350fa61f8c24d84c50182033c67347d98b2a1204050809b0a6e17c461c83cd1816102c1dd85af0932240c3ec8a39181d2e8e61b84c0901730844918809183a1ae436e86b306ca247c63d8cdf0fa61f5c43288350f2e20bc405891b0b2a13b447f8bcd06761a2c2e4857d0c4607641588ba3120533a619e8bcc99bf13b447f831d1012133428a8b89121d3076497831d1012133429b8515096e3072614c6b90d5d308640486bf0b5230a2404cc2109ce2022656c6bd0cbd20264048923099a12dc654c5a9184d2f1e3358bc6993719ac33e4809984224ac266891f096e1b7403f807d1116231c64d8ce9195217bc2f8892f195a1adc485836507260d04677886710c6212c4328809102a1e5c6788cdf002e12c405c82ff181633e60f9858c99ef0ac43134cef8fc224aa654c4cd1256326c25b8ce9184e16bc48d89030b9632a460583bb0af6201c432882f17c932a648f84cd193612dc6748587102621944318ca899d3164c6134c0b8142026c6054cdf8776246c2e58cb18b2a15ea654c92b196232a433e4cb192560c743378cb11215326e2738c2098f717bc2f886af125d1f5642587d498d319ac64c4b3f952215ea3c2c84b1011133648984cd124e138403f8b3f099a249c3c286b9063a244c36e86b309a6198c17b807d0d5e0e4c64d8be78b7e14423c2c9130dba134c44588c718f61e12392c84b0e491e1649786dd063a244c2668927167e134c03f807d120e0e6c1b98be70d7e248c497890701c631a417787850f3e21ec67f4c698586241a5f3c9070dba0c7448984cd124e2cfc26984d106e6198c32f8593120e0f34071807d118e247c634810f0616240c16181fd05de1e0441a88170b1e2f9c66f4c69923e164c1e680e3017a33f448585a90596248c1778a2b16452cfe59f84cd124e244c02b805b09ba14a259fc4cd124e2cfc36e891309a6308444588c718d2134c04f809b00fe01f402c888b118e043c05c84b109a207c410883e1046a32de1868664994f17142884bef85862fbc5ac4c6790961f543b982df188f191c24d4b3f9226133449386dd00ae222c463805b0a5231ec52447298b323032266c9130e522cfc6238b3f125e24ac33584cd1246028404f8651108e2124432884b10c621d433e86810b920cec31e85ef0d3e0d946528ca71215)) (q (ReplayFast.packedGroup 6 0xf041ec4db9861219826d1cda31b6f19cc33a89ac9b47360c6d18db59326262456d894c9b470b146c18da3136e265c4d184891b5d36ce38d87009b470b146c18da3090636ac6d8c95d1b5f1f944398d6c9b5b1f944394dab890636a61628da78c921de44324da58066113c1ec80110f69368e6c18da1935a367e56d89509b3b0b143f24d9b878612626ccc4150da21eea6cbc2c51b2b36443284d93930e14b44c24d918fca211a56dc36d15b621926c7caed13bd363624484c29b1719446c4c84514fe35b2432c33d10c9361e339867112ed36163398b469b07360c29885371329360e4d0852d1359360616582ec9aff09242e34d7d88ba119c2054d7b86ce0d041d24d7988ea11cc50143f187e20fdc31d4d7781da131a6bac1ab02bd35ce01d803709a935c60d781129adf119c1ee4b47968e35b61b686a09ad706ac0ae4b4796ae257a591c3790d4123ee4ae89bf176e25c247bc46b0c26158604485648abb1584045855c91e7021c041856491df19bc335898291d706bc08848e78c8619142618c1705e1238e0d7811491bf168c2d389b291b72ffc49a48d79106259a469c8cf0a4e12aa467c4b1030212aa465c10b05f92316336866f12ed22ee1a3866f0b96220c397867e914f01940ae44bd897a0bc2441c1e914a121fe2ca895490e3259c184893c90cb0b1442fc1e905b921762748665020a2b845a3485b86ce0e9242cc2cb06ce07f4176885795fa0e9242ac1fd043e2fb401f485383ce15f2425c56f1066189a405c5991015210e2ca8b22802f22cc00b48419146210241fc89f107d20f644b883c907722ec41d4839916e20e241bc8bf106d20d64478834904f22bc413481f9156207a400c89310011fce44d87f28fdf229c3f7408f9116023a3f5c8890fd500d6011803480572204015479380321e4a0f8c02703e101160118044807f024c01f40418126010201fc02d007d01060168040811f220c0474015802a023a00bc8ef002d210646f8016907f236c00b483d91a6005a41dc8f7002d20e64798016906f23ec00b48359196005a413c8eb002d207e47380169003233c00b47f391ae005a3f7c8e3002d1fae4628016810b021400b40838106005a01dc03b002d00e601c8016806b00d400b402b8056005a3c9c87f002d021e0438016806f00dc00b40558f260152008c79300211c7e3c9871e8ddf1e4c377407b8fe601ea36bc7f30dad1efe3f987be8e2b1fcc38a46f7904e1bda36cc8270db11b4e41386d28f93209c3e447bd904e1ef23b5c8270ed51b4642186d08e87210c3a1471b90861c6a388c8430e211bb642186ec8f4721643d1449390b2124a3f4c859103d1ee642c87b88eb721643ad474190b21d02387c8590e1d1e8642a87a08eb321543ac474590aa1d1238bc8550e2d1ce642587388e17212c38547e590ca20e2217c865085d0ee643283b883af21940eb40b790ca02da3e7c8650fd51e2643287888f9b21c441b470390e21c0a3cfc8710fd11c163cf87048df71e7c37d478d8f3e1e32395c79f0e551c26400870882df20040b747c390021fba3d2c8010fc90a4641a82908cef216c33b47a390ae19da3d0c8530ced1d8e42f86768e7b217433b46499082192239dc83f0c911ce641d86488e6f20f432444938f9a124a39ac7cf092510be3e1842e87731e841dc470b8f460ee2384c7a507710a463b1829083af1cec0eb47058e7a075a381c73903ad067639b819c82df1cd40b740b78e1202da37dc70b016d01ee382807a8def1c0c03d40558df6015237ac6f500a91b6637b805480231b6400846d78dae0042369c6d300211b463688010945f00bc51749e38062278a654c4e719512db63398b6c8ccf0c2c3334d078076341a697c30b1a5d30f62cc8c3c81ef00bc07b42b3812e0aca069c01d01a527a633989e883db007c0f640f9805e03e207ac02f01e908260188208840f00c410343d780660f5a1ecc03307b10f1e01083c6878b00841e2403f803600fa23bc09908ed010600d80409ad319ac34f41f184d207c25bac02916e90f7601d83dc88ff028423f40dd804a037206fc02501bd0af604f82bc8583027c16041c7813a071a022c0350089072604e81c8948b00ec522410f806e043a088c0370221044e01b8112822b00dc08a40e1804a038215fc09f057d071604e81c4842300e4108420f8072083a1e5c0290795359e01381f083df009c0f74d33804a34ca1b0c02906c135960c185291ac7019c1b14d61883a14226afcbed126d357620e846c90c7218c3284d5b808604ea3b9c84b0ee5218e43188469ab306ac1994d578bc2178c0344d5593de1a2a6a9c24b06611bf637e807a9aa314ac23785709a9f16141764d4d86ae1a026a5c28f051a0bb26a4c3811a8f14f43504d4581960d5c16f46f980aa1fcc37c4d438a82350624484c0906720cc41a87fc9a27344c3104d3f8cd619fa59ecb3d00f52ea65d480109a7b093415247ab90861eaa69dc28104fe0bb269cc33b16b934de3238bec8f5321643d446678b5e13b43334d358b5e2d2a699c0bb02e6037a698c043026134be02184ed027134b6336867c9a5703b449b486390ca218c33f4d298bde1ada3eec7dd0c99349e14c83389a4b080c2c44d238b5e138433349f188ee27c403d4a6b8a6229aa690c3bb0afd347e2a886b69a3b0a9c0f982309a330f3468c4d1b8776) (ReplayFast.packedGroup 6 0x26da6c5c0cf1c6d1c566ec8d971b6e38b438a8d8b0a62261c6e689a29c030b147004dcd8ca2211c5868b0b0c960b140f485a51b9a38e61708e33892e15fa6d0cadb13691c566db87151b4214c44c389a91c66268a71bcb870fb61de47064e358e56206a719c5310a560b14719893b09ca198c269830901c625941b682ef15732ae44324e3383d2033c17087751452138461084d1134a269c1e68842951f033c5478b868e2b1c5429889a310ea1dcc43247158e2a2b6c4d14e31890a121c365471590f61b94439878910ea1dcc162836d067a2f341918a3905be0c841d28141028a076c0f282a904861d8438a80d31c5f120c39c4e2d92a225342418e278a620b146d74e258a56038c5244e0789221b426eccdd91b2e36dc1628e251c4e375c4d1853106da0cf4350887510f61dcc57c86e505ba381c3274e2b8afe277c2168a009c53176c02a88229c4f36dc71389a3136614c426e8d6d0cc621d443d87730efe1b941b6833d179a0e9451c8871042a3602713cdb715b60b142958531135213743318a4901c60db4432833d0ede2c344fa879705de2f344b28309127538961628dd9092a365c6db895312a214c41b6833d0d4221d4439887b0ee61dfc57c87890dca0c8c1908bcd0282051449884df1c4a2564327859712a93896498833d058a198c18483a514720b7c4a4825b1a76078c5374e2389ba197a710c91d11d2280a70fc1e91c2d37666ec8d969c3b070c0914dd992ba26dc6ec89c909ba198c432833d161a1e5c70c8e1b856230844e24e199426216c4a3830912e1385e5858b0d0afe317c1704dd99bb226da70ac4df1c2704142694e11891e1f92707c1fb03ee2782706c33d05bd382e37e87a69c1307645c94d899b12193a703c217074938164ac8deb1381380e08282fc9c030d0c6ffc1e505b937f63d787a69bf70ac45094df98922123c0a189e09bef1ffc2b44df58306148a6f9c6d30e3937c652f869c9bdf01345e68ded8dca21ea6f5c2b1074937a643a887310f61dcc3c486e51bcf0b7c1918bcd074e058c05381891bcb052406987110e61378e1bc82ee9bc31f946efc8730d39377638680d29bb70aa4537c0d314de1c326d0cdb71ad9365e6c1855d1b6e0c546cb8da112a626dc1628d8b136635b443a887b0ee61dfc372836d067a2f3451c83a5127a085427582ed10e2198a6ecc95d1baf2a944324dd586da2d844224da19b0636dc6d089a115b6253a6d3c1190ad936866db8da71b41374e06986d30e25372621184149b8b13ac6dfc3090cc536c60a289fc9b4f12246db82c51b620b142448db71b4d36ae38886f49b470d9c4b84d9f813202542b84d979b460d946cf8d9712e6226446a8909129625e44bb8975130207a4241852d1b5625fc2d2865119a22e14423884d108a213c1e183c116162a245678b4f0ffe126c260856901a20324224857d1b7a2abc13286f50dda1ecc368803f07b207dc10e4dbd8f9e36fc27c4dab92ee25d42968973090607a461485ef1b5619145ad897d12f6168c6de8b0b161a30f45f1c5c917c61a2a6decc3907a60f5448488d511321f7c3fc8813098615b42c4818b03f607dc4ef8ba901461fca6d5c97312ee120c6d58a890fca126c60f80cf1b6a24d26d5c97712ea14b44b984830fbe1fe426084c30ad215b46d58c1f11b636d61848b4c9b5711244b9897709061f3439d87d10f86126427c84f507860f046de87bd8e661ef420a4d979b56364c6e88db51b2e19d44a889a903d237226cbcd97132a12046e64d97890614b46cb899c9b6b371433a89511b6a26aa6e8c9970a5a268a6e2c2c506ca37444a78995090637126e8c2c5090214b46d389509b5736ac33a89a312a226ac0f48db51352372619e8aae9b6b30a45ad82a30c1e269c4d28917072237244b24917922e00543f74dab9b6a36ac4c489b3132e0b146e7c4811b2936ae6d58987130a263c2448d969b5736ac4ce89950906365a6d5c4811b5637366cb89a89b570b142408dab1b2a25626e4c33d10b30ac442c4db59b6a26244cb89a3058a12043f28dc89b970f1c00887ac9b93120416287df0ff213042b484490f9a1cec3e887c3093213d41d78429078e1ede3db87a69b6b36d44a68987130a12246d44db586ca36d44a7899509060b146e2cd9d0efa37146e3c7cd0fa1371624d80cf127213b4331830912c628744cc4db5890236d46d489509b6b0d9424082c51b561f9439d86f10efa1fe454b85690892233444889010902126c24c80cf078224c427686630612252466489549b3f367c6da4dc38ca226ca6ddc651135136d66c189731306226446a897912ee25d46c386a11b76120c43a8a890f9e2d4c5f08bd709f20f0406880c91b7d367e6c18db71b6a36dc6c18d9f1342265435084831b3a21ca6cfcdb71b8626b46cf89a29b8712046e189b7058a36b43504dc39b861a846d5895c9b870b146e0c4811b59368e3598d831b4625cc4c1889911aa24244bc897712ea361c2418dbb15121f3c24c8bd709f213d41e080d1019236fc3d28b4f10f21fdc350869d0ada0634228828f1b1e051a6dfc4c303221f940a382c70da21cc26ddc97312ee120c6c3890911aa1f7c3fc88730982130c2b4856d0d421a74224818b051e1b6c37b87b50f961ccc6de84f90fda1f5424c8dbb078617c423b4dbd831602b40b181469b7725cc4bb84830932)))) (q (q (q (ReplayFast.packedGroup 6 0x1f34402857c9be70b1419e836712e236fc4a380cf05be2c343cb8e1b142536fe2728dbe9b8724b447c88bd058a13c4328884710a22a2458687890dca392c700833d17260b7c0ed80c91c0a370c21781490645370e3288847161a0b1449688f9117a0cf416f80cf01922e4c0ed8e011c9621145a7836706d20dac6e18411134214d424084c3098203d41e78df29c0b1cc439986d106861b626e1c651108e2c34162833d05be033c4a3884d14520d941b38971020a138c4df84d50b3e33e61e68cf90605363e049809704413426141828d043510463288847151210425e1c651108a29fc350853b0a7a1a7c4238b0d1c961e240ed801f058a0ef45e184850fc92f0e36986d10e661c040a48289064d133637e8b8f07861282208c6fd0e022e3c1a186d1077b121c0648aa8868712141de849883cb10441a18e5d0a6e14ac1b6833d03ca133452b8865161a1e5c2ef8e04899b0c542664abb95f21e2a266cabb00ae01642668d0883cb0b141b6833d1cc213c420883431b1e1a7c2f78e5d0a6e14ec29e852b03ca28e43bc8b0d10a21e5c1d282a7056219444e08943133a39b431e896d020a2cd20f2c4f108220d0c72e853d0a7614dc1b68d8f0d3e2f0c0f2852b1b852f0e162833d1cc22f0c3288e6d858a23c44928e6d0ede27d43c382ef1b6602b41914e6d858a392c16f80c91cd92f0e422885113ea1b945e14e6d91e224946d98e6d0ef936ce1778d4b1b6603da6e1c2c506da0cf47308e6f0ef2214432889431b8625b2737c2c506da0cf473084f11c960b7c0648e711b8625b446889051cdd39c64a188fd119239be32888471cdb1e241918aef0641370e0f48e6d0ef221446e14e6d83b60cf41b682c509e2392c16f80c91cd61e2c191832102920a2436a4e6b95f21944734c99d1ccf0414732c4e309a539762788d8f1ad9396e56c85689b1f21d43b98e011c960b1443d86e510e61e241b6833d085e0e94191832114720b7c1548d8e86870b142788901119a25641b6833d0686194434f86a1108e14f429d8b0d0f12392c16f83230642032457744118822399472d82c5062a39a4735852b0a6e1a6c7368e670f161e6472e868d06760c8c09e850a9cbb2aec2e482c50a360cf41d2880b056239bc4598e5d141139be45783169cdb0c542f7868b0d120cec28d8a3906ba2c3413787971cda39765e683a505623972736c5a90c7139ae2088e5b1cce21d46b64e5b9caa07a418a8d6d0a5639a455d8e5a9cd3015c02c87d91a130d743464abb91562aec6844e5b862a1a2c344851b06ba1a2c19d869b0a6e14ac0f48e69161a1e5c5e68e5a9cd31a2c19d81e9058a0b7c0678e5a9cbb017c4a08e5d1335396e02f89971cba24f272ace5b06fa395272dc4f11cb539967328cd310ea399e3b98b929ccb334c2088e650a7614f41b688750ee6392c0f484f110f61b9419e83a7012a23946854e658d3a21ec3728e6506fa10ba732c4f108221a7472dc87510e61e2443d86e51cb5398e270840c9cb71dcc72582c506da0cf41d28a3905be0c8c19082a9055a076c0648a708823224c72d852b0a6e253c16284110d360cf472e89311cc3033c5e68e5f96220b7a72ec4e509a603fc6b944119126240c27889011122233472d853d0a563424504825106da104434f4e5b86da1a841a1c87b0dca21cc3c488750ee60cf41b688cd112224042788a39085e0d0c2084e5986da10443504e578902130a72ac87b0dca10be19e81bb074d0d0e1a182c504aa0db4190441190ea1dcc725887b0dca21cc3c482c506da0cf468583a506460c8451c82df00f2029c0e681490e621ccc3a186d10ed61b640f683c1056610442e68475085d394e24087389ca307042b64e4b858a0d146f4c0d105bd363e06481cd14e1342e43d86e510e61e2443a8773058a0db419e832306420b7c1d280a7029209f46c74ad18e2a0c545688673125e25744e589930a2a37643468de913912b4638a8ad11a16392c4e54e4f802a00e2723c95b1c8e271a726c2df02ca0c8a725c95b138e13c47234e4995da1d6c1218325014e0522723c92911ea0db46f3869f0d42115c29e8e410c9e167c4de4d0b9a1625744c989c90a2a1a346f4c33b14ae26da685cd0b1bd2263a722c5cd08ea1882715c1e9187a17f47154de9929a23644868de90a7a14ec721c6511c83211c4288b0d0f121b9471dc2c506da0cf471d4e2d8e1e034a685ce2d0a2a1a34344833b0dba38f46b6852b1a16249c48d8a5783d2169452b8a389c7f07a42c14e3d89e2379a716c959153e145436e89031a1214ac6b64ad18e2a13c4568899112b6272c716852b0a6e267c26e8a4901c626d433182c506da219419e876f161a27d43cb82ef179a25bc18489449c5b35b46f3c87b0dca21cc3c488750ee60b141b6833d1bcd2b4618a8ad1125e37644c94ad19c5a2534568898895df0a245774e3b85be0c8c1d28bcd074e029c0b182a901a61c443804ad1921e227c6f4852b0a6e2614684851b15a21e644f7868b06760db41d282b118422632684c68d1a121a22568c1e9113e243c3b98a3906762b426f4c2c509e20db419e8de90d4138de0538de49c5b0c546ec85150d1a1a2413b831500ae0d726ecc5150d1a1a2413b86dd1a1637640bf8069086e143c05d8d6a9bb314546e6c4e7095d365e3c6887a8e2b37646db8715135a264c241895d1b52) (ReplayFast.packedGroup 6 0x14c44d48537133a14ac755894309be2bbc5868e76962f14c403884950ce6391c32888470f1214c429580710ce60b1458b89510a2a142c09e836d02412c5e32888470a7614f42988071092a19cc1b68b1711c224547204b178f1214ac33982c50a2a142c09e812093ef167c0fe864f13ee3602577c5150dba12bc28580c102e602ec0ae82df00fa0cec4f7868e94a70b1416f8323064203240ca8aee80e319cc0388d6d0a62238448a8951130e26a41b68e4282430cf4191407194a639a4162853d0a7614dc0388901112223344ac894d129219441bc89e9077a211c4228a89161a27d46d98d811a96033c5c389df05c2072c73f40718a7614f42788673058a2c5c038890d11b2263c4b086511d3a0de44f48847108a2c343c489f5173a0bbc6c08d4b01ca07d44ef8aed0eb60524776407189e2033c735807112da0de45e140718a7614f4090837b00e12c5e29b853b0a7a19cc1628b17121a23644c7896106f227a43288847108a27d46d982ef01621f9258bcb170a6e14ec29e84f10ce639cc4b6837913d20cf47364e73858a194442289f506da390c017803105ea2342721c651108e2c343398e7294a719cc5298e431ad93a360ed82e09c870b147218959129a19440678847161a3832721c53b0a7a19cc6e18e42973b0b141a28b9c9b870db45e1c2c51b8501c6067853b0a7a19cc16286510242211c0388b0d17860b82735c099012a024c2b981250e4a1fea090c0cf058a194474e8847109e2a245868b0514d20b840ed8ad1005e00b40904a538ce6294c4ac894d1ada233444889010ce60b1429e853b06da1a7c19e83bd0ca2211c5448b0d0f122e4c7258321039a09541448e7a94a719cc5298d6c9cd319cc6b64a538ce614f429d8a531c87243446c8e43131d294e1b68a53162f026404a89250ae62c5c3284a5394a62be432889430a6e14ac7354a538a6e14ac5298eef1cd2250a529c7990f1614ec29e84f10ce60b1419e83a506420c8c15482ad14a623c44ef8aed02923a345468a0e94a713c41de81490e66294c37b800704853bbe3288a311c953bb6121832684b30d2433f825906413bae1be837b13bd3ba62eb88529bc70b2c6f14ee781b20612772c42b14053b8e2cf81fd13f327e43274e9786822f320b1c1631d2e3a6a770cbff128d3a5e74b8163062a23bc770895106da3b7a770ce97062a058c477836d1db23b7c44189a29dbf14c47644edd931617c44c648c1882a1f0402a88c100213b6e21185689db31de44368ca49d9b064405681489d2f3b344ae8e9702c53b5e0cb818d02453b560cd853513bd3b4e2cc857e850f0a1c1214ed195da0522552caa505bd3b362788163062a23bc1b68ecd1d9239344668901058a0d1c29e853b194a219c43087730f0e29fc16f832306421a7c0538aee9d9b0c544778ecc9d9f029c0694eab92da3aac4a14ecd9d9a393616283471c993b3627882c5068e329443388610ee61e1c53f8a391c020b7c19183210d3e1a840ed80a7051214f45384ecb8ca223c2726cd4d10ce21843b987871c993b1e7638ec99d7e1a82763c8d9121a13c41628537194a3b0c4c28ac5126e139473b4ec59a9a1cbc6a24ec38a7614f41628347194a219c43087730f0e29fc16f832306421a7c760c0c315dd3afe75a88729d7b36ac0694ebb9bce1a8275cc6511d6f211c75acac519493ace742886a9d63073412a82429d5f131c26080b101e93ab6052848d09853aae29585371c2a2672754c4dd09d624e2753c01d003600040904ea592c224dc74789849d47041409b4e499c92277a750c777160a048274fc48d015a130a74ecaa51c013a6e74b895c9d3306342b64e97994a219c3b98883136d3a561628e938e72219a748c0d105c53a3e2728e128dab3a340ed86d49d1b0b1472582df01920522507c487141d2b762a48adc9d1711542604b558a922d545934e5b8a76396a744c8791d0f070c742c7ff0ad93a0e37e89df1cfe2aa424c83c307822e3c0638ba89ceb079c568c6fd13be2b4473f8aa895a303340628b8f06862ea238ac5371cad058e162871515a2058c4e58e75128a0db46e14e81970e39fe2428487175139f605680f8992b14dc64a4e7b8dfa1c043688343171d39d6339895b058a13c473a89c706da39e443289b49cf31dbc5868a7f009a1a844cf852b09ca134c73b810512dd39de3be887305de1a840718ab49ceb19cc49488f50ca2211c586836d1ce72f0c5c9416395a20b1438a81630c8619cc4ae8e73128e033c73a8777152e2e1a73ac2e103d226da739c67312ba190c45f892f067a045c49688f9117a0b144df89b703d221942cc880b0eea1ddc2e48a21159e2a5c344857f14120f0c1e08251093639c606880c9171e1bd43658e058dda07dc6f9c03f043907963288847161a39ca0b1c1e5058a37cc0b189471b870cf473041639be625746e189c9125a23e445e82c509e20cf473889a1090236d44b881631c96380451c82df03b603247024e7390ca26da702c33d058a1ce43e6878b0f321f44191842f1c09058e19e82c50ede1ddc58689f50f0e2a5c3cb82ef05da0c8c21783a7074a03c40fa8163055a381670281489ce30b146df89b712e221943b789f505da07f44df4e6f890226826f9c95d1b8627241628df3134239bc4a380cf067a3972737c95d1b8627241b38db512e139765458bd69c37)) (q (ReplayFast.packedGroup 6 0x1e363c6886c9e1f05140a080d29e1b0aac1d24f0b89022532784c3211576193a783ca210e6d08760f4821c9e0b026404b86249e0719cc1bd85f90d3d363e6c781e912313c06019802f09893bfe37e8efd8dd200fa77dc0550f953a4616283451d2138fe1e185cd1c7d3be6339836d1d8237b43504ef790ca268a764c36d0ce63b221a4c3490ba619fa77acb530faa395c08c8bd69de720ac2ff4ef183860eaa777c1fd1b013b7e2e786229d8f07dc2c44e9b8a162bbc259416380e23a6c0b14ec598e215ba761ced9110538660e181e59d6632920b1c07102c6272c0f2895d0d7e2714158833d136e07a443285a30eea2c3456787970436216c70c83a503e625c41b282fa9d771bb437a4ea58386034a0f2c07112ba07944e44e958ad2063c2b94e79827a1442735c475085a188272cc0c11549393626d84aa9c6f029407b4e2f89be12ba6f3c515095d342e26d84ae84ab1dcc16f40718ce60b1412a8679068e01c448088cd1c5e329443388610faa1e1c53f836d1dbe0c8c19086a115c61a7c0ca82890a56277c5768951027a25342858511086a14a40b08a0f02910bd6219850e80e309541a380710ce60b14717836d1dbe38dc6f38ca510ce2184436877f0f0e29fc37283230d420134571869f032a14ac17a8d0b012e216c72c4de79c6e19cc76f89871bce3934350804d1d8e14ac75242f5805e00c446488dd05ea3a3c4684d0b858a21843c3832105120c8c43387731a161bdc4ef87331d2a121c73f814903b63a4271bc673068e0b1475f86a11c6e3b645bf4e379c6e19cc1628ec51dbe23647614e5991fa241474789109c931cbc16f4e37921a033c7354e2f84aa0d1c33982c5092a38bc298853d06da39247268ca510ce21843b9878705be38dc1914e49994a390e4368e3d8dca3a5a717c4950ce60db476f8eba9b43122c2604d0b803a007c1714a6f8b26199242ecca518e215a236ec0991af11b5641085d884ab01c433982c50daa2404466836d067a1b744a682550a5614c429d8537129e2f0c49884e51d1e134c4a480e31cee0bbc586878917f2392c529887b0d3d09561b68673058a1a8443a82551c5e254212ac8cd1122240427882c5067a19cc1b686a110e61e24190887b0dca21d43b98a39085e095472c46dd80e21b544ad83150dba14ac298853712a2253c28a84dd1492142c25781a7017a2bbc06d815c8dbb125436a807106da19cc16286a110ea21cc43d87730dca39cc49886dd12a229bc42e894894df0b14339833d06da1e24191814502820c846198a3905be0a140e8825514dd2176481830910ba253c24487e48dbb19cc24a8e3c8dab01c433982c502c61b7436a88f5125226441b6833d178625146d085310a7a14ec29b899f1cf23bc42728e4b12de342c4f48e770f12294a6d0c6731b4138ee0718e5697a7120426046d58ce60b1435f86d517a60db419e82b1074a1e643cb87950ee61e2453f82df1472380419186a10d3e2b8c0b281db032a14c42fc88e1122a39225e9c673058a26344d38bd31bb7120c6d646d589e2376c71d887510e621ec3c486e51dde1b52637c10509ca31ba36ac7730ce60b144c6836d067a10bc1d28a3906460c8470082a90da938ee2788673058a38ec734853d06da0cf4158869f074a17e43cc87970ee61e2470082df14720c8c19080a702ca076c5384e3b89e219cc162898d11da24844a0836d067a1a84026869f15c614ac4cd8e8f09ca25ac73b8b0d0f12392c5294ddb9bb63a7471d4e418d0a142271dc67306da1a7c2f88bc31315376e6e1898c8dbb19cc16284950dba38ec4d5853106da0cf4350887510e621ec3b987890dca28e416f8e0106420c8c73983a503b605040a28dda9c77125471d8e4110ea21cc43d87730dca390a777c36d1d830cf46f54e438f1219cc162836d067a0e9c1d282df14720c8c1908e0103820aa40538eee9c8338ec0b180710d7e19cc1628bd306da0cf415886a1074a14ac2988d830f3224ec524877f1c2a038c177896497a719cc5e989a69c77058c0388e9d0d7e0db433982c50d421a7c57185310a7a238448a89a7067a39cc72085f90f321bdc3b98733173a0b7c06181488dbb01c424a84f106da1b74721892911ea125433982c50d420134571852b0a7a267c26e8a4901c63b044a28e1512de0bbc73b8e7913ea1e243ca8e3a9d8319cc350853d15c61a7c49488f509e20b1419e8e731c821e643cb87730f122e7416f8ec106413aa6177896e8dbb0db403884f1092a19cc18a8ef31c86145436e86a1009a14ac754850b095e2bbc06d80d701060572779c51509e212543398e431c821a8409e852b0a153bc629585371d1e267a775cc1d1cdb2bbc2854b17962e1422038c16300e219e43604e5597523baa723c0d117ad01c67238071153e263c4398673058a39544d484830fc939560388e47153e25644c786731ca9391e0388e471cda25644d48e9d0ce62494478849510f61b94439878910ea1dcc1628e0106da0cf42178e3b06460c8451c82df00f205040a28eef83b629ba776c3cd18a13a7643d86e51ce70db46744e6d953e01c2723c4f1092a01c4721c6731bcd2ee619d8bb89adb050427c40718ce601c46b64b178356143a577c17301760372038c0710ce60b1418a852b0a622c5c4e389a90a2a142c09e836d15de3906162833d179a0c8c3c4879695df) (ReplayFast.packedGroup 6 0x227c6f48d790c46189413186dc9af3274442787ff109a28a4444888100320e841578d79082215c4812c4530b0d3de6072888f112e0b0c7bc8fb5a0460bba7bcc0130efe2fe43cc8851074a3ed400984e519be3e8400b830b1ef1408e072888f004a008c810c0e3203f138c099501d80ba0714072888f00be004c41d83631f1a138c072888f112e0b0c012802300263e8409980e3203a2ac441c501d869e039444788970586004c185880105de1dfc5ad87991bd6005a7c6c89700260d941b387f306623e3435b4cb399661e5a80dc77d20332b147d9501785460e6a80ac7f3202709341c58338a0231ce43cc500f869e0dcc161887510f61dcc3bf86e505ba0bb4806c21520170d3c1d2500985860dc407982ee9bd30d346f45007836a04ca5ccc36717313e3614e8f8ca00b225c25b82c30026038c08a81a705de06b41b3900186661fca0d0c0250046004c09b813b03420452574c3630665128e126833881cb004c0728839112e045c18882c30046009c0e18651108a21444fa86e509460bb41d581f3054e08c440081fd115d128e0098ae91076039441c8c15094620fc7f787ef0a5a3b9642087f189b630fa251c89706de222444083710026039441c8c150386194442787ff0ae6112c37b87f106e6211c54484a3170e120c2a64c058a5a2fb2574c01301ca20e444b865110a21b9442787ff108e2c3456281c305860d3c6a282dd179a2e941b78371038622244408019182a1a0c2b9844b1dc9039644b82c30026039441d8ab51f1620fa55ac34f019e0b7c3bb8773152e219c574849a81cb004c602884109c2225c0098c0510823f9c44f900305864014730834d06961ae445f86bf002e033c0e1900101c603a40729007156a15b2803c8970586222444080190ff61fdc40187d50ee61dfc53f86e505c20bb458483ab03960aac73d5005822e198c32f85af0619400e44b805d00260d941b383730fe622fc35c86b10d6615442ac855b1aea023c14e8338a003004c60288411fce227c06781c3112e0b0c02e8061023e1c8c3908b0d13ea0b7c177833b067a0d941b987f3117e0ccc35c868d0d66140c2914c058386225c00980ed094620fc7f787ef091214b460244a38946225a60dcc1b0e452a2e0678a8b17113ffe2e586829ffb392433f4ffb9cfe277a7fcc7a70dd200fc06783c487030e0417781990d413fde2ea867c9feb029c0a34ff38ca23fc65f984c48aef1cec32487e5152e1de4423849d05c215dc3294fef805200947f6c51509653fae29886710d4213e41b2813d06653fa641f8fe789ba30fa74cc5391d313f9607984c29fc7166c4574fc78026120c2408fc69fc313a44474fdf8a561ada217c36b085d3e9e07181051f4d0df6339837d1a8d2c262fb8b089fbb0eac0b583a49fb710a45f04fd99fae0e9c0b48bd69faf05b45eb4fd583823f4e1a683a69fa308144574fcf86960e927e6c84f0ffe213466b8625074215ca7e5c5f70a761a727e4c1bb0ad93f1e42085510fdd3f161558d4b0c453e567ca88469f870d0433f4fc1878212627dfc1eb06960b727dec37f1a961a7a7ddcce50ca13ee61b982ec99a719cc6694fb7837e15ca7dac65110713ece3358b589f6316947d7c1e917a93eb60d881ab06693da67b38f6903893eae02e802500463e427d4c0e3036a04c27d3ce5711453e960e18ce3874e338c3cc4fa38c1a182c0474fa180ba0094011813b026e040c0e24f9f80be008c013823704760a4c15f4f9d951612827cdc4e51f330c2c3314f9783fa086a7aac5cb1ea93e565628caa9d4700940118ea290b70ac442d4bdd8902033c5ee8bec9f2707a42d182b11e8a1e641d24f91827604dc0d081c49f1f07a44004f8d8c1e023a7c5c4e7187d3e261a7857318e21a0a743ce8710d53e1e2c680eb1c1d3e162e580169f0713b432f4f81941e07ac0f18f7f81a23df61e18f7b878227f2251c48101da070c25187db170d3de615888009437120450d4f77836a15b27bac4630a1d3dce27681329ee306a41c944a38e56128a7b7c3651edb18443584f6b89c221027b4c1a30d653d9e0d281c49ecb175c1a88682986f131461b858c9ec716a42064f6187a60f544f04f5f85de3d765fc86489eb7120c5c34a1785de285c3be4f59866609ac19c4f5785863d561a7880a9ea70d0442c4f518562169c3124f4f83d23d127a6cf250af53d2e6878f49961620ba7a3c353037a0eb27a2c7850af93d0e1c483309e8310941e24f079e0e15ea79fc2c70e7127ee0f189fa99330d542eb867e96c70b1c3f248118cd6172c2ca85f116c61a7c4088587102630ac56288310cfe0e7431148118cd6172c64c88109e7b00cc79e48118cd617c45b1869d08a600cc34f8811033616542e58f050db61ed479d8453075e14dc1eb4b638cd6172c5b14c99993220ba79eca011e6d3cee2bd8a2110d219f2408c5f10b2a172c1458281163e20443114a8d85be2a3424d4f39834e043a79bc4530336277a79ac2ef05160bc2799cd4d0c8a3512798c0c305920b7a797c5a50c9d3cb61e48e4c9e5715145934f2989162ea2793c025005212d2792c3bb09553c8e5428ed29e43120c27c4f1f8172037278eceb106412a960678aa49e3728c416f4f198b42254a78bc0c90da13a8600e801b0432299c750888c9e2b1cac3f346d58df21b52789c72d1d993c46430879f09e9))) (q (q (ReplayFast.packedGroup 6 0x409e30785550d6d408e0c6818f0d41404614a82bea00f1adc31486b2a00b0e3c1c8808ea0070e9437287daa0030a7c1074fe18542083a68ac2b1069e34527e8cac50f2d3ed632a884d19ae2f927c6c1f306053dde1b28bcc9ee70b243f24f69841e0c0a7afc0e505f60c0c793c105062535d61458d749af3074c0e582dc9aeb09fc1d24ae9859e121c3f248e38b5a08d244bc573089611da445c5730bb318741d645b78cda1a020d0c483093503962db80e5111e008c01288970586222c45181a1117e0dcc2ec82ef01c604cc0da85370f3a3ed22ecc5b70bb2222c45181a1117e14dc44b837301ca223c02e80250046004c3c1877f20361e943cc887510762cc433887ef1fde227c72b80e3026606d47c681c48bb3238c0d180e5111e008c01281ad0bb1238e44580e5111e017401280230026071408a85d9826616de44588a3034222fc29b889706e6039444782c3002613b42748839113e1944240884514fe27d45a788270d460bb42c284c08343222c072888f004a008c00981a10fe6176479388e30b6e0e347af48e38bb2039444784eb187d16de7b4801303421fcc2ec8f2701ca223c012802311c604cc2db813091c73da46ba8bf910a2004c0d087f31116238c0d386b31af21ada2dbc05f00ba196c35886b30b6e06ac5744f69802606843f985d91e4e222c072888f004a008c7afc1151ee535d600981a10fe6176479380e5111e00940118d751ee516de02e80610aae06ac29183390b6e1a226bac5d90026222c451805f00ba045447181ad200a35d43594f2780be01740e281a3033e3d7c7b445d9802606843f9888b11460394447805f00ba009401188390ca22114427885113ea1ffc37285d91f6a0d947bb883f1e4e04cc0da81c5033e15b480083329e4f17640098f77107e3c9c41c888b1146194442289f510a21b947da836500be0174471900506c61a1c3594f778026068441c8651108a27d442886e50bb23ed47e890031116228c0098839112e194442289f510a21b942ec8fb5109e1ffc072888f004a008c07182eb026640447bb4fb5912e039444782c300ba009401182ef01c63ed40994fd1912e039444782c3004a008c1b78d3b1e6a0eac07190068bb3225c44588a3002620e4328884f0ffe21145a789f501ca223c1618fe1113e1764109830f1fa2408c1b781f905d9408e44b82c31116228c3288847161a37fc6f4884513ea402442787ff15122224440801913be104450081f51fb60bb417890110ad13f462408025004614d46808fa91cad37fe1a58dfe8bb3225c00988390ca221144fa82c30bb20dbc7e882ec8bb3225c161888b1146004c41c8651108e2c347f0889f1bd221144fa900910a21b942ec82ef05da03c48109023040622ba811c4810ca221145a7888911020064208853509823d845d5c3cf17560822810c34b05ba405612d83a48bb3222c7f088970586228c00988390ca2211c586889f1bd2120442289f520122d3c4268a2903422224440801906ca400c07882eb202213044138f6107aa277c36d8aed0f721fa40a385d9202a1ac280ec7050696091280ac5ef1a4a165c45545d9802620e4328884709021f944228b4f09820f4c1ea87cf161a2b14544901510761b1c1a7861505ba1a0c5f081e303be10b42ec501589021a4c33c876309ee32fc5f0501186ca19444268a290a5612fc4578d290b21400e44b82c31116228c3288847161a37a4240884513ea40244288b4f15122224440801905e2395c262852d1daa14d4576870102961ecc8018be1075e278c1ec500381921bea7f0c0e51fc140061b1852d1fde1fba7e3c33b06653ed60da81c503463e360cf8f8c9f430d340e08ce2834303944478013034220fc2748013034230fc41f41a1912e0d9c44588a301ca223c16180250046004c2408fa1034220ec3378bef2022038c8038b988343004c072888f11163e840d08fb5116e0c2c400805f00ba0c541ae833d112e0d9c35c868b0cbe17242d480171f2622aa7dac05f00ba0c541ae833d112e0d9c44588a301ca223c01280230ca2338c42281b513ea40140994fa181ca223c7d0865109da22da7d0c0e5111e13b444b833d108e2c3451c888b11460d9c42289f51b02072c80482c31bd221443728b4f090222244408019002620e41d2825b1a76104429a84c107aa209a445c0e5111e138c072888f1116040c02e8025004604cc7b384d29af3017c02e801306660d8c30286b9002e35e44134f8d912e004c1d38b9906764002516c4df0961222e44b888b117e0dcc072888f0586004c7c6883b1f6a13947d088ab0616209c4008599145a17c445986bf18413ed644b888b117e0dcc02e81c50586004c41c8651108a27d47da4f8d912e222c45f837300ba0714335902317dd3de63368b589117039444784e301ca223c02e81c50052009401181330962038c445889e9ebf0ccc6bac6b906c5222e009888b0aa21fbc7e38559011e01746ba8897202a0b0c1b386751ebd35e64e8883891170394447901d00ba07144458d7906763e347bc88b709ca1ae461486b3148a13427f1c4df187d3de6072888f112e0b0c01280230ca221144fa902105dd35e644b901d00ba0714072888f0586220400c80131ef20d941b7837120063e3435986b710721a1c35d85ef002e209c7f189d1108e21345868cd714520b7469284e31e4e) (ReplayFast.packedGroup 6 0x23e2bd8427082d009644788bf01ca004c40080270052008c01285f11166023c45b83091fce20d444f81c3019e2f3c39187f9202213842698d511ec5023e4558013100207a42cc80270c962f147d88313108e21347f18b0b161a2b3c44f8ed300bb2f3c21683c11ed6017c7514025913628447b4854f011e01747b3802701ca00940118f5f020a407a7b4c89b01ca009c7b4808f05ee0f6c26c4f69804e3d7c73380e49ebf004c07288ab1002166441a83131fce227c0678bcf0e46204c8088d279f1a16225e7c8ab03d22c2c5868c3d1da60b941708265069a349a447ca11113603944558013100216641c48551111e1acc35b85ef1f463f8400b8303020a20d47af8bcf06763d0c14e90289ebf22ac00987990f362be466b86551a1e22dc2e586b91075226e5088013113620025e7c0131002070c50983a705620d94459888f1f461ada44dc89b115616644328b0d108e195445b8013067a13840728027061220d43cb877514523d7c5e788be9ebf03942a884d109a60f3417b8d290b0d2846508889b067a004c40087ef1422226c33a88ab002621941628a570ede1f3445b84831fd138d61b286b296cb0cf4162880a9423004c3f780e516ca0d941c488bf002619c401380e51c6a0c247f38835113e033c5088873156d28462418a109c6b004c33888ab10722f144228a7f156d2d96009805d111e057c3f788ab1002166401380e516ca1ddc5868a97108e195445b83091fce20d47ad889e96cb004c4008027115603940f48b6506123f9c41a889f019e3f1c1724d279156222400c842d0782017c5c74b659ebe224e693820e911f0394044810d1ed11fc608683028a93152459342f99022005a098c4892059018623782a70c75017e440801905920b1c3654027802638d441c82f9004e005c7cf88011156168432a884d19ae21443728845169e1fc444f888f117e224c45184810262004c00b82b111561684014802300c2101c23786271ea217242f7847f01ca017c046845d08b21adc2e38389049d224e0098017056200a401180611126101c204846f09c63d4423f88350bde3bc422e8c0e912722ac0728013079a0f6c7d3882705f607cc53d488f802638d441c82f9004e005c7cf88011156168432a884d19ae28a444780290046101c2378f510be222ba447c3cd108622ba093c46f080d009e093889b00260cf41628e35107222ac3f8889f01ca2d94013903d05fa0bec4238b0d10ca0b7c44980cf041a3eac44740279136004c19e82f91c6a20e44558023004e0d943288a5710a2224c372823b054e0e927d3d00501c92d9617c80131c6a20e43f8889f0052008c23d8407079a0f6c4518827090219445f98b64824f0be401480230026049c4208fa7011e11ec1ed84069f4f004c71a88390fe2227c072903d05fa213c5829010811f03941c38385011d049e3f8889f002638d441c8651108a2d3c24082f9024e04c61e68b65115d049e25b889f01ca00a40128023080e102423d84ef024e04c407181011f4e1c54047852b117e18341c286b696cb22ac07284c514f6038c5b2502d8a82130a808c0e50026038c08286e710693eae080808e9f53190c66842f9802638d441c85930caa21345678847161a2c2c3f8889f05f222cc7d485ad11253ea62c988ab1112220400c801303d2209c61e8ed307860f0475182c9058e1b2c3688f6b05ca0d2c1a686f49ed722ac1e083c303d222244408019019e3fe4738825f04413a8e45581e91112220400c82e11bfe033c73842f99c6a18542d880131c6a20e42c98655108a2d3c4268a290fe2227c072882705f240b417d88ab01ca004c0f9820d0b122c7c2f788bf0d6e14ac0d78fa7011e156447542f98026185441388510dca213451488ab01ca017c0128023004e0d94808823103e60be458f88bf0712226c162833d154a0e9c44781b51a6138d67518e35117e004c07287f1113e045c06781c31ed60bf4071811f0e462a24824883b0d72198c27088eb0d653dae072836507122f0c44d4e35802603943f8889f1c6a198c3308fa9106a3dac17e82ff0b5e40027b5c1c3019e004c071811f0e422d3c38a8f6a9f532d3471ace351d47223c2768faa9c6b38d445185370fe2300444f4e3580263ea441d86bf002e03943f8889f11563a8c41a80cf038638d43fd87251856047c07182ff03e62c7c4574e3580263a8c41a81c30fe2227c0678fa910761afc00b88ab0052008c009856d0ae614ac23784e1080a134c1e680e3104e047c71a88429f53004c3f8889f1f66219c43587d516a61ffc7d488411d4620d4824cab50c8e2e1a7d4c025004614dc5c487150ada3ea4447504781c6410a3f8cf8b0fe1328635e8605194141161ba904186ee280a819c6710a821a823f8c013107240cc41a81c320821fc4451904510763fbc65c87eea08b03941a78ce320870d9417e5041802640cc81c8ee4a07f1aec359503b908e2b14009805f00ba19e41b1903b1ef21fba81ec8ab178a22ba81dc013108e2b1465287f30662093404790271f6622fa81cc0e30026017c02e84b70ca204444238845035a069c5628b4f206e1fbc7f7883b06c60ccc652889aa06f122481ac52d0985049e072805d024e07140d182fca06701740128023206313a47c84ea381ca1394751502f8a561aca816c2fd01c940ae24084c4958f2b1c3285029811e)) (q (ReplayFast.packedGroup 6 0x1f404084811552030409980e3022a130c81b80bd0a56142c48b4e6d858e3a320fac2cd03ea3ee2622c32d0d1d2f1e4ef835114011f7609d8139017204522a4c91f12361f7411f854912551f7629b891b178a21145a7884d1452211c5868a89161612dc2cb809d01360244443864b1cda23fc5e38f25095e03043ee80e30272223c83783d307aa302c1dd8c270afe07a4481830520ce28bc48347dd978a21145a788471616165c050809f098e1f7460585ef0be20eec62289229e4b3c942bf8693096e07a44818c270b5a1b12837cb4f14fe230c04888870982131c2c690570c861234245828d0bf6013436881970e0139b648d8bc5108a2d3c4238a890d2612dc03e80810aca2f1c2578f25022e2f144238b0b0b2e01fc03e80810afe33547368916a0db015450087cb13be408c835c4770ae133565e28845169e29fc4238597118602444438671091240cc0988a6b0fca130414780eb01ce073c7b04bc7921e12042608cd51815152629b866b118602444438bc5108e21144278af9158a29fc3ff8c9f19362f1c2a4804d0bae17542fe8e99140541a629b8c14a0cf165c327884d14522c7c2d68922a0cb16ac831c3070cc112f632384bc9be721144fa864505e203c407682ed032e21345148acf0b12352c7b086fd03ba1ba46f94fef958a2a243218499141e03447f78682a0c30bfc80082fca0bf1b6c415505d8a6e1a74260845507b1416e1c590598c221ada7c3ca4b169e415c26084c70bf6122c2468f86a0af292c2c3505585b21f92829c2c913f941463e18878a09f1374255504d8882060c0344e07891e381a825c7cf0ce213d479086a108a2064c0538165051e1bdc38087330da2051c16887e493e319c4298864d108e21144278a6b19a21f3c53f87ff07863c843508e5b0ad2064c14789f0a07b0d64345503b8d1a1a241ad8316a0731e142bf502d920e005441e50298d3e2b8c811828313bd407e4c08ce712dd160e010801f0b05404657482cd0da140165868ac515122d641a78cab141e19145578fa91bd23fbe13189fb085a1b527bacf750a153fa60688e5116662f5a7f3c8ff002a20d27f1c2c30de13f1e23a8b6a9f5705fc06e4eef93323bbc4ba4fa78cea1f927d1c2af140500960f580249f3f14ac60a4da1875e36827c6c0c1096535562e486190d1e0cec1d6401380263552727c0131c9d0216009808491e7004c47940838026020a01bc013006d021e00980868073004c01c4d73802635ca01dc0130075340e0098d029aaf004c6ab4b7980262de218bc013062d28260098a0880d3004c03449ef802627ba503c013140d3a0606781c3111e049474086eb00813e2e0c1817706693e067c08bd69ed719c42a0869c9ed313a40994f5f8866107a772c26f057d3b660ba815c9d47172c2be426984d2093a6a8c17702bd34161618d050c9d34e61588ef1106932e623f8404979f152c1bb86a296d714dc2b449fb87860f044fd4b2f8a2a1a3c69c84b2965b165c4134a1194c20f4c20b8708915722bc45588bf142113162628453098522ae2be88531155284670789df0436097c50048bf83f634242c448b781d6130c0c7811e915f079c455c1dd13f9228e240849d03d2223c1e082e105ca0b247eb857d0da2099437a489f802600e401b82c3058a20f440487f2911f078c16382e0911303b408f488196d612721aac3070b5619a2072ced914a1017e29b856c804f1aec358402599320d545574023834e044200cc5a31e9d004e457801301ca009c012830710720c1441a8023113e22ac1098bc5108e2a244278b05161a033c02e805f1bd22cbc455888900320f0c50086eb0c570104596405f819e22ac44480190c8e12741e183c100be1ba40decb8f008206f4092405d869607ac1724029891214b4260402380263b9400980230fde009c0728025060a20d41838cb91071008e455801301ca009c012830710722f1442886e5060a20d47f7883b069e2f341b2805d114640e4009802701ca00941828835038622ac1838839178a213c3ff884d1452165c0148023060607cc1138a7b0b120f342f7840708de15c429585370d6e22fa02ec01310a21b947f7883b069e2f341b280e52076136c086855309a5009601288a30026200445580290046284424a8481116e220441c8bc5108e21144278b0b169e1ffc02e883509de070c31584c11a3215c2315c0131156200401288a31422220441c8bc5116e211c585805d106a12542778029004614ac29b852d117e223c1e68405081216c4319862b0d5d220601288a3002603940138309106a284406781c310022f3c391811f01ce03ac24088ab0b32204c3ef8a6103d2222444080191802231c25f83c11c1e1632508c013107e3e2c5084c3f90ce3eca508c013107e009445188011156222400c8839178a211c5858ac5161a28443f78fef107630fc08b81e9187a0d3c2ea85d705ca2abc16e8d4d05923af261fc313004d2cf659e83829423004c41c852d187e13a460a8834916f22ac2cc802701ca004c3a78acf109a195445b8309106a033c5e748b381d6150c72b405d9156004c4008599004e03941848839178a3ec40f488471da62c3402e489b855a079c10d488f804a228c24088ab002620042cc8bc5109a28a44228b4f14c2211c585884f1112220400c84c514f603ac07381fb1c1e277c1e087090f72) (ReplayFast.packedGroup 6 0x35541d68589056207cc5c6462b822a24ac11f80a10136020431584071c9a0f72315c07d00fe02043828917022a24ac11f84b3123612ac60480d711fe1f6449380c1123e2f144238b0d111e213c5828845169e213451480b90146165c4618091110e1f8426d8913091222dc29684c11ec20f4c36586e90c5631545ca85fd125d18ae48d87d9124e247c5e2884f160a16c4109862a8fc31c1408a892b047e01f40408e4d0abd1c1608a892b047e12cc48d8c0901ae23fc3ec8927123e2f1442886e5108e2c3405d850f0b721714597868f058a0cec4858f770671045648f891b0fb2249c5e28847158a04521abc15b066d045608a86790fc104563ec8927123630643ec892714ee0d5c382890f09562a5448d83bb022a15fc2bd85cb1246302405c84d3184e07a464e470586ae125408a80c10fb2249c02d83cb17ea2e0c08a8a95092a01fc03e80810906245c699850a822b045447f8357095e243c3ec89270e0a244c24080cf15511c163ec892715422a541ab84d3022a23fc257890f00fe01f40408a89181202f42858f5b122d045604e8357095e243c04d813318120d5c3ec892701fe03f44898aad02290d5e54a87d9124e01fc03e80590102246c642891f18122f14051884715122b145868d6711060d5c4878c970e0a244c27188ff019e068448b8a2312160b145efc34705bd1c163ec8927178a211c5448bd7019e1f644938bc5108e2a24562802517ae0344240884d159e230c048888717be0f044fd87051ce2240a5efcb0b0fb2249c2bf8fa920a90d5e040807f00fa01646b388830fb2249c48d891f178a211c5628c8506ae00944228b4f109a28a45868c0901462a5425980c1017602e4096888f0a1623fc48b866d09b6244c24487e5058a242c5ef8c978baa325a5efc66d161a2b1424487e50586241c5ef858d098207cc2a08303071224ba5efc8c30122221c1e986cb1e662e3a5cac8c30122221c2c38589079a136448984890a7e0f4c45b85ad1c1e240a441c91b0fb2249c48f8bc5109a28a44238b0b190a028404f809b077615ec2bf83f70b92172c0f4892312062e5431d47058fb2249c5e2884d1452211c58580a1013e026c7518bd5124617242d6840717be18ea1abc91b0fb2249c48f8bc5109a28a45678847161a2c2c4288c09014601fc02c8d6719b6172c2ea85d712463cec481820f110607a42bf88bf07760d5c38283af0782163448781fd0966241c05c82fe8e0b221c04886f511861c140fb86d086af2b141ab9075955e1a02382c8c30122221c37a8b8f0da21d6416382450e093cee04f809b0b5a08ea66dc7d9124e247c66d8bc4990b246c3ec89271833165c48f4a958fb2249c54a892f0cd6246c29586790142027c48f8811178a32144914a95952a247c3ec89271236165c2e48f3a952b1f644938c1920ea248c54a891f0b5a240c48d85930a5641ec48784ab09d231aa83dc7d9124e14ac048807f00fa221c040864d108e2134422884f16162a245148b4f0ffe3ba42b4856d20f6245c2a8891309022f5c7ed8a6120fb05a477dcefb08ed41ee3ec89270c9a213c3ff8569108e1f3c5628af90122221c33684830cfa327c66884f5085a280422390798f8e11da83ac91b0fb2249c2d085cb1e77193466dc847158a325e604807f00fa020433e86830cda19bc19d89171216056c63ccc970a1d312e2e58f3a98330eec3ec8927123630644918a950b2616b448f8903181b2f144238b0b181930663ec8927077616842e58c0b94ee15ea54ac0a1013e18ec35386408fb3246c54a84e70fb2248c54a84e10b5230625c5c5bf0a111f6654a84e11716247c54a87d909ce30642d78657120630f42e485cb0d1224aa5c5ca95101a2a5c2738b8b121d2a563ec8c0b121e12ac48d8c4b124612bc06083bb152a028404d891f0b2a336c4979073165621d43c28c2b0afe210c0f48c7899b71ae449585cb069e15ec4078a210ef221a416f8ca98c8a279a63cc3cd19b5312e3ec8c0b121e16a454a86bd125e1afc2578ca918f23024495866b00b2015c05d80d711fe0d8c0e1834f13ca312c7b1cfd1074d31e6050809f00fa02042e4863b0b7e302405d80b90a1e158c2694c0b8142026c02d84950796302c7b189229817302c02d84950796246c54a87d90142026c20685af123e31e449786b9125641d483bca2110d232aa83ac903187a246a63cd07318f228a443b8b2a98f3028404d8405079a210c48f4b2b98f21a743398b2b121541ce03f807d010214ac29b891309a614c4608c9170a1602f46044c0b9236125454a87d900fe01f4040805b0b9624ac35c892f123e30241e58c791816210c514887719a6242c595852b0a62288c48b4b2b981201fc03e80810d3a1a8c3388365122e056c67d850e9603056c2874a958cbe164c3ec891b20e624ac34686890676172454a890f095e3d34060880f0b5e1de46088902952b246c32f8b0112461f64839892b0d12172454a892f00b6247c050809b092a0f2c2d7840512060f3461e8b2b108541ce54a892f1602248c48d8811123d41be616869e952b197c54a85a912452a5648d906f1256197c2c98a950b9641c60f4857d101e28843bc8869069e279432282dca0df1f6434686890cbe16cc35883651236172419d8f931529419e3f2877d143d3c962448dad20653a360608aa8822b12dc04e809b00fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe16182f09657072c2be4603a0be180a56ec5fd1ad20a2c2c44ad18586287a553cc890d3d2a565108869193524be1e18cd09257097c13283ac924f10ac2b9425d84ba0aca491c6eb007d247e29b8c00923714c434e49138b9e2e3a40ac3730b3207f440a8588921f0d2c36e490b8d121a342e4833b1f25241e2ef868e920731a442348ff9ace08ea461c531154d221e5a988751661220e1a787d985860b7a315c6a10a93065c261444b890233421d4c3090cc908fe1558fa2844f174c1578622831f40a41d3411d81d6152c261411588ae3a2a050cb4f14fe2b7204fc66f1f85027622584570c41026e1b98a1e812331741d2408185620eb203fca7f13ea1a843228a1e80af015c48f407d8386016e2ec857080af1f64493805700fa089c2718c6a80b30b2c5de40578fb2249c02c891b0b2e193442886e5109e1ffc4268a29108e2c34544807f00fa089c02d83cb022a24ac11f80a1013e026c20283cd099e16340f980810d1e0cec02b809105fe241c0fe890304620764682409191fe0cec3ec81c3074e0d94181831080af0cec02c890f1236230c04e809b0122015c443813301822f2406f8e5105be028c32389fb0939020648d87d9124e165c02c890f0c9a2134514805b0796028404d8405079a16342c3807f044e133c2068847161a2c2c08a892b1186027404888870b9215ec2be808111fe04e460485df014616c418289fb120e0b0c6f4408192361f644938059121e165c3268847161617242be81cb0af60f04146884f160a045449588c30122221c60485df0146248c2d88ba90be6084c375874713be010410380e90372048a03fc08100fd03e60dc856c8103089c26980ff181101fe47f87d9124e01f448d8597188501f607c891b0fb2249c2cb8059121e193442289f5109a28a44238b0b0a56089c08e83a90af60f0403e81cb039e30242c683cd09b2042c178890680fb2134514854908ae2144372852b044e12dc48d87d9124e165c08a892b047e230c048807f00fa221c0408c0901462ea436887b107ae163414687010a66063c48b85b90a11152611384b712361f6449385971186221c2c3858908a60f5c0e587b10c562ea21d4c11d12361f64493859700b2243c32688510dca21345148847151214ac11388c30122221c2e482630752161c2c483cd08a6072c26c84d109c623fc0c78c090216241c1028ad087530454495823f0b920474131891b0af21f64493859700b2243c32688471512230c050809f0122221c2f78457075201442e68923093218ec5e585ad090e24bc481853d0bfa077473d43a988ae047448d85790fb2249c2cb8059121e193442886e5109e1ffc4268a29108e2a242958227096e0ea42c683cd09a215243d883d7076e126208ec91b0fb2249c2cb8059121e193442886e5109e1ffc4268a290a56089c25b8a7917aa0f0c1e0811d0b1a16241e6845307ae13442a487b0823b1f64493891b0b2e2f542e48059121e29e41e083c301f2193442886e5109e1ffc582884d145214ac11384b71186024444383a90b0e0f3422983d709a21ed43d984e30dde23fc0c78701040207ec0088041018a070c08e418f822a24ac11f868f0676066c0c783a687530a34441819b031e0ea429e892e87530454495823f0b921a3c19d8bcb124618641d4488388ae17bc08a892b047e1724347833b0a56230c04889df0a9241cc4978bcb0d6e248c1b286190749152608a892b047e1724347833b09c623fc2a48923179624bc34d8bcc8a93246c04888870c2e173c7db8a0081f3246c3ec89270b2e0164487864d109a28a44238a890a56089c25b88c30122038c0cc84d309b20f341f585870b1a138c22b828d11fe1c0438d854914f20f045cb80f90c57028c604454983e6016448787d9124e246c461809f0136024444381d9039608d473a8902844f02041ee891b0fb2249c2cb8059121e244c3268845169e120402d83cb022a24ac11f80a1013601fc03e8407044e038c261852b1822016448784812069089e48982270a920454495823f0b921a3c19d891b0fb2249c2cb8059121e193442886e5108e2c3424088c30122221c3158a79155e341417283c307822d8c48380d101921b4418186f506ca1c1612f83a48c57246c3ec89270b2e0164487864d108e2a242bc8be08a93246c3ec89270b2e016448789130c9a211c5448b0b11860244443857b1f0215f2113c91b0fb2249c2cb8059121e19344268a2910a21b944238a8916160454495823f1186024403f888703e6162410782110b5a089c49182fd06ca30247ec80a30a9215f44fd857a8a93172430c868f06760e9202cc7d9124e246c08a892b047e028404d862b07761c1425780c1123e30242cb80b90c9e211c5858b0d0af615fc2e481e90d1e240c19d82df058a0b0c485890700b2102c52c89130a9224bc1c487e18606089c17e4059923618ac3ec8927123e165c1dd864f108e2c2c2bf81e9120601646b3809f01360f341f08a7b03e608d2382c7d9124e18ac26d891309d223fc1fb83bb12360454495823f0142027c03f807d0102247c5e28597108e21145858a7f0af615fc2e48705125e159429b8b2b19aa248c48b8b8b0c751c1608a892b047e246c3ec8927123e165c31583bb178a211c585857b0b921a3c19d857f03b22144372884d145213a447f83f7013e026c62a89230386) (ReplayFast.packedGroup 6 0xbc41768d4b07ae065c52e4e599cb212ca8c1c6070c12425a8c0cbe10932120c4ca517f8ab2156c816517d8f3e21123c8c791070542ce85983aa9b6305046d8517b86c2101a8bcc0fd0625177602a88230bb945de1a3809f0f1b1e341915175869a0eb28b9c36522e33b044bd516f8e5a051a013c60d004d433626d90cca2db083418140dd8962233c06e516b841a0c028b4c3910203040418047f187221fc28b3ce17108d459614a863ca2c706c423582a322c3005441b515f821613628aec63f0c6e09c415e515b802a21028acc6fd0dd20102898c6c70d652c0e2d38b03225d09b61a08e9722621e5a11cc239046e09b415f51578c1e1ada8aacac51a59454e1dd8c4aa2a30e2435b514f8c120ae431d514d81da1b9a8a5c24f0b8d3fc62408ff10c99452663d86b10c16425a8a3c6350c5a09e221fcc1d209e05fc21f8068a28b142c2848153083601a28a1c3a516220b728a0c309060e011289fc4dd09a144f61ac8d52a27716bc2739139860e199289bc4e7226b16a46565133973e1b72898cac5222944be1588ef0a25b32944ba512b836a0e9a784c36d1e1144a6347912786b60d6403451258d7644745bc912386b2340a890c5cb1a59447e1dd84b4a23b1aec81d511b867631925bec69f15c62df2382c2650e0940561309014a23327bc347429d8d621acc14e846b0029445e19790d0a22b13c44628680a227035c6085111a222254c2cf89aea223165c2d28954a09b26d42d2895a80af015c826503b80ae40ea009c0570025376602b8dd8802b015c00a4ae180ae2b82681c0571a05341e02b8d069aaf015c6ab46f380ae1bca5bcc05716f10c5e02b83169413015c504404580ae0112522c057148901a602b806893df015c4f74a0780ae281a6a8c1a91aa1443e242848713c5443616e82e10afe05b421686f4a217165c0f5857d04ca0b72884c5970af5308e1828c22a20f177c2e3510580ae145c2898068a2070b14880cd9113a143fe1398d66a1fb0c14701480780ae15542ab8806a1f7015c41c855b0ab200527f7c6b11fde0c0a87cc43f088212ca87bc37313893bee2b48e511df543d602b835b06b20cac0348a0908361432688cd110c41119623290f38a2229cc28490f182ee426a877c0b9021d35660d88d58a1db07f42cc81e90afe201440789f50eae1de4176821b073a0b72808c645202143ae35190e9985a1622873c3730d45439632286430a6e333a871d0e1139619b44d650e18cd619c44d550df938619ac4e250dd8b422f5276fc2af1dbd436e02b80150fe5436686885c6a1af0d9c66450d58e1e1c62869c6050b8e1ac4868c29b049d1bee230841e827f28045d480c7027e1bea535c10b060527c62cb8a6b090617c44f8509b834e426a867c1b1219543361ed84d0a19706a428550c994c23322863c4730c4143161a882af0749430e5c786fd05863f12860c759171d42fe02184ee9feb13f427a81951fe942f630586aea17708f413c50b98212020a85bc537090219ac43a887310f21f545a98ac50ffe2f845eb84c119361a045b583c302da0f542eb8efa845b015c1168044a16b0c2c6ad40fb81f6020a612c66b184a326a859c1bb0db942c63f288730d4942be53f879f0d421a7427a828f08a22df2856c52d0ad142ae24090a99d2619f2853c97d12f2252c4bd8bc912bd42964bc81e91295235e46b8948a14706b41c950a18a2214240bb815ca13f018c294509d92fa172c4bc509b817a057282ac0570d664154357509986ce3a5a84bc057002a00da84ad049127d424e2c385990b2a255a848d08f0a2214240bb843b0a51423e22c843108fd42361b085110a1205dc21e8528a11706d46974a9d83862a745c35089841a0bea843c1c5038e05e40218136a03b05fc1b14fe3858612047f186490fca420c1ea83d30ef21f7c1b3836f06e2395c380807b01e228bc368876103c6407416e5085860e083a841c4810de219241ea83d317f23322840c86516223b027b6c38f1ed92b562ac8ad4a0ff0b0c07680cf0386287c5d8811ea0f7015c00a883aa0eb10242058439079541ce5e18944a0ab06b4522503583d22a3a7aac99713363d544a74fef8542393a7efc10d09a53f0e55a89389c9f015c7274fb780ae156c00a902d007200dc1814019803225527d1c2db1f453ea6109807097bb0b0c5ee452580ae05cc03445218a4201942924dbd891236f27d1c01d1fdd2b6e3398ada915f007c45749fb803e27ea7b0c0331ec10966337825880e31a4c0384e0f8062383a710c8ad1c41361618a8d849c7f168c71f43498cde0d226b6c6751ad9214e2cc88529b4b0ed46d24ee98b323ba2795c6711e553cde0198f36964719cc5914d0d8ce634327a0c3b11e8139f60c88e7c9f270a641274f39817a3ce27abc057002a209a011c0bd00453cee06b80be9633015c58c4ea39322272c38a899e9d170ac45868797142539d639587da9ce340644394d55869e31925d3c1bb174d34ce58a8b6a99b70e2417d4cd58cd62cc264ec8671955325e33783471ff9323e1b98a4716ad321629d8b2698d70d3c6474c25984a2182634cc1d0172292262ec4eb18ab0c2c3324c27861632ba42dcfd110b53066589840487a30f442c34c1189d212ba604cb0b0af52fd6585857c9793172c7ab4b978b9632aa5cac34f20e92e367ef856c97070e9c1d682810565)) (q (ReplayFast.packedGroup 6 0xe340e283890716441428a84a907ee0d941dd83e107f60fcc90e8d390b6208ac09d8d5d1fce005483d81c3235e20e290ec389071a0e2c1b285931a7216c412582111aba005484b907b0266487441c4d5d8aaa183c6ae521d8622193c11888471dca2c2c19b815b103e31b400b4d398b5a092c30285c7083a00547ab8801205a34e441c521b8aa2134290acb7505e9484e1978510a41f06b484b520b82c6436a902c44b107d47e65bf8946a3d7058c4c151d393262a744a351d1932212044cf51cd92e601c44c94f9d92fe0d1c4c7897f1286033c1628f9ca38b0a8c3574f8f92e646cc66842f785ea0bdc28091fb03622dd428a83bb0b263e3c1cc8515036215549094f8f836216a47c78398a35b429453c4f8f83621554902839285ef47e417a83e107760fdc1fd83f316ea12a428a920b238a0e5490782f7073247ec04291d324350bde17b82a307310bde1b285931aba487458c829523f6021428285b1017e0bdc11881d9235a472c8f58f8ea38b14542d491d080ff058c8e291cd12ea257c49a88450a6e01fa8e8d20f23a1482e17a8b7509520fcc1fd83f723f20f841dd920b242948766ae907b002a436c41c9217903e005c33789dca42b14542c99215242e16bc90e82a30d520e4c8518663034604cc186521d8a2e1abc32c921d241f06b4907521f93020cf48b1521d838a0e4c09d91fb010a044c90dc505017d485e28a83650d8e1abc15183932146068c09992171302271c4a2833d1f49485e90b893512fe48661a78fa4a42f19bc1a08681158a464290ac59307220e3c90a860f242548566ae9213a0f6005486d8017103e48463378c4aa4170bd41f9843d07c218141e584a90a2a44146ae86051486481490583932146483e0d4920d817e020a905c60505360a548ee863c93ef26044b789bd138e27dc4ad5209994a25fa903cca512f148161c8838f240741ec00a90db1d7220e2563c341158d47e617a843d07c246c40d885010a9e47ec84b8a59079547461cc86c122cb0a8c8b2519fa13614428b1c98112de26f44e1885912b53e3e4d989c71896270275bc80d14422a5c426864d131e2f844ce4d39913e3b8a17aceb71a721a3c1ac835b06560bd40344d399f1e433c75b8d3922c647dc1b28593103e021c41b883b233e16a400b88111ead467e41b883b0cd614ac9014f8fa19e3adc69c916323ee0eec1c486ab0aaa40b47ab8689103e41ec7c788390b5216bc00b8bc910013e3e83d8f8f103d458e69c9163219e3adc046838b070a02141fb83e1222612bc8778a590ac93d368cf89c49a73458c8678eb70776288c2858085103e021c195868f20f634e441b8f571022005c2d48f8f107134e675b8a23010a021c867850b06561a3c83d803b006e0fdc26b91450496018c01a850906ca0eec2c983890b7e1abc7a6880f14421b94426864f10722d6c2d78659002e20040e287dd1a713d362c98f4d0afe172c0ec9147002d458e75b836506c22c04284808523861ab48b191d10a56164c043883b0cd647e4900c5a90c25470e2e3832f0a1d2bae32a8aeb1bd535866b080149d6f470c8678eb724021a248ff86ab0731480675b90cf24020e62901cbe91071480675b90cf13da41ec8678eb713da005440f90db07763e3c41c85a90b5e005c45d88009f1f00542c98a790c9a211c585857b0b96005c2d68f8ea3ff142c8dd83f7095d3ade8e190cf077602348fd841b010a0fdc1f084af237602e42858a591d6e15928fec983137e27144e882c51e3547be4d989c923ab271c8ea89ba9d6f444c14a829b06ca164c1c786ab0d1247bc0ec81ef0b5e3adc4d9857f1616464275bca790c9a25e475b89b4a3870d848e191fb114e142423583cb00ce4362453c361114e143a8fdc2a31afe43628fcc83917d220da8fbc01508c62c028fac64f139145de1629176a38b260c4b882cb23893ea64bf89c91f5225628f9c97b0be225f2777c9631dde253a8f8c97f058a0c8a8f7c0d906be09e40344ea79d4e22328f6d1b312ea2fb449a4121858a04828f5ca65239147a609982f70275479e5348898a3cb02341c951e38a9e478600a8d72a3bf02f408851dd8c6a16b40f7835f04f1476e00a8016914f005445383caa37702ec8dd51d98af63c1c51091b310d2027a8ebc4d50ac9475640889c0a3a70bdc3618662a3a31a3c195850ea39f3cbc4ae51cd82c6193c4bf51cb91de19cc4c051c98d421a7c8ce85f12341471e4bf8973154a24d28e2c95d137e27247718970a38706c40d4850ca38346f48dfc163130146f60b1898312f225ec408897ca37705cc0ae4727858a1c9a8b8d17112a92206440864c81bf04dc09c817901bd46e64bd8ce9127d46de4be8bc3128146d64c68481133546ce4ba848112e546c61fb83e109a146be1a78ce2a35b272453c89b6a35326ec4aa91a9135d46ae4e4895d136e46a60f48a7899070af464151a7936a26f44ad896f21db0b0c87651a5939614dc4cf51a38a6e265a8d0c5371331467e4ae89b7137e2f244b8519d938a14dc4cd519b93422f844c951998a6e26728cbc6c50d11465689786e5101d464e1618ee2a3231df4423864d12da250c568899ca31f0d6c034518d8be2209a8c5c9e305d90be683d82f9103d46260d681a70671461e28b8c1ca30b165c43785889be7172c5ea4a5d83fa2134514858908aa21144fa86451be6) (ReplayFast.packedGroup 6 0x25cc9358974a42349a44c4899124222632934d269136a256c4cf81e924d7120446352698cde2d6443387d517c2265c625899aa4cf2534932c5cb16c92a1e4ad81e9150e2192931c30905f92d264bf8ca51692334a930c5f119a5497e477868106823ecc4c1525d99c23e3a92dc1fd19dd49664c8844b133d495e727909706014956038897ca4a702f401b4da39b46260a928c36d12f5493e0d7924ea33346644e4524f834e1432737ce6f132549360c28068a497334c8eb869ea493036c25752478a6e25d291dc42f13bd48e64cc8bed127d48de3738938a45f189412f8620a45724dc6fd894ca44b02044aa4287864a0a1c19151ed8cde48ba8a5c31d13bd3bbe4ba896306ce3bba84dc36712d51f761b3896085ef0ac44a94223859625b203ec22320020bdc34486c50446400403e8b1706c20fdc6f385570fb93c6e0788f60999f12041658cce80fb088c80082f70456164c2d883f707f60f8403e868f1bce1a248ff833b01821b142a8824f0fc2307c453897f12da20e4889836705be2c348c848a79e361952127c0b9006d01f680083bb07960d8403285090a1e3d9c84d852b049e04f42aa8551114e18442e3922b0d1e08f419d81c5026601f44bf899d131e25b44a1848106ce2bea03ec64d109e214437287ff108a2d3c4238789161601f48f682cb06ce0c7a03ec96b12d2259c499807d221123de4c4914b1321088e17b83bb0b2648e411188f70aa647bc912852b0c9a211c4228b0b158a29fc8f48e69213a326a47bc2f704460eec2c9924705ee48e411188f723dd31b663685f112d62c8c4be4c6d92f62c8c4b448f78a9e0be41fb83e1049e14ac1dd8593245a12bc88285011afe17bc32788f7108e2c2c8f448f7a39631fa127cb7507960d8403280670a1e2c5c84d84d511ee15942e3808d049d088e17b83bb0b26088c91d429d94ee35aa111c2f70b2608ac91c83e107e6357414e85570776088c882850114da31b483d4a6d8c2235fa111c59305ee48dc1fb83e107e6357491c855704560a741e483bb095e0304924806914da08ac1dd8b0b161a35ac30882b504920a94111820d04f2307c19d82de9ad700546b5524981b219344238b0b010a35ae83d8f57103e005c2e59108853b155c5ba83cb06c201942878d6b157618442e386c7053948e617b923907c20fdc1dd859309a2491e8f78c6d244b26044e1899f137a272c33985f1244949160e28f68a4871f7425752418112184a636c64d108e2c2c5628c6ca47f1a0c340866f213931b691e8ca518da25e291ecca512f948ee4bf89b3138e48444e0523985ee08ac898523785ee16c28efd1df242948d64ed809ea3bf083417d8303060a477a919c967102225aa8a5c98d1022262a17bc5ad07c20fdc11582f720022f2c1dd8593167618a48a58de71ece1f7420e922d0aca23cc04481af01ae083c18191ab00ff058c03f91d786e6257a8a5d00107960d8403280670a12143c58b914b1ad602f404691d6a463365c190522f868e0c92916c4d5017235ca17bc5ad05ed48a60ab8082a35b2054816517986060bec8bc803685ef0bdc8d652258a6e31fa8d6c3bb0b26058c4bf91ad12f145368a6907aa43313548eec10b006d3d9e28492190a1d0bde17b83e107e63574115860516ea44142d68f6713ee47742ab85011afe45328eec22b200d453600a880121b620e47cec81f0682295a7b3c605200e155c2808d7f2429235e5de88d68fbb142c8ff80bb01050bde11590070aae181435885ad244a0fdc4fb83e124360fec2c9922d1ece0c3c3ee91dd07760d842e3850f047a04f47ce8651108e213c3c48b0505ee19bc4ba895f126a45344b942f7983e0bdc91491aca45b01941e584af01b2307c41388010fe620e441e83671dc5489611590070aae181435883f70b5a27b4912922b23bb0f2425780692376143c2e291dca4570d8445385c70a1e0a6484d8302a44b01941e584af01b603641899224a4530c941938341244f0d9c4b75225806e0bf2910c37912c148760f48948a43306ac8dd4c2d87a61302352cc2d0d49485600a80371c9e0c0a900c8cb1ae546be1b68978a32b0db44c050018a2a2dd255dc01502b927de4c0896f06ce27da17bc97913660b141a0864d15760c9217ac52b0a2108ae17a843d045616a417b83650776164c1f083cb0a2e12a428a910507f60fcc2d7824b2002465420e85010a0a44fc19b833b235e47561c3838505f345847ab801505f146be8d38f4d0cd632248e451958b8e0a8c900846b20d32cdc043500186ca0e2c1c68d5d038a005484b907b1002005c40f8f690b9615ec8ca8fe69d530a6c14a827884570bd490a822b200216b425483f705ee0eec2c983e107f614548829069235e48841b282a31afe021428280bf01c63aa48fa864f23a93aa64238845161629fc4fa91e9239219143358ea8a3d326dc4e28c6d139546be882921d054635fc28084d0a0d3145428b8365070e0e148d781c523d2486483491d5a3aa26ca834c64d108a29fc8e4866b133e41a44a252199392272c90c8946a44719ac4ee50018b620bd41f983fb0456485488285150952145c1fb82f70d8245948009221873606b40ac920ca0030e1c0e291e90626092c80082ff2307425c8c1841d0b8d48768d7839b035a06c426b51af870e478c2684d39933e25bc568894484570bd490a82f70a2e))) (q (q (ReplayFast.packedGroup 6 0x2144372884716164b1a92cc99107864962973c24b00d14b962e4857ca5c7211c5628d4ca5c32b1496fc5d519354b6e01980310b194b4629592d125b64b760b18978a5b74b64125835906ae207a96cca0922894b5e2fe92d586ea1a7a969c41b08854b464da92cf8b264b363268af9187d44363d9910c9893164c1dd8c4900f94b2e5008477038215ba820cd4d20814b2629e853b0a6e097c34f85fd0e021ecc8868e83258f1c14429425f8a7a14ec34d83751d8e4b0c380885303ce097c13286ed0442284c01f52c5908a27d44268a2903fa163417983cd01c6135a961c53d1d05443600781f707ae16327e9c3c30baa15ea7b9c1c10ae539b622984b9076e0f5a40ec5db103a208437c80d11cda2a4c1704f1783d2193c4238b0b0afe0f047d8842d109a28a456788bf10a21b944228a7f161a3c5c2fd8fd306ee1c147b985db0c8a20846f486f89fa71bf440e85db009e442c16488aa9ee71c142ed881d10421bf437c90231fa53c5e0f4864f108e2c2c2bf83c1109a28a456788bf161a3ec47638f730c8a37fc8868f1705c13dce327884d14523b1c2c38589108a29fc4238c7f0d3e114c0cd8f371c1e39fc7b952c181a20d3417252bf896613a45774e2b8bf638aa95ec4db09a128c64e88a3117254aee6698972a5730b2c0908bbd032202b44f152b781ce3d8295acac52412271a959c0fd006d4ac626c83eb09a54abe5768ecca55b0d1c1628320a5570d3c45352a982c625ea953cce50c9d4a9652682dea5474a8486f866b137a25bc2f890e6a5431a8434e90f70be249da900d20113914a7e882850a981b0e341c4838b002a30328fbd1f7144530361b2838b071a40b46068f56a53b155485e529b8666140c8035299849e12c294bc15b14463d641998511220a060c21a8528a51f005441c528b9eb2441292ec1db058e07dc381509f80ce427a902c6d10eb9464e4de895b138e464c4b7505b84e60d8a606c83923262002394c98b089626621e5c9bb12b24a3c4d941f19376256439489b280fb07c421e807d07952d261b68da2950f497492c43f3969227221f0c839240a456a115c94d03fa258203ec07d150e303494581f107c201f411586b30cb2401c28a910507e616bc7ac815902b6416c6ae9257100241ec7ab8017103e2f2441e407d80fa07c494c822b252d4a662d48c0ca44f489c4c04c0da53207c4945822b181a1454898529983e208ac606807d252f14548828f5902b649e294ac03b006e135a606c1f104560eec2c9807d0b5a44146068f58a527255c4e189b11d8625f2948c1bb13bd4a3e876896ca51b3d3c4335259a4b2271a945c1f1045601f42818339049644145ba4bdd931a266c4b58bdd12814a2618982fca50b0d9c4bc528383d22532900c37312d935ae5ab8966967f0834152461388ba11ac31e43f78d7a31ea0f8c61300fa08ac0f88a230a124a0c1fb85bf0d6d0fde2d4927883e307c4309807d07ee0d6c1ac868900d21ae432b8433160223ca1fbc07d1ad607c419d86130776164c9008551250e005c41d889f167e207c2e5857b101e1de41fb85af095e200406081e905c5480603e9289045633ec03e41f180fa08ac34781f11aa645120f8cd6b045601f43099285250e209c00b8039006e021401a883b103e0cc418181f10496170441e86b1179219649008800a50b35ac115807d250a4a265809278a50b141c1994d6b8b52184e03e822b07764a14944928b19f62c042878b17107202144138017010e0cb44e885c7108e184c58586a70d1235aa945d289045601f494283bb0b2633ec3478b0105394a262d69289045601f49428593067633ec5808839007200dc400881f060607a4682883c99f7141c67d52898b5a01f411583bb0b260ccc606c15b1819400641c8827002e20dc41d85f120014a1e2ab815b202647da942c07d077614242859283083a4a142d68a2324f2056482d88391eae005c6b58a3313a14a1603e83bb0b26288c606c839103e209c6068800a50701f48a2928186b21a3a794c9df091a3ca293fc9b712ba43b44b8527d83d2256a5b8cb71113943de87b896aa4ef0dcc4b452438e56203a479cd7311e5480615f8230967f20fc40f8017107621042e58b3f17c10a7641c8085010e020c14e50018cd631fa03ec22b077601f4543927720021a2434786570cb233fc1e58de70b5e3d9c92184632402058c93dc979129625ec876895ea40348042b281af20c149de03e85a924ed15860468560a4f30214043808305f149de03e85af150e470293ac9bd136a270c4ad896f24e717c440a526d902225e2908c24f20c141de932895c9e4721d45a34b5f8efe1b945de896b1d822522543ca8700fa1ae46ec8b750d112a1e03e83bb0b2616bc5af8981150e26d25afc07d0b5e08ac90885a906be0eec5af91051e4649b44bc90a512f625f484e907715bd49b61af866f16b2219c3b9927124da26c44328956a4e326bc4328954a4db164c9388a6d0582083c0f7827905f6170432c86b09e4707bc9364b5f8b5e0fdc2d483bb095e03047b38f2312f242944bd897d15be0d3c5af4f239e4626e44d788bb12a93c8e93989b112ae07a47918864a4e7164c93885bf0d62093c32c9060a4e319bc625926f92a63d4c4b3526d8a021adc30885c3058209e2934c36712d1484603e83bb0b260f841fb85a90b5e486c9088979214a) (ReplayFast.packedGroup 6 0x164c03f825f8c9e211c5628fb3136901fe0b58a770b26097c28a85df00fa1a3c2558e4d096613a4577817f06263eac2858f7500d202e42b2856106b2433c107830100fd097e0b58a770c2a164c12f85250b922b1c7d789549b133ec44a5452584be05ac2c9807d1b1225544de866b02c625ec0f4864f108e21145628b0d14fe1a841b28525069e3e341724d8982d6097c53b8615158f164c5634b13807e0882563cac7259a256a563cac7092a058c32a8c7f108e2134422884f10a217ec2fe8b0b159e28a453f87ff0dca17a46c792db0d420d945868b0b06ee277c37e870f0fd21f14589898124fa3ec47699303085a0b2442985db0676013c156805d1426034a589cb0b25c23ba49654ac78c8a19ac45c892912b649f49814821982a2512292d1050d02092c19d833084bf05ac53b852b1042468426d825f0bc6441494f8525095d097e0b58a77104226f4335825f158e25ea12fc16b14ee20844de85930c9a211c56292f9108a29fc57c866b115a23a448e825f06ea3fdc9764a778bc2106c23e83c90a26110a410c16b0a56164c41085e3220a4a7c2928a77189212ca410c16b0b262084335869512b63cbc42683e714522c4a410c59325fa164c53285930c9a208457c8c3f237d304e04a8097075520864268acf0b26363c2c9884d14524bac96d8847161617a45628af902d6097c34d8587079a0f9c77492e125d90f9e29592bd2349097e0b5852b0d3e17bc12f8a23187e20ea12fc52b0d82441412f833b04de1a0431e91a507ce4af212fd10504964bdc2e3416b8c2a164c0b5825f123a23a44568955135e262c41086790bbe01f4968864d108e21145448b0d14fe304c35086431b3607a47d891a9155e0f04132881c98270d940b1918f12f5208645688e9123a18542c989bd0cd62084210864d108e21144278af9193e2b1453f87ff19361a743508e5b182520864de85931041304e2eb828f20d920863358f2f1b12211c422897b158a29fc35083651826214a12fc16b0c2a164c12f85df00fa4b4441088a912322624326884514fe3c5c321867312f24b24483d127120d4b26326884f0ffe21345148847151233442b48429260241f278bc6a106ca463c8d748218c2a164c78b894d0c9a211c422884f16162a2453f87ff2592190c3228d9b10414b9e00a88009043193442787ff108e2c345858901119a224433c86151ca2442c37c88210bb644242be83bd13f54b2648088cd0d3a2c9c2fe92c89e2f177c03e86790c2a164c97386451e2e243444e928326073ec4797884716162c3416e8dff1da60d342168e28a60317ec97fc4490b0d41f6504849b0ada15a4128907ca5cf4b4478b92e6a5ef141419b52e79e5e3624422897314fe1a841b2918e9e2f3cbc423884d109e2c2c51487ff0bd24b6c6cf8f16a5a3177c20d847d0a32110a964c56d0ad2408c37e87c508ee0f0c215857a9e2f19e430a8f16a58b106c23e8442a31f214c89e918e84bf05ac30a859304be22a448c88e5136a19ac3268847108a213c57c8c9f158a29fc3ff8c9b0d021a74593856904ca17f4215906c84bf05ac12f895b0b26240446688910cd6193c63f8847108a17ec2fe8ac514fe4be40ee86a0976f29745db50418f8a11da12fc16b0c2a164c7978847109a21144278b0b158a28a453f87ff0bd24b6c9758d9f04be264433592f925c22c9c350837713be1bf43e292ca84bf3cbc4268a2925b6211c58585e90c2a097c3358f1684bf3cbc30a884d14524b6c4238b0b0bd2097c7748f1690a70ccc198815325cd097e4268a2925d64b6c4238b0b0bd2211453f8b270d423c5c0eecac525c241020b5c6150b2614ac968816b04be25544c5864d109a21144288acf14fe1b94962897b0ce614f445688e9123a14ac4298cd303ba2df40f38d08a58b4b64125835906ae209a429c365259249420eec53d16fa1a7c1548d09051a3f7477881dd043e00fc37486eb1c6224bc500425f8a56097c42980711295214e96c824b06b20d5c400425f8b26193c2c9825f121a19e4295861525ee4b1c9628852a5ef0d941b68973259344f496c52c58a6e2614295910d25ee24dc27192c4a21b213c3ff88471616070c493857308524422429c53d109a28a497592db0a76277c3f487a9108e2c2c2f488510dca176c50091090afa07041e283af0b0e163434d82150755097e42787ff25e2164c88688471616214c4268a2925b617a442886e5159e2a2412f8704a21b164c886416ba5a218542c992c9123a23a44568955131626f4335864d108e2134422884f15122b145678a7f0ffe326c29d853d0d0217542eb816b25fe34246b482810516086a97fc1dd0af21284668816d176905ae474891d0dfa05ac71052c9a5a2164c96492fd91222334480895b0c9a4bee423884d108a2b149708a2914fe326c56e85d725d94be62eb83511a7d4b262c9864d25924b4297bc52b12c224dc29b8e67130905ae3e2816b25eb11dc2b952f389a64bbe0859294a21b213451492eb25b6211c58585e9151214dc29d853d2586443438052c98b26213451492eb25b6211c58585e910a21b944228a7f159e2a249778929132214ec964825f0d2a4b1c76392c2a5df213c3ff92ef25e3026404a8572a5df211c5858ee925c2164c4268a2925d64b6c2f48ac525db19ac29d853d13be353450052eb83f64ba62fe8588a58f)) (q (ReplayFast.packedGroup 6 0xc143278847109a21145858a2914fe21bc66984e312be25d429b90e69be72474474898b24a225ec33982c50c9e229c423884501a22c343c48a7f19a61a845718a529ad330643d781dd00fe164c327884716163124362868913de281c0bf84b3031d326e20d912698331ebc0ee807f15071b143464a6583b22f520c7c18f067a25f2481c5f10b26211c4268b0b19ae28a4310846f10df164c2f88c4918311ebe0ee807f0b62164c28a8a0904a2240c541833b06b209bc0c7886f060a193c60f8847109a21145448b0d19ae28a453f8a6719361eba437c043046229940c78c9b10de334c4bd486f83e621bc58f4c9b831e17c42fc85f7123a23a4456898b12f6193c33982c51e120df44238e390fca07347fd418f924222c4476898d12fa1934339836d058a211c42288511c721f9453f86e503c639fc0c792bc950701fc0ee86c50a36004a3d7cf0519a623544bd897312be16241b98d2521ce08143d74a6ba3421a8a481c07f03ba1b14504851b04e6004a3d7cb0925850bc67f983d313c60bc21f3c5cb0c9a27746f988470c862a24562849b05b61a0a0eec1dd00fe097e4e289b71396172c4df91ef1f2a2742113cbed12e1077603f91ef0b26077412f89b1135e26d42f8866b18fe17c44da88e5123222a43268847109a21145628cd714fe089c6b4837525da174464d425f8b26097c4dc89bd0c9a172c481425f8b264b3c4e188b911ea24a42f889d1108e2134422884f16162c3466b8a2914fe1ffc722884323560f3412f864522160f9c351836506ee0dd43d787531fee1bf47288b8e8f5f136c7c68d7284bf0f9c34e41dd80fe47bc2c9825f00fe47bc8d48593103a07744e1864d0be2211c426884516162a245868cd7145229fc8d587af0d3a14ac54147af83ba270c42185f11c8a461449488f51172190c3228de922162e3c3d791a50ea61a8c7fb8bcf06ea1bf23d7c1f30be212dc3d792a30d460d9453590008f5f17c4722853b0a7a1eba541c9c315060d9494b9278a35326e44d7922313791ebe24d8cd107820f5c3d887b50f5e1b6c15582010c462ea42e780c7171d0776408866b124222c4476864d108e211497d8a7f164e2c2c2f48ac50d3a1a842f885fd1242270c8d481dca357270c93089809dc324d49308940966f24d46528944903b263440889908ea7266c408899e80ff16b403f89c9166e1d4c29589b70b26193c423884f16161ffc624881d0a2a12ac2748ee0903b01fc8f5807f13921d4c4ae85930c9e264c4db89bf108e2c2c6248b0d0cf223e445e892d0c2a46ac0f48fb1085a0f04986881d06ca4b1a986d2d1231d473e05580d28ea716b403f895d139626dc4e48753239e219c4238b0d069e07a4985c2dd261319145ac4a1194221b2a59bc07f261a4c2c59b807f06b22824984530ba61601fc98652f5971e280437e87c703764bd2986c5ad23d54c2e59b807f26124c169828a08966f01fc4db875310ce2cdc4e489cb06761a0432285930c9e211c58682dd03d216b44ae4b3780fe1d4c4338b36a613288c41b4b37939627242c98ca5166e260a3a9c07f0ea6272259bc61526164c2441b841d166d4c2e0ac930b25924a7a985c9cb11f222f449689930c9a40144235309a2c220dc983c24d06ad4c161258357106d4c0e2bf8a8518c94c0614d8332848f091c19852fd8a2a2cea97ccd570c1235fa71ccb0b161a38e43f252f79412140c9654691a24e1a42965c3592593092c19b488185b2220295ec33d0749484e09e8120a353175c5ea82611a7d1d4e2c98752a2970834727506d83c60a1a719d0230ad90a2e2c4828b0d3d2ed6250849901a22ed26acc9070a21320e3268847158a481a56dcca512f52a5665287f280ff16b403f430188360604034407f8602177c03f89c7060217244ac89b313762a5461e4ac79ca215a4500844907971f1c5634301860201f403f895913664b4464183cb0a2a1a3c259817f15b601a41ac897e879701fc1808c8312b226cc1e58adb12fd0f2e03f8301190601f496886151ab20f2c8c781b1070a4a3c20e8607220e470c1258a089ab301fc180807d25a2320c30a83cb2352463a1e5c9591366263c4dd8925116a25b490083cb03fa0b0c40a8ae5078617ec3be8783161a1ffc6ff8efa990714ac7d492d906b2092c1ab8838860301fc4ac89b303d20c0471989c700fa0d3c56d906d12fe452c9098561190615940d881591ab23d64882836302fe12ca641c6c1083a181c23d86130b8e099c6415213a3524a5c41c51a9870e0e14947841d0c0e484c2e3514b89b64bcc2a9854f251e1824126838519f6171a719c9c70a56466426d92f3069e41b2180c07f137638cc1804f8d82b64a5c56683391127154c1268014860301fc4c78959136607a44e389bb0c2a164c1a78adb02d641b44bf83011f1a20e48bc815b112538ce4c789c7136625642c983010a7614f40f4892511e222d41a78c3f22961e143b98e3305c9452e0f4866b187e1dcc61590390e720b9497583c1059203448a5506d92da31943b98c3e9fef17ec7d7c3d50b0d3e36335892511e222d41b286a110ea21cc43c8c2b158a1ffc9758d4d00aa28043e58ac7088a17ec40a896d1e2f0e1c1c2928e958f277c23b89db837615ba483c15b10710c062ea8a951fa505ae77489db25f101fe03f816b14ee0c0428a890725b9149688291448603) (ReplayFast.packedGroup 6 0x26044ad925914f6380456348d796b219bc8528b948cf7164c03f86910caa211c5628b0d222e21145a789f50c0a2a545358177030219ec81390071a3e14ac2ab85011db200542e38299017e45e407189f7183e395c46b89728cf719544238ac5152a0d9486880bf01c606b48c1838f13ee2edc5ac867b1ff529ae2c98655108e2b1458691170d2201fc30280691506106c3d790d90b8e2a1c7c9917913ee307c5db8b59240e15e433d82dc8d23164c32a8847158a2c3488b807d00fe29ac35d92d114121a42535c5930caa211c5628b0d222e01fc3028a6b1c9a054c565855522be01fc565928723520cec400881f2357227c42f51a980fe2b2c2aa8557250e1aac198824d20f6200440f81e9172929ae03f86051aca29ac94e915f981a1ac2535c07f0c0a457c20d85c714d64a6a8afc07f00d2054c56586ab10a52b2e03f90071596303288bc07f0c0a434c88b86bb253a1abc358855722be14045e5515fa3f6005486d880110ca207a88bc07f21a618140f7835f222e4a7435786b10aae3aa4781511780fe427c869835f03de451c12491170aaa155c8a65117a00e2a548658d60a1a701fc302824b0b8e1074606900199f6401a7fdc84513ea211c56286811e13191433782ef12bd3c0e00a8a949df721144fa82f29dc315443574bb78c9e21345148847158a2c2c4fb8adb240e19f42f491090cde4b6c48489731296257c1e08bb6970b2e140344ed9a25a267a54aca9510753a566cf8efa9cab1bd48088cc89c9b01f4302806908364b4c8e186330d6137ce1c68ddf802a20fa6b4c99f1d2e25d2608c0ff006d2a0e84f807f0a522a0c5c2c41b21a52a0e31985ad008a427c03e807f0c0a14a420d85c714d6401c68f8d6f09de1012535c6ab222e14423d7c55109c64a5407f92b084ff036c60841dd9452335c2fa858904fe188a05bc5f50c2e3a544ef407f816e01fc4e481dd0b621b144db89bf138a23e4496859313a2211c5858c490f5e17244f783fd21ba44240b0851b13060cf48fe80c110de12cc4c9486f819227ea3d7c9c5137e27444278b05108e2c3454489b711f222f410987af128e3a044c985150d111ebe3d789930a2a240a3d7c9b70d1227144df89d1108e2c345448b0b11f222f44968a0902960ef412889831c962e4c4fd81bd03c616f62e68bb4816f02dc03f81dd135e26c42f889b30d8a27444228a7f19a625e41fe814b232d15de5858a89161a30242be8b87141e27ec250c6471bd102de05b89bb00fe07742d882130f5d0ff64f7851b0503281c34641bd8afa27ec2bd418f82164ac428180be816f164c05b83fd127e193c4228a7f108e2c3403f89b903ba063c0de85c913de0584250898b0b7a164c327884d19ae188c4228a7f108e2c2c62485771c9a0a0453545bd83ba02dc03f818f0b260ff40de893f0c9e211c586884514fe26e42e484a1131627bc0b085f90aef164c327884f0ffe211c58588ad11d2437462481eb1c9a12cc8d08aef0a163dd42b281870dba15a2250c9b9115a23a448e80cf111e12842bb897a88032bbc25740b78b2601fc2d881dd031e172410984f113de05842008bc50be2211c4268b0b19ae28a42f4857d22123c1431186211cd64b6c4218b1f03c607ac13f847300aa1be437a83af0dba1eb43da874b0da214f41e283d7040e032405b440180fe07741fe818f0b9227bc2c981bd124222c44768651108e21344228bd5161628a453f8b4f03c63124884840109663934577817f233a266c2858f750a1e36847fb85650b7a3eb44be8673183247242468e54880310042bbca07150506f62f38a08831f164c03f85b1042607741fe818f0c9e211c5448b0d109e2c140de9196894319cc162837d1e062e747e58aa51876098420841bd927e22b4474891d0a2a28244c58251019e2e1444784a11cfe38c41e186eb0379100649088ed128226344be8651019e19cc16288470aee38e44538a89090e0d144fd84a0831f01fc0ee818f232d02f628592b1017a3b620c7c3fd03ba01fc2c9818f0c9a2144372884514fe211c28a86c502963b842008e7312e510065448b891ce625d20c7c1dd0a2a0ff403f85930d8a052c0c785f110de10041f5864d109a21145148a7f163e3b840f98d690a5639a434e89731b3b190c54e4d6983ba01fc3628a090b621a2c7ca831122be00dc958486f8b2601fc0ee85150d8a052c0c785f107fa146c070886f0a56140c34588f3067602fc0858c1f18fe19cc8e3486f90de0fbc268486f80fe164c0ee85150d8a052c0c7851910de193a0a5c519224e1a2a05bc3c3058612046b48b0b0afa07ac4fd86d901e202dc399871502962d4c0c988750d4535a63398c191bbd21be423884d161628a4421886f079a11fc22e84d09a3b056c0434c198ce63672532ce5113f5240e27484aa87fb077403f85b104260ff44dd87af93821ebc19d86c514ca281c4814a658be223c445a897f0ce60db41628cd310ea21cc3b98c2b0e721e2458f8843076e47c419080b503a20a1436b874b0ec2081c7588c649207449c28c86888f5f01fc0ee86c50f5e27bc28d868c8f5f1a2c0ee43fd83ba164c27887af18320cec6b48ffb0b9227bc503817f182237cc03f85b10b2629945e285f10086164c426890319ae28a41fe8623163e3c2468e4ffb80fe1b143d7868903b93e56139826f04613c262f880430b26)))) (q (q (q (ReplayFast.packedGroup 6 0x38264238b0d09e21a4c33c8fef10a21b944228b4f13ea2134514878916161abc35b83651c120e4c0c390cf14121a143438083014644c63228847161a299c5c981d910a21b946098251108e1e2454486450c864af419e82a7074e229c13c8169047a0c7c0a487310e661c4436c9117135e366c4c55117908a27d44268a29108e2a2432192db222e33441a183c30da6259c1018d80a22f262488680d29c130d9413d8e090a1604f486bc64514ce2e4c80a8c130c8a190c95e833d074e229c18f8169039a090c3b0875d0eb21be43a1876503da0acc2e6857b07860efc4c588d9130a2584530903c9c13282434286871c123aa218cca61063143469588d1f01c60d94177896117861ebc4994abb80fe04fc7cb83eb0b261adc1c7839120021adc1c8838f06ca21443728845169e21345148847161a190c33c869309e23fbc868850b13da35847ab8abb22b6207c00b87eb00561e4c41f8b93257a058453081e303d610bc1558410a1a31adc1c8838f06ca1abc4238b0d15121a14868801521a7456c5c983e1103e1fac01587931f0220fa868c8470f12191420e85110b8e04f411e833d063d4006958810b010e425a7f7cb0d15122c2c322864312f222644bd890912e619dc6cd910b1bd21b627cbc5150a1648a45434469a4521442232c46908c92dc61c891308417252c7cb895e827f3fbc1f5807f0b26082c4e188b911ea24a44de89b5130240044c8864d109a21144288cd714522d3c35785ef1c8a16242c3860f16e225bc1658d25040a29144cf848107aa0f4c5178e570a7204fc4ef4a45948a1aca800c20b13023fbc03f85931e1217bc3078b7112de19344de892911ea22e42c9884d108a28a44fa8587079a40044cf83d507a640f25b8c6b305462dc2800c4db24353c261f586cd00fd082e03f83eb1fde1acc3578a45054617bc1b285930c1e3e741c8864d108e21347848ac51452082c56d90010b1219bc2c3890912ea257c1ea8acb87a628ba522c2a315964ac45228465212d40f616590d6a00f068c0d681389e13211c4228ac513ea3c24800c67d0d020d0484e413f827e173c5ea825b0c453fee28581a725613e1600a8f85103d0c661e082cb1f022abc18c8cc89fdf0fac3634f9d802a3e4e90b90da9e5319bc8bb4e4d88821422371c6e3137535661c68bb7a52e020a563c973045636044b046ad868e436a2f5c66f255912b650485eb20790fae1f584ad00fe1ab44038ac70c5a31ea563c24d0c1a0e2c80085c69557201c1c588391b124a1a356c07f200e01fc25683eb07160e349478633883a35621f5c4ad00fe0fac3198cc5004e201a319c4ad00fe0fac35d8633100e1ab454ac29b220e140459d4633998a01fa314c2cb068e202a1f5c4ad12fe271c1a0866f137626cc47888b50c2a01fc2c983eb131e1a04433886110d61e143ea8b5318561ffc7e98629176e26745f0848117ae0f043e68a6101520b441658ba912da1f1c3198aaa8c53164c4e3898f12fe19bc1a0868110ce1e147e9886b0ffe30ac5a987d510c223c445a86150c522a5468f899d17c212045eb83c10f9a298405482d117521f1c555c477200e14ac2b44a958c5218b44e3897f0cde0d0434088670efe1aac2d6895924b625b41c8838f251e107486c909f0a111b8e92d896c8c670e441c7929d251d0fae256897f00fe18141f58aab0d6212b403f880713760e3c4b686330efa496c2d689588c6712b472643eb80fe12b41f588070b5a18b42ab807d06be07bc54a8ac687d701fc37184ad0c5a01fc95a877d0c6625fc4dd88390b5a25641f5925b12da0e44770c38f251d393675a89c69c030e248a48fee976f15445db4d898a064a2a174c58d05d21f326aec96f133e29ac4a24ca790ca25325dbcee125624a74803860d241d2e161c786b096e30e4483d4af3961a0b1419e842f0fca35e47944acb8aa206b49584a6b83862222256c07f095a18b45358c7b0c0a177c2e485930c9a211c56286af0aaa155c655907a94d712b403f86050c5a177c2e485930c9a211c562929d0d5e155c2d68acb013e29ac4fb4acb9b1225e2543d1ff0c6929ae7b6907a91af005486d8f9d100118d6543850a895b18d453592fd11ae01fc31a8a6b15962bcc2ab855500fa16b48a681ef06be02145b884ad17092dc61af86051d521ac2579c5150b5a2a52565c07f14d62aaa541c14915e60aca535c07f0d7629ac1af863500fa16b454185550aae07bc54a914d158f29dc0428ac700d212b60a880d9095a061427481c6958f09248a34a958aae1554882850114da4532541c63514d601f4541850b24522a1e8dd84b2950701fc8038635220a01fc35d8a6b06be16b40f791470492164c32a8847158a18cc54a83eb150600521f5c07d1aba10741f58511017612c2535c07f0d76235e2d6863500fe164c32a90d3108e44148a28b0d250e207c400883b069e46aa31ac5ad0c691a46652895e8cf7056c65383568c6b01fc2c98655108e2b1458691170c6a28245e546358b2619544238ac50d2201fc3028635253a1abc3588557152a00541c788d68c6b164c03f86910cf619544238ac5161a445c03e92c500d2181430a863514d62a52541c39111ad29ae0a889ed0a1e142c29585570aa21aac00a85c514d5235e46b89f694d709ec15281f30caa211c5628ed916e2213c3ff8d9f161a235c47a89bd136a) (ReplayFast.packedGroup 6 0x19f2704ce0913053c4e00a881e9e17183c86d4e09a4da25f269fc5a901692dc68d08ec896d330bc1794b5d9e16253a354c8671a7d069e9108972827f2da45eb40bd8a1243c428840b5834e02d409f80bd00fe1844307928f030e26ec4d983eb0b6225fc4e0892511e222d42c982c516e226745ae851514121aa44c782510902394c39d86490fca3c1c4188e090f4a1de45fc8813078625b47258a6121852d76308860f07c24a3a354c99d12fe0cf416289b3124a23c445a85930a2a263c704896d06ce1aa21f0d2290a15069e2e4807d016a04fc05e807f0c22183c94789bb07d616c44bf89c1058a2dc45ae8f130a16433c09e81a707c21f844c7896d1ca60d9c3c581209e2704fc05e807f0c22183c94780b516e226ec1f589c10b622d744ce897f067a0b144d985cf0bde164c27885151c12263c4b68e5309021f941b38e5d0f161e64409812106421ebc0688d2514a92d76308860f251e2d74285815710713c261558205074a1624525879496bb26744bf833d058a26cc2e685cf124a23c445a859309e214544c78e0912da0d9c3d790c916ba15e4155900317c1382628d86110c1e4a3c1c88e0896e304fc4bf8ffb2562040c28a810d1286263c4b68367178502d609f80bd00fe1844307928f137626cc1f5897f1382164c4e3866f0b96027c1a0886710c220b43c2878715be15ec5b880b49dc3126c50bc0d110dd1ebe07880c9142d02f603f87af0a12142c4f680bc8d5339740648f12817b04fc4bf807f07d63c24354896d06ce0b2c09e8f97131e26ec4d989c1124a23c445a859309e216e435b90cb10721a3c94780a302a20cec05e835d04f626741288ee11ca640063c583229dc30d9c1658ee11e27397486480d113f63ade75b81bc9dc317345aec3670596397486480d113f62e3c5ae87591d611aa63548ee096bb0cf41b382cb1d6e2f842bd87d10b9a27d43c38b8f177a3c4c18f47af9e1228242f3851b027e01fc7cb898f137626cc1f585b112fe249447888b50b261abc35b88390d0e0d94051900112da0b2c19e8bc312861ebc4ce848116ba397406881bd100a3adc3e689fb21912d764c7836512fe2f0c4a187af133a12044b682cb124a23c445a8b5d1fc61f943e685350efa1f4466490d187822f825aec64512da0d944c7897f124a23c445a8593067a2f0c4a187af133a43240ec85791d5244c45f090a324521f6c906877916b94326322864318ca49ac3ba876f078228a44fa8b4f219140064bf86a914e24a3c0e28bc3083a250c288830501fa46ec698478d859619bc1a0809f06ce1e32770cee10d6d02d647888b512da0b2c1b3832306421ce40e68eb1076602d49024e539ca62672416c2ab0bea20b27f7c97d17ca252a7c7c9730dce24d27c0c96b24b6255a73cc27306b92ed64c686e712812e2e4af897514d624d255dc08b23c929c61c786b68d530e4435b413f87d604fc2d8420b92f625f44a582b10415170e0538a54827f2aec09f8b8a87c34afc255431988e6114c2b4413f827e2824128851b0a2a01fc55d86110c1e17bc1f582130cf21a4c2c984f107c22914009864d0676211c4288b0d0f121b942e18c1f0d520c64868832306420b7445381cd014e059452ac3a5074e09f40c48a708e5329540a443198c9a211c5868a6709e20c640c3864d108e2c345338643109a28a466b8a8917262ed439487dd21360d9c6688f0512ce23447c089628e53229c32688510dca21145a789f5109a28a44238789161a2c2c1d3872921ad0c663268845169e27d44268a29108e2a2418c472982d21ca25dacd7903c616244d746a99fde3e822e1c64d108e2c3454486b30722005486990da87c304fc50485e704a2145403f8abb0c22183c1f585930d0e0f843548c1f0c9e211c4288b0d0f121b942e18bb521a23dea5dac5930c9e213c582884513ea211c5868a8904264ac407190970206299c5de896712c2234474089328b87307c3278847161a299c4268a2919ae2a242f7897911aa25ec4be890912e6257c71c8e45141e37a469289fb17690f8609f86871412179c28a807f157619e4349859309e21914326884715123fbc35485c30fba0dac50783e08b8719344238b0d10a21b943c485c28d5304fc03f86a90a3638222e1d2bd067a2e4c15381d904f208f42e18e79063d38262df919f0fc12fde85c90968e8725845c389328e5319344238b0d14ce2e4c32688510dca405460988a7014e052439887330e221d0c36c81ed222e23a44c5886f0e512aee03f813f17ee2144372884513ea211c3c48b0d15763e5c7048c1f1f1e3e8486890012426142a800ca090bce4002868cfa10fba0d9c6e78962a1770d9c81650018d5e1adc34383651ef53e864b98dcf12e93e3e60f92b11a3e434407183651742257a704c07f027e2fdc42886e5108e1e2455d8f970b261abc35b8365071e0e448008e090a1627b409e812121b538261b28789161a2824342868704a238247bdc2c517260cf495e81d906420a9c85d4e09951225e444c88d5121225cc7c791b31b36283c5b18fa11ef52aee1098abb1c1144c675483929c1321144fa88470c8a01fc09f8f970cf21a4c2c984f11fde434470450d78c8a0cf495e90d704fa0c7a1f0c645108e2c34321913117261f741b38de919a2259c468890513f50c6632180151eae456c816881f0fd600ac41f831907c1)) (q (ReplayFast.packedGroup 6 0x2d2c3c287730e721ffc372893715be122c2468bcd173a070c0f581e3175210bc36e8ed50ae12dc65a58fc28e532d6c3949223216e390c5b850b7a16e26044c889cb232a488403850b780e20c1c1858c1f208a370c40890b6a4471ca436180b50cc147fe60f8941247a0d1c0678e48903b20744c44e43937a26fc9288adb1c8623bc5628e8f09ca307c8ff522197860c2c4a252178e7230fa12ac255187d47fe73b8968a16f471c4c94e3d890230667348c1910e5333e7498b588e531ca405a89bd15b6219c3ea8b7113164aa484a887189ca3152171c2c516b20d0485488670f0a1dcc2c0849705c51ca643880b5199e199426980e30e51333e2708870897312e444c890912ea260c4c091b312f214dc85b91cb16b21a7402688670bfa0ddc3ea8b531e7e283c654cf61098121c630a91ff097202d490b88710cca0c1c0b191eb1c7a25d2438c4b9195212e46678870a42f18548ff84b9016a485c44c890912ea260c4c089790a6e42dc8e583a9168d485e90b830b02c5485e05a8664a3ff12e427691ff12ea38f44c151ff897247fc4e5920f928e48161628ab4a3ff472c1628fc323c9471e55a89468e5313c48e38729130626048e58b59069e219c3ea8773209224d4747830b183e429416e4729a38e058c18583070e52272c4b88da311de2fba8e3c973239a0c2c8e344b9897225ca8fecb25209147964cf91a5180225127e1cb5910ce1ce42408fc29c8725ec4de89bf24a224fc7218adaa0e72f0c4a34729a3960db4839836d183e497c1a0886710c21dcc39c8a7f0f0e121c1be869f06420c8c52885fd1d62392c39451c79322264c49b925f1fa239ca8b4c16323d645264ba89731c7b247c49a4871939625c473788ef10e1333e71e896f133e469466789449c7b0db47648ca50a6e21b471e8938897326444c984b9130932a644c8909195225d25b8c97b137a2dc44df4ca9930626044bc895f216e3352438cca505963a4a25cc5371d9102d605a84b910e2376428a8657095e142c255817313de01f2526c975130a2f0c49c4871816a16bc4384a458dca33a2438c4b9016a32a435c91690d6630a41518393035221c435c8c290d1216d42864871816a12e465486b9229245a46148a451f021acc1518393030e307c1b285ef0b26146c504801304a20cec526894b214a21c2526cf81183e29348b8d1711e132c449384a4da38222444668901129a254c5ae8949129e1ebc7848e5d01a2471c0f18d25149a31928e3cf61212630e44098535151239ea8e0c8590562259c8d8c1e922853e064ab897d137226c455c8f80a2d332a425c80b518521ae46da86d69ff725f419e82c51ff5457e8db898c8daf1acc1c882a306ca1b5c30780151fce2f0c41f514989723314654513182164182654c0b50b5e32a2822c98d21ee46da654c0b5195216a496e91eb1fdf058c4a5895f25523d269399116995302d42d78ca89b8725e44db89891b8624f2654cca905ce02d425c859322be3c2e96e92a91a7f18548e6816323d622644848975236623544a590a50be214dc1588c3907a60f5469f8f0b06761a3c2e48fef1e9230f2785c2b10a6e17c49358fe907863c2c40591430b9e4112785c64505920b1c34e86d110ea1bd42e78f449a7f14dc504926b18023fa412883c30dea1bb438d803f04421d3c3a68a8914fe2d3c5078bcf01ea1c52654c0b50b5e02d42d49116968b371c24c48718562450a25cc4b9137a25ec05a8ca510ce1dcc2d7927090af215c57246d78d661abc7b683911e1512e605a91490972137452491b1253112e605a8d3f0b5e470425c8981136a256c93e921f058a26d44e1859310ca0ac419e91430eea2c341b28acf0f2e409c35986b70436284c32c861103e625148b4907a897334fc05a85af229212e44d88f9712f20d1c16285af12a6139c173920710ce21b415887730dca0b7c1d68a13018206d449e887109620fec09d44b99a7e02d42d7914909ce44c42e584b9183e429c337809f0682219c3c28c49096203047fe44b9816a34fc8a485af2262172c2c984b912960d3c7a7880b10ce32a225cc0b505ce172c2d784950b2619bc04f8f5510ce21a43c28c2b03ba2d1456f857b25b60b1461e81e30e72122c24686d700221d2c3d68207078a163421484b910b946ae25d8738a3530d9c95c517783c629528a4cd3f016a45dc8a485af2562038c90f919fa33e307c85391310b96027c43387850efe30f45de8948a29345dc60f8d3f016a16bc8a48981136a256c4b781fd1572407a8a4c0b50b5e45248cfcf971361452605a85af214e460c2e591490c5325cc4a6862912c145de05a8d3f22ee3bfa8c1c97d236a255c3378da8a2ef02d48afd2b109c24bba77fc5930b5e45344c088f51252270c4da899112b6267c93e8481058a2194158833d0eea1dbc5869143159e28a45a7879706d60da41108a6114263bfa8a6d14d131225e44cb92070cde0b142408e92a29b16bc2c990772262172c8a49071129545262e585af013e19bc43391491eab0b147aa51498902451e1628738a26325f47618956a0ef2634933897280e3445c8df8e0900e241dc4db5117a4aa2712878c29f0421435e4e185f11395434e4d885f1136d432e0459240a19326044c89003939625148ca8bc28bdb11042f64ffb9336263454589409f2f49bc4bc4cb98076021c65c4d119a22) (ReplayFast.packedGroup 6 0x3c963388f24a3c7154c8f152c38bbe2f2a21fc057087d462e17780f301e2462a861c583218522ae2cc88aa95e700c4579504b803a412a451cad31145294e22b8a529953025465450af8ce242ba814c09720512b862768ae0997300d465c4fb58b463ed25aac3d516a9365e3398d96905b165441641dd8b2a07727dbc5591f6d2b762cb8adca57f16649754ab78ce22ada879c55121e5325e1628c9684ff145c13f52b980c64be2943d287144547b616291ec8e4f19bc393443f84ee10fa5a4c31516914ad628a84aaa3971a4c8e5405784ee015a956ca01171e277c72986caa5530b143378e931949499e5c784110d9614e46164e838b9e002c4e888510dca213c3ff8845169e213466b884715123ab429c80b71d060da415591498c4a3e0e2b383aa84b7096c1318ba50ace189a671c36b0376338a7a4c9d1108e2c345c988510dca10bc4268a2916160b142cd833d114e034406488dd1222228469f899707a3166c88581bd03c617342088b8f0be60f44365486f812a025c1d64497892e08a44c7899d058a0cf44378eb781a23972654c1bb0ace32a2731c5391f91394e2fa82010b1121be278857993820cf4162898f133a12044dd892511e222d44e689b310de032416f87750ede1ddc5868a2114522d3c54b879714c2127421785790afa173c69f84cc8af307ac2bc81dd099921be19e848110de1dd43b78777161a28845148b4f152e1e5c0de8a611b3610bc2e78b8f0dfa34fe2fa8d750b1121be19e82c509020b7c51c81eb03c621bc38585cd1d6d1c2e19e8b8f14022dec36583d30e161e642178417103216342c38d7514d317cc4ef44178f4a1c242608535082d1c2e1e98b5318561c2c5308416942303242408d9b2216078c4378055171e1f0450844978452185424b8cc514d22264484897b12fe25cc4ba91b31306194429b8847108a213c5858a89161a29fc5a787ff0e2a130472883d51baa34fc32282c7059201341bb8f609a7f235448488990cf225e469f910b001603bc2084dd586ea17f43514a698452125c6628615172a29a46ea4d919b222f12534c67909e20b1419e8651108e21144288b0b15122c343c48a7f0dca29a416f8e4b0192398c72989be9cc7392c19e82c50ce60db47348cd31b9e2b8c60988dd14a5394e47c892d1cde34fc4db4dd5930a264c32886731ba92e564c7899d1392466471e44978c2a08a424b890912fe25cc4c088d523662aa432888470daf2b145ac8fa31729125e11484970c2a0b1419e86d70ca23ae442389bd117223d4494899f16162a24586848105be37a406489b51a7f165c6cd910b1c5206f236bc2c5138e32943378e5310cd125e4c78eb9132108b61628ab5067a2a944e34229816a125c7c186d709c2134c332865f017a423c1b08e63228204a41868f39045a08a42858a090d0e1a142e282788daf499c36b84971f0602d48a48c5525ba445c0b192a9129616547a48d3ea293499c36b8f83229225ec4c58999235624fa8a4d29b229217c433990ab24c319cc1629260a53749644be52678dae02d48f58c5524cd365e1b68cd31b2e0482845c77f183e25845638bbd1732038c845528b877600f4093c3cd024d48e691c8968a4df261449b8b7112c12b2e49f8933127a16545658588a4db13849795267932645a44c1526186da334c6e08a4ca4b30db48af5169934246ac4a34f838dae125c05a86bf18420ffc8328db922d10ffe35f8f830d7e2cec2ef868b141209bc31c86090c8209cc330865f061a0ffc10882348daf125c35c80b524b236e436b5259892e1ae461486b305460e4c92ac5bf08d149064b08985126e48a66748afd15a134ae6958984810302044c8522396be25f44af894b24430d3c0fe82b110ad2d7e04f886716be21b2907c9931396483c4c14d5f9abe26125e0c48d178142d627690b4a40b0c2c33451ff8d86199a8d5c33d058a2a2a8cfd00913bd2176162866f16b221745f791ab10cd460e1858660a16f2ffc49b4c5589da3152855c985132624dc1b68e731bda013236bc6d70d5d424636e8572a11b2c945ac4f5586ce24ca747c7dd130a258449b8e971c872bf45b84bbf8b32293a5b8c2cb177d29161e6846f08051ca64c4898d1176253224bc729092e264452280819386260419e8081128a0c2c184916281030cf416281c31786033c1b382df12de2c3418387970102256a522c497016a1994276894513020cf416289911786033c1b2836705be25bc3bb8b050dce038c17e44978e522dc48558a45016a3d5484690911d1e390c8558f55092e2912747c72916e242ac74784e50616134c071919e892f13842069141183e125c55a8934892f307c1a0866f194a47fc43385cb0b2a1ce47fe8497189542ae4bd89b9135e3b5445d830b12a93d565228f55136225e44cb8341058a2a2c49e830b06123e5a7aaca45216e0c2c1849183183e429c2e5866f21563d5285bc34f247e219c3ea9049126a3f0e33782c51f8529164b98989131a41dc33789e7060e0c2c43687dd148a24da5b8c0b518822dc276ac97b1316481449f4e4392f2481449e4b71816a2dc44bd898b058a2ad45a5893e96e302d45b886450cde25cc55a8b4b12692dc639480b51c862d6443387d50f0a2dc432382c512fa25e456f82d90935390e4b9889d121a23644c48985131a0d042ca89e7058a20b4433886b10da))) (q (q (ReplayFast.packedGroup 6 0x2d4c507900915ca130410285789fc726444e58f1b0d9f1b3c8f24f6f85c611343358f6f2006244446e8d4996b2219c43087d50efe29fc82489391a921b3c4b14d498cd60b0c1b98fe31a920bbc34f8ae3016236ca801cf6f05c6113433584812006468c831ca9d16b224f4433886b0faa2d4c3ff8be1098215a41dd85a909da2912801c4810cd618541e5cb5910ce21843ea8f3f14fe0284507804d06ea0f2a7f1c66b0586485a7d1c537090219ac5ac886710c221ac3ea8b531e7e29fc3ff8707141e37542b48ca90ad93dbe171844d0cd6192c0408985191619ac02683651eab4a5c41f444d8c2a26fc4c989b71ede191455a89471eaa264c3228ab5128e0d3c737892d11f222f44d08e5d1d6e3f8c3fd88671cc61a0c7b2844d0baa2e3c29a86fd040a0dbc572877d161a3e8c16e444d818215a42b6842b036a3a5485a844d089225742cc8c389fc7264c4d08e5d125a23e43ea877323363f0e50b82dc9edf264c7378b5910ce1f5439c90490586251c7aac9710d9f0c245a542e38c9602041fb86bd253a2d6c2ab80151bbe227c5ae82e2879714dc2408fb310ce21ac3ea8b530ffe366c5f08ad31e02367c36783ca9e37267c4de899112de22e447a8929234a0dcc16190829ce326144c88961132639c466a4f0b8ea6265a77fd23312dd207640e8992852719bc33989ca842308ec11b829304213a860e18b7117622222747c4491d292fc65f88bec9c7b2a5418386ab2112495a6e9cf53129d34d684c8938969716a45a54b9593ea2d3c8048ae5098215e61018f60892f0c148b540818102263c4ce897f092e13c45ca84812552271c69a852b1fd215e269ac807004f183435d8026982f16ac9024a658b5e197a473cb7f12791e7660b8ad085c73f9c55a907a8103125c0408999131612044bd852b05c630644df42e39332155c2aa8f5713160b8c4dc897b235624fc24092a9137a1ae47ab8f6d12d20d9c333917085c7262c1718365071e25a483f8b5d127d1c2e5c48946844f089c4a344b98d723db2171c6bd0c1a1ac2040c4970a560b8c532808112ea46cc4be870b0972260c47382e712fa26044bc85950f3a3c2a473c5f11212226460f895f06e6439c43a877f16a6402417682ef098208141018f1a897326044be852b09e21a4c2aa85570d72436c13d84b912ea25cc4bc8909113223547f18667129607f452088e70be603cc3d189de8e1725cc29591b3153a24d225ccf6d12bd020624b8a65097202040b1870b0f3b13b402185af1afa15940d781a51a5d1c2e8b492590be24982040c49714ca12e4171852b0aaa155c3ce80811336267c35c915b0e163db44b1470b867a1ae442c8667129d020627880810e16282e35c8db48e170c2477f8b4a81030cf404086b91a6a199c38582c5205a25247b791c08e173fa419e8481058a0d9c42c87af1202224446692e712a609ec2ca8dd31416120471e833d058a0b7c16e8a1703c607ac3854e3d8b9a366c54881bc9a6b199c7c04081810234d48b1479d892e0b8c2ab855514ca12e4295879d0d7238f45268f6f22b538f635c8e3d23563db47f34e3d867a2f741628ea1235624f42ca848111fa23247f38f55126609ec6e98c39098217cc3ef87e716162a245fc92cf233d374e2ca8481058a0f541e9918b0efa1dfc5858a890f324b3c91d479d933e46ac4a244b98a56263425c89930ce60db473490ab10ea21ec372908b1d8213b41848caf129912e617189910a5612e435c879c9b73319416f81e31ba51e761628db50cce1f748e0894c89731ae419e89370972070c54a879d24552fae19e894d24562c444324a958b5e418a532c49705c614ac53289810d7e2fac54a893497d725cc6008974952b16a46dc4a65892e2994171852b152a058c2d58beb1c7a1afc6dccdb907fd38f64cf8e3d13952fae7479002952b125c1718a6516ba1af42ab85550a563f0c5f54027952a009a7e1c2c5067a3f0c8ad8939004e0d947304fc3858a1af42d48ea11f8644b48a6cc01127944b6240861520ee1dbc3bb8b4f152e1ffc2608d9f07aa2cec6cd907ca0ef0cf41628b7f10ca24c27e1c6bd1676177c3028a09057618e25f5c2c5128a41ec19e8e610c1a2faa532c2e313222994747c6bf02c616ac83283fe94cb14ac4c48b5d14c9386635f85ab23052d762d484ed1959299635f8937038612e4832894d10ca3a143bb44b98fba4902171c52b09720b8c4ba89731fd20d3c4be890911aa42744bc923f0b2a219c3c287d50c53283c0de42e38a562d7425c852b0c5219bc16292a9236a12042438911225a23744cb8b7310d6172c17191d90ffe2992314c5550cde0b1425c8629131a262483b85cb0b2a47648a684ed00860eec1ee84088c5314ac70c8936897319e430a862912ea25cc25c852b180224d41a785550aae1af486d860d0d620a541c78c1f12f216a433386391296172440546298a5618a45aecb5d25a23b244d04b5d8a563b244c946298aaa155c31486bd1f864aa4240912d132e219c3b988650cce2d72314c6bd0c0a1ac49698e8f07260a544c485a90c7217243338628a5a73db46ef52d189024aa2378c48b07a61bc2967cd9b258a2804963c0d109354b162e781eb0af9125e114849712fd412e241904a94bb166452e4e95803a3a52715c5991c55470619e91c0a48b010c92251c98d264722136c31504d9) (ReplayFast.packedGroup 6 0x17a44458a939b1e2402445cc2b163e07cc5a9871501c61dfc2ca84810a6e17c461c83d307aa11346af888b186e2524498830905fd222e158888a924712042ca844d0cf20c5427888bd125a2574158888b0f321fec41889230a6a14e454985f513be1e8c71e85cd0b9e185c76fcf73140138f61588595090230f467b8805101a159c3e68a97075a0b5c5eb4a93856216546ac86250b92159c1d6833b260a1a3a491c2b111161fec0f484810b2a11347f489230bea17cc5498c3d1c7e4b1430b8a01252215c2549c805101e2d3c3ab84c10b0a086a491cfe90562222c41881e9090216542268d591c8a189461c85cf08e60f4c5008b8f0dd61e84491874f0fbe204c45f82211cae277c075803e92471f945b18a92911707a42408595089a1e143ea87510ee638fc45192cf0442033c4914833847212045b58595089a0ff432588330f321fec4188b61111614dc2f88fe91b3e1d4c10c8acb1119222e10984810b2a113445e892d128e033c0e18e3d0a6a14e444585f513be1bf43748041024a1c8c60dcb0b15124b3a445c535038612042ca844d1c8a15dc2e78c1b069a222a60dc1c3019e28043758041183604922bbc5950c460aac2bb4e3d8902474a565c6e71e2a395a419c21309021654226878516a617a45b08e3d0a6e1c542f880e309022d4c2ca8c2b14c2084c22685870b1207cc5ec8acb1b3e20cc7824acb985630dc5654e3d986e251a5b5c23907fa0064171864b010238f44ab919d1fd2248445889c5137219e476f87990ff621d477091c90d46191478d87051c5210ac5b54f1b8b3207a42408c3d10162014406880f06962d3c54b87570ef213046cd8c3b0b0a2804491821c9dc30d9489e918f1412106c58080169dbf16640f4892111da22c424087850faa1d443b9877f16a630ac2bf8d9b11461c547fb83c10192033c0718d5f063a25044b586eb061200fc17f81f3043938f617182391c7a1fec17183fd233a2d845ff89409ce308348fb4e3d842623b44588c370b5e31544a0423985c60ff400c864b010226144c5889d121a23644c48993131a165429b85f10472253494182b11ab2173c6f98799106221d43128bcf1baa1b740e091749be717c46ac85cf0b9a0ac42ca87850ea230ac2bf88bf10863fdc76383af078a1e9c3d686fd0d9601541bb82c9069a450a6accf4b187908e64c685f10a6e1654486889d0b5e356443a87250efe30ac4218ff7163e0f4c0f98d5f12c20c1c33282fb05fe13b41c280e3126e08e40e1803d0245357e16183732315356687386a312c20d94183913d231e0bf4504841b160200da1fec0190c96020435c814b87fa052a2bbc1c3019e15dc2b687230dce04940cc9158986f1f5439287731d011b3e1b2902e8bdb0aac311444d806600bc0188c368297052c344401985c611343618019133e26f44c888b911ea24a486b89b51386272c8d284810b2a3fa461c875307aa0f4c3b98b5318561b3c7518b1f0c8a28bc77f8db5152a251493e8c3a889b0b8c3258081089a17b42bc8c8720f51136171864b010211342f68d49990e3c4c2bcc08502b6404a2b0c38b071a3c4a226c2e3089a192c040856111d224744cc89b9069e172c34188670faa1dcc5f0909517ae285c63284ed12d20c2433285930b5e3d3c4aa45618ac2172c2bc8c9c990f155c6ac45798b961e1461e87d5209215e44a7893916c313b4613457996a61f543c28481258e283c78085788ac3266c8da834f0ac2219c34185ed16c2321c7c2824d16520212643c557252e005a5b0c38b071a3e122b0c34f124223b445887850faa1d443b98b5318562f848248d9b09364b1c50783c11282158418484ed07120bf433280e30b5e395c26289570a7222aa226c64b010226244c6834f0bda11344338ffe889b192c040898b089a190c2ca85cb16a63d3c5b0894c8bdb1554813841d0c1e27ac288909f0bda2e5619785c696c3192c04088f71eaa14ac2ab8e3d0b5e258462a8d5e91ef0e2c6f9444d8b2a172c1a7898511b2243444e89e7105a219c3c28c2b1e9e2b7c4a681e3089a25841c4830719b607cc2c485ef22a2409c2ab8e3c8ea712042ca8c3907aa1fec41888751f8e37545e786fd1dbe2e3a367c5950d3a21d43c287d51e7e1ce49628d9b20a5006636186cf0cd623dc00c89af2346434c6438fb280331d4c4cc91a1137230047d985cb127e219c33380188ea73e8c3a946cf937e264c47c892d1cde26dc4e2834f0b96165434188670f0a1f548f48ee115bd15e61a785cb0b2a3ffc0de886d0dca21ba2b0c96b1242285c63244ad85863a4a226cc2b0efe0b0c8048739091612347b086d10b0e17cc38042e38c96020417183cb8d7e12b481d42e385c61b3c171844d0cd60f2c48888dd1a9226121e5c2e3089a19ac1e5864b010210740438b0102b635945ac833310c20d945b043cb85c62e542b08565035e06c47f1852b0c2a0f2c4cf89cb137a264445c88f512523c6c4b786450af10f2e226866b079626145ac886710c21f5453f904916ae24e49318962879719ac30a8e710902418c240866b079539c67388fe385fa42141814f6f8ee636e25cac2e31ede1b3e4cf89cb137a26448d28fe30c8a2e54367896e972b24a447a88b90c2a15e61b984810af21fec43a85691cc6375435185fb0dfa1f1423b8fdb0fa227d45ca800d231515e624087d50efe)) (q (ReplayFast.packedGroup 6 0x23bc4a5895f201e2d1a5f5c5ab10e12efe90790c92396232e5a38873158a497a1ffc6410032042c11485530a9e01c435f83ff167616ac50485012572482a320c019021608a42a9854f00e2190446591bf17d6483c8e68163104e24d2465c5530a9e16ac183902f0cc9190635f8b3b1412140495c839924290f2e98083368217006427080710b52199408588cb061a0f2c30a88f30a56153c2a98d7302b603fc26a80bf079a030432089bf12ba25c44db81e9177d1906320866b1b3923ce60884d28c8326444de88b912b624a44b791a7136a0b0c0fe83c31f721df45858b0d187a37a46ff8e288217232c00c84e124da23cc08591e2852f190431b82970579232e4658993003201c42d58c211daa1afc4e548cb803201c42d584e1042621c44658c210d7e3fbc3358d650a56153c2a98d731b3b3e340ad801506ca0a6c19b8d9d0d41359694a8a231aca3e8a7f7c991117225144da896f11ea0b0c1b98c371cc21fec19d8fa30a562ffa7d1c67b25293b5643888cb1f4625c26e1c33b2605209e8fe8fb288731f2c23b41a78d7e41920c7c40b081210e423f4071831e209c8f5818f00e2209c0d34815929625e440a895e834f3fbc96e418f80e2209c114852b0032138478d9045031e200443a887b0e4a1dfc61586e51b86307c0d3900310860f3426a80e3112631b61b982ee834f069c49b8ce912e52b6e39f81ec900331b46c291d70d4519a656d89bc831f260c6d19073132501c64138019031e1b0c81d91bf0cd201c476a466989c20414184880109aa0fbc334503b831e1b0c00c88270452154c2a7830705f2083417f84cb0cc52fae270810506122c8467e8801820a0c2489880de831f006441384e1206a47ac400801909c240d441388371b864a6c5f590532006196481d85c90d12146c070818f1ae5414e413801909c240d441b929b1b86414c5f5cbeb12e5414e00c84e1104e08a481a88372536370c022852b200617c40b18935038641d41e690931d0a2062400c01909c240d489888010cc540ee2f881631ab2252a81ac307195d40be265914b05fd400e928893f178625ea7ffc18101c13e8e16191c69f0722b44748e81127d3d561c290889e9b1a3c22191268217056c41b810b070a02fc199817f01c1224e3738932904f006441386791eaa49e47c6815b159a47547a688930cf63594511489382b62b3429585531126005419d9306912719e43358c89254509de13b8362904f00647aa88271abe138493c926d23c60e147c64837820a0c248304827829620040ad8b01159a0cdc449867a9003005c6b98039100220dc413881f010e00dc0428083231a196c17f91ac9eab00647aa86c31ee713845324f558296006446584e11ae6056c58083570cf60ccc126855307352c06343912708362c02465c3071e96232c0ad810b070e2b3458c82fe9e9700dc01c82fe9e370c2c2728cae986330c434f4f159c921a026e3cdc7170d3b864ae9035128d39c6643915a9c7b0b3c3684b5189022d426cec33b1911207640e898a9abf49d44e54ca98af2409c6438f5698e30b1c6e54c559c9e425c404902c96d7417c30048a39396228c4a3492386de0aac1d548a3a6122ad2445c3d30b0d15de2ab83fd871a1aca171c2c30e7108ae4b0822b15e108e623a856918e232aa00cc2e307fa006433c864b010208e42bb89b7135e22a44728919132e468c86989b11fd2222c4a9859d114621d42fb8bcf1baa1a8c36e836504a2463c504841b1602207a451c2b10b3a3fa424087d50ee62d4c61584c11d8e228c43b887910f6335c3ff86e50c4a188c7e385dd0e0a24ac6ff8375059232a2451cbcf1baa283c7b0488b911621d487386a312ce0d94183913d231e0bf417d8a090836207c9278e709117265c2408919115226bc3bf8b53098216bc1ea83d31abe259c183866509da4532419c5950a6e120461c83d307aa1e143ea8b5318564b1471f92cf258e1c5495f8ec70dea277c07786d0837f06fc2b645f790ea20c43fd89230ae115de17185f7133626641fe89a10be2165411c80190c9602044198799106221d42bb894f0562189444583651f061a8a445d13d231e282420d888a8aef26844198875114614ec10988310ff61e644cd89990be223744888b6b03820d342b98b61127217642bb4b6b934214ec29e899b133216542f88e4511ba2444450823f0c4a188c2b385cf0dba22de1ba83aa9147266c4cc89a10be22d8434e8d9d1271222e58088409067266c4cc89a10be2165446e891111421e143a8877318564b14419894f03d20ac471f8ec71da608841e092c114022e3c37586cb007e0b2461d4833842616bc62a88dd114230dc49c45f784720ff45b58833111625542d182b103d226fc29b8fe9123a23a4456848111461e643fd8fc71c7a17e42fb8ee10afa2014406880f169e2a5c58287570ef2088478a803f019e22dc02e84cc9e2b247447488ad0dd21bac37e8a0103760d2c9124ee18b9e185c4ed8e209c7b21d441885a3056214dc5e786a30c4a2f941ba85cf0db9228e2d182b103d212043c287d50ea21dcc5a98e3f1146088426080c9019e00fc375831d075e15fa491c6a307421892445c9bf0a6e2d84600893e90672dac2ca823909020ff400c864b010211344198e3d124614dc2f88fe911161d4e3fd8d9f0ea538f65698a910bd1222e2ca87850ea2) (ReplayFast.packedGroup 6 0x6e67d585570aaa1544295809f0af23154403907b002a456c00b87eb0f263d5c4e88845169e06e42898cb909d235247f389dd0c862fb20dcc5791eae27444278b05108a2d3c4fa8c55095612cc27480c11fce2fb46bb8889091a0edc25e83d50372278a7d5c5570aaa154404f8515256a3fb427486a71ece35bc84780c1139a452c7d5916b9ede3a864bf896d133a3a844a14fab8b7e16e4347868902fe3eac1ae86ab002a083415a4f6f8c9a213c5828f6f17151a9e353814a9d37240c74d51698d8e1ad28b1cea112d945661f18234a29b186c1d64429885215a282fc967250a417a8a5c5b1008a101a898c86512b144b6643928ea1a714542f39280a113191c1914f038ca2211c5628f02a103171c133863aa0d33dbc4bd434986923f448624fe19ede436a622cfe112f51a9e35386ab0a2a463c67d85e50b8e3114287502f86e2278a807c38905ce45447ac860d0c16056462a4ffd978a28ce51991089fc33ae44de4f97871e125a7b7c2c5067a3962759cce9130137964da8fb112b5327e4e185a113692d7e35d92fc91771b1c3584581993e2d7a2bbc979214a160211cc1c3127904ee6f289c2813f027c09d855124d904ee04f85770d7a1ae4273913b047204ec184865922820fec813841d06ca4a4c74b85550a2204f445d4e9792b626d4840898096cb07a419e82c5228522ee1a7923f10c221b43c386e50e4e0e9c0e1893487f70f740c7413b8aee1ae435e809f227608e42738665117615542ab86ab02f2495c09d83fb00fa17249498b6500fa17241a78cab10ce21b43c286e51892392617b8e43942624f21fdc4b101ba02e417e413b9c860fec04280d70275390e25584b10a26345606b8cb896cb26f44ad89b516ca260245dc0b522a23f8466d423985ce0e242bc90270471027e2bb86b9013e22ec2bc8c870f0641ea038c34f00e131ae1a78cab058639225afcbc1171d22ee273809f0aee1af435c8579190e0d3c3c18d4918aa3d5c00a8f850b860b0c01d818f0b5e40ba42ec78515bd1e0e2aa85eb883a41a22e1c015006905e60e2817902fa12ba11ccc8718a9027e04f8239016a13ac332830b0aee1af424a86b9022e1e0c90f409f847215dc35e86b909e2027c52480e31e724a7c12885c3130225bc4a282cb06ce070c177877f0f322e622e1c4dd1a2a219c430886d117631ac3c287870dca030425883bb0b8625ec4be909d196225e22e1cb5f0b8621741b385cb12cd170e1a78ae70bd61c9c0e081cd0b852d7e4a0909912d5027e2bb86b91ea615dc35e8de5047202d4273900f0802019c04f8365204e0f7423f818f080600f41dd885d12ea25ec4af893512f203b40e18cb12486048a42ec3671c8625a23c6d0bb21b5027e3c6809f1d651e3660f878c813f0d0404f886d0dca3a5c1d389331272159c42e4401a53e4414200478d92ea257c49a80ed038642d211cc5770d7a1ae411c878d09d6309c90f42b584920ad4152478d89d6045c24a8c270f07307c7c090a70cde0d047b7836722e23e5c42c85cb13ce2244466878d16be219c05687850e721e0c1d98cb09edf25a44b3926512911e0e1a0866f013e3ff43c6886702ca3dba11cc5770d721af42958551047226044b78945133e070c5b88e850f0508e66f2900f1d66226446a890912ea25ec49a89790386165411c8cab10ce21b445d8c6b0f0a2d4c37280cb01862e940f1857b1b4227f2759c4e71d66390c49f4eb383863acc04f500f9bca42742e5893d132e37644b34f53930225bc1b38ca89c87027c433886d11761e1437280c109620eec658893d2132259a6f2c94112d6266c4be8dd99c8642622bbca650aed34569038b97247931ae60f8c6a99bb1dcc8444ca9930225bc4a29229133d2f2665588bb983e219c3b98cdc8aef2f241738f6d117615dc1c4902718a922ee5e48f6d226e376445d86b30d62409c2ab85ef21b641ec7ab801525ce19bc00b859d1f0a345245dcf6d072222ec357860f002a16fc85048bb8722155486d907b002a4b9c00b88bb1e252f2689b8de50aee052c2bc8f53204e32a462a907b002a4b9c00b8bc91a913d4e6f2814b226e3d4c357860f201d3d4e2aa900e9bcb376489b8f53226e376490f8c1f092a13c41b284e70cc6429c7c0830d22e2045c7cb85cb1e52325c9118165014e06446f24f538d661ac481385570c2241ec7ab801525ce436c8168f53002d43262758f98a16b0bbc57e8ae6a15724f44b389791d42265a84ac93f133225ec7508968a11749c44bd5089869e0b72532c4e714c94216915898ca0ff1dfc5d04c898cd6322434e507386e625ba831c99b236a130282fc99712ce2b4449e5053934225c456889468e17264c38589a09ac701946b150459bd6257281dc2c312cd40be40592e6a01f0e341c5836518aa00547ab907b25ce488400b4d9d9eaa3672801c02305f9367684b8d9c9eab0c1c7aa4fef923225127d1c9bd136a270c6ac895a9b5b0b0c6d64f0b952232c276ac26f066d2a9e3358aa684eb09d46b34d9d860e2f6458c82fc9acb1dbc6324bbf9e1626625bfc2c316fd246649f8941102224f2114c9711dfe25a2038c2c31e29006600c80710aa208a4270921b09a60f6c82a86b9190e15e484b46419152239448c8a0287ff00ec01b84d8821704848bb832080e3006408582290a5601c432083ff177e2fac8df91eb02c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194405f8847109e030425e4157856a00e4088850b0c0a15e404491bb14ee12bc0ab815101090ad62bc8089022218d20abcd5700d20adc1f84111807204440ab827fa20a09a628092b8822309a408883bb013e00e45af85570aaa15442958807002a41ec8ad90db1eae3c4c44f8b2d0f2600ac3f5866f0ca228cc53c884715f217542eb81e30b021f920abc03916be09a41af81110aae154404f827f056a071c187897f133a055c281883882af00e415a809f128618146ab83f1010a12bc06080b902ae458a187c55700720ad40e38b5f04d20d7c13f830f0a060212187c09f0aa200e408882b516be09a41af83bb14ee18146ab806907e2092404284af04f2030405c81d902ae42ac84a859714f10ad6889808484ff29dc15b8069010a09fc0e3850284d304441dd85570aaa1544295809f00722d7c2788aab0af23a646a48c5520f6456c7ab879300561fac5e28b2d113e0d3c422884f1466229c6828b4f0ffe17542eb8e511d5a078c5c78b7b0d962f041e984168223155c2aa809f00720fac3028b5f056a044428b91050a02355c95c85c7100e393c83d85c304d2099c11a88d682230ad404f85570aaa100418782b50aa2027c4818f6d022212ca187c2b5013e155c2aa830f08033f84403430f8d5600e45af82b506be154453b8605013e1004481830f1aae01a4124827903de12cc09d811181820444750450382a23b9a200c2b700d20c3e04280d909650ad62ab85550a56027c01c83eb16be2aac2bc8e990b8600ec32884070812213c23784e90ffe2e6c7f342a5a222193a14ec0431ed108364bf89c7128648247e88ce88373071427481b883e3010c11a4157871e055a09ac1351ed2010c18741b9a48a0c3c09a415797164a2209dc2b9167d0446834916b0b2e42aa01cc111027600e404f81b902ae1b320dcc09f022204ec68a4111827600e40dc83bb013e145428583e1250e444c54380bb1ac2379c30884db07f229c4088413b8aaa00e42ab8015013e07c45ef81b90776155401c8557002a15e40f8809f0aa208344e6829d0c9a21144fa813b106a417c2e58f52841b027c0dc81f10aaa00e42ab80150c2215e41e483bb04fe444c03485030a0229b42e48f3b139a0a7407180fd183e1b1c358864f06ca211c4228b0b13ea15ec177896683e3155401c8557002a15e42a881b9013e145488981f10802307c4e685150776193c41a88470b922c34347807d067604441fc82df0182379a0f8c09f0aa206e401c85550aae005428a91130af214ac1dd82b512fe26cc4a1833d038608344ac81f1150a2192106c38f0c22477c106850f0b8a0a941538cea856b00e42aa8557002a0e3c04f85510372273428a91130af209ec29583bb0c9a211c426885116162c3451486e5056a0c4c8bc82fd03e6038c011850f0b721a3c19d908b25b616242bb88eb0afe16d40f48b9d126123ae72489b08b6b19344278b051d4e1ffc6cf88470f122c2c519857f03d20b144988b7112ad15de4be85770c321a9a15ac1b9013e00e42aa8557002a18444e685510a2a444c32688510dca0e3c2bc852b01460f241dd849523be083428782b50b8a16e403482a50d1e0584153833b0b6a1a9c721864d109e2c143ff8d9f10a21b944238b0d161628cc2bf82631d4e0b1416f8a1311d52dc613185cd0be62e3c37a87590dfa1bb4758804102463b5c0c4831e91d7250406985cd1b551a9e50989348b6b284c49f4111939a0c44088840192fe26744a1896d06ce48a2088c8350b921a3c19d90ff0422044493d429d938226cc4e385cb11d508de1888236807300e404f81b90776273414e4039810600e2088c64d108e211458689f51472417c77781e912922dc449840398d4e1454284850b03720f241dd809f02ba018c0a9827f02ea100434785c90b6a136c4e68111007220d44e089b31376303c6bb48358c9a211c4228b0b13ea417c8848999127e25a45b8897a82bb01a4869815c8d4f027c0dc83bb0d4e20d40428d5c91d727044bf89b3138e26ec91a8cb0906b27342ab85550af235244038f5720f6005c2e58a328d4f027c2a881b90aae15543538c9311d635bc01cc7f3007220e441a8303067a0d947d24d6f939a35bc41c4d77a3222c2c6584d6f983e193442289f5010a456c7f3878d143e40b2519ca330c99324e2aa855109d209fc4f7807d006a0fea5f3c58713791ab6649858c83733d9c0dc86ad1aee35bc0abc60f002a055c5f34e998f06321c00a4d778d5a06e46bb80dd09b63a646b8809f1ade14540418f329ecf027c356851503721b32799d28f1f2641ea74cc09f03721ab46b7910504a214543c18c871fce4a3c83d8f5718aa456c32882c30f2600ac00b80ed108e2114427859b158a2c344fa87ff1e66287c79a83651d3245a436e8e9b8bde3f326bbc6ad0a2613a465c4d71811610748504d6f8a2a027c68ac6110d992f2618882328d5b3a6c0dcc6ad1a2a027c7d586ad0a02140c88281b90aa235743088a6d0b9202145ef8d71017e030445d8365179232a26aec5570aaa201c7ce907a9a2b144c2748d1509612f7e3638f6c8d5b06e47d585570aaa027c5ef880720f6436c35682c51cb112f65868b0509792f7e2a881b909663d9c6b7908f018212ac274809f1f5627348a5808501722e2c7b789c112fe26cc4e385cb192d2e2e1c7916c897b307c5c58bdf1ab9) (q (ReplayFast.packedGroup 6 0x21344228a2913ea222c81e44398072263c4e7857912e6009c05a898b096e023432688450c2227d4538896124de1f741658ce7158e07cc1ee804307e21adc14a91fb046a179c6b343f1a11e45ea1f5c61114e1055e1e983d502ae28bc26143d18902211c4288a890dca366c1e3cfd9078d096629a853909021944423884510a22a243c489f5169e1b945698f011fb2304c37b89df0dfa1ccc0a482590596360419f83d1171d0cfe19f83a504a60c7a1e8c651108e2c3454480531cf6072c5c943c7982608fc500833f0749096632888510dca213466b8847151225f44bc85a11b36280412d85cf17a9044637682b11625009e01c80190aae155401380150fd61e4c015855122b600e46ef852b100e3d5c08881358072377c7ab801500761fac3c9802b090200d43288aa9108e2134422884f151228a45a787ff17c2395c5e98ead1ca215a473183bb1b4210a41ea846f080e164c1f58017026a372c1e38e531c15044662a90db058a3fa4328833d108e2114427885119c62a945448b0d169e1ffc37282df1cae2f4c06483d50d9203d41b487192042044209ac0f107aa0f4c07989e313a2213451488471512166c2408d9b026a17d42c442378682216a116c02f0d91009e0138039003108364be89d112f5009e01c8551004e15e404082b5007215442bc80810ca200e4295855104f615e40408027046e13c412482e704b231141e88845109e21441068b4f0ffe1b9401983d51cae367c25e82e704f608b421786c887a3194460a890911aa211c422884f041a2a245a787ff07aa2f5c72b8e6307e1096601c85510af202044c582590b2e262212cc0390af225cc67089908493096412482b595463b62124c61504f60ad4622824900660f541e98651108e21144278a89158a27d43ff8ad31b3e0f4215ac8d5121225ec3288847109e083454487ff07aa2f8473185690db610a421c4259930a26444b98961068219bc3ee865105964b8c423884510a22b143c489f5169e1b9412c8321064636040e88e9f14a908de13d86c71eda311415a82370b36248447688b1133625f44b5909b13860b2c3379082846f19344238845109e08345448ac513ea1ffc0198ed907aa0f4c5698d9f046e0f4681e830f994a25ba11bcad312fa26047288be11cc615a421486dd046e174c34142b5930a26344e782b512e5009e01380390aa20c3c4e680850a060e3c29585790102193442787ff1b3e21443728b05108a2d3c4268a29108e2c3458580a304f614140198497133222844ba899b132e39441628b93085e0f4224bc0390aa20c3c4e680850af20204326884d145221145a7884f160a140c1c785050a561ffc6cf8acf108e2a240518e5701c62e2c18181f31ca2125c240803312fa25ec4bc894b07a6366c15888af043514162a8852b17a626642c681f30606038c07e92368a0713c434980390a56154413d8579010219e43268845169e213c3ff8d9f06be214437289f5108e2c3454485030a0a15de4cc8f49133514162788693007214ac2a8827b0af2020433c8d9f06be028c5698e511cae00cc60f8401137225a41b380f307c2339a281c4f10d2600e4295855104f615e404086790c9a21145a7884f0ffe367c1af906317a63d244cc449780660e3c173864d109e1ffc6cf88510dca21145a7827b1cae125c1ea84bd067a0b142178aa50d9112f60518084892f19344228b4f1cae038c01982e710a21b944268cd704f626e419e82c5235610bc453893f1d5a125c364895508e611547a8440187aa0f4c81e8e57183e0cf455282df085e0fc675686c887c300cc19e90211d8235e45d5841086bf46cc44c88d512f625d44af84c109860f5407880f31ec2277c16687a31b9d0c3e2bc8551007202044c6898b139e00e4295827b0aa226142bc89730c9a211c4228851061e2c345a786e5121a227419e82c517260b7c2178ead1ec2078c4c4430f90a21b944228b4f109a28a44238985121a22742959057098217cc3218af30b190ad646c890d113a25843ee82cb0caa21144fa8b4f1b020bbc10180f101e63d8482b84c10be6122c81e4249841a194211bce511cc62f1a106c847108a2b145a78bd31db106e655684c08347263c4b989891bae25320abc48d0c8e40bc8c5413587a603cc07892ad1ec2173c0f08bd4822328047ed8568813f28444534039837200e430281570222027c1f58b5f046e09240418135056a136c08484d2826b1adc1b281a30722428c09a820c856b1adc1b281a30722428c09a8ca90ca2211c428830f158a1b9459b8b591ad203b4337895e826b13a406b81348493027c01c83eb0222055c0dc823716be181488285171aae480c23d841d210108de88280390c0a145c6ab8b5f013e1e0c643824b1c9e170c2e386b70a0a303419b82bb20b608d20dcc9ed02ae044401c860507c22d7c83d809f251e142c09e8651108e1e240dc90db181e1c9a0dcc9ed013e055c08880390c0a0f849478b5f20f60d3c6b0889f212e19444238b0d05be030416e81d9006a393c1f5850b0a4a403c0a981b90d6e08dc60641578222027c01c83eb0c0a2d7c044857914e2055c28b91051aae4ae412482b70a0a18ec04286b706ca0fc41af827903b20ad21f8c4db09a2134c1ef9298856b0ad479d80e3061e19444bf80e5138d0c3e60f8847108a2b144fa82ef0d2225ba15ac20d0226) (ReplayFast.packedGroup 6 0x25ec4b49269135e2a247ec87890902366c86882cb05de03c436984390e66052419f40ff817a009c07f81350c6644b209ac669251e0e342b0857881ff02f40138417026a03fc738841d0a22056c420413585ce0e248138bb718a903fe01385eb0c6a0e341b28039082e009c05e88f720f640b400a8f570f2600ac3f58651026a211c426884510a214d45448cd7145227d43728be11fb21a0c36680ff0bde166c86285d28d070e3483d803911ee19444238481155200543f5802b0c2a1b5a31ac417004e143635b86e10d65105e05e80270a1a19a420b915b071a18d2334c60f0d061aba31ad0270d6e456c2b0c0830b822ca2286c2e70712409c89e918f18aa282420d81590a19105e20b860f0bde18d40138cc50cf202f418a869309e2273432683e5108e21344228a29169e15841c686911ead15860138679017a0c5434984f10d661584334869191162a245698481205a00541f685510fd6162410289e313be1e8c57445618cd23d5a20bc0270af218d466280bd139a19344238a8915a621145a789f5109e0f942408679062a1a4c27886b70d5e0d9434886830ac240b400a87271b360fb43f586450e7a33243df83d3082d1c9e24080bd205a1b2616187cc8d2315e47ab8683883a27ac96c86850cf7092c2e34635817a009c01c86350c1e377c0a5866981062c0433d4635804e02f401c85790d6e1abc6ef841d13d614443428b9488731bd45c786d1087203c479a45d3911639ac72a45b59fba42ca1f6c3d507d916067828ad30c4618847ed823e8af30e3435b44c5840a162225ec033005e40ac46e44398dfa1b2c07884c487db14d45e943e5806600bc7f888dc86c34a144b340ff871a476a063c8df1e32256205ec039003202f40138361071e03fc05e89c7004e031c1b0838b12fe329443686e5133a25b484c894309c623ca1b0c6b30d6e183436340bd804e0fac06380ff133a009c2bc897f12da0d9c01c898f017a0f9426840bd804e12f407f80c7133a15e44bf896d05960d9c4e680b500720f341f684d301c602f48478361081a00f421c89590086250c0e18bb2887326ec4b686e303fa1e04514858c87db15e407f80c7133a25fc4b683670072263c1f2c4e3053f2f0c4a1420d93162f144c440ff8ca2211c56280270af203fc10680c7056a311421c8ca5108a27d44238b0b0c22347c05a8295053e0d94538896f136a27dc165859705de038c53984d307da0f9411a914f03b24b9221cc84706be311430a889911aa24244c089790b2e40121afc0390aad083601386110d9a03fe2bc8027097a184453889cd06be347c1b2829f052a16d410680ff12d61934165884513ea0bbc07184d309c646da07fc20d004e15e425e861114e227341af8d1f06ca0a7c14a85b50d5e00e4042843923f6423c1b08027016a193442289f50ba619344278b05108a27d44238b0d0b0203fc2718bc3126503fe269840d01c603fc01e8e1d12651606165925b05de038c53984d30b02138c83b89528ba725a416582ef01c629cc269858109c62554581893e841b009c2bc84bd0c2229c44e6835f1a3e0a7c14a86af00720834426884f14522c14042843923f6423c1b085d314e6038c07f8f8e8ba7257c4bd80b5079a16340fe894b0b02134c20680e301fe00f470e89348b6b00e405a898b12e62584165864f1dc621144a689f505de038c53984d30b03138c1f68cf486bf009c2bc84bd018e184401c80b512ea29c44b1899906ce0b2c1af8ee3129e4164357843923f6140e1b0908f07e242fc20144398b7239021afc08d07b90bc61598ef0818f00e425b80c70af20202124cecd067d031e0138579096e00e41af827b0d2613c42c085030c2a18345388249188a16d406385971d7225e2063c64d108e2b14903864d108e2a245f083c107862f5c2408845169e3c0429c853515a6213c3ff89f5109a28a45628ca51eca24244af92f50db61c0406387c1202210e417845b5925222e447a8981136a25bc29a85390b2e2dac24b45038b02009c2bc835f04f62734326884715122b1456986690c2229c4281923f1fae320c240864d108a2d3c780884f0ffe21345148847158a2c2c7e98a6106823d9473189091405140e24089cd0c9a21145a78f01108e2b14334884d1452270c4948981136a25bc2a88a6113be211c5448ad30a0516062bc803906be155e4c88eb912e51556326884715122b4c7eb8b8f04ca09845ea45518a723f921afc027097a0d7a21cc539090212fc078858d082e278a1afc439096e00e42bc8081090209ec01384f1139a19344238845151227d45a78ad31e021844538835f124226e44be896b0596339c12c815709810d7e278827b007212dc21c8579004e02044e6861114e21a4c33c835e84b314d41b3903d001a0962282ca8915a6120425b897912be1cf46cd8fa115d20b348088f61082f0f0420b43c795a60f1c4ef435f8c9a211c5448ad310a21b9442787ff108a2d3c4fa8b0d07c20d7c2828095120a2e6448445058a6a14e460f84810c9a21145a78f01108e2a2456984b700f610044ef864d10a21b9442289f5109a335c4238b0d1c962e4c60d825b12ce10441018ce688031cf47d0435f89023c0425b8d9f098210041af43e1983e120448e897b12d20d9c6739009067a392c3d7825907c21302281c36707a110e60138439097b183451a44978caa))) (q (q (ReplayFast.packedGroup 6 0x120c4d6446580320c1c4b8830b135a264c241865f08730b0c4a3899311f222f40e18ab51eb6272c8e98a8f0fb62a2435f85330ef21b943fc89c51bd2248c5d29090879f08243a3874b175201ec2458535079e130220bd053128e1dfc3cc8bcc88030d3c1588cb307490fc61a783731f6630fc43687730efe1b9416e900d1f710fb6013897687cf122460243e1992e25fa1afc5150a6225da14fc18d03160bba12cc64f1502439a09ac2cf0d9504366948588820711bc67b40bd87121aca04fc481178a211c4228b0b15122c345a7910b1c8e366c1f68551140500e63068b84804f00e400c802681031ca44b940278102009c0868135013e00e4813860f083a2b344f68d7102a2427c2948e4d21b1027e04f810d017a009c9478103017a027c947810d138e04d44bf8081004e25b4652886d061e1b9484c8942821b04d4040810d083a0962086c135013e020405e8027251e0a7c1c88d1f0bde043453983cd137633144bf8039131e273418789430fe207cc19e80cf058a4a942c5429f92da25fc1b3928f0072263c187829e843f1e240904135826a027c04080bd225a241c5664135813e02f40138134813f0204013809f06be0f84232821f1a3d0f964c8898d13ba26221f0c09f01020f4668e8acc86bf027c0408027083a19a412cc3db21e509265d0896082070e44286409f804e02f404080ff013e321c2868365061e0d7c328884710a22a2456286e5166e3acc5ac8643170d027e0408027017a03fc08181ad013e29cc1878391007233148678a0904a20f341b28187096e1a4c2788651109e2c1475388510dca1ffc4268a29139a457c8dc82590be617d497892db0db61fd42a685690c3616d2081c0811a3e17bc0138cc5017a03fc01c89cd0206043453983cd0c9a211c426884f15122c345148b0504920c3c17e8303062607cc109858f1f0626ba081c027198a273401c8081017a027c07f83d11566038c081864f183e2114427885113ea2c143728f8f07c22ef444943e18fba0cfa1e8c027198a27340408d1f0bde02f404f80ff079a0c3c32788510dca0962187c1031cc9096612c8cc1056b49a48dc425992f229f44bd42498b0e262a07fc01507fd027e96c824b06b20d5c1ff4081807203fc04f8080816b2a245868fc30931027e07f8027013e02d43079027043f1abc363841d0c1e00e46b889ed0a22427c0a88d5721b102d601380bd016a027c07f850d07223c0a05ac039013e03fc27880b483f717d426240b5856a02d462241a38596364205ac557016a12043288847108a21445448ac50f1227d45a786e515a60c3c25e83ed0aa20b2c1b38ce718263f6417782050406277c0788aed049239ea05ac48111aa24244c089790ca2165c554884707ce1b5a04fc02701fe07ec30786b71576331401c80b5139a068c04f857712e9027e01c83e5004e111466286790d2613c412c864d108e2a2456988510dca21145a7884d14522c34585884f004e183c35b8365088a3314278821f07a224844d8833d058a391c04f8b9287a3111430786b706ca19344238a8910a21b945698789161a13c41628e47067a2e4c21792bd2042304c45382ab019210444ef81cd15da052418f421f95a6120448e89b9043e26ba12cc64d108e2a245698481108a2d3c4268a2916160f94484897b12fa25e46cd92c51c8e01545c786f90ec610045b182c924ce1b2c2fa888a834725cc4e6864d10a21b941b281a304b20cfc95e81d9060a0a9c1e3c04304750cfe674893683f707ec01380ff007233144cd899912ea3d244c2425992e62634518898a843f366c217857883f7009c66281fb01fe096405a83dd24aa02f40138039043d096601380bd016a331401c86b707220f7410fc0152142170c1f841fb804e33140fd89cd017a00e407f821f07ca19344228b4f109a28a405a85ef0d2613c412c890512d225ac4af902d12ce0fb40c38587079a0cfc1b481dd10a21b942e78481108e2a246cd884d1452222c4228b4f07da2b4c1e88fd9255a3a0c5eb433f804e120432688471512259c6cd818712d6241456983e510a21b944ef86fd0aaa0cfc01c89490a0611a219fc2b11f6a0eb42e781c11401096633c864d108e2a2456983c7059612044228b4f0aa2214437289f5161a0d9c6738c1304b20f840ff833e87c30f844dc43c7890219344228b4f0aa227d44268a29109e211c484897b07da222c2c4841713c60b3c664421f807219344268a290bde227448688d912e625844c5858707aa125a0fdc4390a0a0f7407f8027016a120405e83931ee214440c38365198a00e44e6864d07ca211c426884510a22a245678b4f0dca174c482896912d6257c4b383ed1b36140c1f88949007a0f1c15881fb043d174e2788693007203fc0138cc5139a02f41c98f710c9a211c5448ad310a21b944228b4f13ea213456783e5016a14440c383650cf23f6460985d31b02096405e8393030e26e45448ad3161a13c419f81ff07c1174e4e6848112f625f44bc83ed1b3608fc28183f1129600f40fe821e8af33f6411f92bc8ac3159c3124505804e10e405e80ff1ee214441b28cc5007202d41ee898b139e195442289f50a062b1a21cc0270d6d09663268845169e0fb44238a8915a627d442784171b02125c102858504b22f4a105d0a50415105e1b3836f13be1c0403d87b90a090cfe5448ad3123a) (ReplayFast.packedGroup 6 0x456c4458537002a057400b87eb0f2600ac84b8e4f0d3a2d5443a887310ee1e145a98cd709861624517883d103e39145b192c50fca02bc5ec82ff0d964b9c1848b8f03d2170c0658fe682e713848f0415d802a05743938a7082bb005401d80350b52209c816915b0aae221c2739137081245841e48a730fde05e40ae8015006a425c28a84a920f63da404d8fe682bb005428584af02e603040ae8a3f20f529ce00a88870b5200d401d84e7226e4584205846f22b6209c539902c910f209c816915b002a20fc2408a7d09da3f9c4439161004e247c48b4a7d802a00ec01a85a920e929ce69988c294e316a400a803b212e138400c84d7195a158a443c0ed21ca221c38a491f8a5a301a413c015104e1c9c2ab8b5b14e63f9c0e18015104e1c9c8ad90971c9e45845388537123e20ec97e8303122e0d943388cbd0099247e335891e94e329c48b08a731fce070c84b8e4f002a1afc32d907b1ae619ac8ad891f86060d940268ded15cd209e5398fe7002a20fc53e9161123e1afc413907a923f247c610915a923f005441f8a7d22c229cc48f8fe694fb29cc7f380150d7a380444f87f3067a337c545915a94e70c24538c0151e9528fe1618254946b19c42a085f119b21a72487c41509ed212600a86a1009a14ac1ffc3ff22b513362ab8015099a13846b944cd802a207c0139161205a0dcc295928f109220fc328884514fe1a8c8c6802722c214ac328884514fe2d5c4fa86451f72211c54486431b360dcc3518d4b109e1ffc72888510dca2c3458580150fd61e4c0158b2d20422e3c5008e290e8a1d9c2bd8bd516563ec410482b3142e17ec5cf84cc9093155c26d91e10aad104e5cf8923121e0eb21abc3570cc5042608480191091042651a89bd02120f8e1858f9906af2d0c332410992de272c4a288af0386042418a8a7103e6080c10283570586272c1b9892911ea22e44d590e311ae230c73b87e5072a291c3e780b11c0e03a41a5834d0e621c0437a8147082613ea1abc9b512de0b0c1b98a3f06ae0cec6b190ff074e1e643c287730efe0b7c5d080c101c612c48c384d518920f8c034826f046928fe1cb8553176d0d5e51f83db20f609341ab8d7294e325bc4578109128a272c1b98af10efe1e6443a8bcd11860cec4d5883b06ae3e341268397073528fe26884d50aa6153c79c83cb212d28d645784dd061a357c2d48664946712c421e8c1c8213272c4b782c323960422518c4eb184d22be457899e9423407c4c082cb12dd28267ad866d211927b62988a9c93d719c4825869c939f2454013892c923b2b1433684830b6e0b5c3f249078cda241a489c5370a5a241e4b8802712c9240e0e08167075923de6fb887891e725a44b885f10a6219c434e46a99e8a1aa2031c0630a4d237e2988ec891af272c29889aa919724f47439206915f2514457896e813714dc04d8cd4915f272c8d290e510e1224e29b887181362cc242dca7f1185026e43a877f16a634dc04d4849928a25bc4e589ab038614c465e88c290832d5c4b148079cde009c282c8070a0a261241ccda31692475a41ac37312c9201e28288488feb2ffc49c47bf969236023d7ce750249093e161824e8f07438c4e590d70d391b5e7ac901d06650e565ab837320fe21d206ec3950a56292407180dd24bd18d6298896481bb219c06e886c872b19ac4654109939625144b78981021239ca1afc9711106272a084c79514fe1e643bf8b471c4a31b206ec77f0dca0d7a05cc4dd0b5e1994183887114ca1ae436b8109209e12c406e8d0301822bbc05c922d14920f3429592cb183e0e544a389711306070c127c33d1cbe2e62084c5af10e21374332830714ca1b5c0848a5907b61ae452483cd049e158c0d583970792483406086350dbf449c1994635949214ac52c83cd072a307c52481ab138a260c6d1833d0c6a483436f8798849f14ac1e486b909ba379c2a980c115de093c60f8395138a260c6d1833d1cbe18d21cac80110ea30ac1ca876392fa25e4421897a872b200443a8773183e38321afcc1f0f05093e8938853021f0f2c1cd410989ba16bc332830710e204246f385151dd606bc87741098b5e21c426e8665060e299436b81090a3e093c60e41098792043c89f86fb219a3ce435c80690e4e31a4084801506be1a1c1e583948e4f13746b9435fa27e0f3486680e30d7231a408480150d0a3d643c08d871afe17bc393877f10ea0d7c9504727983e1d8c636896912ce1654393410f81c61ae426e852b035e43bc0878563095e0234343839b189e307c3c0880110ea21ec3bf86e50f0731b44998e7312bd1e064e289711306368c02c8afd0c691d8e87b8ba112d51ca603e92b48e4f1c9c43a877f1856161c93b8ba112d11c9e34e835f99a60d7a370cded19d11b5e2d586bf1c451b362d586648d231a2c34685e71a051a0e2e689128cd31b0c7114635867a33a48228b61128d18ce0f485a30b963d122f5c3af07ad174e2418a9c8b872c343f28b6305ca0b242bcc6cb069a2e3a12ac34f04a915de5688bb114d515960d785568abf267c5b789aa8aaf157c01385648aab11042914551804e01fa2a6c505093514a632689c68a0b120c2408994824f14b40934503977e2682154c2a906d23bc2093c847108a213c5448b4f0ffe2f8401485690776049a262c9ad1b0612f62448c06892f07f451f8c3488d3)) (q (ReplayFast.packedGroup 6 0x2aec358846b0d6508c6046839a825b1a8c09686a0836f2ccc24d415f883e171a097c2b10b46086a096c6710be2269a086c24b1a0503fe6be818e80c329fc3cf8fea80771fe43fb87cf14fe3faa01ac5311cd100567ab8015212e393c015883d175a0054015883d02064a3c01a92e70b3e01848b08655108a29fc84b8e4f007619ac338867310761fbc3f9810d22b60c0c83080ff1ae614ac35185ef0be2476c2ef92f72386106c2838313224e0cdc097812d04964932086c015096e043441f803525ce040c947859f00c2458401d8655109a28a47fb802b0ce61fcc33887ef0cd620ec321884514fe20f442787ff108e2a243f58793212e393c2ab85370d4617c48ed83030bbe43d4347907d02af10a424c410d802a01848b0803b0ce61fcc33887ef0cd620ec869855725b100ee081928f006a4b9c2cf806122c219544228a7f109100ae081928f006a4b9c2cf806122c2195442289f514fe213451488471512005401d87eb0f2600ac84b81fd06e607d41798fb90c8a191c1678b57021a1a7c2c6852b097e06642fe915b13be135c5d483af09b6126441f410d964e17ec229858e80ff0b1c16486d11c1e4ba43804061a12e009c48b8103251e00d4973859f002a194c42380610912456c241883f00762962030cb0d002a207c081928f004e245c01a92e70b3e227c32981e905ba1f9442688450cea2b3c4fa87f318aa07f4572839d043500d67898103251e00d403f907a806b040c9478015021a01848b08027122e084c3f580350f2600ac7278327002e0be43268847109a21144288b0b19ae27d45a786e502be227c1c9868f0b9209d41388231036e14b481b8029057e3f9c182902d15ca3f1480480f11656055c1e742bf821a01848b08027122e005467483e718aa1fca0dbc015036e20fc01d909714b2456a138c271057d0e4e0309161002a227c081928f064e005c17c864d10a21b944238b0d021a0cec16f83a701820e4c5e68fe6872706d400a81b7107e425c14e415f802a06dc41f8d0302064a3c193801700c2458417c864d10a21b944238789161a0434013891707260ffc342815f0fe619d47bd415f80c2458400a8027036e20fc28f815f2596340a1ffc393002a06dc41f851f00250e4e0309161002a227c081928f036e20fc28f81c51a060c9c00b82f90c9a21443728847161a043401a90971c9e0cec34383591f2a0b7c5e680c11fce0c14099839309be155c3594327802a06dc41f806122c200d472786bb16f243fc1938d0304de238a193c061258645820dbc06122c2009c48b848302064a3c00a832718aa1fcc33a81b6864f005419387f3059601848b08027122e19d4081928f09063652193c06122c2005444f8103251e01848b08027122e120c08680150fd61e4c01583ff0cda20ec1938f57002e274417c8aa9077a211c422885119a2034458689f50dca2b9481082031efa3c4a1ffc103251e0ffc7dd907a87ff3d5c030916102064a3c0138917090600541939101002d0c9e35d8605004e177c3588b7717a20ca488341b78ca2211c44f87e4821b01848b08027122e040c947810d20f619b47dd410d821a456c081928f002a00ec84b81b7107e2c3c07f8f9f1fcd06de081928f00c245840db8c5506ca194442886e5109e1ffc4238b0d002a227c3c9802b1bd20c9c1cf839d0ada15cc2958413207e476a193c06122c2009c48b848302064a3c32888471512126c00a889f0fd600ac05a8f12836f0d9484b8e4f06061e32086c06122c200540db883b004e245c25b836502064a3c3f58793064e1fcc62a8f570ca221344228a2913ea2d3c1ff801705f2155c014852d02ae04321ffc6bb0c0a155c35a432786ca425c7278303217506de081928f00ff01848b08651108e2b140138f79122d0186081928f0ca221144fa88270c8a06dc34b806105da0b9c00a86710fde190c39383270cf22d3c7ab8585099a13041ff4061904e005433887ef036e1a5c08186930e4e0c9c42886e5109e1ffc2f7883d1eae01fc2f891db0bbe3d2c1828fe703860eac0308570904f211453f8727104d0c9e00a907b064e19ac4228a7f104f005484b8e4f16ae1a845d6883c836f1c9c413887515f206da413d0971c9e0054351836506e60c0c41e4727802a0c9e295853707fd095e1938d0d04ae090a2f2c483151d0be6081928f0b423c4a10fc7a5109e2f120dbc1030ca24a3a0cec675028606dc1b5854301d6087c0ce41739746163a0aec1310a8237c2081c15d002a00ec01a81030e4e063a081c727002a207c2d792e70b26040c17c802702e6155c0ae8017104e20ec35c86b306ca17944438b750a3e3544681801325960cec15883a50fe61e5c1628e1e910f00540ae890b002d179601d8035197210142f28b90904f005440f8917002e00ec01a866d1f0a344468d8c4a82070be4013891702e6155c00a815d002e00ec01a85ef185241ec3368727031e164c2d7881f1f0a4b9c6968c4b10d20eec66b810308091c9e17c8027002a05cc8ad89170a5a122427684e71fce2a7441f42f9802a057400b91611eae17c400a815d1eae005c17c85951e250be60b9915b22c214dc2ab88270d3a21d43c282f918561c9a17cc17322b6057400a803b006a1204244883f0fde139c0c7881f05f2312495a4827802a19ac338867310761fbc3f980190a2a434c8a2472782e6) (ReplayFast.packedGroup 6 0x2eae94d89c4974705fc73c4b95871a00525c8c57119462fb25c2c2b103fa167432281e91482086c2f7874d0d6227d41b28a1c96e30cec42b43f185860fc25b5c2c306e6450a592c9e70c66219a451c94711462c945c34b6785862a3a5afcfef128d2d262ac90bc968723145ac4b3f928a2e1c4c84b338fe22cb6307861100292ca67b986b908712c765c3893e962725dc4b98f5b12692c0e162873a8ddf1a2c67f8a70863b0d9c2e942ad8f8e1f2c50086ef055a00fc110874f15122c34507831c960314c44c34af3934a120c4c54acb92a2120c4a64ac792c612244b24ab3934212244d642978b520a5a485d0ed0786242c3ba877714422b3c54b8c3d11364b1c714490b878607a46ff8de905c2242c064874f110d2aae4cb89751b52253a552c98912e636a44a646e1907225d449c89630dc22d5a14bc5df052d2a8e1b68976817f02fc0414a8b8d6206c4357460d802a155c3068a42950f2a7449f4107858a260a01bc107006d11a6234899290bf307c39c46bf92ce217c4a442978d7e1a24345865f052e139c00c8a70852f1afc0c180670a3a10ec14b803b06b915e6447805d0af20b922aac68d0aaa1a2a47bc8f71cd12a0656a8f6d16ce005253ec0ff09a129ce82884f894e31a246fa868a94470af431d4a19807a1012304c46b0aad040618281008c0f181c3048014941b0174170888f05ca0b241a68f7c910f166437a8e051ef9170e0f4859916162c3461e857f00ba0b8421683c10c8a191c2e1483d8b2a17cc97f86208463022c118482789c2134a3c0cba9077e280236fc5ad03e1174e1658f5d1b0115de6d68b568ad72b7c58e812e898b10f425844a3870a128a21cc5af0872264c27386650872264c89d89710b5e139c32f86bf01722684185894701da1e0426292b51bce0f240608aef0aee0d9436f44c5898a268221cc5af092a10e4183830b08ca25c44a384e1134203b456580191b0510e624a80191a2e360c24a801916c210e21fdc4ed008616bc697908701160fea21cc495110d069e1e083c3004230ac2418671163e17c4421873925b61a740e988730f9e3c8427a80b3089e3662074c595258900ee074803b003214840d386b90d7e15ac21c8827107a24ec44f81c30c8615b43fd87f70e4a29fc37385d30d42038c471c307208520f600c8521034e1afc01d80e90ad61ae421c88270ce220f4241867109c240d43a18dad0ba520f63e88a7f09c240d42e9cb570ba510e64d68483087225c441dc3071a2d209e29889a71276269406785310386238448a88a50a7a14ec2f884e1206a18d441a82c31cc20d341a5882709361f6c54486e50ff2248c84848278c86443c618456b9e3600ea074c03b1e3600644c38521034e1ae44c985310ce21afc4c6803b01d21fdc53f869d0be2262a074c937038614c4338889d121a23645cd84e108ea11cc81a896106e6230c1ca887b01d21b945e6883b075500ee00c8521034e1a1c35c86bf1b0614145b091d30ad6261c49b81c3007515ae6c1889f11960c5441388750faa2e242b58940904f3dac54e89410be224fa01dc03b0ad91f9e19b833103520e6a3dec5f11ed515ae3388fe910ea21cc43c87d516a61f3c3ff8be1141e368479084f51f8e089e7318569028e111c3de41a78ad600642908827107a3dcc2d581a70fce174c00c8505044e232e54e8938844f00642908a1b1276238c11385df0c0a1a2c31b847d224d1f9e00c85211c3220f22b5c0190a42209c41e8f730a0a069c1098315130e258470c89850586243446c89371a562fb40e187df0fce2d4c3e7872b17f21fec5358123175e402479a856b01860104374872d0dfa051c22384f68ba725942e98932907b3dcc465883d104e199c54a89331802258a465c6671195242e544862912162f5a465cf7305ce20f441380190a0a2a7449c893b1fd2238c465822691c70b0c46186711b81232e00c85210586232447e888d128224e428288cb11c60d941c6838b002a111449e859511ce2a24314849b1217172466580b491cf1df43ef8c2d231518a65858a890c51238e00c8521119223f444689411272141446586b30d6211ac2f78557030e24f42ca8c3907aa0f4c471833b14323eb2471c2c31cba032405a881313c61622465c93f1436266244fca9d1275221e4d6848323a521261c6838b002920f64138019107920fe2ad8014907b199c54a8f73126e25844c28505180d20ee1a6823e904f14ac41386af0d660a8c1c6860f0029209e00c8f731b05207e28b801881b3036404147f3858630ea1c9c39313bd1fbe51180828f071e0c4de437b8bfa0dec34f47eb9e2234b21f9c3f3138d021604289a2810f26dc29889a2810b16844d340838106021c04280148e172a8c6964227900e26843858a0d044d1e4e2a089aa8f1b009c4ca4727938e32244e446b59346168c4a84655934e266c4a089c30a5a070c3368c748b1f232c4da41f183e22f22283ca9f1645135e4ba82cb12c512ee53f89f5164612ec6f144cda066297c09844bf887a060c293441383c6002c44782dd02da3af21ffc0431c26041461181a5210d00ae8bf855b0ab200aa1e7c02f00622cbc468439d8d3a0a3c35043938eb62ea40a28286872325c47b58962864f25ac4b3859512d10be64a0866712ad0b3e1c8801484eb0cf416e827520ee4a0a15fcef712a109d6473898884e3)))) (q (q (q (ReplayFast.packedGroup 6 0x226448488d50ada15a40e181c1037611cc49a823f16c2188c4a585cf257e1b721f6c973003225dc24183ed1306111c4f689348d9f14c424185950f7a21d43ea81a70931111e00c83ed1306361c4b989770906111c2988576888f0fb44bd895f0612111c4c08b4b1c11111e14b8c0e87db0fb44bc8981003225dc6058b43088e328a1f6c97912e600644bb897b09060a5c4be85950d72226448488d50dde303c2e489ef126a2c4c0b080cf03862a743ea89ff0a660fb436783c3047d1b3e3cc87fb07561b3c2b64ba389d619924fec30b004e00642758357078f13ac4fe830b17b24ad46f389ef17460d7403e826f078d303e4be897b003225dc6568983181e21d46548978995b25cc4bb84830d7236d4377895f0b9225e4333894b0b3a2e145e34c0f9b0e14c46074ca992e6045c4bd897d0b2a226448488d50f0a1d443b980e916c2252c8528e3f18da15fc44380d11419328e4bd897d1302302c84e834f13ce2c94416886710d221b44a587850faa1dcc6158cd70dca2d84074834f0b2a226448488d5126a2c4c5e68f312276257c60f83711a8a20f462a89de992f4a344f24c6983c631a45b14c0b93020a4c01388c4925f190c49747c99b0e472c33986930c961f247f68b3d13de05fc3628690967b14548cb47c98a2a25f432583bb232e17244bc85a118150fb629d852f07da260a141c45705061bf22d8c7c912fa0ac410989790b2a42946ac909d13021ae44bf85b11e5e211c4268b0b19ae2b3c514857f0c4a088494585868f93009c4bb869305ce25f44bc8899121223542f985f50f9225fc797884f10a21ffc3728b3d069a3ec434186170dfa14cc4ed4b3d856237ac1d6818d16791f2601389790d7226044628b2488ef009c4bb895f0562226446a8935224221a44368cd70dca33dc7a39132888f25cc241861510ce218443587d50f3e1ffc0d084990786325c27c84f5014e05947e48569028e111c23b87c90e65325e298852d1306337c4ba4c93818202fa56ed2e115ba280a648c5cf03d627ca40bc377102d321e2fc92d4990709140eb4c7d8a7a38ca07cc53d01f12476544891d03410ffe18284e307fd31b616480c905c131a632186471c7131562be857b03c61e02627c037029a02fa624c6b90d611ebe3d7849a988b4b6c95640fd803a03f2529ce4b14a51b8634986e0856b0ad44bd4c3b858642d23dfc69325410dee17387be83f719cc1bd414f8b2a07ea041c14f010505360a6808282ab055404140d581aa020a06bc0d70105056e0ad8082817702ec04140a38146020a618c26b0b8d30be4a089311d8224d2616d0e31396435c603869e984714cc7e44c1b811a02242ab83ea93af010c4eb4c19932219b44c34c13935614b44cf4655802e19523c1c8d70f052ad655a893a923f122448f4c0f8d3a39a48f94c0d802e250258ecb1d1315301e83989ca87fb26642ce894e805700ac1fe8102980b070c4a24bbd949e266a5d8c4e709612d561b3826d12612af64e1897d1282426c13689a6949f258c4cf89991ba625d2477c991130e25cc136893682a305440414293852623bc4c041b9890206e2485c4b70a5a242c8ce4a1986fe352c35149fd81b6145c25749d5938619b486f890b804e269a3e9c2c30b32387a3b8c1fd0b32087206fc7691705005e5b089571362005c06f896b0ee2009c4d3866d17811dc64ab89b901be25ac0fe8017138a43dc80d8ae4855b0b0c5de41c59efe0b9206fc0170cf226c418480df12ae26e40e289a7004e2eb400c41c583d20d3c2cc892111da22c43368b591532219c4308647058e0b243c287731e9e40e43cf8ee905ca175407e85310a5a27145d8899a81fb13e427a8165076227f206fc95712fa26c476180179386005c4cd8f1b055a1ae488b89c3055a1ae44e2801713363c6c4ab84ed0ee2269c33885310fa60b0c4b58105061203f40e282fd05fe037c59089b106ca07cc01e859303d22af435047d393860ab435c89c50ee2269c2988671002e266c78d895709da1f4c0828309038a0bf459089b1131a0d942c981e91c7221cc35047d3938a26e44b590f7254230bc50e41c5820a0c244ea81c507de2c823b8c4ed05f3006495a8bd90792449a156c01713363c6c4ab84ed1372045c6da865f12d6164c4d88f81058607f403b90ed0776270c0f48bdf131a0f0c15681611bd2034400989ef0eea293c8938689159e0f3421d8a1904390ab649088b10dea38a4376857d007e1f4a03bcdff0ee2226a00bc9c309da26e408b892111da22c425b8017131a46d403b82f91b6a25ac16181fd0cbe164c48589b080ef005c00c89a7096e46d44c689b90d7227148ce867116aa01dc4b58dad254101de7f484ed1372045c49088ed11620c2481a866512ae26c42c981e924d60f0c1e082ad08ee42b43fc87f70b8629fc4f5401789da01dc1849035002e03f607e906080ef01dc3338f8117bf1a441ac8a071a061a2225dc6710aed01de4b582c3096e13b435c89c521ee467479289a71bce4ad45ec80c107920cec89382df12fa1dbc25d8c1880eb01d403b85fe838b0bf409c8137200e036c0e24bd989d614546f380db22312ef60f48bbc97930b0c0f487cd1ac92f1e16181e91c352f061a782c319212efe35c865e95332a6416e4bbd99ba30fa5d9c3bb1da519a605c866897630e247014bad89ce31f2489c91312c5) (ReplayFast.packedGroup 6 0x1036258840d15de11ec36b84a3070e0052204c34f136e26fc4ae859903d225c46aa93030eea0eec5678a290ee223ec01e83cd081112d62bc84e7136e26fc4ae81e911aa12d44078ed30776058c08d880b8956340c1ac824b066e02ec25844b592ba26dc4df857911aa2714158859903d21d5c3bc86e5025e088443281fd007a046c4b88bdf096a340c343824b227a0cdc1b2838724a644bc5d38946896b139c38b833b224e0b941e480c109691c5e88c80d9095d15e600c8469135a264c4db89bf12ba16640f4892d117a23e442e89cb052e27142bc86451dc2179445f82e7061229dc4d08d8324d63fa41e18717187a202c314880d06961d3c54b8a0f110d1c5e15881e90b9e1a0c50087170dd600fc110874f0e9a1d545448b4f0ffe283c81b8e6301e922fe4ae82b10c8a26dc2cc81e9125a22f447c897124fe07f452083c3043601dc3a7875516161ffc23b8c3c8af325744db885d13960a5c4e2801908d2264c4df88bf05920b1c2bc874f132616640f4892d117a23e41588221118e0f0c1e08a610d961ddc7fc8b8094c30f0450686cb1ff115e60f4892d117a23e45858b0d1da638fc07483c11efa03442bc48bf92ba26dc4c9801908d221744e58297138a2f1c770830908d2264c770895d178e26fc2cc81e9125a22f447c87cd1c7229dc40287f70e9a1f7c40989a11b0630f407488bf14c2151a5e3c9bf0b3207a44b886c9058607f471c8bc70e9a086c4098619186921764c989bf0b3224b445e88f90cf2303c0e2480390ba44820e2c1e9069e2d6464b8a9910ce175c16482c70ee6071481c42a98ff6200c5a986e50052150c81b82a9256d217642e88669947058c08d4c5f8fa6204a364c6c912e1316e06b84ae91ab25744e289b7139623542e5834f0c8a202a61fc331070e0e1400a4c0f8032438a075c0eb01ce27825f5cc13180226425d1c30917452f6674e803494bf205c52f811c8f3b30344d3899b12d61e741f34ba789d605e406b8132972b07a41588b69867a450a5a5d0d713792c9e156896896271fbc0ad84a30a1e3dd400a90cf19f529de082906094d30f042bf4a318b2e26fa509caef0dad27fe2968da7206d27f62e789f288e314bc238856893db19444b649e58d5e1ac41c5831a93b7269c7ad8c0c91ab272c4db89c5164a25721a4c5f514d1090e1a485d30fca1ce43e6820504061e5c3c588670ede2e6419089e505be05a412185d1218120fe49d80cf130d20565ca86b28a8712242a180eb098518f61d682a70c791d8e18d90cd061e0052353c3771a8d0a362c6828d0b0d0fde7b1868080571af41fb8b49005502be2968847108a213c5628b4f0ffe1a0413280ae8637156441f40af8f9e12242618c5b0ada4bc43f284f9031602bc5c7831b22dd18ae0ad80be8c2f154c2a780148b63033c3d7456b8a9618aa2a3c5690ada10ac5d344778be6185c76f80b6888f02ac75243ed964e17ec81243dfa5c61932179c54706ee1a8215bcb0b158a1f9413fcadf05aa19fa105c3cd0051079e29e89da82d71af4832411b82d60fb489b816b004e25e408d86b91945046e1f68a6502d6046c89b83ec823725ec4bc894b0b3205ac01383ed023624d40f38dc512be42941058ca30e9e1a44586911a83cf25ec4a5816b0d7216c48538980823725f44bd8979129616640b5802712ee045c08d86b90b6226044af9121213a07f40f3411b9296045c1f6897d056225ec4bc859902d6009c4bb827f150242944ba8ca3091214b4348833b0d4e1e643a8877316a60884172811b098509fe2738663022e0c320f3c56b10d2079c0ee847682d709fc0b58979088e260c1f683df12960bcc4bd895f03fa16644ba89830a6e0a5c605889912121dfc61592bf056e07d407980f11ec216321efc95f12ea0a5c4c08a31013624d2179c983088e0a5c0b58975181614dc791827f87da139c223829707be111c4bd83ed13060a5c4c089790b32084c852834f187e1dcc81c8c5f05c905ae223829712f60fb413f897705e613740b583df92960d5e183835682d726044c1853112f216640b58213130225e4605890911aa42941a78b59192e2a6443388610baa191c16482c70ee640e43cf80fd05c90bce4bc8447052e26044c183ed12f603744a5859905e503765f580dc85e7257c1f6897b03fa0f7c295913f14920f34071858d10362fe441c82f287bf25ec4af81fd07da137422382971816260c1ef80e309aa0f342c68a2910ee2d1a1efc447052e302c15bc97b12be07f44c188390ec509fe1f68979088e0a5c605898312f609fc4af82b7129616640fe84dd10720f7c2c683cd227e135429580e30ec72da45a343df903628a45fc887705e638945a342b7852e26044c189fd01b909fe1f684dd088e09fc2d5913884ff0fb44bd89791296166426e8447052e302c4c0921923ba29242a991e30c0e325c53b85c904fe16a48278c1d07be036431d82b700d1111e4c183ed12f625e44be8e090b2a17c44c0844712ee145440a89ed12ea02e426e904f077642942bf9219100a0f34525876293db25ec2f8881507da145424a89791132242446a84e72276379c4a580d90562429406b91191be624d419d8799142520561f6897b12be20544fe80b9126a25d4449d0e51125111e4bc897d12f6260c29886710be21a7443a8c2b10ee335c43c87ff12f6260c2f885951c8a)) (q (ReplayFast.packedGroup 6 0x2240458c3f0fcd02564d382971351024e3c9899e80df1f0420a406b935625bc4a2891f133d006e023801b1d760102025c047003600b450140478812249403789150032011c49489cf00d6024c488835f1202026c025406f80d6024c4888409124a0d7c4808095013212242348b910ade24143fd87d522763d6c486406b91fa1024492835f16c22402023c409124a06dc023891500d623f4036c4eb01ae379a035c093122210244928047036e273c1af89011126012e89d8904808f06dc204892506be2404023892d00931ae45324047808e23f40db8409124a024c488835f120219c42a0913b10e22412023c1b70812249414b892106be240418584eb009224b453780468093102449281b709d60d7c48086b91f31011e049891100d601b4024806f008e012c7108097013228d2127c6b9152906de2048925003224544868297012624441af8901013206dc06788fd061611a485687fb16a638ec1fd41b78812249400c8915012614144868911013206dc8564093881224941af89010cd20c2c47e824f125202e400c80931229093e1a784390f2e2b143408fb3049d19a61af89010812345c492412585b604922d8c6a10d4619146a7440988121942234c52d0a6e273a1afc35f124a01ac036804900de011c0258e210b3e193c204c409109d11962758e1518de06940bc40938126025448684830b610d7e1af892908d224b435c802700d601b4024806f008e012c71082971242167404b8095013211942f78c49185214ac334884b0b921a2c5388067086e171c19490d88cd30d7c4948469125a11942f78c4906ca1ae404b806f00da01ac025804700922f7c348864112120cec16291b088cb0d7c494806b00da012403780470096388414b8465124111a6035806d009201bc023804b1c420d7c4948297124217c4232c59d1e0a20c43a88d8e88730d3c43744098ffe4bc21afc06b00da0124037804700963884109834f10de1e643a886410b322a4a127c66d139d073e4d58d43133d04d644b856c81db26dc2048439049e27144df859508ca0d7c24a8409117a23e44e585cb01da26b455990e31b06200c3f590a918960ec47a081cf22761e9c09a897081db093c4e289cb0b9626fc2ca846506be29dc20480ed09560eec2bd880d160a47fc204835f227625c453b84af01822684535894688cb0d7c127840907c716bc334435f86be29dc20484650cc90d7e2d78408849f0a5c1278993003211a41af88a2849f102414b89cb0c2a084c45e88f9049e26b4871835f128e070c89d834f16b20fdc4b8886110da0dbc16186e515320eb45d282b3136e1da40f18e070d910d7e14b840914ee0f8a127ca7701da12bc060835f1306035c4a381c3081244ec127897086bf29dc204829706be0f8c4a3435f81da2c4c53b84af022e0304076829713962bbc3f7834f0a1e0d7c58687971eee33ea53bc4e70812264c27084ed0872201c45149e1803e1b6437a87330da21f9424781488d9b23c445a89e087670ecc3f242698c9a211c5448a0f19a24b1c7be40ed804e26dc53b897104d2271400c85151396172c07684eb137e1b343c28cb1077612c40608c6a8d9b009c4db8269138a006428a89cb082f172c64e40ed804e09a400c8515220a29dc27889cf136e27144df8595128e272c4b884090d8603b47b989a081db070c2e5825111f203b46558c6b1f1230ec4338869019611cc23a83710f0a1dfc66b90c284d300640138297139629dc4b884090d9a0c2c4a381c3069e105c4d08269052620e41fb4269804e44145698365072e0e6c61d80e304d22922569d1051b123d6479c8a48882f009c2048a77220a1b34185829713960d3c4a38971096e376420b898306ca056c7ac46cd804e102427386cc94ef009c2048a75a2760062530c15b066d0b5e16b8c46948b11cc2978568868b0d141434a418792396212fc64d14ea189a0a5c14b04bd16f61ec8dfd07890e4e16887cc8297052c4c189c9138a47ac083833d0b7a264c328884716162c3416f80c1136e0e4c7f68b3d0776172465889be872727243288845108e213c3ff8b0d17260cf416f81e303d6168442886e5085e21345148789125a22f447c89ad1b6e290429789bf1c2234fc1c94a41935a16840608a41134215b462181b5128e304414e4a4189121f322dec983067a27243288847161a0b7c06489b7130627243288847161a392c5c98b0b138a24b445e88f90b4232440f189fb151216f4604414b939227144db85a10d8a24b447c814b17be264c2348cd10c9a211c544849b1482191405a8a170676318486e4a418d8a052c5ef8469132627244e289b70b4219344238a89093629140648a40948b2f7c06889929483052c5ef8469136e16844c98cd1135a0c5449688bd11f2193c4238b0b15121f3c6cd8aa9192231a452046898c8e0b1c7be849885030a043444a418db21bd439986d107623fd22d3c1e90b4e27f4088c1110de923ee0bf80be91ab035c25848bf84e605fc034488782b6143c64d8c788ee34afc2fe837520dd021e04387710a62235c42ec81113491dc629889a68af32f841dd8569148a2f4a25ac8790ffe21d45a987d517c22b4c7e38da1141e31c46e0440992ba26dc4df857909ce12d414b85a9139610245d1804523d616a45d1829713960d3c273859903d210341dd8ed32072203c43387792615) (ReplayFast.packedGroup 6 0x191c1a78f1495d71f6c3ea877910ce2bac7d9834f01da2dfc0b5896495d7268c5cb89a695bb26942f889510b3a259441a81fd156743a434f4aad838631ca1ccc0bd16b60e62549c33d12a23a2c15f43999eda1abc1cc86b285230234044855683ab074c0ea829094ef131c3a4820694df1ecc26343998732183c1674a6ba3ba418252ec1fd143a3ee41b28cf101d927c64f8841494a717bc2f88c4901d928fe61890d88733432c1cc4a359f5a158a517c5592199285e046860b1445018e03380628d0b1a1492489ee941b1a3c13c8d029217242c4cd4a0386ca44f2123cea9048d28062ab8015238a1aca3ced09b0f3927ee08d836d1ce630ba43fc9fb0b4621fa4fdc9570b3226e24f8c7b9099127ae03d876d05650b3e1c782ce8887110c034494b92ba00d44a549e997fe24f2352c46901de1502063c64b12a6031c575422982b23d6419988fb06c507e60ac89e90a16145494f8f59004e1a94360824b012e09bc02b8387035a144405f85bf094a035c2a8863909a6052c0fc82288d4b05644f4850b0a2a4a7c0138f590496025c19d8387035a0d940768397017e030425280d7021219ac340886114fe1a844898b310d4927a60d881af1b120bfc58b49e38586487217fc15906663d6420d88fb00d10b3617f82fd03e60b324f0c1051f2e43ea2f6c5f50bd9277e0ad850e939f04fc3e6492d933a46642968027135124a669286f50b0d15e63ff8578924b1f4c3be406f80aa01ba490c0ed1b061efc43a85050e71245611f8fce92231ab4399490d837603da166c365059924262a08264920f26c414b89b4920b11a413241b7836e26ba352ca3f133d0b363528588800b00141664047800a011c4f046cd808e1b32134c005008e09a2344c047000a1a222d3c0470b4d04460238110896b001425a42a9808e0aa2075c005008e03aa23bc047000a11da2a3c005008e151a0e2c047000a0712121c04704850d26002804706912406023800518a90a0e0238005050523f6023800515b903f6002804701f91a0e02386828c53001402386288f03011c00287808827011c20948e7808e239a2e1c005008e170a47cc047000a283247ac005008e27aa03fc047000a01fa301c047000a180a478c005008e3df205ac047000a02d22dac0050b69027e0028047013d16060028580845b011c11648ed800a36e2474c047188923960028dca91c3011c71445dd808e17723a9c0050ea523760028c3691b3011c0028df2906700140238832847f0014023823e91a3011c0028a16816f001402380b6837b011c00281bc919b001474048c9800a011c66448ab808e46a2451c047000a2df244bc005008e297243ec005008e36c2438c047000a430a437c047221d212e0028047215d1f8e023800513e11f060028e068f27011c0028f868e03001481446fd800a011c4fd46f9808e001445546f7808e3cda37ac0471ec11b760238f3c8db7001473f46d9800a38c236ac047000a294a369c047000a38aa208c005008e1042368c005008e39ea365c0050db91b2600280471b65004600280108d5b00143694669800a2ea2329c005008e37e2304c0050da1150600286ca8993001402389de898f0014023870088d3011c00286fc889b001402386da8873001402386f680f70014023807a8813011c36c43fb808e1be202ac04700a90f3e02386f48703011c5004265808e2e3a12bc0051b79088e0238a2e843b011c4f141f98a06224c5af41b792aa2c9c4de41678d620ce40d58608827f088c4bf40738b5a100a019c1b7181500c602380050f120b2c4f48b2306f2378c7de838108ae36cc03d80ad0ec2095a017c1f9040a2552016c99f027e2642004c66b120d001e2418aa8800b23a40048007000a237401688e50b323dcc466402d806200b496d881b0eae239420492db10362fe40048007000a23746918307079d001e0038009806600c44788a7b11c9001e00288dd006200b4472800711f200244768595163e206c3ab8bf9043a2bc4466883b11a1002600388e5052e23d447c8031006600242c690191025002600288dd005e164c2cc88cd18822d8418388c911a2070c1b98c3a800f23940188033004e1ae435e88e111ea23b42ca86ad2241001621c800511f2001c00486bd11da1654472400987f62384244802f0066001c29684c90fbe2a2400288f9087223942ca859911da233489b866711b22e1c464400791e20fec4708489005e00cc7f9400587f62384244802f0066150426487a5109e3b2c01983fb11c21224017854109921f8c51487df0f9e2b1433880730012001c002887d08d223b414b88f509ea13e41328d2d0d02175c2ea8167118109961fd88e1091200bc019854109921f8c514846911da0a5c47a87df0f9e2b1443e80470cda34b434084f509f2099421381670da910e61fd88e1091211321fdc3fb11e2009c47c8033005e14dc55684c687f7006401388f907f614dc21c87e316a628a43fd887508d223b43298bff1191194e14b88f5174633544684469806200cc2f885908873009c47c8537005e00cc26343fb87f623c421c85a911d910e601980310b2616345148877089a190c24488e1004e325447c4409843a23321fdc64b0aa2238424485930ca62fcc78042cd859a38f21afc89f130d05460a880be836f231433a89aa813719b42c389a481330e340aa8332812f))) (q (q (ReplayFast.packedGroup 6 0x25bc4de89b524fa125a05ec2a9133e009c04a8489017a19642d7895b136a0ff408d80331b510ff660d820f19b50aa605e86590b5e29aa0b3c95b136a49f41588315067a219474b8775161a0dac567879708d208846fd8efc817b2a041548981071202f435885c102cd0aa66da89bd133e25140138095091230142d7895b117219d42af87f707260aa2171c213004e02544c88483153a033c7ad8c130a5e14cc3d787db1a2e010437283070dd225bc49184688487178c04a852d013a0e6412185e31b061af448582b1012a19b417185ef07fa0d3c5ac886910da335c37286250bd3159c1d642e38bc6360c12186bd121602741cc80950cda14ac35b8365080102762f18dd109ae084c2f180950cda090c6c186bd0cf219542e5859513ce0d3c433886910c220b43c28c2b19ae32c456f85e9013a078c29984c709921f0440882e309ae29dc2c648118cda0ebc33482c90f99202e06480d11211178e1218679004e1b0c40585ab1022244c2f1811b0032317475a879710ba34d2405c5e31016046a408c5e3023629d4405c02702c5178e01380ed0cd6090c33c86c3003207e429585250c0e178c12585c702b610747ac8b59002a0d9443384a30efe244c5d0807101c6324a121c52b1022090c5ad889f1b05135e42e8998873321744a7424390ba19e4281885d13322284485880b02360d0433788890a56009c3598399012a0d9448984d71e5213cc121480b9022202c44fca630031202e295880a9113242c2e5899710bb14dc29680ed004e0252405c80b1b05204640885a901da14dc33c8502902314ac5ad8811004e0254296852b0cf216bc1cc8bbc902314ac405c6b30d5e0e343078a008f4f211c4228e1113ea2322352cbc5109e1ffc4268ffd03ba10a41e286a50f4d1fce49d8b9d12ed1e366db8d8713051cae060911e8dff147c18b46e78afe0eec46a4171826605c405f46b58b2e229a2d2c99f132e266c28191210f1915568b3864e87e316940f48a9a86bf35f42b28557034a04e20fac3051ab503e61a48f50812b07d44d380f912a20ac409683f113561ae44d1809517be1a4408d833b03d22a4c162914312760d9c6e28964812b0fc44d5812d0d720d7c346855502ee058434585c9130e07d44d380f912a20ac404a89a3114a07a420b833d0696046c44289650d6a1e143a887731c7e1fcc08846b587e226ac09686b906be1a342aa8177134602540fa89a701f22544158868b0b9207a420b833d023622144b2834b02c222943cc8831173e2f9467b86cb0bea26921afc1f5134e03e44a882b1025a0fc44d586b9012a268c19d835f0b9207a420bcf450f3220c4048435f934604b41f889ab0d7229c44d2833b03ea269c04a80f912a207a467f841712ca02f46da8a810a560d7a20bc2b10586125c8a1836514a50fc61f881f5134e105c4d143f183ea269c4d185cb012a03e47a7895083eb03e44a889a303d20a5c4d5812d0d7a18143588ec302360e244b282c31aaa1dbc4d289f514b9025607c86b5134e04b45ae893b226e192c04a89870e5626aa0bac175094504b607680f912a2268c32581f5130e0fc48718d87012a0a5c35a81e9134a49cc2f889651ab2172437f881110160eec1e4857f224e20143478a7f1a06280c09643f181f2328c076864b0dce02544d583f10c961b9c04a89ab069e07d44c38bad061224ec0e1883f1b0631ca41fc4e724320f6c93691dd0ac61c8e04483871fc51b9e07689a30dce21744d546e783ea261c32586e712ca1c8c37f881101f225444d181e90d6a03b44d285f10d3a21d440587851a412046295926d1b051c8e0768aa3023603e44a882b116ca268a373c0f901da0b9c56e41f581da192c391809501f21ad437389651346254445288110c8619140f48a8f056207a45b5834d0696231c1e181110e9e1d3454489f5141e07d4478481181da192c391809501f21b9c56e4723935603b437383f192ca03e41f889508dcf222437389ab0e461cac49d472381da268c1848b21134a20442d489a68dcf03b4325809501f21ad444489a3092a2544452889f127620fc4d282b10be2170c6ac87230f2e204c41785cf0dce37ec89792bf0c4a065c46ec34d0d95227e07c88368af31f545a985789113360c4ca849501da03e44a889a3114a26942cc88891356303c0e24889934a192c04a80f912a2268c45288338be23fa4419875286bf14141af48838dda131a07cc0f9130e299407c898711060a5c2d586bd135603b41a78fb310d621b43ff86e518ba24ec0e18bcd106a0c1c5608d830ad9220e07c8987110626ac05c86b9132a03b444f893b0616222244fc0f9130e224c4b283071111220e4d289a71346172c07c89870c9622942ca834f1956219c434886d0f0a1dcc6158cd70dca03a456f8cb10bda078c37f8c27227624ec4b288831e622f34065878106e220f426448898c961bfc65740f981f22d8449d472b819e045c1a78c6710ce2d643228ab481f32bac4d580cf022e12544d188dd0fa21f6c54489f50e561de437287f900ba03e44ca85051112259454a86b91b06227a444c0cf11122b441cf8b7e81f3192c04a88a51652345c07c83070386259441a89230ae63f5436548dd8c962bac4d58095019e268c10988a51712126c4ca86431652345c18388dd038620d43cc87fb10ea15cc679869e95d7033c575849b0c86) (ReplayFast.packedGroup 6 0x218464487d514fe1e7c1ce82f309ea13e422884c915da1ee408e849f076232fa08ec0a702ca051a05ec14915da1322049c1e916cd01fe2cc81c480d7172c3e887d70faa1f34510886704fd017e02f899102ba267c00c806b11ae04b424189b5137a024c2d48c0f1396064c4ad927d0b32231c1e0807f0976039c05e896f1d460134184904680ff264445c8945167e033c6e387d116a2292c5a783d5023a01fa0c9c05f132205744cf801900d6235c0968483136a024c2d48c0f1396039c05e8ea3009a038c4718c0682bb017c00c806b11ae2644096848302ba2a745b0894482bb256c02f801900d6235c4c8812d0906303c4e5815d0e72371c43a89450d4220dc603415d936a07a44de859900be006403588d7132204b42418c0f139622e40ae87d10fae29fc525879f1442321435084f91da6064c1e0807e82bb024c2d4805f167e0b0c1d4896e8127017c4c889b500d6272c4e189bd00321e0c04380930b2a04b443a895b24fa1e140d38ed28127024c4b782c300d6017c607899100321e0c6ed812c812720ec02f8019012502f643c87ff10ea017c4c880bd0ada13b477a894481cf1f7c5a98a8910ea2f8424d83c111e902f643a857910f1024e4cf809300d604b44e58b4b1ed5024e4cf806b139621d45a981cf01260f544de4093936a017c4c8899f00d604b443a87d50212303c8e889cb0126039c3c288b9017a0e040ae89bc817b26d402f8991133e01ac09688750faa042460791d11396024c0738b53039e1e143d880bd02ba43441ec415d81d2270a084c3c317c1039e43987cf10ea1f5424d816509f102f64cf806b025a272c43a8b530262038c43d86e510ee024c02f91d11386303c4c889b51172039c4a280bd097625ba073c7d514be039c11f84c90bf20dd439c81d511e2127408c83aa817b01ac02f8c0f136a0c244de89c31396435c2ca82cc80ef0bcc1ce84c880bf01dc05e84dd00d6017c084407780be02f403b405f80d6272c0ae805f23964384148cb1303f2207c88286071aae092c0ad85c70946059e20e801480bf017c4cf84dd00d605741ab80bd02ce13742d48357008a20fc2068b1309524774315405f89ce01ac4e58537136a26f405e894511720d5c4ad85990ee2017c3fd87f70ea230ac53f87931fee013440b869d0b0a132444d875b232a0c54051824524ba1bd202fc0bd00d6301402f89ca82d72b64234904082bb0a444ad806b136a272c4de816b21c61dc44e1812d0b2a2d2c05e894511720b8c8498ec70552267c7fb888b01d60572171ca2910ee1e0a154c06b1396139c1489275079a4862148c06b02d604b44da89c3137a16545a589cb09ce44ec4b78c07185a0b0c7928875133e1dfc6158ba11476161a0c7c4e7195d05ae035816b0d8629920b5c06b09ce26d44e189bd0b2a2d2c4ad927d237e05ac4b781f9137a01ac05e8945092a26d44e588b916264414125815b14c2128c19d80151bf62b343cc88d9133d05ae62f8c34817b02f40358c5d0b561b0c864416780d646fa05ec06b017a0c245d640ff814e13e205ec96f058613ac0358c0712b626d44de8925143901de457806b817a01ac35e8b5d18422d6c30286b1128a267c14881b1092e18344b7847b02d64572035c9b5137a02f401389c30b2a063c2f785f30bea01ac173807718821384183914102ce26041c491511f6e35f412690131e86020c6b1827702bd01de05e806b075226f44e1818f0bea17cc2f789b50b2a01dc273913b008a059c4c091511afa0f7407f4077817a01ac1d48945133e009c5f5406b92de01dc4a2806b09c21532035c077128a26f44b789c3031e17cc2f78027012a22e460282a905c60b0c0358581023600cc5cc87990f2e1dfc3c48e11115628422c0c027145e289c00a838b049a160480942a9817a19941868077936a26f44e1859500ed063e4da89bd138616540c782a9128a01de5b080768b030cc405d80831ac6149c60e455f97322bf402c42a99386063c2af8117180a26d44de8595055202f4171896f004e025445c8581079a2f9c4098819103630ac5858b050ffe1b9441880e9124615b4722852b0a5e14cc41384c901c62ebc1c0458189c2045c2688a5914fa0c6c0718f39007a404c091811b0e4227d402c455f92de153624b899e831f26d44de89c30b2a02f401380950abe173c2e685810bc6304c4cf83a9128a1534273913b187201141e6818f01fe455c1b283891d2d15364cf8c131172264461c83d507a62ffc3fd87d516a630ac2a688b3019a031447443a989da0ea22f1c581017a26d44de89c30b2a22e46208309060e25144ad927d0562178c4c88b3f0e9b033c46387db0ef223e22f1cc412282138451782cf031e49b41e684cf060607cc10d8a3d0b1516064da89bd1386165405e8027012a191c2448483133e264462084e1145e44ec8a0818f24fa0f3470b881317cd157e4da89bd13861654349858109c2139c403855e8b0340d47d1455f937a267c0138c13012a139c2768c39132225141ea8bff0ff61ff43ea8b5319ae153445980cd0b01125e013891f01290ff640c881b0f4a1d5c3728855173e220a05ec5af0b5202f42c9807792b625bc4e182b1137a07f44da88b924fa0b0c24b812f00ee17cc3a7874d159e469c5858b0d149627d43cd8c3d18ca0b842c68b2f173e17341a683af014a23a2154c95b0562)) (q (ReplayFast.packedGroup 6 0xa5c4b5830b12920ac408b889512e218d4338896703d2168c0db82f9062a31b407e834b069a0d5c1e1826502221cb43a787550f9e1ffc7908c23028d0d5e4b0802b12de0a5c185801912ce25ac4a481e90b4615fc4b28961005625bc14b896b100a29fc47940fd92922584015896f052e259c0f48c6d12e219c44b586bf05ca0b1c47985a303d2120c43a88730f0a40e47a287cf1c7e173c07e42f992c200ac00c896f0ede29fc1ab41b792be20e460f8b6880db01b40db896e80db01b42758297177e25c44b582f90be225a217cc4eb0cbe0a5c1858949177e259c2d5896512d6168c0f482f906761a1c228839110ea1dcc81c872b05c91146275865f0d0e0a5c4b5830b1292168c0f48bbf12e2413c1dd903910ea0d5a17cc4eb177e25c431a830b12921a3c68181ef05f2114408d824b048e1f9a17cc4eb177e25c431a82f88b5713ac34244e589d6316a17cc29712d619945df830b12e2252477c811b09ca0be404a44e592c625a44b5894912e22254479887512ce07a441988d888a30a5c4b584e5177e3be44b84357852e25ac4b2869311e503963388b590e5e0d3c54c80e505ca191c16384f909ea32240b2845106ad162e2d58c5c8807009c4b289670056258489b896b224221b4372886b0ffe21a466b886718561e142e584e71266070c0048969064e17b44018cb1077619544a485af069e2b9c0f183650cb617bc308860f1a2600542378473030e100c53b83cd0b15196e49981c3171919560158961226e25ac319c009164906de015896109ce259c0048c27129206dc89b8b2512d506de33c802b12c2139c613894912ce00244b88b59069e07a443387850ee60b9406081b703d23134769460d8c1a2852315cab90dc51836681826f0dfe1834013862b157618145bb8a3e8c570b3c309c613146d1836891911c8c170e341c580150c16177c51b84630b8e0ca434545f992a2009c4ae45e38ebe1f022dbc20506de0bb22cfc8510dca21144fa8371053e0e9a2c0c9d110a21b944268a29108e2c342cd8d0505ba0b1c69f82070b1115e630c8349031b0e940c683ac8a9b167c0fe8efb0c9d151e1ff893e895b045c4d789b9004e2694456898b0a9a00ac26b89bd0d72199c6da895510fe25a415882c303d212b43cc87fb10622e7c52285791a1e17242e785470d1600bc1b78b708af31a4c3018d4b160e34222a6c98b005626f435c8117135e26e47cd8dbf12aa21fc4b484ad0f3220c42a685ef18b227948b9454d8562262c01589bd0d72009c68785c90d1629c419d8cff074a279471a84bf8c220c6a256c2c312aa26bc0f488ad0f0a1d443b98e3f1bfe37a4088449788ea331a21fc07b0ed9105642787ff108a29fc63e43f58b2e1c1480a8bd487bb19ac03b870f1f6621ac3ff88670ee60d3c1ab800b058e0b7c5ff80d286af3ecc430879f0cd61a841bb839d069e01dc2638aed0f8213e408e835683ab284c25781d509610d5e78a82e38592051a06ec0ed0cd619e41a7802b06ae0374166c019126e25845808c8e81bb19e41ab80ed0cd603741218fb310c221ac53f87ff16ae2ffc49940dd8cf216bc32f86c306ae03b410880dc857300542b184d321de3ce425784b1097e0f2a108c5af0cbe1b0c1ab821121e208c41cb80150c0e0ae412682cd0b5e43fc21f82350c760fa41fa922d09610b3653083cb146a494c2694211942612bc2588ad303ab10f429381771449059e0b385c6826f0294177412d932e2c944a74093882a3fd2035c5690fea11bc5ed8bd2805704b40138095026e00ac0ea806b12d20b0c166406b825a009c04a8137005607543368483092a024c2d782cd058625ac401806b03b21d0c185804304210b360968027012a19b42418dc72152172c60641d58cda120c81d8e931ef1062e38c852f0a66132407b8f34812704dc0968027012a120c0c5896b002e255c0498940831719b42e5880313c642a2015c12d031604dc01581d485531af413fcc7b16920c6c40a402b8586307c015896883ab04b401380950cda120c667418b826e04b401380950cda120c33c824303aa185413f866d09063de4433886110d61f545a9879f0ffe1c1c24d8be1141e40dc27c856d1b42062c39c92a9023a0b1c488427f92c612b42d241d583aa04b45ae801683ab07540968027141202520eac137025a009c04a866d090624cc0e2c2c3199d064e2128226826f0b9c0968027012a19b42418137048607540c986bd038a219c434886110d61f545a9879f0ffe126c27c856d0fea073c52280a703123bd472b822d127e24f42e581dc838b07140c9865b025a04dc0ea8027012a009c2db8b4306760e248018884832709fc183812d03aa009c04a848303263284954811a84ff075454a86610b52064a0eac4ed038b0d3c0e241cf97fe30320e2c12d004e025409b82430906071433c86552552046c1c481cf05fa038c33684830b6e31cc433886110d61e143ea8b5318561e7c3ff87070932283c963903709ea13e45228429076226644cb8b73031203a447441cf86120c1c0c941c5a26a04b209bc12d09c244d42708137206a064e0968027012a3de4433886d0faa1b944ed834f209223ac3198930826f0c2459084e5020a2b8467e813682bb17ec03b412d81da057404a85311d9219e424a8c0f0259039e073871482bb125400c412d8a62120c7d9834f10ce) (ReplayFast.packedGroup 6 0x22944d181e303d606240b483a10d96189c34185cd0eb21f9414380ab008d0626452806c82030c540538aa3135a0d9c1ab884706d20dac1b28b0d17260cf442886e5109e1ffc4268a2919ae046430a88a50b8606241d68ba50562268c0f181010a5601b2080c101134901b6728806c820325444b288a50d6e0fac8ab85ef002a16240f98a77040e040441e87450fe61a0a0c4c357108e2c3415f8357108e0c54053836712ca070c49d81b50c860b1419e8b0d05be03044228b4f060a0ffc698899501c616ac26140a786ae211c5868b93058a0cf416f88510dca21144fa87891616046481083a7074a3b044a882ab134606d40b4833d058a02544d488a503c616840ca8eb1063e062405381490e621ccc396860908121a0c1df857a832b02544d485a1018222943b0875d0eb20fec341857b07860efc4c38609014a030c02c893b12ca13a40fa4119867a0b1418a8095135204644d6878d154608546698e6915c602f41d383a520460a0c3868357108e2c343c482df0daa04840e081c31d9d02f619e82c50f321e5c3b9878905be0c840908289032a029c0b280bc842b0cf4162887510e621ec3b98af90f121b945c982df0c9e0c8409083a720420e9410b816904fa06240538a828233269c18a81190a56114208cc9a7067a0b1418a86350caa25941b38357108e2114428849d0b3e2c344fa86e517260b7c677805920420e946ba8215014a04642554655812a26a420b8eb9135518d604a89a90ca2211c4288eb50dca26ac5cc841712c918ce312862304c610ac1c046118c2a170e04a8085135116ae25b852b12ee0cf404a89a91b0619446718535108e214424e8b0d0f121b944d385ab06ca1adc2f785c3075a159c0428fcc8b8725dc1b3896506d202544d482c5067a19444238b0d05be030424e89a7109e1ffc5448ce305620abc1d089510b86058472387f3130e0c1402190308b87269c45286cb0ae516ae162833d05be2e4c7ea9021074a33a4155807b0ec216ac0538eb1063d16ae21c873308d21c3416280951352229406981490822073418f449d92ee211c75a89ab10a21b9442289f5161a0cf404a89a9058a1854228852b093a105c4b289a506ce167c2db8ee30a6a40844f583a48b471d94159449d92ee0b1419e8847161a0b7c42886e5108a29fc3c489ad0f1a2a8c2a583a5074e04840b48701014e3b42228c977012a26a424e8651108e211475a8a7f135639a422889ac895703dc159876b0e39127604a89a9067a25941b38651108e21144288b0d13ea1b945c98cef074a07640f98215054e1b7c4a844518d7628541678365012a26a435d8977067a194442886e5074a0a9c2ef8612882f40fc51b82ce88070aac0884391812a26a42cb89a486af02546dd430b893a261a17cc9a3004e26da0fbc90f0ced06de4c88fbb131d063e43388610efe29fc350905282df12ac25783c901b201a2097c515110d044603d879081fb13a426d802712c624cc4b28cc3007a27b203ec58d051a29da036c6cb0ae100f603e8971007a25bc03689490caa259a01ec07d12e21ae407e84e70cc601b401e830c80fb25a4036894912ce04444b7829712d61a4c03e896511e621d461592bf10f61b9443c87ff0c6a03f401e8933112a04bc6818251225e37ec5cd837711b904be088896f052e25ac349807d12ca23cc43d86e510ee335c4b485f100da25244b38599007a24cc5f28bb91bf501f64b4811112de0a5c4b585f112ce03f40368949007a139c95a830d1ab219942e4807c822303f44b486791dfe01b401e84e70b5232da07ec96700da00f44b4894912c200ac4b7829712d61674499801912ca120c44a874303d21d32036c0fd022201b426e896f007a100c06e4111807a24cc0e180fd12de00244898c7481fb01b401e8933052e02e448980fd0c862b1c01389711d121efa07ec03d126601b405c896312260a5c4b58969112a070c2b687fb0fee1dcc5a98a7f0986130453284e707aa0f4c35c897111e6375404a80eb1bce259c060888e80db00f44998961003200ac4b2896f09062a742988b29122500f6088806d0cb203f40c7894900da259c01e896f0c6616a44b5406d81fa13ac0368664807b04444a4896703d20a5c4b582b10d7225c407e84eb12d217c46ac85c9007a23cc3948094807b17c42d1887510ee1e143a88c2b19ae15fc11088430c4a0eec01e8d18822303f427590c90cbe25242d4896b12ce18cc4b78bdf01fa13ac4b390c9129207a432f859312be21943ba8a210dcd03f607e8b4d12ce2584015896f052e25ac44a86b912e225a400c83270be2259431a84830ce223cc5b0887510e621dc43d89490f0a1f5461581a70f9e335c37282b11d8e32c424f884309f213d472286250b9e029c22483b51206230207ec96712c200ac4b780fd0d72006414b896b0616252415881e90b4604444af833d082e1724377411192c200ac4b7829712d60c2c4a485a303d203f435c801912ca120c1588117112a25a4088812f0afe49ac406880f1616258c54b8757105e279424f82210bde034401f86231c8a1bac2e78380825f168c0f482b107820f0c097874f0f2e088401f86e90dda150463680c90eea1ddc51080e9079e240c0e0834d02dd04be1e183c11616170c074880a8223168c0f482c703ee04bc3a78b0b161a2f8c2be40fd92c200644b2802b12de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19444238ac519560d3c55782630c8a2c3416f884f0ffe21145a7867921c6190c28686b10a561b1c2b484c10c2a10ac74742d9832e19e487184511189065e04a89a9032e3eec4d54197812a26a4023819706ae211c4228b0b161a29fc35389a5190a4b5c264875b13460ba416c82c703c61c0c885824485b3065c04a89a906ae21144fa82e915e22594452884714fe1a9c4d292d7134629ec10b8995079a165c64284c915122c2c19187cd059219a41d791dd0afe296416c830a864722941db80a30cd1085e37a82c9042d0ba604a89a9134a268c2cb819706ae211453f86a725ae3214263871b109e1ffc5a78847161a2c2c33c88a505d21a845ab869d15ee161429c832314ee26543c98eae8a73165c16381e31656442c7288a79092710b447042e9812a26a44d289a30b2e065c1ab884514fe1a9c96b8c850992211c29b82e90016003c5b18c6909250ba60cb85370d26360c04a89a9134a268c2cb8357108a29fc35392d7190a131c3a484c908d2214437289f5109a28a44238b0d1616229409b83231faa1a7c13285850da6081c88682c317420ba41d9c0b10d910c8e0f98357108a29fc04a8197134a4b5c64286a706ca20d41b98a7706060bec1098f26826f165c88583f503d60b2434d8a790cd20ebc2c340a9815204da018cae3059600c400586c8863f070c09a42af88520f120cbc9a5064626ac04a89a9008e25dc4d688a50ace12744d3859b13a2211c4268845109e21445868cd713ea1ffc37285ed032e0d941c5838d07123f5448b8965088a0b0c5d09021055e268c3f28b0b0af60ecc18f42af93a2211405887cc832f26b404a89a9008e25dc19189ab093a269c2cd856713a2213466b85ed109e1ffc514884716162294157819706960d344d1857b0afa20f416a87e50766028c18fc57d03c615ec48081bd0a820044264873504ca14e42144197863e02544d4804712ee12744d3859b13a2213466b85ed10a21b944228b4f114a16ac32382c705920b0c4b29151032214ac4ca84c109861bd40dd8197074d16ae04a89a9008e25dc24e89a713a2211c5868b0b0b36229c2d585c3130e03240de89a28b8702544d4804712ee043472c89a3077615ea2d5c04712ee05846f489ef130e167e347810d821a0cc2157c9ad012a26a40238977064626ac24e89a70b36159c4e8884d19ae17b442886e51452211c5868b0b114a0cec89384210b3e17bc5968be50c42188c0c38473055e08fc26484c71faa1d043d48749022216041618d2503da37a42bd83b30789167e04a89a9008e25dc19d89ad093a269c2cd89d1109a335c2f688510dca213c3ff8b051452211c58586b10d0e1adc4d180a30a5615ec2be883d0776167c4c38e5909660b0c16c80d71276070c5e6811f032e04422cfce510379159e19189ab008e25dc4d684ab012a26a40238977114a166c4e8884d108a214451489f50dca159c2cf836507160e341c48bcd1faa0e941d38705122e25941558619037611141618d251742132420888a7014a38b22cfc567012a26a44e888510dca2134514859b135622942d585c30bde2cb40c3859f058e0b241618d3f0b12161c4b281f30dea1fc44ca459f812a26a402389771356449c2108359108e2c3445282dd0b3e261c6818a408b3f098c4238b0d108a37a413285dd03c6167a2e1c9ab0ace16ac2e186b70ace02544d489d1108e2c3416e82630b36229c02389771356449c210884f0ffe21145a788a50a56173c4ca86f11d5a39441e785dd03c618222e7c52b008e25dc89388a513ca1a1c796898701461f344d18e51090a1a0c63485408b8702544d4804712ee449c4e888510dca213c3ff8845169e213451488471512166c4528647058e0b241618d3f12ca4544358852b0d0e170c796898713464b1c2e786888b8722944ca84c100b606ec37a45ab812a26a44e888510dca213c3ff884d1452166c2e4804712ee2294347831f0662092c6818987077a16ac16382c31a7e25948a881910a5626540dc8e630de916ae04a89a9008e25dc198824d0b550c7e02389770c1e0c7a2b3c5c91356011c4bb833b0ace170c04cc0991659170e19d80951352011c4bb868f13a2211c5448331049a092c681898705ae16ae6e786b7063626522b3c34d069602544d489d110a21b9442787ff108a27d4023897706ca0e244b282c3174216dc2b3459f8db21f322b3c38b071a245c222838912ca22942b38381099206640dd8b9f0c3a15ba2b3c5cd134512ae4d3849d8c0a1aec30586b088a30234126838b0662171c6b1841e87d70b24304436b812a26a42cb89a2864702547dd89a8863f0ccc1988155049a245a15fc4e902dd02de2f980b683233d0c8a8824d063505261b3833d0586211c4228b0d0f1227d46f4805919de0b7c6bc8323019206440a487e50e62121430442a181ae0c4a13ec44d1de5085e24687e4842b0a8c0fac1b108d600520cac5d5070106261ed846c82d303c437a411986e21322080d253067102ae15084a3014f494c181404782320c54053836712ca0da41b58357108e2c3442787ff114a011c1d082b1055e02ac4a885ab132a15cc36583ff0fe5011e19e8119062a029c55189ad0c220d941ab88510dca0eb4023852b0ace3a6c35b40ab87420abc0c440478202029c1b4836b058a0cf41ab8847161a0b7c5c9884f0ffe213466b87890232) (ReplayFast.packedGroup 6 0x45040ea8387070a181c00a847b081618ec37d867b0579039601180ed008e19c42e48d571a5a218453f883f01da090c350808306ca02ae2dd833880d72d4c3ff90370fe90116433886b16a61ffc09887f48047011402f806b01da008c015889d0032011c5808fb310c229fc3cf80e525062622035c04500be00ac00c80470cda008c650898d005625345928988808b00641db8505052e008c02380e701560ea40808c4901da360c022898d181a30044cd4045808a01ac44e898b130a0f7443a87bc80d701ac2f88a8680d719c434e8b1500d5040601180450032141414b804706ca0e240768d830ce21a8443a88790faa1c943ff8b1d1d4e04041fc83dd00d701ac3fa41018be20fe2055c101070a02aa080c5b30046039c1d48045076e17bc00c8297041e04041b283870712341c00a80ed1b06117c351840710ea21ec1dd8b750faa1b94347833b23024212080c3030b820402073c019076e1414011804701ce1ae432c80ed1b06418417d80e325660d9419640e7804600646da82811ffe0cac929843706660d6c073443781c60edc00c8505008e0d941c480ed1b060cb626688cb1309039e14080190a4610ec009833b00460a5c6da8fff0656038c5ba8045076e164c282804702020bec2e0865d0d6210140768d83079a0cb43cc87fb11d6421407387f4865b0a5c3ea872518562c745da8a530b0d0cae14080bf02ee27bc009852306560cb421b83030b8e02ac10743f993b6263217dc02302020bec126820e87bb25344c4898503d223621dbc4e1003249b48ee921907b61c8c08184b90ac50dae50389ef06af16ec041833680470c1c68b836b16c20fe401180e30076006411d8281206a195c1db82971eaa0c1c023835706ca0ccc50383dd006e040a1abc0ed0ce24724266887510f2266c4cc87ff06ad0fe61b58b61007608ec00c8d83050240d432b8047076e120c0768671052e3d5418382fd06ca0e1c8e48d9d038e21d443987d50f9e0f744f78a07093613e4060813d03090f763478359224e3b9447f847908320fe47a643b786d600640768b01052e26344c585f1008e19c434e88790ffe2d8485b436b80be00ac1b58019113a011c18a8ca1131603b4580838287233cac03b43838cda0d3c5ac8c8918e621842fd81c114fe0f721b5c05f005626244c685cb0032011c336867d10ce2d4c615881d00be00ac4c4898b0b2a0c1c1c482fd01c6262c66d81f31eaa006402385890bde454418d903713090d5e0768531060e2d842d78c410ada1fd477a86cf127901ae7b5887510f21f545a987ff17c20eec035431f858a050c39c9000863306ec1bb83a6803b007400f82e484771ae414041dd847e0eb4491834b1209067e08d897e832f03b44e4415d8ca2007c30a81eb03c607a442287cd10a21b944228a7f108e2c3424187c1091e12443b486690d5a1c4c0ae8983067a2e0c16f81c30382034a0aec531156e1a740ae925082f30d6404dc24b03b90256681816e810b035c608829d017e067c0bc4047934602544d48197013626ac1ab8847161a066402389770c8a190c4528fbf04761b140428319063e2f7c4c3431f83c609a218cc0951352066436289a7032e191404d89ab06ae211c5868b0b05ba318c4f9423b832e191404d89ab06ae211c5868fbf1512011c4bb86430bbe08ec2108d9b224e261c3478d0306320c7c0cc80951352136c2748d83182a24ea18fc1970c8a02544d4855506d6269218cc04712ee092c04d89ab0bbe07640f483188477185404a89a9032e026c1ab884f0ffe21443728199135a0c8c4228b4f0c862294470826507f601547d8876d0f96254411d831f12760e0c1c88377106a0e7c23483ff1a0226521c8c19706ae213c3ff88510dca06644d68323114a099430a838307220b640f38468872306644d68357108a29fc29d86a30bf626921c1c199135a0d5c4228a7f070625941ff89a51b0637521c1c357108a27d40cb86450b6e269211dc9510b5a18541ab88510dca21144fa8847161a065c32282dd170607640e1893b00860e0c1d282a7056608ec69d830512c90e0e0e1893b037606644d68357109a28a441a837507220ffc23489a51fee2652191cfd50d32394218cc95103bb0aec13c4199813626ac02389770956268c04a89a90b421a4c04d835710a21b9442787ff109a28a40238197114a1e843d189a503321a0c1a68fd5038234fc1d685790c3a161c37b856e8333269404a89a9032e026c1ab89a30d26011c3d1884f0ffe213466b81dd03da13240c381bb165a15b41ab884513ea011c4bb852b0332066c8a88ba112c906360f48fb107e20b740b6868281f30ac42cd8d3f075a06340e086cb01f10c2e19d9127075a10840e0826485d3190c74642d9870241e20f6c59b0be6431a04dc2d9069e065c04a89a9155e19444238ac51956098c42886e5109e1ffc4268a29161a19e4871866f0cd622942f78605165a26944d381870b96166c2e88d3f013616246bc831908d210e439f82650f1e07b47ea81fd07050b661a78197012a26a45578651108e2b1465582630b92191458682df10a21b9442289f5151219e487188c5114a0b64174836507120e345738fd5074a2f344b28917037634ec57280a9088a35e436884691bb90ba604a89a9032e19444238ac51956172416c867921c60ba44ca831b0a190ba60cb80951352)) (q (ReplayFast.packedGroup 6 0x219c3b988df032e1af4089806b01fe0d5413a40ff852e017c00c80230236329443387730c96011c46f81970226138407f411389da1af414b805f0056008c08d8c17194e2622087c0270331040e2418023023600f416586750e721fb43fd84f509f215a42b681cf148a108c0a182390e6e2d1451483c1029e27c207fc02b0046046c652886b0ffe24dc0e182430ad903ee02f803d0046046c55e8b55046e3292035c05f0056008c08d87dd11dd018e0118ca2808b008c377403b8d722a02011c0450076017c015806300d60aa44c684b7113a0064023866d004600f41618b59069e01c4433886110d621b43bf8c2b0f3e1ffc372898b0b6e0244072836501f614ac29786b7098e17bc3d980ff0e72123c10e8e6d0b2103fe161866d09221ce207dc0fb092203fa07dc10301f62e6c0e1847508e6077207dc0fb01a5040e0e081650ade0eb427c84730c36187c247821d0b1103ee3868a4508d103961248fd501522f3406980e1a1aa03da048c29f06e20fda035c03b00be011400c80470cda008c01e85050389018e01d805f0056011400c80470cda008c01e80ed1602323201dc0450032011c031806b01da19c4011803d06d60a5c04880e10d1e00ec3df88750efe011c33882c30e72120c1158af281c302440228019008e018c03580ed0ce2008c14b833b06b6039478d87bf10e61f3c00c80470ce2008c070813d1e420b32070c0e1017e038c00c80470ce2008c1ca803c81cb0cec04880450032011c031806b01da19c401182970f7e0064011803d10ea21ec3ea86e507f2011c1b983a505622b2c25d406b8d72279403584bf0d650246325852b012203940cb4091808a0064298804680c703ec022806300760a0435c809080c703ec14b8045004600f4031808b01f60114048c0190a0a011c011803d097603b2031c0fb008a00641b58023052e00f416180630d721a2c538833b0842024207dc045003214ac6c180e598521ae403586b281230a5c07d803d0586141403186b901222624081894c81230a5c01e82c30a0a19e402380e700c603ec01e82c3012222a44cb895305ee07f472e885701920d941b8836f18b205cc1ea86f507fa3b1a048c03d01ca0b0c081894f1d6e397405a877d0f2e1f7c41785b7201214fc234823f0d060242081cb85179103ee485801717b90396010801f2605022e4c58999095a286c49f40878762064a035c60f00d5018e02380ed0ce22482022c087008a17bc031808b0106056c0aa85c1165a0cc4072833b01da360c07d851d1912017a07dd1270a4d03960af808b808a018c6294087808a018c043808318a5021e0228063010e01a409780bb18a5021e031824b010e039460e408780c6354c1ac824b00ce043c2934045810e092c02284e702dd0116031818f06660cec0438131008e093412581831a0601a402f866d0116040c08980bf025e038c07d856504861adc07680450d01044e04380630496340c0c786d68117018c043824b1a06063c199818300d2008c04586d7022602fa0c7c0870496020c05d806902be10f45d8415f81763732098c24d049607e42929105002a118c4ef408780c6021c087c15b0671021e031808701cb02ec19c40879b9a021c22084350b8d021e0318dcd1f16018c034913d0a4e3732031c02300c60cbc0d4815b0176020c0728dcd010e07bc4f7851d0462057a043c063065e02ec01181a901ca3734041815b010e149c20c90f90b8d021e0118063065e056c05d808303520394087805f007a01ac07681310b8e17240438c24821f355c2e3810f0263107c7af84350965043e1188463148501ae1c6838b0205018e03583650046043c2e2833700c604c419d8047004600f414b8bdf03de449c34380ed086619c48e484b310ea03043b987d880c7043c2e2833700c62f7c89386870866413a031c4dd021e171419b806b00c6358c1c5831b0df61342087c06b06ca008c08781ef0263011c02f866d007a04c406080708263011c02f866d007a02fc0718bee821f04c4011823100c64b2c681810f002a06b490680d913de446419485c6821f0a6c1e58a070b8d018e011823100d60d9402f8063021e13741cb82b8821f011c07686710486063c5ac40638046035c27280bf00c606b40ea810e82630d9401185ef0b82039419b838d21960cec0768297154e017a089c12f022613ac26284e4825f137451940e5965a405a035c1f9004e0d9401182310736405c072850b09ca04bc0fc80270046155c26e806a81cb009c076812f00be19ac011910507960cec02b86811afe21842808a7f0d42090c26e8a49182201ae108830d1759008e011806b004e07e40768b130a2a4414148815b00be092c3618f59094619ac19b8dc506ca005419d8b5f159a37bc281406b808e08ec02f80e5071204c418382fd01c6477492992b30486221419d866d0d02219c035886a847703940f7802282630394011813103df1ae45ef41318262039403181d507123d0c442925306060a6410741d583060d8a098c02301ca08ec1c484e509ce0752080c72d04c90396072805f00460a5c89d84e703de02541ac85e7049609e412382c081cf017c14b887f120e26bc2ce895281cb19e402380ed0ce2008c07280870d86371463b891881cb008c07283c90cf2008c5d684e70b520c248a0840c81cb008c33c80e50b522eb489d84e71746) (ReplayFast.packedGroup 6 0x9341c2813a808b005c4e38945004e304c60a402b806600ac023803b0ca200f600b894304da271a01dc84710a22b143728b431d662cda015c9811f76067a00ec9cb128e137c00e89711c2a3144082846701ae02fc6f381550ac500764e5801d138a251c0cb89b7058600bc4238b0d0056030406d83f105c20b7c18b895d03b20cec34781791a0500be32881968057272c4a38e2f145a0eec28f82e7182202fc0aa89bf248a49fa011c0170295007600b8615029500661658f5d00b1005e00e8017022e011200bc01d002e008c08d803b0c9600640cb833d007a0d9c0158939149a2f343cb8eb50092017a00ec023007600743258019032e009c0cc8489183e00bc39c401d8c9600640cb802302360cf4013819900d6005c01d879d10ce445402f86b904e2280454585ef007a0d9c3cc8ce9008a12241d282ab005e1e2c0908145085e307c00e893d111a0ad42ca87e5102624a2022c017127200765b0802a803300ec01e802302360d9c00b806b005e006443a91c8803300ec01e802302360cf41b38017005e007402285310a76018c49c8bcd148e0062031c0170056011404e805f0d26360c29e853b0a62007401d803d0046046c1b3877f183e0cf43b982df0152378c08b83c70d9238dc4c28d970e3237a49574045802e007401d8023005600bc5b086e0803b00ec01e802302360d9c035833d16da21ec3728773003a011451c81eb0efe402460f8fb91aea04b46068fd50d96217447b4045807600f40158017132e224c5b0893c805f008c08d864b0cea19cc05c402b80c600ac03580170046046c01d80270f3a49a44aa8f091d8100ae03580170046046c01d80270f3a06640158495007a00bc02f8a4f1bb201c2017c03b007a008c08d8027033219d403580170f3a00ac24a8c1f0d7209c43488a010676061c54585ef06ce21644a7839912a622442448afb01ca1f9418e80f11026080c01786f5212500ae031802b002e00ec01e806b09ae022a015c0230236018c01381990cea005c3498807007601ac01586791556039c552885d008a040a015c063004e0664015805e803302f46694017804600ec60f803d00d6046c040809106ce037455f830d002e00644d78b9512a9006601d803d0122006404080dd157e0c343b1808900d6005c08b8e230046046c24a80270332307c19e88591122254c07280e3161e0fbc5d340e5867a0d9c33a8ba10abe1df40e08b0d0fca384424888ec80e300ec01e802302360d9c33a8c1f0c960d3c88a8bef07ee21640388867043202940e089530ee6217c24788ec81bb020401d803d00320244011811b06ce009c0cc867509c2307c03586b900be03ec1a78f15002e10040608953096221fc8a9409181020064013819909c200ec015805f0d722efc3318593061a011601381990056017c35c80450b9200ec01e8023023619d460f806b1f0212b419e8859112225344a98acb1e0e1ce43f2831d07821e2c418877d102620f4455402b807600f4011811b06ce19d4035802b131a10044a640818046046c00c8027033219d434984b70076307c01e8b2900be00ac1a7911510ce21b43b9877f0dca02043ee82df01220392040c02300321a4c594805f069e009c0cc911510da1b94433877f0ee616bc270803b183e00f408d8a5105be07641b38ae500b235ec06081f301c60a9c258915914b10066011811b02c6006403583e28033008c08d81631e3601ac0118bab007603b408d86731072307c00c80470a62200443d86e5056a0cfc2f88483216100ee011811b01ba138481a8163010200ac01d805e8173011c0138196810302044c580b90102008c08d833d01fe24fc0e1913b244a2c4484540b9810201ac4dc4081810244ec05c802300be0d3c08d866f00d6037426e91bd004e066488a886710da30ac3728a2f059e03fc47592930b2a312c1dd88cf096248b478f8cf881ff03745d1846507de314205cc0dd0172018c01dc03b01b9020606e802309c240d48e6803b00d6008c040805e81bb008c08d80dd0032011c282867501fe044c5b08aa48227037403580ff0046046c08984ad16c2058a089c11301fe008c08d80dd0032011c33a850516c22aaa089c02b00be037400c804700d603fc00b80230236192c42e81131416065a089c6751cd21b3c25a40ff81ba008c08d8019008e19d428282c501fe03b46c18dae81ff037400c85050046046c07f812f130903fe011811b067a037400c80470cea1414162806b10ba03fc4c6889d131624dc4c481c3033a192439b87390b2a1b945108a290ff634fc074806c81ff037407f802b049e017a07fc0230236006402386750a0a03fc097885d153a044c49840ff804601ac7fd8985126e03fc4a6412f858a362c49c40dda2760372096c67306da37ba06ec0dd1b8a018c01381990d72017c011811b0cea01ac00b812d0046046c65288670cea12248a340dd81ba2174011811b0262009c0cc812f0cea122449881c31d0a2c0a098c06b0046046c0768e691bda27ea097c0dd00d6008c08d8027033219d4244811301fe36a44d841139b5224f207fc02302360cf442e8cec81bb01ac011811b1272253c4cd833d1bf61e643b98865132d01ae14b805f00d603fc07681130b1644ec09784dd01b904be011811b04863afc6c2411380c603fe89b806b852e017c011811b0c96006465282c5008e))) (q (q (ReplayFast.packedGroup 6 0x244055d151032205d418d409d802e022c4e385c90012009c0cc8d2d10c21e7c49684f9027a02741c480aa813b005c04589c70b9200248548091858625b2045c5df17a21aec59d85df093a1814013818306ba09bc135861316ee441a044c009137a25bc0d189b48103211c039c2c30fc901c600b802703322674244892d001213d201ec0170d7618144e38943007a070c29581e480d70024561403d802e009c0cc86b722a20d94019c03d12fd00b6013819900123c844c840098012438c0168033165a0e340aa8c5280bf005c2944059829e24a2016c01700b2017c2958009008e19b44da89c70066438c32190130636267c4de8597178a21145a784c3005a038c4b780bf07121b5a016c017008e19b44cf89c70c86130c5f680e3128a02fc06080d70059016600b805f0a560024023866d136a01644e3803321c6190c09e89bd0b2e01ac18d824d0b8e103c326917d09ed01ae00b8009008e19b44e389b5137a017c4cf806b0a56190c10f84c280d7017c0d58557002e02ec00480330106038c023866d133e017c0d5852b136a01644e390e3011a1114231845d0b8e26f419786b1178a01c4035896e80e3005c17e8303041e1f84112863b0d8d01ae00b80470cda271c4228b4f00520f4c4fa80e3117219143218bed1192225c111894512b64614922828f013e306202fc0170012011c33689b500b2271c01990e322a225bc35b89bd06ca0e2c1c68597002a193c42289f5169e01ac19785c708c2017c038899e80d7005c00480470cda438c019915112de1adc1b289c70c8a26d44de85970c9e21144fa82ef01c6211c544838b071a005402c80bf018201ac19b824b0b8a01cc4cf8d3901ae2f5c60c4073818219b426c84d308b606844c880d9094a129c2214071808e19b445c864505da0bbc101820501e605a4014405f8c8a13640718ab080b3002401990e300b2017c1c4807080bf0024023866d0b9201644b7805f21c601c600b88ba80bf005c00480470cda271c64f89d5136a00cc87190e10c8a0d941c5838d002a111432790dd006e213442281cb19ae27d47e282ef00e2267c079805f00f6180c3a58fb5041101c600b803321c61b1c4f2405f802e19144e38ee312b6193c42289f505de038c86e88510dca40544268cd7108e2c2c2bd88b9143e2324079894507820efc4c8887101ae0a741a6912a80b3005c00480470cda26d42e489c70066438c02c82e7071245444de805f00923edc0228bc5060a211417e8b4f01c6019202fc0171bca271a02cc009008e19b44b789b5137a017c00b8009008e19b44e385970c2a4384327836f06e221145a7805914f6461422a8601089a20aa02cc0090066438c1b280470cda07cc175805900cb40dc4cf405f802e0024023866d138e26f42cb896f1aae172401986450c9e00dc423884510a2080c58589f50dca15f42bd82ef202a038c0b088b90146020c05f88f101b2264202cc27f0d6e18c469e831a806f19144fc4009804e0a4c0ad80270526017c0048333066e092c63c8057006e016202bc1b1035a144418080be806f005c013829300120cdc1258c79220a0ccc1e586430cd6065c0a58993136e1854518864d19a2211c42783c315122b143ff849b1eca030405f81ad002a111420e82f51d2900260138293006e358c02b87ef1eea00242518015036206bc1144009802e3dd43f780270cd6065c278800900ca01a40bf80bf01c606bc00a824d06720d945d08bf910a247d451882f880cb005c0048f75004e19ac0cb84f10c8a3d64137827306ca433c58c8551137e26dc7718a310bf24aac119823501820c4409480be80af009c01b866b0526017c0cb833b0c8a075402b806504963d644db80c10b8e0d9451880bf083a193c0719189108a00544fa84a31742002201bc05f004e0a4c03884a3006e02fc0bf86d704ee0ca41c38166806f009c149805f094600dc00a80591ee901c60138293180e25bc0358017138e02fc0718cba80d7005c6b189c706761914060817f117e1b5c45380690b2609bc87881f12325017e2df805e80cb009c0cb89b71462229a02fc511002e009c14980650bde190c295846b13be441410a83390666093419d86170e4e159405f80c100be19ac554899280cb3d6415181f50a210166013829302b6005c0138293138e0164032818303020f2c4298151002a08c456692b3234a208202cc0170c86271c02c841d159a14444cf852b182a251403580bf01c62fea035c0d700bd016600b802700b20a4c00a824d09460f2c19c8b19052a416c6af855103e1016600b8027052601ac6ab815b00b2005412683390aa20a54360863880d70a4c0c181770796016400a405f802e264417489c680b3005c87182930c8a190c4e3841d07a201644da8511133e41344ad852b0c9a21145a784c301c6005c4e380bf01820fc202cc017138e0a4c87183d1083a144422e852b133e26d47ba864300be25bc4de8063178a21145a784c317da038c4a280bf01ae2dd402c405f802e0a4c871805f0c0e012400a815b1eea0f444cf89c7137a26d432191a5178a211423d8b4f0986038c00b90e30aa202fc36081811aae18da031c017138e267c8d2821f0981017e00b89c701120e1c0fc8159176e26441998f590a5606bc30b82ff11f6267c58b8069087a10ec0dc8059802e15441e68073080e02fc09584ee8093) (ReplayFast.packedGroup 6 0x28a45a787ff168200ec4da899f182626f44c8802d12b6308c014853f0212394474f83d30df100ee8888009254d00ce00b802b01160024013803300ca271c4d98959178200ec4b68c1b0712083c8bc40658012009c0cc91110ca2211c4278b0b0f9e02443ff8315014633944da899f182649f42b6848909ea13e42bf81c1010d00ce0138199011600ac019861500ca022400b8009138e24b41a78aad1285019600b8213004e0664045802b0012181430a8065138e26cc4ce834f09121a04433886d0e721b941628083033e0c142d6804309d20d7c8a840658ca221145a7808b0056035c2748043004e066425784b10792149c0be813301c601940048fba8113002406a80891142265c49c8597178a070c60a8ac9109e4434297835306a21ffc0724089891214b460a888d127a01ae5e2803d108e02bc8aa406786a60704639403d8baa45543f587f91db500ce00b800913763eec4de402b807a019c18a80330056084c25b808b0012009c0cc86151f76002445c89b5137a25bc2cb82c30c9e211c422885116162c343e787e51c2227d4372910b092216dc035834d015623848868427085a15fc0f187c10cd21cc43b4818b056613ec5cf814680d7124424182c31a0a078c3e08769170607040e188ec807b00cc015808b0c2a084c0048027033200f445c8981136a26f4162833d0b2e229c327884710a22c2c58687890fca3844372910b1726120c24881e30f8215043ae87690e1a0a1c5c181c31e1d00f60448aa08067005c01582130116002401381990c2a271c4d9834f00d61e5c0418067007a00ca041c017069e1a044338773116a25b41618c650e72078c0f5809d0f82070406f4067805618148a88049063500f600b808b138e0d3c0358797004e26cc0158009033218544bf8067150200f44f08e1480cf005c4bf834f0d02219c3b98861139e25b404e83671fa900ce00b897f194a21ac3ff88670faa21844dd88b5131e120c4e783ff1286308c6cd84990342070c5ff83c1019a031409a85730a5e1f1416c84690a82090416881e104021c0a015c0170106022c0048605004e0664019802b0d6e14ac033824d0662171c19d840f202604f427d87ed0f862be443582a50d02271a033c027011600ee00b803b1686219c3b98af9054a26cc898897e8077005c4e38981136a375c4ad402b8066023404186050116009c1b2838b052a47ec20f843122ca18ec35592b1182200aa019c60506361adc01983db002a06b4958860506361adc01983db002a06b4041802700761bec0338431144500ee30286b71092020c2e390d904ce2cd431d40338c0a0c6c35b80bd0066212426c9253007611ec236403b8106181422c85c50c763b5450b40338c0a0c6c04580dd0c0a1adc0458027033213641b28105006600ec15240e585b215ca05ec605011602f206ec31b0d6e0d9401390a309aa138c01540bd86361adc1b280092562038c8ee80bd1f7626f44ad854d12dd02f600b8009138e26cc4ac8bc112d902e6080814681232c340448981136a21944ad4089958a009c0cc834f2229020e04185c90116009c0cc8091011202e405e80d59826208205ec70b0173005c00489c712fe250c49683411559022600b80270332022c2e48083012202241738009022e02e445a89c712fe26ec4ce892d1a5a0d04244915518e6219c430873907261f7c0dd82d31a82363407a83d30d5a1c7205cc70b001226044da899f137a12242cb82c513b1022605c870b1302267c24480888173005c00489c7133a04fc24490a88123020c6ab808b0c0a009c04886b106ca02e430280910d620d94357852b1502022c6ab8083017a17842e48009004e066406a8c110996494c0e3803301ba1484477818509060cec43180891301037646983bb01ba305449f40dd9ffa163a019c017006503560488a810c0a1ac41b286af0a56020c6ab808b004e066405f813d02ee03546858017001223bc2418f210fda2be439c8651027d03566ab860501221ac4357831b052a138c26a817107d20fbc31f40918c0a022c6ab8083017a16e431780910ab2062205ec0272172156c0a686b7017e0d9405cc0d50055024600b86310c5a16ec0418d570b92022c0048605004e066400a8091138e26044da89bd0b2e02e44b789f70596193c423884516161f944fa91090afa120c50883bb03b226440f980d9046628b418840b9802e271c1c7813b1bc9024600b80150b76020c6ab85c901160024302802703321854696886715f202441c7813b054a26cc4dd89590b32325a048c017004e06642e48d2d10da1b94433877310c205840048091136602744e74091804e06642e4870a81071724013819901221c2c04140ab8b2e193c4238b0b221215f442886e5108a27d43e782c31f62078c0f587e51c2216dc24887c10cd21cc43b483cf056644342128b9f0316051c27d4083802e02e413f86310c0a355c05580910b92022c2dd835701060ce487f90f10dbe379205cc0911aae17240458009004e06642dd808306720d941c488490e16111432888b9133e25bc4de82c30f4d024600b8d570b92022c0048605004e066430a89c7136634b4433886d0ee61b94048801702c2009c0cc8489133a02ac04ec01712da123c24884830c8e22d41a78bc11aaa23b40f181eb03861f0406f4091802e022c4e385c91aae002430290a9013a)) (q (ReplayFast.packedGroup 6 0x1a1c0ec809b12b9036e42787ff038644340df82d90ae10286017884f0ffe211c3e78845004618540cb88bd16c61f340e482c901b619a44a387c7038644348354085814201140bb812709b6449c5ef815d011619c429885df00ae05fc125819910ea21cc43d877f0dca021461f91dd1635021612886150a6219c426d808d01aa02241618af10aee16dc3e9820301221f04042876905e201920ccc6a106ca167a0bbc0a1011a01ac0768bdf02ba022c33881770912177c0cc887510e621ec5a98f3f0f9e1b9402b81c901b6069c0328543179a350c1ba821683932f7c681868709f2092c09e833683332f7c04585df02ba19c4350836501aa167c89e912706b61a1c15f81990129028654f815d0142049c89384db156e0d94086c10d040106ce1258127220e43340bc40a182ba05dc0508bdf041a022c06d82010bbe1a3c893835b03330f2423e81c9036612ca0c7c3b509e90286328884514fe2adc338891b051e1a6c5a78847025221042448d4303362d8c050807b10522f7c0458615042e17fa06dc4e9033212bc89380db03c905760b38bdf0116177c347814d224d038633a815c814b14c40cf836d067a19c45a3808904162f6443a887310f60e543bf818f0dca02940f0842f01c108360b38d0306b22a7c55b83650219082e0ce808910b61dba0a6c14d02b6011a0d9c68f06b6449c57784a71e3e128c7a68419002a0e1c0d9420597be0664342912884031c5c1ac809481eb368407a41fda13625f20fcc47f211e183c2e341e58d1a079434741f58a5a14c44d041f180ca01ac24480ed17e107be269905509a1079618b808a8337066c2a441e18152034a0eac533099104661b7811882ff01a468184af02fe1a3a0e8c31b09b629b404a41cf86fe17f41028ab2838f056c19b41c59d8a052a0dbc5f11bc1054e0a9817282eb05340ba41b18a821a0a0d7c153008d06b624486711ed60e742b5905d022a29ba0d5c15b02e503fe07f92108353136c46a41a786760d3c347807e8347191c322853114e61a720afc6a715c61322072c08d099203941c081e31d2105460af8151002904060448379062a04045a3419d8fb202220ccc4e915fd064e0e081bb1209063e3e787891ada050484440f5889212241ec87b10f6a1ee438f80f51d3e372427b418b86921ea41578c57221106261eb87b10f6a19a4729844c830b043c517812709b60b3c04a86b70bce0c6c0bc8a6c80731aec20b803906350606311842b0c4905f60aa8174827f14dc09f409f8586027a001c2c7000505e6278841e82ef13c42ae40478a1e011a0bac509008d05ce285804682b7056c02341718a26011a0b7c517008d05a628d804682a7054c023415982b2011a0b3c515008d058628c804682bf154c0234155883a011a0a8c54f008d053620d8046829719e40048d4c828b19e400489dc807719e401d41438b2a069a09fc5f10ea502be33680ae8007000c20940b5816a2a3203bc67100ed007e00f86328277160c48040338066067a09ac671072104ce079816881f7002407d4131841a019a075c3af0b79000600080ea825f19c4179402180421e02096c02111e104ae01088e482532b5c04641278a3a3cb208dca31032d045e64f807e8227144402341098b361622081c6730d4102b660f819f011219cc6c2833d072a30cc439887b0f121b9406283211faa0e94056825303a22952080c33d2461005e00b862a81ff005c15040fb802e06da076c0171259039e00b89ce81cb005c36640df802e0f8206ec0170a19035e00b8f1681ab005c90040cd802e47ba062c01723e102f600b8fa88157005c755409d802e0c4a048c01712b1023600b88b48117005c3624089802e25b2043c0171381020e00b86c080ff005c4e3406f802e1b1a035c0171339019e00b898e80cb005c4a14057802e26ea022c017136500f600b89cc806725ec53d89788057005c0048027138e263c0158033032e14c4023852b007a219c43087730f0e01141f98017138e25fc1a08027032e0db429880090da901163f7815b008a427c0ea8332808b1fbc0ad909f03aa2b341e58057002900f600b89c7007700245ac4033802e263c01381970c2a3b246458b570d4e1a74350839d12da0d94019807b005a13243b088290bfe00ec0298245069e005c45a868118e6219c430886b03861f543ff8943085243f424c895924ba1b6a01dc017073a1a9c03388b504ca0d44340886b0ffe05ac2b44033996a396a015c017138e263c013819700122674496834f005500b6353839d08d100ae240868118e6219c43081c303761f545a98a7f0142126c2618ead16ae0e741164027802e185434980270332022c004802b0066201c0168045116a271c4d989bb133a24b44c7806500ce00f41dd803b17c101163498807004e00240cc806f00d626d44cf89bd132201145e285ad0086049a037c021115222b444e88a10b2e112a035c06f1316364c4c2806b131101be48e8aa080cb005c3498807004e00240cc8615116a271c4d989bb133a24b44c7803d00ce16b401d9181078201943fd87f916a62b143e7853f1eca01bc0384065802e15a45ff846f1286247402187df0416101a01dc7d115121f545a787f910ce14fc2b48f6505b100b600b8009005a22d44e389b31376263c03f8958805b009c0cc91110c9a211c4268845109e2c2c54487cf159e) (ReplayFast.packedGroup 6 0x28ac2db4043832615ca000c00101da0074892806b008a043c02b803d0132010c3ef87f91b1a038c02d80890712306c18182fd041e0c145ff806480b712243ef84c107a614fc6c687f90efa2f7c046849511ce16dc1f3813306ca046403281e30f5213a434282af1b86167a021c01d224a0004035804500ae00f40768087011a043c5858b0d008602241c4913d0146340c15f806500b6223c0f180c1177615fa021d125010e2c2c0748099021e12240468043005230e45a985f50ff60202021d12517be043c1e684bd00ca13a43428e1f040a385c0488d030a3e147434381d90086092c0fc8a0d0816101411784a91f2102660879125010e023416182c7059202241c4913d1a060afc032805b8386016c1e98c030051016e334856d0ff62d4c6158d8d0a86038c1a48d2680030074892810f0ca2211c422884f161627d43ff80990002265c4cd8c911332016c32280a512c60e2489e8d03057e1fd2052c8a1016d016e892899b0b4219444238b0b1922228442787ff021e125405d8963071244f468182bf127206fc88683cf0e361eac02d87e51c2202943e040c583c629e202dc1c30ca2213c58288470f9e1254323805b07763d0425984ff018239f408f405b8b42194442886e5109e1ffc4238b0b14f215ec16a805a817719444238b0b1922213c3ff884513ea0b0c05bc5b7010102960f182af14f102062b68569148a11d40c94001803a0264328884f0ffe21145a789f5108e2c34087903701c600043228a67010226bc052896707120c0c60d82fd041e0c144f440a597be122426083d30a7e0f9c464893d06ca13a434282050d0e167a040c01d224a00f43288847161a00043228a67014a02640878845169e40dc07184890982125404083890606306c17e81f3041e084c18280b7230a02e63288845169e13041e988510dca213c3ff88471616062c0cd81bb140902de244865110a21b9442787ff160a21145a78847161624fc0428c910386150c24b8d01047e03ac00d83ad024a29e2040c01d224a00f43288847000219140528845169e043c04c884f0ffe02043288845169e0074087848909820f4c29f8847161a19145339037109e1ffc4fa884d14521f3c58583150d26125433c80851922016407e8e1703c61a942e6868308122dec2a08e9f03ed02065ef848909820f3481b80e3247213a434282051c3e385c681868701762552000c0a5003a02640878651108a2d3c81b80e3091213044268a29108e1f3c892803d016e26bc29f83d301020e2418181c9227a07cc15f87e50b1224f416385f500010206244808112cd02de00e9125007a19444238b0b1682029404c810f108a2d3c81b80e30912130442787ff0f9e0c5424a8b63018a0e2418181c9227a07cc05182bf017214fc1e986a5230a19a405b40b9891213046d2893f010a324427f8543092e02e2062c10f09121f3c3f2810f0586072407e8200814b19444228b4f003a043c244809909820f3481b80e3109e1ffc4238b0d224a22c44d88085014a19147df8bdf007a26e429f80db128213a410286851c3e385c681868712ae02ee0ec8b6f0ad2092c02181b508de283409c822f0815029689288b1021e12242608315007a26e41e989d90592095a04cc65110a21b944268a29003a4494087852b121614b4299852f132e16844cc80a5029e34fc4b1833b01324542052c5a10ca2211c5858c9111422144372884f0ffe213451484690992131c3d980a117aa44240f185eb0b0e029400683bf0276064c1a6914d0ae5029645080a30c11028642886e5109e1ffc34185cd08ee3f540e0834d0bb23f3204dc34d0d05016680480f10316016204bc53f07a606c4352408583822dba00ec01d010a26dc0838983067a00bc4238b0d05be03040cb8b930046025c26d84af01c2059a04bc10713060cf40178847161a0b7c06081971f7e2e4c42886e5109e1ffc011861523d6084c4d080e1085e0cf40b384af09d2251c0e18ce90ada2e0c1b48535087d021600e8495010a01140cf867306da025c25b809b0a621a8443a887b0ee61b944328e73012201941ff80a48137025c26d8085003a067c1b6867302ce12bc060809b0a561a8443a87731999026e0b384db095e02ec0b94097810a00740cf833d06da19cc16280ed00d6058c7348def10ea21cc03287730f12031409e8f2509d2067c19e8167008e05cc25781550aae159406081a513ae0672042ca9f003a021404b85310ce21a845a38e69235e25ec2cb864f108e2c2c60a893507fe06a44a590a51765025e04284db003a059c25780c1012e19143e486730bbe25e4347897b06761ad204bc097010a007454f81510a56059c26d84af0d422d1c1b29219099e45b407f4097810a059c26d84af003a05cc8dd830f15dd021600e8651108e21145868a7f169e02143388ab71236479c147869b0ce21f3c734812f12ea00a42448b63031e085c0d640858ca2211c00e884514fe1e240b38085109e1ffc04b84e918b5021692386730109025e73488da810b14ac923817306da484a00ec679010a065c011809b024e0074893815d0142340c60a852b049606cc04b86068143026c093912709b612bc06c81e4813702144db802f108a2d3c4238b0d0046185445e819713420574244802903ea2f7c08d85df137e14fc1e980a10c8a3efc06d894709d2081470b8e1f1a06)))) (q (q (q (ReplayFast.packedGroup 6 0x120461c83d307aa3fa409f878501d201b443c887b0ffe1b94047837706ea0262047c13f16a61c5424087d51b361e140748c2b011e06ec0f380ef075618740de408f941e23a2036cbcf1baa0262025c01f010e008c2f88056803f00f401180010cf2193c423884d108a2be45858a89161a335c53f8b4101b6023c025806d135e03ac0708c7f0d4617dc6ea864506ee039c23984c900f61b2c6ff823f003e1d2c1a5858081c3193c4238a89161a03ac42886e5109a335c29d853d01e2190c32286992042038415585ed03021772070c0e11cd61262078c53d0a76211c5448b0d01d62144372884514fe213466b869f25ae039c07040eb89424b1a073c4751f990386320823f245e0d2c2f4406d8cf20004011803d01b6023c025864f108e2c2c5a0884f0ffe211453f884d19ae2be4722806d0c9e213466b8e45108e2c2c5a088510dca213c3ff884514fe14ec078404b8c9e211c5858b4110a21b944278b05108a29fc4268a2919ae2be44c4898b01ce03847228c91230a210c4b083cd009631fc6ea86a30c8a0ddc0758094809714ac29d853d09b2038c082893703862ebc091823f116e012a047c03d0c9e211c5858b4110a21b9442787ff108a29fc4268a29161a26344d889b9230a023c25b80f918fe39446ea86a30a721914497837322160fec470874b01fb3ec410340f999822c34585853b01f21914497832322160e0447087b10bd6442207cccc1161a2a245858c690d3e4b5c37b86db026e4b1c6cd86dc811f2634327884514fe2134514890b133637547fb808e81b70004011803d0c9e211c5858b41108a29fc0458edd01b617c44d780d90ce219cc079897a81b7008c0008edd007a193c4238b0b16822144372884514fe022c4d889b90fc6036c734897d01e70a040b48161224e004a06dc5fd0bf614f434a869b18d23f541fa8410811f1f8c327884f0ffe211453f8847161a2a24585890b133646d47288d9b011e191488582d901b5023e353808e80db1a8c2fb8e5106ee0dd4239806c81e314f406c83230d3208fc8a440eb88e617da073c89d130a193429b8bcf108e2134427885115f21a743518b0b19ae1ffc37285f706ea391423984c919220c8c1c040e1913a0dcc12c864f161214f4426885119ae1b947228fd503ba08fc2b040db832615c206cc5a1161632445448c870d4e3f2c63484c908221b6c96340c1858a0cf478e8b928177120c96340b79f7a228a052c6710a8a113c27a409b875609741d34099899211a41c08683078632c2047c4c90f72131c2408b0b16c61f9410b80030782023c1dc409783a6081a04ac9d3108e2c345858469031a29dc595809b1af101e636a8cd280db11a402cc23f0d06188a00ec4831b3500662a580f317f9000e16383ea800300740138003010e00f400c801d0002067c022810f0086136c0c284bf1fbe2cb2021c057067a0b1433a808d00d603b424487e50e761cdc3cb88130f86288421780431ada03a436580590b9a1a0c1c0846906923eba02cc73b0f861f9441788131e0e20f4313823f084a13d200cc003003a00040cf8045021e125400b809100b200f40438019012a01aa00cc0570112067c162805b06ce0cf433a808d0912419c07385d30fca006418f87950ede080c409813301e23f5416f858701a61c3c1a440598112067c08786bb16f218345e583170de605ec685867500d607c4244829d01c60062021c3691e19004609d84c88007000400e810f092a000c4bc89af0cea0b14013803d1362193c423884d109e214458687891c22335c51487ff0dca2e4c008842f067a0b1433a88a9220634fc24880430f8200cc263826303d9010e24489970cea072c0e6858d064a0f342798c5113d100ce334854101f22b6a008c97911520d84007c33d058a19d458687891c221f945c982df02420c8424884f30282073460a86ad0e26473a006c2c50f8221f43ae8345079d000e00e810f004e00f4327884716162d04001867500d9000e00e810f000201641738027007a193c4238b0b16822144372884f0ffe2c144228b4f109a28a466b87cf161a1a4c24a897b12fa324404c80110c8602544ba800d0a5a021429f80b90016003c0f18e531c8a3b1c4f9801b0086000c4748ed70c3a16d2006c643092a19e44ba80970a5a40dc042853f001a3a7c35286830b9a2dec20481f68023193c42387e5091225d400881e309b61552008c97b0c9e211c3f28489092238445858b0d1682213451480110cd215043da8747031a00cc103807907ae0a32019c48912f600cc8c285f307ad0266013897d021e125416382c9012a025e4ba852d005240dc042809680db0cf452b82c5021e125458687e51f7e2e4c16f8491091e078c3e086ad0e2602643288769067a213c42887ff0dca10bc5c183a706d2131c297806c80b3007402c8095821e049c26d8a2f02f202542f381d114da2fdc26940998382111a02cc001183e007408786510252211c4268845109e2c2c5868789145227d45a787ff004e00f404c80590cea0cf45c980a503c612243e0899912c61d7402d83671e390296328884702522114585884d1452213c3ff8027007a016408786751b2901665a789f5021e12544ba895f12f614b40148059206d02664be899b137225ac0fe86750a7e3844464405987a60162000c01d0002049c26d8a2f224e2124086405b829e) (ReplayFast.packedGroup 6 0x26fc37c895c805f000400280130ca2211453f86710a621a741ce8ab7109e1ffc42387cf161a18540978035005e262472d8c150ada01dc13e81c1073e2bb438785970062191c8e782de806313e417189d8805f14c42418671108a105453f80ad109500660028013000219e400c819700ce02242988671090615da00cc615003222f44c989b712e200bc241800702360b0c42380d1019202d466886fd06960f0c4708bd48033185429886710ca2211453f809b1ad6120c3f184151095005e6278556800b00040028067008a005c00c804d033e0cf4162819706da19cc081887510e621ec3ea87730e721e2437280eb20420b74243810a803300140cb8017009a067c1b6800100ce2f0c032852b1cce03b200bc005008a0004033819701aa022416180170032067c339833d0206040443a887310f61dcc3c486e518ca37a48108d0d15d245da00cc09f0026177c0ad91270062006457a824d038d00668938335049600643474017800a022416180d5008a00040338197011a004c30a852b0a7614f403a80570062067c3398017067a012c3c5879910ea0c841d28cd30512094c14185a28063056c89392c9006101d629580da80971dfc39c886f06f500160098005009a18540008679009622f44c989b71306046c326884716162a2458691eb020e3efc6f4833d05be47e406481bd11c2366c1ff88068097004c002804d05ce1854000867900f20db48d7837506ee22644b98651108e2134422884f10a225ec5858a89161a28a453f87ff0dca165c075804b00da191434b892f1f7e46141c088e10a7201d2036c5970ca2211453f884d1452211c58583ed18d201b42638411000607ac534404b8a6e1a6c0254079802600140268615014a01e43288847108a2c343c48a7f011e19cc0fd80a302bd023e32888510dca211453f88470cf225e444c859707ea3f54058892f011d02c62cb8c6915c61a9c96b841080f30294002804d0ca2211c4228b0d0f1229fc4bd833d0ce601e473440a5800a0134000898912e6262c2cb8673178a211c4228be9161a1e2453f853b0a7a4b5c03d8761018101360ad804d013f05840a6404d8946449c1998337070e092c00a806902aa05a40d7403181b605cc00cc16900d100160098001000a22f44c989b712e2194442389bf0032260c1658149067a190c05a40198ca2213c3ff8847161a2a24585811b117a185433c8315058603ac885803115d231a44ec8019037a1b6c470842b023215a42298457198100c639e892f07f500661618651108a27d41768203143a0bbc2db809f108e2c2c586910b151203ac42787ff160a2ba44ec81bd0db623844938719119a2432002c0130c2a000400c88390062307c32888510dca21144fa8129000a190c339895f12f225ec176859707ea080c13440058ca2211453f88470f122c3492586a715c601342fe84c9000a028e3ad80c080db165c328884514fe211c6428c6913b21b6c26440198002194442787ff108e2c345448b0b0252004c30a867900da190c32280190d2e1a6493b837506e625844b380eb2216055c2cb91850702238459580758e8e03f200cc06d0c8a190c009865110a21b944238b0d151204a430a86790146006403a89670b2e366c1fa80eb011f2384314407582b6194442289f505de038c74680be8033194442886e5108a2d3c4fa8a7f108e2c345448129135e25a46cd801905da0bbc07590210702238438c8747104a3ec404780b10d46286403a80a5041102c629e8e371551028e03686450c86004c000865110a21b9442787ff108a2d3c4fa8a7f025218544c489611316092450e83f50b6e02c42b685b10d4606ec0e184c10bf6028c36440b190a21b9429d85370a7a007c21c910d0e3a028c07b406d800219444228a7f108e2c3454481290d4e02c405b927706ea0dcc64284c70992259c075859718d21b6c20887e503d601b400140b78d4214ac0d5816902c201a4893824b038d02c6328884514fe1a9c42886e513ea04a44c489611316165c1b98b3125ae0fd464282c317423f544ec869f02be02c41c0910d0d91007e29d853d003d00164af8979113219442cb8847108a073c5f48a8913ea14ec29e84c7000a27644378fb8800b191c7e08004809b25a44bd86510596141c422853d14fe27d405b403192c2262c0988373108e21144288a7f13ea1b944b992bb0ce62c8c92d8b6d03f60df422b803108d20132059c7ff184502b62988671026a04bc5768aa10117120c544808a8137230c4b0404d83861d9404d4019890214dc02680190d4606e432281151a9616c413e40a5801603da047c84f160a211c5868a891199022e3e7849b023a3c82036c3c114f1012e2cb80f8803f01ec0c9876d0135004e00f8057009600040338087011a008c022803d002601b433884830d3a06dc43a887310ee068c05987850faa30ac0a187cf19ae2c7c421849f09ea391407481d3014a05941da88c080db004c036801f0002019c011808b033e02f41b68bc3015a0ffc032408b811603ca009c03d003e011402b804b0002019c04380230a5614c429d853d011e067c06d801302d2054a009d1270116004a06dc16102e9023e339836d19a60b1419e887510e621dc39c87850ee630ac3c48cd7090a121c0748b1f0642391414280e480db007c02b8045007a012c0008067010e0234011806b01da)) (q (ReplayFast.packedGroup 6 0x2c2c241800719a209a446889fc80270004015800101f60004004801300373eec4da4013804e19444238b0d158a007400d8a670025007600080090ca2211453f8847161a2a2445c89cb137a4b5c35380eb00d9004e0098fb30235004e00480130ca1006e0048651108e2b146a680251512191c16382c9025a126200cc0090bfa0a2a00ac05504ca1eb42a083c50189004e4238c69001219344238ac519322c2c1ef8fd304ca1b644ec82c9025a220453c4011800202240cb82ad00fd00260008008801b05f40b9815900290016039896a800300140138001000a043c0068045010e00f400982e700ce120c34980190e9e1e5c3ef87f91026308c522802f003607047ea834d00220eb416284028037021c0878a451846015c00e808d006608fc01a801b079e0194376803f07fe02440f48220803b17341e18f0b003900d607481eb06961dea00dc4830386033c2f287af174a07a400d4033821e2914173808d0d260b140cf803122a214ac18d856904f611d40888915010100c62f7858903e62cca017c10f148a308c046806b01da010c6008fe9206e42b40cf806501c611d41c482fd060608fc18281f3012207a410d4019800a0004087800d008a021c01e801300ae019c241808d16162a2458680e9017600745078499079e1bf41e0812d00060b7419d833d033e0e244428f43047a075c0f980a68027015c0338483011a0224161805b0022004c3fc8c23148a11a400c826501322a4400e401981d22a1401a401380ce120c161801100b602345858a89016a18a40748a0f09320cf4341812d0dfa1d641018c82802303441a68a8c801b001400680370022009c0878651108e2a247ad893d090612641de884f0ffe308c00389af14b621443728845169e21345148acf19ae2c3417389b1007a004c322867512f20e2400c8997020a43f4181895305ee07cc6ff858d04360ebc0ed82db006500665228483093214b481b8da102ae08b4729812a802721340878847135e213c3ff8c23077a26c401e8a4510a21b945148013021e2a247ad893d09060b9c34987e522060b5c4bc8d3f0712044487e80c68027211c5448483093202ec42787ff108a2d3c3e789970a5a2ce46d0910302ae089c27a4011801a00dc002810f0cf200440138004802319444238a89003a02ec52d8483109e1ffc4268a29159e2c3458582e7007a001c7ad8c23077a126437e83c1172600447df8bd511c229142d388e912aa151c00940119512120c24c83c1003a02ec52d87cf0c8a000c01787310f7614bc049400d8002194442886e5109e1ffc582884d1452335c4238789161a00dc1738005021e1a4c4c4898b0b2e00443218647100e3efc01c898d006200340e08fd5069a15b45228d3f05ba13cc00c811103c61d6c14340319846043a006c001000a043c44e8693100e2c343238fbf091e190c2cb8789006225cc5c9800f06d2078c2f1800d08e2131a018c001000a00e44c6889d009a0e040204011800a009c00089891316165c32888510dca213c3ff884d145200dc1738005021e1a4c4c6801103823f541a6856d148a34fc29981110cea440a008c001000a00dc3288847109a335c5148845169e213c3ff898d1312043c585889d1316165c648804b130a2c140088645006201341c08041030e2cb48a8819106360cec557928323ba2e2a026c4211c8a449c2f7819080830e2437583490b1207cc66d830301c6041449b809d0386048c10980408023211c42787ff131a26240878b0b113a262c2cb8c910fca440c1648c23108e2d8c42787ff109a335c585804d0b9a11c42f68010809b213451488470f9e09941c0872d0a820d240a38587076a13f2025cb0b131232444c58597113a043c29690370052021405c80e307a6162472281f3079e000c4048030806f00140008679004e043c3288129108e2134422884f10a22a243e78cd7145227d43ff86e5007a013424180bb006e40ec4b389b1135e001c6118a450b6e0ef424c843909921ccc3f28675023a012c320841101020d0c101852d03121632025c34b155e077c12d8669076213da01bc04d0ca2211c544801d0176120c01e884f0ffe21345148b0d009619147df8007184601541de849904d2234441183c117aa176c52288e91c4225a41b781ff006d013601e89611312262c4c6804d0ca221144fa82c30b6e2144372884f0ffe211c58581c1010a3f541a68573075a29141b8861b0c3a131c66091090f6617aa026c651108a27d416185b7108e2c3401a884f0ffe2c2c52280810a66006423486cb014215cc12f813b07420e8c05482de809719444238b0b16c61f94161832712d63244134403583d60d2c63240319f4e25ca00cc52f03a9004e42787ff108a2d3c42387cf151226646118499093614b40149037215a27fc07a40058002004c002801900ce011424181970ce2023430a80311c4e067a018c6710a620c54018887310f202cc0174031862a120c3388531025e0e74350802f0f2e1fe472d856d0ad200b41d0816b00a600743e8830b00c100be5448a0f0069006600c80050026000433c802f0ca2211c54489931eb6251c2418499000e032405d884f0ffe308c45e884d14522b3c5868b0b0c2a26dc08d801d11a20f045c98031006a19145ea8fbf11c100d6544848309320f045b18911011500c64c98007019222f40fa852f07fe) (ReplayFast.packedGroup 5 0x4004807f011a067c1628eb5068e204c43983ed00320df4263807b09921c443b0800b001e19fc06f86a910ce218475887390f0e47b40b291ce801f00241a382c50bae003c0a588611e2a2a643c3816520d9002e000800900fe067c1a3808d0016003c33f80df0d52219c06181eb0f0a04ea007c5d70329002e0048347058a032c78a40058002002400d8001001600144de8145004e26e2002c0010012002c0878007092a165c009864f108e2134422884f16162b1466b8b4f0ffe2d0400289c301d201bc00785a5010a00a4244852d07a61f9405c82c91c8a0052007c001021e125454084db03de12fc4f28981244e003a002c5970026193c4238b0b1682002c004810f0b2e193c4238ac51a9a2c2c0178eb5108a27d44268a29006e34b4890923d0d020f3c1fd80af06761d844cd8021000a25ac32387c103c6080c69282ed03ae0a3c122402180620642009c027001700040058021002626f2010c0090002002c01e864f108e2c2c5a088510dca211453f884d1452335c011800707da00643538469098e1d2401090d7138631fc722869f0212016429591a5180e0dcc04a834d1c2a025c6fd8b5e804300245628c99029623f2005c00b1542000400e89bc8017000400385970c9e211c5858ac51682002c01d89ca8017002400085970c9e211453f884d145200641f68b4f108e2c34585861500721a9c26480210016267c019848b091a00ac33440218012165c327884514fe2134514801907da1a9c234876509921fa442886e5108e2c2c0278051069a07045c185db1879002e00485970c9e211453f884d145200641f686a709921c3c42886e5108e2c345858495001607ac885805d17ea0b24752892a801700242cb864f108a29fc4268a2900320fb435384c90e1e211c586849507024434010800b01a6223a010c0010012251425b85970c9e211453f884d145200641f684c90e1e131c4fa884f108e12540108647239e0fc401f83730d3e0ecc5d0403f800225bc776807c80430024000838116161f9416182c9000625bc09d802118a2109c1e687088073165c966403780121754640403582e20532019c0090fca2d8c16480010012272c45c899f00c615ac37a4005801200142e582b6805f00242eb867f04c215f2015c0010b2e22e416381e3111e3efc16e857d0afe05b42494013828a26e2003c0010026001c02280cd007a021c000800900fe019c02b85cb189619f443387850faa2b7c468810f0342019a012c1eb1e89001e004800100260f9400080090036001c3288847003b2b1401d400780120004009811700be211453f8847138622e4003810f01b2008a003c00918d2))) (q (q (ReplayFast.packedGroup 4 0xd3c015803f001202243b283ff00ca070c5c18053009a15ba005c4b70022067c00a808d0aea013c2958531006a056c0b9811302de0554020806905863d6406b80888007006c0028015069e065c022808d001603b40358057000621d4439887b18562b143728ff7005a0c6426483750bfa35d487540038096010c015803f009e131c8388cab0d52219c0f18c2b00fa0f4c37a8003091a00ba005c01b001500460218015058a3ad4669836d1cd21df43cb845719d2095405580a90d91002e0028197008a001c24a8057001600541a78011003a21ca008c615032e00540258043002241c465586a90122219c43681eb18561b9400c84690eca0acc5c1900b03860d9406a90fd00c9004630a8197002a02342eb85d5009e14ac298803502b605cc089816f02aa3ecc034886710da3d6461586e506ca035c00c8011003d013e2ea85d70b92010c0258dd5005200240c984c90bde099401681c510da11bc372863c805b3d9496f814b07010026004802c80030004038404d801205aa025c0091909010e00486a68083002454c403f80120e7201dc0010dad00e600080dc806f0024416403380020332018c009050d00be00490a8805700245ab402980121a72011c0090d3d008600486a0803700040414015800201fa009c00100dd003e004867e8017) (ReplayFast.packedGroup 3 0x20f4005819f001a000421283b10f6e3d02006cad513ca212425f803880170b1401787c10ca61d740184009804e000e0028033000e001402281970036000c30a8015069e023424a80570b32002443a887310f61dcc56286e51eca4b7c0a5800f005a10242ba87670e260b741728b8305923a92004c0570b32024400a808d092a0024076802b1cd200840148089033e0d942f78049070600d40ad803b1eb20ccc0348183001a011c0aa80168013015c02585990b2600541a7800b096e00440cf80910c2a00242958531006a056c0b9816f1aae01a47ac82bb06ca18e42f7802280130054655886d0dca21ac3ff80430122)) (q (ReplayFast.packedGroup 1 0xc08780150012021c89088670b96001c24a8025069e3d140f18013010e015c0878015224221843cf878710d2335c4338c2b0f0a172c04680371962) (ReplayFast.packedGroup 0 0x2401e8005008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2227518 : (runProg 6 (evenMask 217) (s2227518,get4 s2227518 0) p2227518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h32 h44 h46 h48 h58 h59 h64 h90 h100 h113 h117 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2227518 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,Z911,(R u100 Z1845 100),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),(R u57 Z2067 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z506,Z3981,Z506,Z506⟩,(R Z1373 u123 123),Z2304,Z3385⟩,⟨⟨(R u70 Z677 70),Z4088,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1553,(R (R Z2566 u49 49) u58 58),Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3816,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z977 u28 28),Z1905,(R Z2880 u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4007,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1450,(R Z2376 u112 112),Z3432⟩,⟨⟨(R u71 Z717 71),Z4131,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1595 32),Z2658,Z3623⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3841,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1006,(R u70 Z1951 70),Z2911⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,(R Z1214 u96 96),(R (R Z2191 u44 44) u59 59),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,(R u32 Z1485 32),Z2394,Z3489⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4162,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1701,(R u117 (R u113 Z2739 113) 117),Z3670⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3873,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),(R u71 Z1997 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z473 u90 90),Z3961,(R Z473 u90 90),(R Z473 u90 90)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R u100 Z2257 100),Z3335⟩,⟨⟨Z633,Z4066,Z633,Z633⟩,(R (R Z1530 u90 90) u96 96),(R Z2431 u112 112),Z3524⟩,⟨Z852,(R u100 Z1828 100),(R u117 Z2782 117),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R u1 Z11 1),(R u1 Z11 1)⟩,Z921,(R u100 Z1849 100),(R u117 Z2836 117)⟩,⟨⟨(R u71 Z311 71),Z3901,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R u57 Z2076 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z513,Z3987,Z513,Z513⟩,Z1411,(R (R Z2323 u105 105) u125 125),Z3403⟩,⟨⟨(R u7 Z688 7),(R Z4116 u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1573,(R (R Z2616 u49 49) u59 59),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z991,(R u6 Z1918 6),Z2890⟩,⟨⟨(R u1 Z376 1),(R Z3925 u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1168 32),Z2161,Z3246⟩,⟨⟨Z561,Z4011,Z561,Z561⟩,Z1456,(R Z2381 u112 112),Z3437⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1611 32) u64 64),(R u100 Z2690 100),Z3633⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u117 Z1034 117),(R u7 Z1965 7),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u26 Z431 26),Z3943,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2196 u59 59),Z3317⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2399,Z3501⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4166,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u100 Z1730 100),Z2753,Z3692⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3877,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),(R u71 Z2003 71),(R Z3104 u122 122)⟩,⟨⟨Z480,(R Z3967 u115 115),Z480,Z480⟩,Z1336,(R u100 Z2264 100),Z3351⟩,⟨⟨(R u6 Z644 6),(R Z4071 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1536 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3547⟩,⟨(R u26 Z860 26),(R u100 Z1832 100),Z2793,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z950 u81 81) u115 115),Z1853,(R u117 Z2847 117)⟩,⟨⟨Z315,Z3905,Z315,Z315⟩,Z1132,(R u57 Z2083 57),(R Z3210 u122 122)⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,(R (R Z1424 u90 90) u96 96),(R (R Z2328 u105 105) u125 125),Z3415⟩,⟨⟨(R u7 Z697 7),Z4121,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1579,(R (R Z2620 u49 49) u59 59),Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,(R u70 Z1935 70),Z2900⟩,⟨⟨(R u1 Z383 1),Z3931,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1181 32),(R (R Z2167 u105 105) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2385 48),Z3445⟩,⟨⟨(R u71 Z732 71),(R Z4149 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1647 1),(R (R Z2695 u114 114) u115 115),Z3644⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3864,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R u7 Z1974 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z440 26),Z3949,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 Z1234 57),(R (R Z2217 u105 105) u123 123),Z3321⟩,⟨⟨Z613,Z4039,Z613,Z613⟩,(R u32 Z1496 32),Z2420,Z3510⟩,⟨(R u1 Z804 1),Z1758,Z2767,Z3707⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3881,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1099 70),(R u48 Z2013 48),(R u57 Z3117 57)⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,(R (R Z1346 u28 28) u59 59),Z2276,Z3372⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1540 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3564⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),(R u100 Z1836 100),Z2811,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3791,Z35,Z35⟩,(R Z972 u28 28),(R u117 Z1881 117),Z2863⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3911,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3227⟩,⟨⟨Z528,(R Z4001 u114 114),Z528,Z528⟩,Z1432,Z2363,Z3424⟩,⟨⟨(R u7 Z704 7),(R Z4126 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1584 u96 96),Z2651,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,(R u70 Z1944 70),Z2907⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z2181,Z3291⟩,⟨⟨Z578,Z4022,Z578,Z578⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2389 48),Z3477⟩,⟨⟨(R u48 Z746 48),(R Z4154 u115 115),(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1661 u49 49),(R u117 (R u113 Z2732 113) 117),Z3663⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1067 6),(R u71 Z1988 71),Z3096⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,(R u26 Z1277 26),(R (R Z2222 u105 105) u123 123),Z3327⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,Z1516,Z2425,Z3517⟩,⟨Z845,(R Z1769 u36 36),(R Z2776 u53 53),Z3713⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3885,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R u100 Z2038 100),Z3158⟩,⟨⟨Z500,Z3977,Z500,Z500⟩,Z1365,(R Z2299 u46 46),Z3378⟩,⟨⟨(R u70 Z670 70),(R Z4083 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,Z2560,Z3570⟩,⟨Z903,(R u100 Z1840 100),Z2815,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,Z913,(R u100 Z1846 100),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R u57 Z2070 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,(R (R Z1374 u89 89) u123 123),Z2306,Z3386⟩,⟨⟨(R u70 Z679 70),Z4089,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1560,(R Z2567 u58 58),Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3817,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z981,(R u6 Z1909 6),(R Z2881 u64 64)⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,(R u71 Z1156 71),Z2154,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4008,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1451,(R Z2377 u112 112),Z3433⟩,⟨⟨(R u71 Z720 71),(R Z4133 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1601 32),Z2660,Z3625⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3854,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1027 u5 5) u53 53),Z1952,(R u57 Z2924 57)⟩,⟨⟨(R u26 Z424 26),Z3940,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u57 (R u26 Z1220 26) 57),(R (R Z2193 u44 44) u59 59),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,(R u26 Z1486 26),Z2395,Z3491⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4163,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1710,(R u117 Z2742 117),Z3672⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R u71 Z1999 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z474,Z3962,Z474,Z474⟩,(R (R u26 Z1294 26) u58 58),(R u100 Z2258 100),Z3337⟩,⟨⟨(R u6 Z635 6),Z4067,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1533 u90 90) u96 96),(R Z2432 u112 112),Z3540⟩,⟨(R u26 Z854 26),(R u100 Z1829 100),(R u117 Z2783 117),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u100 Z1850 100),Z2840⟩,⟨⟨(R u71 Z312 71),Z3902,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u57 Z2078 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z516,Z3988,Z516,Z516⟩,Z1421,(R (R Z2325 u105 105) u125 125),Z3410⟩,⟨⟨(R u7 Z691 7),(R Z4117 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1575,(R Z2617 u49 49),Z3593⟩⟩,⟨⟨⟨Z88,Z3825,Z88,Z88⟩,Z992,(R u6 Z1921 6),Z2891⟩,⟨⟨(R u1 Z377 1),(R Z3926 u114 114),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1172 32),(R (R Z2164 u105 105) u122 122),Z3247⟩,⟨⟨Z568,Z4012,Z568,Z568⟩,Z1457,Z2382,Z3439⟩,⟨⟨(R u71 Z727 71),Z4138,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2691,Z3635⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u117 Z1039 117),(R u7 Z1967 7),Z3052⟩,⟨⟨(R u26 Z433 26),Z3944,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 Z1229 57),Z2203,Z3318⟩,⟨⟨(R Z604 u5 5),Z4034,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 (R u26 Z1492 26) 32),Z2401,Z3505⟩,⟨⟨(R u1 Z795 1),Z4167,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1744 u97 97) u114 114),Z2764,Z3696⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3878,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),(R u71 Z2004 71),(R u57 Z3106 57)⟩,⟨⟨Z481,(R Z3968 u115 115),Z481,Z481⟩,Z1339,Z2265,Z3352⟩,⟨⟨(R u6 Z647 6),Z4073,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1537 32),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3548⟩,⟨(R u26 Z863 26),(R u100 Z1833 100),Z2794,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,Z951,Z1854,(R Z2857 u115 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),Z2086,Z3211⟩,⟨⟨Z525,Z3996,Z525,Z525⟩,(R (R Z1427 u90 90) u96 96),Z2360,Z3417⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1581 u96 96),Z2647,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,(R u70 Z1938 70),Z2902⟩,⟨⟨(R u1 Z385 1),Z3932,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1186,(R (R Z2168 u105 105) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2386 48),Z3446⟩,⟨⟨Z735,(R Z4150 u114 114),Z735,Z735⟩,(R u1 Z1649 1),(R u117 (R u113 Z2727 113) 117),Z3645⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3865,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),(R u7 Z1976 7),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z443,Z3950,Z443,Z443⟩,(R u57 Z1235 57),(R (R Z2219 u105 105) u123 123),Z3323⟩,⟨⟨Z616,(R Z4041 u114 114),Z616,Z616⟩,(R u32 Z1497 32),Z2421,Z3512⟩,⟨(R u1 Z806 1),Z1760,Z2768,Z3708⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3882,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1100 70),(R u48 Z2019 48),(R u57 Z3118 57)⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,(R (R Z1347 u28 28) u59 59),Z2289,Z3373⟩,⟨⟨(R u70 Z664 70),Z4079,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1541 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3566⟩,⟨Z898,(R u100 Z1837 100),Z2812,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3792,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z973 u28 28),(R u117 Z1886 117),Z2869⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3912,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3231⟩,⟨⟨Z529,(R Z4002 u114 114),Z529,Z529⟩,Z1434,Z2365,Z3425⟩,⟨⟨(R u7 Z706 7),Z4128,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1585 u96 96),Z2652,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,(R u70 Z1946 70),Z2908⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1202,Z2183,Z3292⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1481,(R u48 Z2390 48),Z3479⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4155 u115 115),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1693,(R u117 (R u113 Z2733 113) 117),Z3665⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3870,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R u71 Z1991 71),Z3097⟩,⟨⟨Z460,Z3958,Z460,Z460⟩,(R u26 Z1286 26),(R u100 Z2251 100),Z3328⟩,⟨⟨Z625,Z4046,Z625,Z625⟩,Z1517,Z2427,Z3519⟩,⟨(R u26 Z847 26),(R u100 Z1777 100),(R Z2777 u53 53),Z3715⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R u100 Z2043 100),Z3167⟩,⟨⟨Z501,Z3978,Z501,Z501⟩,(R (R Z1370 u89 89) u123 123),(R Z2300 u46 46),Z3380⟩,⟨⟨(R u70 Z673 70),(R Z4084 u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1549,(R (R Z2562 u49 49) u58 58),Z3572⟩,⟨Z905,(R u100 Z1841 100),Z2823,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,Z916,(R u100 Z1847 100),(R u117 Z2834 117)⟩,⟨⟨(R u71 Z309 71),Z3899,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),(R u57 Z2072 57),Z3198⟩,⟨⟨Z510,Z3985,Z510,Z510⟩,Z1409,Z2311,Z3388⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1571,Z2613,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3820,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z982,(R u6 Z1912 6),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3921,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,Z2156,(R Z3237 u59 59)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4009,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1453,(R Z2378 u112 112),Z3434⟩,⟨⟨(R u71 Z721 71),(R Z4134 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2662,Z3629⟩⟩,⟨⟨⟨Z188,Z3858,Z188,Z188⟩,(R (R Z1028 u5 5) u53 53),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z425,Z3941,Z425,Z425⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2194 u44 44) u59 59),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R u26 Z1487 26),Z2396,Z3498⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4164,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1715 u36 36),(R u117 (R u113 Z2745 113) 117),Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z477,(R Z3965 u114 114),Z477,Z477⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2259,Z3339⟩,⟨⟨(R u6 Z638 6),Z4068,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,(R Z2433 u112 112),Z3545⟩,⟨(R u26 Z856 26),(R u100 Z1830 100),(R u117 Z2787 117),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,Z929,(R u100 Z1851 100),Z2841⟩,⟨⟨(R u71 Z313 71),Z3903,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u57 Z2080 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z519,Z3993,Z519,Z519⟩,(R (R Z1422 u90 90) u96 96),(R Z2326 u125 125),Z3412⟩,⟨⟨(R u7 Z694 7),Z4119,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1576,(R (R Z2618 u49 49) u59 59),Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z994,(R u6 Z1924 6),Z2896⟩,⟨⟨(R u1 Z379 1),(R Z3927 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),(R Z2165 u105 105),Z3257⟩,⟨⟨Z569,Z4013,Z569,Z569⟩,Z1462,(R u48 Z2383 48),Z3441⟩,⟨⟨(R u71 Z729 71),Z4139,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u100 Z2692 100),Z3641⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3862,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u117 Z1045 117),(R u7 Z1968 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z434,Z3945,Z434,Z434⟩,(R u57 Z1231 57),Z2205,Z3319⟩,⟨⟨Z607,Z4037,Z607,Z607⟩,(R u32 (R u26 Z1493 26) 32),Z2408,Z3508⟩,⟨(R u1 Z798 1),Z1746,Z2765,Z3699⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3879,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1095 70),Z2005,(R u57 Z3111 57)⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,(R (R Z1344 u28 28) u59 59),(R u100 Z2269 100),Z3353⟩,⟨⟨(R u6 Z650 6),Z4074,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1538 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3550⟩,⟨Z868,(R u100 Z1834 100),(R Z2805 u114 114),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R (R Z1875 u5 5) u53 53),Z2859⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3909,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),Z2117,Z3225⟩,⟨⟨Z526,Z3997,Z526,Z526⟩,Z1428,Z2361,Z3418⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1582 u96 96),Z2648,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u70 Z1940 70),Z2903⟩,⟨⟨(R u1 Z386 1),Z3933,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,(R Z1478 u125 125),(R u48 Z2387 48),Z3456⟩,⟨⟨Z739,(R Z4151 u114 114),Z739,Z739⟩,(R u1 Z1653 1),(R u117 Z2729 117),Z3651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R u7 Z1977 7),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z448,Z3951,Z448,Z448⟩,(R u26 Z1274 26),(R (R Z2220 u105 105) u123 123),Z3324⟩,⟨⟨Z618,(R Z4042 u115 115),Z618,Z618⟩,(R u26 Z1499 26),Z2422,Z3514⟩,⟨(R u1 Z809 1),Z1763,Z2770,Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3883,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),(R u48 Z2025 48),(R u57 Z3124 57)⟩,⟨⟨Z495,Z3975,Z495,Z495⟩,(R Z1348 u59 59),(R Z2297 u46 46),Z3375⟩,⟨⟨(R u70 Z667 70),Z4080,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1543 32),Z2554,Z3568⟩,⟨Z900,(R u100 Z1838 100),Z2813,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3810,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z975 u28 28),(R u117 Z1892 117),Z2875⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3917,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z549 u44 44),(R Z4003 u115 115),(R Z549 u44 44),(R Z549 u44 44)⟩,Z1440,Z2372,Z3427⟩,⟨⟨Z709,Z4129,Z709,Z709⟩,(R u32 Z1589 32),Z2654,Z3619⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,Z1004,(R u70 Z1949 70),Z2909⟩,⟨⟨(R u65 Z405 65),Z3937,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),Z2185,Z3295⟩,⟨⟨Z580,(R Z4025 u114 114),Z580,Z580⟩,(R u32 (R u26 Z1482 26) 32),(R u48 Z2392 48),Z3486⟩,⟨⟨(R u32 Z751 32),(R Z4156 u115 115),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1698,(R u117 Z2736 117),Z3666⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3871,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),(R u71 Z1993 71),Z3098⟩,⟨⟨(R Z468 u90 90),Z3959,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),Z2252,Z3331⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1528 u90 90) u96 96),(R Z2429 u112 112),Z3521⟩,⟨Z849,(R (R Z1798 u97 97) u115 115),(R Z2778 u53 53),Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3895,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),(R u100 Z2049 100),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,(R (R Z1371 u89 89) u123 123),(R Z2301 u46 46),Z3382⟩,⟨⟨(R u70 Z674 70),Z4086,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1550,(R (R Z2563 u49 49) u58 58),Z3574⟩,⟨Z907,(R u100 Z1842 100),Z2824,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3776,(R u1 Z10 1),(R u1 Z10 1)⟩,Z919,(R u100 Z1848 100),(R u117 Z2835 117)⟩,⟨⟨(R u71 Z310 71),Z3900,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),(R u57 Z2074 57),Z3200⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,Z1410,Z2317,Z3390⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1572,(R (R Z2615 u49 49) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,(R u6 Z1915 6),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z373 1),Z3922,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,Z2158,Z3245⟩,⟨⟨Z560,Z4010,Z560,Z560⟩,Z1454,(R Z2379 u112 112),Z3436⟩,⟨⟨(R u71 Z723 71),Z4136,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2665,Z3632⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1032,(R u7 Z1962 7),(R u57 Z2928 57)⟩,⟨⟨Z428,Z3942,Z428,Z428⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2195 u44 44) u59 59),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z601 u5 5),Z4031,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1488 26),Z2398,Z3500⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4165,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1716 u36 36),(R (R u117 Z2750 117) u125 125),Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R u71 Z2002 71),(R Z3103 u123 123)⟩,⟨⟨Z478,(R Z3966 u114 114),Z478,Z478⟩,Z1322,(R u100 Z2263 100),Z3341⟩,⟨⟨(R u6 Z641 6),(R Z4070 u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1535 32),(R u48 Z2444 48),Z3546⟩,⟨Z858,(R u100 Z1831 100),(R u117 Z2788 117),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z947 u81 81) u115 115),Z1852,(R u117 Z2846 117)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u57 Z2081 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z521,Z3994,Z521,Z521⟩,(R (R Z1423 u90 90) u96 96),(R (R Z2327 u105 105) u125 125),Z3413⟩,⟨⟨(R u7 Z695 7),Z4120,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1578,(R Z2619 u59 59),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,(R Z1926 u46 46),Z2899⟩,⟨⟨(R u1 Z382 1),(R Z3928 u115 115),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1178 32),(R (R Z2166 u105 105) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z572,Z4014,Z572,Z572⟩,Z1468,(R u48 Z2384 48),Z3443⟩,⟨⟨(R u71 Z730 71),(R (R Z4147 u114 114) u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1644 1),(R u100 Z2693 100),Z3642⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1051 u69 69) u81 81),(R u7 Z1971 7),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z437 26),Z3946,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u57 Z1232 57),Z2214,Z3320⟩,⟨⟨Z612,Z4038,Z612,Z612⟩,(R u32 (R u26 Z1494 26) 32),Z2419,Z3509⟩,⟨(R u1 Z800 1),Z1757,Z2766,Z3706⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3880,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1097 70),Z2011,(R u57 Z3112 57)⟩,⟨⟨Z487,Z3972,Z487,Z487⟩,(R (R Z1345 u28 28) u59 59),(R Z2272 u112 112),Z3359⟩,⟨⟨(R Z656 u46 46),Z4075,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1539 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3563⟩,⟨(R (R (R Z895 u81 81) u90 90) u114 114),(R u100 Z1835 100),Z2806,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3789,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z964,(R (R Z1876 u5 5) u53 53),Z2862⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3910,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),Z2126,Z3226⟩,⟨⟨Z527,Z3998,Z527,Z527⟩,Z1431,Z2362,Z3422⟩,⟨⟨(R u7 Z703 7),(R Z4125 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1583 u96 96),Z2649,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u70 Z1941 70),Z2906⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,Z1193,Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2388 48),Z3462⟩,⟨⟨(R u32 Z745 32),(R Z4152 u114 114),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1655 1),(R u117 Z2730 117),Z3661⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3867,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1065 6),(R u7 Z1978 7),Z3095⟩,⟨⟨Z451,Z3952,Z451,Z451⟩,(R u26 Z1275 26),(R Z2221 u123 123),Z3325⟩,⟨⟨Z619,Z4044,Z619,Z619⟩,(R u26 Z1500 26),Z2424,Z3515⟩,⟨(R Z814 u49 49),(R Z1768 u36 36),Z2771,Z3712⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3884,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R Z2034 u36 36),(R Z3129 u53 53)⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,Z1354,(R Z2298 u46 46),Z3376⟩,⟨⟨(R u70 Z668 70),Z4081,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1544 32),Z2557,Z3569⟩,⟨Z902,(R u100 Z1839 100),Z2814,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3811,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z976 u28 28),(R (R Z1900 u69 69) u97 97),Z2878⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3918,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R (R Z2142 u46 46) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4004 u115 115),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1449,Z2374,Z3430⟩,⟨⟨(R u71 Z714 71),Z4130,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1590 32),Z2656,Z3620⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3840,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1005,(R u70 Z1950 70),Z2910⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3938,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1213 u96 96),Z2188,Z3301⟩,⟨⟨Z586,(R Z4026 u115 115),Z586,Z586⟩,(R u32 Z1483 32),Z2393,Z3488⟩,⟨⟨(R u48 Z752 48),(R Z4157 u115 115),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1699,(R u117 (R u113 Z2738 113) 117),Z3668⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3872,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),(R u71 Z1994 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z472 u90 90),Z3960,(R Z472 u90 90),(R Z472 u90 90)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),Z2253,Z3333⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1529 u90 90) u96 96),(R Z2430 u112 112),Z3522⟩,⟨(R u26 Z850 26),(R u100 Z1826 100),(R u117 Z2781 117),Z3718⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),(R Z2061 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z504,Z3980,Z504,Z504⟩,(R (R Z1372 u89 89) u123 123),Z2302,Z3384⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1552,(R (R Z2565 u49 49) u58 58),Z3575⟩,⟨Z909,(R u100 Z1843 100),(R Z2829 u53 53),Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2227518 ok2227518)
