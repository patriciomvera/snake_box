import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986798663) (lf 57349) (lf 57349)) (node (lf 31337759301653) (lf 1157564758855909600) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622741) (lf 2031736) (lf 12416622741) (lf 12416622741)) (lf 123709085573325)) (node (node (lf 40133852209157) (lf 62129856929871) (lf 40133852209157) (lf 40133852209157)) (node (lf 52231030431767) (lf 3277083) (lf 52231030431767) (lf 52231030431767)) (lf 12819325099) (lf 14967054551)) (node (node (lf 80999653353768227677749252) (lf 136905641205973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218610196615) (lf 3260741) (lf 96218610196615) (lf 96218610196615)) (lf 1026937276964839556) (lf 14967070875)) (node (node (lf 7600842271574581174406) (lf 13946306041455445884986) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11611234445) (lf 3391845) (lf 11611234445) (lf 11611234445)) (lf 129206375243915) (lf 140202833862871))) (node (node (node (lf 2483200005) (lf 66528037642341) (lf 2483200005) (lf 2483200005)) (node (lf 14563877013) (lf 3424517) (lf 14563877013) (lf 14563877013)) (lf 93696104730989123407757334) (lf 8855446076609906966728)) (node (node (lf 92919001325701) (lf 140203907735787) (lf 92919001325701) (lf 92919001325701)) (node (lf 10671595665) (lf 3211559) (lf 10671595665) (lf 10671595665)) (lf 3557138461) (lf 66526426882073)) (node (node (lf 112711552868493) (lf 13798705064517816729654) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440712) (lf 3293515) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 118211393151111) (lf 68725987057693)) (node (node (lf 14026940557) (lf 8389615733) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221931) (lf 3482023) (lf 131403519221931) (lf 131403519221931)) (lf 1495245658989871116) (lf 1843297))) (node (node (node (lf 1543577607) (lf 8255266891) (lf 1543577607) (lf 1543577607)) (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (lf 31339772715033) (lf 7852466261)) (node (node (lf 1812062219) (lf 9372026984762366017742) (lf 1812062219) (lf 1812062219)) (node (lf 29140078370853) (lf 3408175) (lf 29140078370853) (lf 29140078370853)) (lf 69823216607263) (lf 136903762043033)) (node (node (lf 43431850270727) (lf 66528440295513) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438747504683) (lf 3342675) (lf 32438747504683) (lf 32438747504683)) (lf 12101532526851584983048) (lf 123709890863261)) (node (node (lf 86321931657349) (lf 14093884496544902529118) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526737) (lf 3473785) (lf 97318524526737) (lf 97318524526737)) (lf 61028197556295) (lf 17248821465))) (node (node (node (lf 13355835527) (lf 15772262573) (lf 13355835527) (lf 13355835527)) (node (lf 1946329101) (lf 3293461) (lf 1946329101) (lf 1946329101)) (lf 101716973658265) (lf 14295802005)) (node (node (lf 7453250302387237781643) (lf 17248952497) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125905692565637) (lf 3309885) (lf 125905692565637) (lf 125905692565637)) (lf 55530505183301) (lf 6241869899)) (node (node (lf 87420906365063) (lf 136905641107641) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816082649227) (lf 3293535) (lf 102816082649227) (lf 102816082649227)) (lf 1663051) (lf 69825498701911)) (node (node (lf 30238650327047) (lf 9445881521099197104318) (lf 30238650327047) (lf 30238650327047)) (node (lf 483383) (lf 3383707) (lf 483383) (lf 483383)) (lf 122609439695047) (lf 6778560549)))) (node (node (node (node (lf 1106053) (lf 16040911047) (lf 1106053) (lf 1106053)) (node (lf 31337759285257) (lf 3195139) (lf 31337759285257) (lf 31337759285257)) (lf 1098979476296204436) (lf 114912858284177)) (node (node (lf 40134926016521) (lf 62129856897071) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777399830) (lf 3522845) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16845856939) (lf 14967038151)) (node (node (lf 81000834017453136398098436) (lf 1135043461982748852) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 127004935774343) (lf 3211591) (lf 127004935774343) (lf 127004935774343)) (lf 43435608825863) (lf 9224371956933029609626)) (node (node (lf 1224988445433233416) (lf 140204713140443) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 792728653582860428) (lf 3309929) (lf 792728653582860428) (lf 792728653582860428)) (lf 129207314768011) (lf 140202699612367))) (node (node (node (lf 9463472261) (lf 66527500738601) (lf 9463472261) (lf 9463472261)) (node (lf 14564139161) (lf 3514795) (lf 14564139161) (lf 14564139161)) (lf 16577405111) (lf 8855446076609772716176)) (node (node (lf 110511187435657) (lf 132507192058063) (lf 110511187435657) (lf 110511187435657)) (node (lf 15100797073) (lf 3408169) (lf 15100797073) (lf 15100797073)) (lf 4228341807) (lf 66526426865737)) (node (node (lf 112711552966797) (lf 140204444672183) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222823) (lf 3490125) (lf 101716705222823) (lf 101716705222823)) (lf 1035945575865442438) (lf 105181121531399715726983196)) (node (node (lf 1220629) (lf 17249050875) (lf 1220629) (lf 1220629)) (node (lf 96218744414351) (lf 3277173) (lf 96218744414351) (lf 96218744414351)) (lf 14027432139) (lf 1585320401457348696))) (node (node (node (lf 2617368583) (lf 1958123) (lf 2617368583) (lf 2617368583)) (node (lf 120409073885339) (lf 3260687) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 6241820693)) (node (node (lf 5033385995) (lf 202317723713640) (lf 5033385995) (lf 5033385995)) (node (lf 55528894308389) (lf 3162419) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 25840603750411) (lf 66527500640313) (lf 25840603750411) (lf 25840603750411)) (node (lf 32438747488267) (lf 3211609) (lf 32438747488267) (lf 32438747488267)) (lf 119310502125765) (lf 139103053717661)) (node (node (lf 117108525670533) (lf 14093884494345342271550) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849681) (lf 3195259) (lf 132503030849681) (lf 132503030849681)) (lf 61029271330887) (lf 876647))) (node (node (node (lf 7305658333200028598407) (lf 16980517037) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10478164980977407000588) (lf 3227927) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 833265998702641304) (lf 6376071255)) (node (node (lf 42332338626571) (lf 68727597867109) (lf 42332338626571) (lf 42332338626571)) (node (lf 1368103) (lf 3277119) (lf 1368103) (lf 1368103)) (lf 11953940565911115702276) (lf 8255168603)) (node (node (lf 113810124972175) (lf 9445854497302812229816) (lf 113810124972175) (lf 113810124972175)) (node (lf 1053944578930204810) (lf 3408225) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 58829979623499) (lf 69825498701855)) (node (node (lf 10256777044239291965446) (lf 141304359002353) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1532087) (lf 1179664) (lf 1532087) (lf 1532087)) (lf 122609439694991) (lf 1876133)))) (node (node (node (node (lf 1089541) (lf 15503777959) (lf 1089541) (lf 1089541)) (node (lf 10330428896601853558792) (lf 3260675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825655831) (lf 123709085556937)) (node (node (lf 92918464454791) (lf 69826438324303) (lf 92918464454791) (lf 92918464454791)) (node (lf 10671579279) (lf 3473695) (lf 10671579279) (lf 10671579279)) (lf 483357) (lf 14430036119)) (node (node (lf 95118293049483) (lf 69827109511271) (lf 95118293049483) (lf 95118293049483)) (node (lf 1035927981531652230) (lf 3375433) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12027736550504854511622) (lf 53332555816989)) (node (node (lf 149534722326536) (lf 139105067032763) (lf 149534722326536) (lf 149534722326536)) (node (lf 61027123585063) (lf 3211631) (lf 61027123585063) (lf 61027123585063)) (lf 1679437) (lf 122609976598687))) (node (node (node (lf 11074117765) (lf 62129453998121) (lf 11074117765) (lf 11074117765)) (node (lf 32437673631771) (lf 3424519) (lf 32437673631771) (lf 32437673631771)) (lf 12282290327) (lf 185823505596500)) (node (node (lf 7379382255801213173892) (lf 132507191861423) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15100747921) (lf 3522857) (lf 15100747921) (lf 15100747921)) (lf 4228309023) (lf 53332287234073)) (node (node (lf 7527046286980775231620) (lf 140204310323415) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716705222793) (lf 3457359) (lf 101716705222793) (lf 101716705222793)) (lf 57730333745223) (lf 123709890977949)) (node (node (lf 29138736029701) (lf 17249050869) (lf 29138736029701) (lf 29138736029701)) (node (lf 131403384938639) (lf 3228023) (lf 131403384938639) (lf 131403384938639)) (lf 13758980237) (lf 15101321437))) (node (node (node (lf 4765048839) (lf 16040943819) (lf 4765048839) (lf 4765048839)) (node (lf 981886983818403978) (lf 3440913) (lf 981886983818403978) (lf 981886983818403978)) (lf 3825541145) (lf 102762974726248130400518164)) (node (node (lf 11476770955) (lf 202317723713640) (lf 11476770955) (lf 11476770955)) (node (lf 10773348927599370633253) (lf 3309875) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 140200551768223) (lf 123709622395033)) (node (node (lf 43432789794823) (lf 113643491687329514818043960) (lf 43432789794823) (lf 43432789794823)) (node (lf 10994736881380184383498) (lf 3391835) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 119310502109321) (lf 9298167940976811344028)) (node (node (lf 954862087519248516) (lf 140204578889951) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030800529) (lf 3309947) (lf 132503030800529) (lf 132503030800529)) (lf 12322848423038629232654) (lf 1925351))) (node (node (node (lf 40133315338247) (lf 15369609389) (lf 40133315338247) (lf 40133315338247)) (node (lf 10537312397) (lf 3375385) (lf 10537312397) (lf 10537312397)) (lf 483371) (lf 52232775720983)) (node (node (lf 24740152582149) (lf 66528305913909) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239321546759) (lf 3375425) (lf 30239321546759) (lf 30239321546759)) (lf 125908377215173) (lf 8255135771)) (node (node (lf 113811198697611) (lf 2056315) (lf 113811198697611) (lf 113811198697611)) (node (lf 3020251149) (lf 3514795) (lf 3020251149) (lf 3020251149)) (lf 50033081278475) (lf 52232641437727)) (node (node (lf 100615985488007) (lf 141304358904033) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639445) (lf 1376296) (lf 3825639445) (lf 3825639445)) (lf 131405532684431) (lf 1892455)))) (node (node (node (node (lf 4630585349) (lf 62129454243881) (lf 4630585349) (lf 4630585349)) (node (lf 10330573028832560988168) (lf 3326211) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7986470967) (lf 132506252353737)) (node (node (lf 110512261111943) (lf 69826438291503) (lf 110512261111943) (lf 110512261111943)) (node (lf 14966579343) (lf 3260709) (lf 14966579343) (lf 14966579343)) (lf 1024053) (lf 53332287348809)) (node (node (lf 95117487743109) (lf 66528440279095) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 3490121) (lf 57728185999369) (lf 57728185999369)) (lf 127008023060679) (lf 68725987057749)) (node (node (lf 11879456911) (lf 1144052860663447770) (lf 11879456911) (lf 11879456911)) (node (lf 11142328850567594852390) (lf 3375473) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 51132458639373) (lf 9371954918371161194654))) (node (node (node (lf 13221798021) (lf 1925227) (lf 13221798021) (lf 13221798021)) (node (lf 10404224882845128286218) (lf 3358987) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1515577) (lf 14631485652)) (node (node (lf 1006739467) (lf 140203773452495) (lf 1006739467) (lf 1006739467)) (node (lf 123155906789520) (lf 3326251) (lf 123155906789520) (lf 123155906789520)) (lf 8523341855) (lf 123709622509769)) (node (node (lf 25839664226315) (lf 1117028512710705334) (lf 25839664226315) (lf 25839664226315)) (node (lf 828755251310133384) (lf 3195219) (lf 828755251310133384) (lf 828755251310133384)) (lf 57729259970569) (lf 123709890928845)) (node (node (lf 10182981046451145187332) (lf 2089087) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781505959783715651726) (lf 3342711) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14832738501) (lf 15101305049))) (node (node (node (lf 11208302727) (lf 16980517099) (lf 11208302727) (lf 11208302727)) (node (lf 1946378261) (lf 3178773) (lf 1946378261) (lf 1946378261)) (lf 94300641405253634983526424) (lf 14564368533)) (node (node (lf 13624270987) (lf 16175194289) (lf 13624270987) (lf 13624270987)) (node (lf 95119098552453) (lf 3211577) (lf 95119098552453) (lf 95119098552453)) (lf 516153) (lf 9150593986187843240088)) (node (node (lf 81605370723245044522893318) (lf 136905775554745) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 129204361732267) (lf 3277149) (lf 129204361732267) (lf 129204361732267)) (lf 936859236700815496) (lf 53332690034767)) (node (node (lf 47830836387863) (lf 140204310257855) (lf 47830836387863) (lf 47830836387863)) (node (lf 1080961229026295952) (lf 3473789) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122609573945543) (lf 7047258181))) (node (node (node (lf 13745036271621) (lf 1080992568731861164) (lf 13745036271621) (lf 13745036271621)) (node (lf 34636696870935) (lf 3490073) (lf 34636696870935) (lf 34636696870935)) (lf 4228341787) (lf 7986667591)) (node (node (lf 42334217707533) (lf 13724936101521842143284) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628003266567) (lf 3506497) (lf 56628003266567) (lf 56628003266567)) (lf 117111747289221) (lf 16846135515)) (node (node (lf 113811198828687) (lf 68727732002907) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390292621) (lf 3228003) (lf 97318390292621) (lf 97318390292621)) (lf 120410416455883) (lf 105785658223678075989245982)) (node (node (lf 963870386017198214) (lf 141303956250849) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3557072917) (lf 1671244) (lf 3557072917) (lf 3557072917)) (lf 8781650092566125297806) (lf 7047274535))))) (node (node (node (node (node (lf 90117) (lf 7986798631) (lf 90117) (lf 90117)) (node (lf 31337759301641) (lf 1157563659344281824) (lf 31337759301641) (lf 31337759301641)) (node (lf 16443187381) (lf 2064508) (lf 16443187381) (lf 16443187381)) (lf 114912858316945)) (node (node (lf 40134925950981) (lf 62129856929839) (lf 40134925950981) (lf 40134925950981)) (node (lf 52231030431759) (lf 3293467) (lf 52231030431759) (lf 52231030431759)) (lf 12819325083) (lf 14564384967)) (node (node (lf 81000833945388945089052676) (lf 136905641205941) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 3293509) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 16846119115)) (node (node (lf 1187857) (lf 13946297033705294348346) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 3506533) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 140202833862863))) (node (node (node (lf 4630683653) (lf 62129454227529) (lf 4630683653) (lf 4630683653)) (node (lf 119309428007061) (lf 3449251) (lf 119309428007061) (lf 119309428007061)) (lf 12819308727) (lf 8265082710607389065360)) (node (node (lf 110511187370117) (lf 132507192090831) (lf 110511187370117) (lf 110511187370117)) (node (lf 15100797085) (lf 3260711) (lf 15100797085) (lf 15100797085)) (lf 8388976669) (lf 53332287332425)) (node (node (lf 95118293049477) (lf 13798732086115580952630) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920940896786378424328) (lf 3342667) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 127007486173319) (lf 68725718556749)) (node (node (lf 11879456905) (lf 8389566557) (lf 11879456905) (lf 11879456905)) (node (lf 105015240155279) (lf 3506545) (lf 105015240155279) (lf 105015240155279)) (lf 12249052438445024641036) (lf 53332690051161))) (node (node (node (lf 2617319431) (lf 8255266859) (lf 2617319431) (lf 2617319431)) (node (lf 120407194837147) (lf 3326221) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 5973385237)) (node (node (lf 2885804043) (lf 9372026984762366017710) (lf 2885804043) (lf 2885804043)) (node (lf 24741763391493) (lf 3457327) (lf 24741763391493) (lf 24741763391493)) (lf 96114251522628260181950494) (lf 123709622493385)) (node (node (lf 25840603766799) (lf 66528440295481) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841543503883) (lf 3391829) (lf 25841543503883) (lf 25841543503883)) (lf 12101532535098123534344) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 14093884496544902529086) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 3506553) (lf 132503030849709) (lf 132503030849709)) (lf 61029271330891) (lf 9445746397716005191888))) (node (node (node (lf 11208417415) (lf 16980517093) (lf 11208417415) (lf 11208417415)) (node (lf 51129237020685) (lf 3326229) (lf 51129237020685) (lf 51129237020685)) (lf 136901614280873) (lf 16443416725)) (node (node (lf 1155085) (lf 16174948529) (lf 1155085) (lf 1155085)) (node (lf 1026915284316102788) (lf 3326269) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 42336097181701) (lf 8255152219)) (node (node (lf 96216999387271) (lf 141303956054201) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361715851) (lf 3318163) (lf 129204361715851) (lf 129204361715851)) (lf 50033081294923) (lf 53332690001951)) (node (node (lf 47830836371463) (lf 9445881518900173848766) (lf 47830836371463) (lf 47830836371463)) (node (lf 168229171806260) (lf 3473791) (lf 168229171806260) (lf 168229171806260)) (lf 131405532717255) (lf 13134604255219358924836)))) (node (node (node (node (lf 1138821) (lf 16040911015) (lf 1138821) (lf 1138821)) (node (lf 48929945329673) (lf 3219847) (lf 48929945329673) (lf 48929945329673)) (lf 1499191) (lf 132506252353743)) (node (node (lf 40134926082057) (lf 69826572574799) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551960982613777399822) (lf 3359007) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16845856923) (lf 16577716439)) (node (node (lf 86321394720907) (lf 1117027413064843444) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005875364007) (lf 3260743) (lf 127005875364007) (lf 127005875364007)) (lf 56629748359175) (lf 1810525)) (node (node (lf 1224988445433233416) (lf 140204713140411) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1433647) (lf 3391851) (lf 1433647) (lf 1433647)) (lf 1053962173398221003) (lf 122610245034143))) (node (node (node (lf 10000343173) (lf 57731139051561) (lf 10000343173) (lf 10000343173)) (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292327) (lf 712789)) (node (node (lf 110512261177481) (lf 132507192058031) (lf 110512261177481) (lf 110512261177481)) (node (lf 10537345169) (lf 3424553) (lf 10537345169) (lf 10537345169)) (lf 4228341791) (lf 48933972287513)) (node (node (lf 7526974222789667537028) (lf 136905775440087) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318121824393) (lf 3539277) (lf 97318121824393) (lf 97318121824393)) (lf 1646665) (lf 105181121517887267174711324)) (node (node (lf 15944596496389) (lf 16980599029) (lf 15944596496389) (lf 15944596496389)) (node (lf 131403384971431) (lf 3309941) (lf 131403384971431) (lf 131403384971431)) (lf 121509793849541) (lf 193520556818524))) (node (node (node (lf 4764852231) (lf 2056427) (lf 4764852231) (lf 4764852231)) (node (lf 102815008776331) (lf 3326223) (lf 102815008776331) (lf 102815008776331)) (lf 31339638497305) (lf 7852433477)) (node (node (lf 5033517067) (lf 202317723713640) (lf 5033517067) (lf 5033517067)) (node (lf 55528088969221) (lf 3195187) (lf 55528088969221) (lf 55528088969221)) (lf 105015642808479) (lf 119311307448473)) (node (node (lf 43432789794827) (lf 13872496543863466164312) (lf 43432789794827) (lf 43432789794827)) (node (lf 58827026554891) (lf 3277145) (lf 58827026554891) (lf 58827026554891)) (lf 110514274869385) (lf 139103053652125)) (node (node (lf 117110136348821) (lf 141304358953183) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390276241) (lf 3219847) (lf 97318390276241) (lf 97318390276241)) (lf 61028197523471) (lf 194620672491620))) (node (node (node (lf 1122313) (lf 16174915757) (lf 1122313) (lf 1122313)) (node (lf 10537361557) (lf 3277079) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740248) (lf 5973401671)) (node (node (lf 42333143932939) (lf 68727597867093) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239724216359) (lf 3309887) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 6376087579)) (node (node (lf 113811198713999) (lf 1121531563521802424) (lf 113811198713999) (lf 113811198713999)) (node (lf 1053944579064422538) (lf 3440993) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 50032947060747) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 141304359002337) (lf 118208171548823) (lf 118208171548823)) (node (lf 12483739828) (lf 1245208) (lf 12483739828) (lf 12483739828)) (lf 131405532717199) (lf 16443547845)))) (node (node (node (node (lf 872488965) (lf 1108016365720617126) (lf 872488965) (lf 872488965)) (node (lf 10330573011789929414664) (lf 3285391) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7986421815) (lf 132505178579145)) (node (node (lf 110510650499207) (lf 69826438324271) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819095707) (lf 3490079) (lf 12819095707) (lf 12819095707)) (lf 1024059) (lf 16577650839)) (node (node (lf 112710479093899) (lf 69827109511255) (lf 112710479093899) (lf 112710479093899)) (node (lf 1384489) (lf 3408201) (lf 1384489) (lf 1384489)) (lf 118211393167559) (lf 68725718605901)) (node (node (lf 9731956877) (lf 140204578791643) (lf 9731956877) (lf 9731956877)) (node (lf 61026049777679) (lf 3244399) (lf 61026049777679) (lf 61026049777679)) (lf 51132458688581) (lf 140202699579551))) (node (node (node (lf 13221601413) (lf 66527500509225) (lf 13221601413) (lf 13221601413)) (node (lf 50029859676187) (lf 3178761) (lf 50029859676187) (lf 50029859676187)) (lf 16577388711) (lf 1761493)) (node (node (lf 7379454317793767399558) (lf 140203773485263) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 86871888822416) (lf 3244331) (lf 86871888822416) (lf 86871888822416)) (lf 8523341879) (lf 66526963769369)) (node (node (lf 7527046286980976582788) (lf 140204310323383) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 6789194545579406164104) (lf 3490127) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 57729259986953) (lf 139103053766861)) (node (node (lf 46730922074117) (lf 17249050845) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010555477762724118670) (lf 3252619) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14027432133) (lf 141302345490649))) (node (node (node (lf 79187223900077411688054791) (lf 16040943787) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 981886983952621706) (lf 3457297) (lf 981886983952621706) (lf 981886983952621706)) (lf 8120639529) (lf 14832836821)) (node (node (lf 13624254603) (lf 24696987752) (lf 13624254603) (lf 13624254603)) (node (lf 10773348927599102173188) (lf 3326259) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 860289795624386718) (lf 136904298930329)) (node (node (lf 43433863536647) (lf 13872496543862660726840) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994736881380318601226) (lf 3178845) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 119311039013001) (lf 9298167940976811278492)) (node (node (lf 1237015) (lf 140204578889919) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 3342715) (lf 797232803100295312) (lf 797232803100295312)) (lf 12322920480632667160590) (lf 15705358564))) (node (node (node (lf 22541666164743) (lf 16980222125) (lf 22541666164743) (lf 22541666164743)) (node (lf 990878240020267148) (lf 3408153) (lf 990878240020267148) (lf 990878240020267148)) (lf 483355) (lf 6376054855)) (node (node (lf 42332338626565) (lf 13724936103172250566708) (lf 42332338626565) (lf 42332338626565)) (node (lf 56628540153895) (lf 3408193) (lf 56628540153895) (lf 56628540153895)) (lf 117111478853765) (lf 104576584825608357357895706)) (node (node (lf 96217938911367) (lf 69827377979499) (lf 96217938911367) (lf 96217938911367)) (node (lf 3020201997) (lf 3539297) (lf 3020201997) (lf 3020201997)) (lf 58829174300683) (lf 69825364418591)) (node (node (lf 118208171532423) (lf 141304224751857) (lf 118208171532423) (lf 118208171532423)) (node (lf 434213) (lf 1409068) (lf 434213) (lf 434213)) (lf 8781650092566125297862) (lf 7449944167)))) (node (node (node (node (lf 1409392645) (lf 66527500755017) (lf 1409392645) (lf 1409392645)) (node (lf 10330573028832560971784) (lf 3350935) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 3691307031) (lf 123709085524113)) (node (node (lf 84122371432581) (lf 61029808201775) (lf 84122371432581) (lf 84122371432581)) (node (lf 14966841503) (lf 3309861) (lf 14966841503) (lf 14966841503)) (lf 368669) (lf 66526963769431)) (node (node (lf 112709673787525) (lf 66528440148023) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920724715757726105608) (lf 3539273) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 118210990497927) (lf 53332555767837)) (node (node (lf 14026940559) (lf 1135045110511911098) (lf 14026940559) (lf 14026940559)) (node (lf 11142328842320922066958) (lf 3408241) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1495245658989871172) (lf 9371954918371161129118))) (node (node (node (lf 7231862348606289805445) (lf 8255299691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10404369013426366930954) (lf 3490059) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3825655849) (lf 1744981)) (node (node (lf 1812045835) (lf 140203773452463) (lf 1812045835) (lf 1812045835)) (node (lf 123155906756752) (lf 3391789) (lf 123155906756752) (lf 123155906756752)) (lf 34638576082975) (lf 136904298930391)) (node (node (lf 43431850270731) (lf 1144050110474928310) (lf 43431850270731) (lf 43431850270731)) (node (lf 828759099802173576) (lf 3227987) (lf 828759099802173576) (lf 828759099802173576)) (lf 57730333745161) (lf 139103322218709)) (node (node (lf 10182981059645553180693) (lf 69827243663455) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8781505959783715618958) (lf 3408249) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 13758931085) (lf 15101305041))) (node (node (node (lf 13355786375) (lf 16175161517) (lf 13355786375) (lf 13355786375)) (node (lf 51129237069845) (lf 3195157) (lf 51129237069845) (lf 51129237069845)) (lf 101717107875993) (lf 14832804037)) (node (node (lf 11476885643) (lf 141303419363537) (lf 11476885643) (lf 11476885643)) (node (lf 125905692598437) (lf 3277113) (lf 125905692598437) (lf 125905692598437)) (lf 21475344440) (lf 9150593986187843141784)) (node (node (lf 87420906365067) (lf 141303956299961) (lf 87420906365067) (lf 87420906365067)) (node (lf 102815948431499) (lf 3293533) (lf 102815948431499) (lf 102815948431499)) (lf 972888033719779464) (lf 69825498701915)) (node (node (lf 30238247673863) (lf 9445881521099734106334) (lf 30238247673863) (lf 30238247673863)) (node (lf 1080961228892078224) (lf 3506557) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 131405666967751) (lf 7047258149))) (node (node (node (lf 22541129293829) (lf 1135035764260307116) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882915351) (lf 3522841) (lf 52228882915351) (lf 52228882915351)) (lf 3959775259) (lf 5839052823)) (node (node (lf 42333143932933) (lf 139104933028069) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144912192706764806) (lf 3522881) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 125907840311429) (lf 14832853147)) (node (node (lf 6420178585566483398790) (lf 69827243630683) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686315) (lf 3260771) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 123710025195727)) (node (node (lf 963870386419851398) (lf 1157564759124410608) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7852171301) (lf 1687630) (lf 7852171301) (lf 7852171301)) (lf 8781650092566125265038) (lf 7986864231))))) (node (node (node (node (node (lf 90119) (lf 6912794663) (lf 90119) (lf 90119)) (node (lf 48929945346057) (lf 3162371) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148056213) (lf 2080894) (lf 12148056213) (lf 12148056213)) (lf 123709085573321)) (node (node (lf 22541666230281) (lf 69826572574823) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551816850382935736334) (lf 3326235) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 16845889723) (lf 16577667287)) (node (node (lf 81000834017446539126980612) (lf 136905641074869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100616656707719) (lf 3342661) (lf 100616656707719) (lf 100616656707719)) (lf 47834058006599) (lf 14698504347)) (node (node (lf 9346855575561) (lf 13946306040904549089338) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686285) (lf 3178857) (lf 11879686285) (lf 11879686285)) (lf 120410416439435) (lf 123710025097375))) (node (node (node (lf 4630814725) (lf 62129454227497) (lf 4630814725) (lf 4630814725)) (node (lf 12416393353) (lf 3457285) (lf 12416393353) (lf 12416393353)) (lf 12416639143) (lf 8855378520966094717072)) (node (node (lf 110512261111941) (lf 132507192090799) (lf 110512261111941) (lf 110512261111941)) (node (lf 10671562897) (lf 3309863) (lf 10671562897) (lf 10671562897)) (lf 11658900732827557789724) (lf 66526963769429)) (node (node (lf 112710479093893) (lf 140204444672231) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168335525) (lf 3391821) (lf 101716168335525) (lf 101716168335525)) (lf 963883583378350214) (lf 51132995575837)) (node (node (lf 14026940553) (lf 1711436586065756252) (lf 14026940553) (lf 14026940553)) (node (lf 131403519221903) (lf 3539313) (lf 131403519221903) (lf 131403519221903)) (lf 1495245658989821964) (lf 1585320401457348696))) (node (node (node (lf 4764803079) (lf 7181262891) (lf 4764803079) (lf 4764803079)) (node (lf 102814874558603) (lf 3211535) (lf 102814874558603) (lf 102814874558603)) (lf 3825639465) (lf 6241820741)) (node (node (lf 5033287691) (lf 8855513644349823500462) (lf 5033287691) (lf 5033287691)) (node (lf 55528357437477) (lf 3506479) (lf 55528357437477) (lf 55528357437477)) (lf 105015911243935) (lf 136904298930389)) (node (node (lf 43432789811215) (lf 66528440164409) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827026571307) (lf 3473749) (lf 58827026571307) (lf 58827026571307)) (lf 12101532535098123517960) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 14093884496544902398014) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524493969) (lf 3539321) (lf 97318524493969) (lf 97318524493969)) (lf 52232104534031) (lf 843877))) (node (node (node (lf 13355901063) (lf 16175112365) (lf 13355901063) (lf 13355901063)) (node (lf 6241361941) (lf 3162391) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 9003002018649834291348)) (node (node (lf 15944059559947) (lf 1153054011731607728) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026919682362613892) (lf 3211583) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 55530505150469) (lf 6241869851)) (node (node (lf 113809185431687) (lf 1153058410315284696) (lf 113809185431687) (lf 113809185431687)) (node (lf 1053944579064430763) (lf 3342687) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829174317131) (lf 69825498701903)) (node (node (lf 47832447049751) (lf 9408965512754617893054) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499317) (lf 3506559) (lf 1499317) (lf 1499317)) (lf 113813078204559) (lf 2007269)))) (node (node (node (node (lf 1138823) (lf 16577781959) (lf 1138823) (lf 1138823)) (node (lf 48932092846101) (lf 3227907) (lf 48932092846101) (lf 48932092846101)) (lf 4228325431) (lf 123709085573265)) (node (node (lf 79791760605869319544422404) (lf 69826572574767) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10551960982613777367054) (lf 3408159) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1126004372998013082) (lf 14967038103)) (node (node (lf 95117487743115) (lf 1135041811574325428) (lf 95117487743115) (lf 95117487743115)) (node (lf 127005338427527) (lf 3293511) (lf 127005338427527) (lf 127005338427527)) (lf 12027736546106405347334) (lf 53332555817037)) (node (node (lf 149534722342924) (lf 139105067163867) (lf 149534722342924) (lf 149534722342924)) (node (lf 61027123585067) (lf 3457387) (lf 61027123585067) (lf 61027123585067)) (lf 1053962173263995018) (lf 140202699612319))) (node (node (node (lf 11074084997) (lf 66528037642313) (lf 11074084997) (lf 11074084997)) (node (lf 1269787) (lf 3358983) (lf 1269787) (lf 1269787)) (lf 12819292311) (lf 745557)) (node (node (lf 110512261243017) (lf 140203907735759) (lf 110512261243017) (lf 110512261243017)) (node (lf 15100780697) (lf 3457321) (lf 15100780697) (lf 15100780697)) (lf 8523341883) (lf 66526426865689)) (node (node (lf 7527046280383705464964) (lf 136905775440055) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716168335497) (lf 3359055) (lf 101716168335497) (lf 101716168335497)) (lf 57729259987013) (lf 123709890977997)) (node (node (lf 29139004497941) (lf 139105067245789) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971407) (lf 3342709) (lf 131403384971407) (lf 131403384971407)) (lf 13758980293) (lf 193520556818520))) (node (node (node (lf 2617434119) (lf 1925323) (lf 2617434119) (lf 2617434119)) (node (lf 120409073868939) (lf 3375377) (lf 120409073868939) (lf 120409073868939)) (lf 66524279119913) (lf 5704818709)) (node (node (lf 80396297311661228071944203) (lf 202317723713640) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 55528894275589) (lf 3227955) (lf 55528894275589) (lf 55528894275589)) (lf 140200551833775) (lf 136903762026649)) (node (node (lf 43433863536651) (lf 13872496543863466164280) (lf 43433863536651) (lf 43433863536651)) (node (lf 10994520702001000833034) (lf 3342681) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 114912455614601) (lf 9298167940976811344076)) (node (node (lf 117110136283269) (lf 141304358953151) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833321) (lf 3244411) (lf 132503030833321) (lf 132503030833321)) (lf 61029271330831) (lf 1892581))) (node (node (node (lf 13745036271623) (lf 16980418765) (lf 13745036271623) (lf 13745036271623)) (node (lf 10537361549) (lf 3293463) (lf 10537361549) (lf 10537361549)) (lf 1531963) (lf 7986683991)) (node (node (lf 42334217674763) (lf 68727597867061) (lf 42334217674763) (lf 42334217674763)) (node (lf 25841275035655) (lf 3326271) (lf 25841275035655) (lf 25841275035655)) (lf 125907840344261) (lf 8255135819)) (node (node (lf 96217938911371) (lf 1153058410315055288) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417261) (lf 3473761) (lf 1417261) (lf 1417261)) (lf 58829040082955) (lf 52232909873183)) (node (node (lf 118207768879239) (lf 141304358969585) (lf 118207768879239) (lf 118207768879239)) (node (lf 1482805) (lf 1277980) (lf 1482805) (lf 1482805)) (lf 131406606491847) (lf 16443547813)))) (node (node (node (node (lf 1409359877) (lf 66528037642343) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560988180) (lf 3293443) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 4228309031) (lf 114912724066449)) (node (node (lf 92919001325703) (lf 61030076637231) (lf 92919001325703) (lf 92919001325703)) (node (lf 14966579355) (lf 3522847) (lf 14966579355) (lf 14966579355)) (lf 434221) (lf 9076798002144061472918)) (node (node (lf 112711552835723) (lf 69827109511223) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999399) (lf 3424585) (lf 57728185999399) (lf 57728185999399)) (lf 127007486189767) (lf 51133398229021)) (node (node (lf 9731956873) (lf 140204578791611) (lf 9731956873) (lf 9731956873)) (node (lf 61027123585039) (lf 3285391) (lf 61027123585039) (lf 61027123585039)) (lf 42336231399437) (lf 140202699514015))) (node (node (node (lf 11074183301) (lf 108807751488355205487820840) (lf 11074183301) (lf 11074183301)) (node (lf 50029859659787) (lf 3211529) (lf 50029859659787) (lf 50029859659787)) (lf 16577388695) (lf 1794261)) (node (node (lf 7379454317793767399556) (lf 140203773485231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1008893188419813520) (lf 3260715) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 4228243487) (lf 66526426767385)) (node (node (lf 1171471) (lf 135805189939383) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 3539279) (lf 828759099802173604) (lf 828759099802173604)) (lf 57730333745221) (lf 121510733389981)) (node (node (lf 46731190509573) (lf 16980549853) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 3277175) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912724033677) (lf 15101321433))) (node (node (node (lf 9597689991) (lf 16846250187) (lf 9597689991) (lf 9597689991)) (node (lf 1286173) (lf 3490065) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 14564368581)) (node (node (lf 10403045515) (lf 17248952559) (lf 10403045515) (lf 10403045515)) (node (lf 10773348927599370608644) (lf 3424567) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1144019321196298398) (lf 136903761928345)) (node (node (lf 43433863667727) (lf 13872496542763149099064) (lf 43433863667727) (lf 43433863667727)) (node (lf 102816082665643) (lf 3195229) (lf 102816082665643) (lf 102816082665643)) (lf 972891882211819716) (lf 9298167940976408625308)) (node (node (lf 17044108140551) (lf 140204578824415) (lf 17044108140551) (lf 17044108140551)) (node (lf 1080961229026328744) (lf 3391869) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12322920488879339945998) (lf 1876069))) (node (node (node (lf 40133852209159) (lf 1135039063198040268) (lf 40133852209159) (lf 40133852209159)) (node (lf 1302559) (lf 3424537) (lf 1302559) (lf 1302559)) (lf 1007675) (lf 7986733143)) (node (node (lf 24740957921293) (lf 13724936103172250435636) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724199943) (lf 3440961) (lf 30239724199943) (lf 30239724199943)) (lf 125907571875973) (lf 14967087323)) (node (node (lf 113810124955783) (lf 69827377979483) (lf 113810124955783) (lf 113810124955783)) (node (lf 1351104630041640972) (lf 3162467) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12175328519691929477130) (lf 69825364353055)) (node (node (lf 819742003801809030) (lf 141304224751841) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 434197) (lf 1425454) (lf 434197) (lf 434197)) (lf 8191291231262545068174) (lf 7986815079)))) (node (node (node (node (lf 2483134469) (lf 66527500754985) (lf 2483134469) (lf 2483134469)) (node (lf 10268893333) (lf 3391749) (lf 10268893333) (lf 10268893333)) (lf 7986405415) (lf 132505178546321)) (node (node (lf 92918464454789) (lf 69826438094895) (lf 92918464454789) (lf 92918464454789)) (node (lf 8191210140077751713934) (lf 3326245) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1024045) (lf 53332287348761)) (node (node (lf 95118293082253) (lf 69826975162423) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940896786378440740) (lf 3244363) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 127007083520135) (lf 68725987057741)) (node (node (lf 9731940489) (lf 1144052309766652090) (lf 9731940489) (lf 9731940489)) (node (lf 11142328850567594852366) (lf 3441009) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 12249052438445024641036) (lf 9371954918370892693662))) (node (node (node (lf 1105927) (lf 7449960523) (lf 1105927) (lf 1105927)) (node (lf 10404369013426501148682) (lf 3178765) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825655833) (lf 6241853525)) (node (node (lf 2885787659) (lf 131407143362735) (lf 2885787659) (lf 2885787659)) (node (lf 123155772539024) (lf 3522861) (lf 123155772539024) (lf 123155772539024)) (lf 69823216705583) (lf 136903762043081)) (node (node (lf 17043571204103) (lf 2039929) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802157192) (lf 3277139) (lf 828759099802157192) (lf 828759099802157192)) (lf 12101532535098123534404) (lf 123709890928797)) (node (node (lf 10182981059645284720644) (lf 69826975096895) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8781505959233624260750) (lf 3424633) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8117504253868195217548) (lf 17248821469))) (node (node (node (lf 10134610055) (lf 16980467917) (lf 10134610055) (lf 10134610055)) (node (lf 1946378253) (lf 3227925) (lf 1946378253) (lf 1946378253)) (lf 136901614297257) (lf 16443482325)) (node (node (lf 13624369291) (lf 141303419363505) (lf 13624369291) (lf 13624369291)) (node (lf 99517145063557) (lf 3178813) (lf 99517145063557) (lf 99517145063557)) (lf 1613893) (lf 1794139)) (node (node (lf 96216999387275) (lf 136905775325369) (lf 96216999387275) (lf 96216999387275)) (node (lf 129205167038635) (lf 3342685) (lf 129205167038635) (lf 129205167038635)) (lf 972891882211819656) (lf 53332690034719)) (node (node (lf 47830433718279) (lf 9445881521099734106302) (lf 47830433718279) (lf 47830433718279)) (node (lf 450613) (lf 3539325) (lf 450613) (lf 450613)) (lf 114912858267791) (lf 7852564549))) (node (node (node (lf 40133315338245) (lf 1957999) (lf 40133315338245) (lf 40133315338245)) (node (lf 34636696838159) (lf 3162395) (lf 34636696838159) (lf 34636696838159)) (lf 8254873643) (lf 7986667543)) (node (node (lf 42334217674757) (lf 139104933028053) (lf 42334217674757) (lf 42334217674757)) (node (lf 10847144912193109417990) (lf 3547567) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1026932878649892996) (lf 14967070923)) (node (node (lf 7600770206283894702214) (lf 69827243630651) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 3309923) (lf 95119232770189) (lf 95119232770189)) (lf 113813212455051) (lf 140202833862875)) (node (node (lf 1253401) (lf 1157564759124410592) (lf 1253401) (lf 1253401)) (node (lf 7852171285) (lf 1835104) (lf 7852171285) (lf 7852171285)) (lf 8781650092016033906830) (lf 7449927751))))) (node (node (node (node (node (lf 141837671120900) (lf 16577847527) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846103) (lf 3187075) (lf 48932092846103) (lf 48932092846103)) (lf 16443154597) (lf 132505178595529)) (node (node (lf 40133852274697) (lf 62129856897103) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960965571011592206) (lf 3391773) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12550758555) (lf 14564384919)) (node (node (lf 81000834017453136196747268) (lf 139104664330421) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875314855) (lf 3162439) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 16846119067)) (node (node (lf 1224988445433233416) (lf 140204713140459) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611185293) (lf 3211625) (lf 11611185293) (lf 11611185293)) (lf 129206509461643) (lf 140202833862815))) (node (node (node (lf 78582687194285503361908741) (lf 66527500738633) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 14563877001) (lf 3482023) (lf 14563877001) (lf 14563877001)) (lf 12416639127) (lf 8855446076609906966672)) (node (node (lf 92919001391241) (lf 140203907735783) (lf 92919001391241) (lf 92919001391241)) (node (lf 15100797081) (lf 3326247) (lf 15100797081) (lf 15100797081)) (lf 1564735) (lf 53332287332377)) (node (node (lf 112711552835717) (lf 140204444672215) (lf 112711552835717) (lf 112711552835717)) (node (lf 92919941079177) (lf 3457357) (lf 92919941079177) (lf 92919941079177)) (lf 1035945575462789254) (lf 68725718491165)) (node (node (lf 7674638247921714299016) (lf 141304224768245) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015105904807) (lf 3178869) (lf 105015105904807) (lf 105015105904807)) (lf 114912724082885) (lf 1585320401457348696))) (node (node (node (lf 1543626759) (lf 13355992209000575352874) (lf 1543626759) (lf 1543626759)) (node (lf 120407060603019) (lf 3244303) (lf 120407060603019) (lf 120407060603019)) (lf 3825639449) (lf 7852499029)) (node (node (lf 2885902347) (lf 1974385) (lf 2885902347) (lf 2885902347)) (node (lf 29139809902597) (lf 3522863) (lf 29139809902597) (lf 29139809902597)) (lf 140200551866543) (lf 123709622493337)) (node (node (lf 43433863553039) (lf 66528306077785) (lf 43433863553039) (lf 43433863553039)) (node (lf 58826892337163) (lf 3424599) (lf 58826892337163) (lf 58826892337163)) (lf 114912455614661) (lf 121510330736797)) (node (node (lf 99516339626117) (lf 14093884496544365527102) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030849705) (lf 3187075) (lf 132503030849705) (lf 132503030849705)) (lf 61028197556239) (lf 876645))) (node (node (node (lf 13356032135) (lf 16980517069) (lf 13356032135) (lf 13356032135)) (node (lf 6241361933) (lf 3211543) (lf 6241361933) (lf 6241361933)) (lf 136901614182553) (lf 1761367)) (node (node (lf 24740152582155) (lf 2007157) (lf 24740152582155) (lf 24740152582155)) (node (lf 1026919682631049348) (lf 3244351) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 11953940565910847266820) (lf 6376087627)) (node (node (lf 96217938927759) (lf 1153058410315284664) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053937981860438154) (lf 3375457) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 43435877294091) (lf 53332689936415)) (node (node (lf 10256777044238889312262) (lf 141304359002361) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1532085) (lf 3539327) (lf 1532085) (lf 1532085)) (lf 131406606491851) (lf 1876165)))) (node (node (node (node (lf 9262121092) (lf 16577781927) (lf 9262121092) (lf 9262121092)) (node (lf 48932092846089) (lf 3252619) (lf 48932092846089) (lf 48932092846089)) (lf 3825655847) (lf 132505178595473)) (node (node (lf 84122371432583) (lf 62129856700463) (lf 84122371432583) (lf 84122371432583)) (node (lf 10671579287) (lf 3440927) (lf 10671579287) (lf 10671579287)) (lf 483373) (lf 16577650887)) (node (node (lf 112709673787531) (lf 2023543) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981128999046) (lf 3342663) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12027736550504451858438) (lf 68725987057755)) (node (node (lf 149534722342920) (lf 139105067163835) (lf 149534722342920) (lf 149534722342920)) (node (lf 34637770711055) (lf 3506539) (lf 34637770711055) (lf 34637770711055)) (lf 1053962173398212746) (lf 140202699579599))) (node (node (node (lf 13221568645) (lf 66528037642281) (lf 13221568645) (lf 13221568645)) (node (lf 17044376608779) (lf 3383707) (lf 17044376608779) (lf 17044376608779)) (lf 16577454263) (lf 745559)) (node (node (lf 6198790635083801870468) (lf 140203907735727) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15100780689) (lf 3506473) (lf 15100780689) (lf 15100780689)) (lf 4228309039) (lf 66526963769417)) (node (node (lf 7527046286980976582794) (lf 136905775308983) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716168319113) (lf 3408207) (lf 101716168319113) (lf 101716168319113)) (lf 40136939708425) (lf 139103322218715)) (node (node (lf 46731190542357) (lf 16980599005) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015105872015) (lf 3211639) (lf 105015105872015) (lf 105015105872015)) (lf 112713566560397) (lf 193520556802136))) (node (node (node (lf 4764917767) (lf 1925291) (lf 4764917767) (lf 4764917767)) (node (lf 981871590655615114) (lf 3408145) (lf 981871590655615114) (lf 981871590655615114)) (lf 66524279119897) (lf 7852433429)) (node (node (lf 9597722763) (lf 24696987758) (lf 9597722763) (lf 9597722763)) (node (lf 10773132750418941878276) (lf 3277107) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 140200551833759) (lf 136904298930377)) (node (node (lf 25840603750407) (lf 13872496543863466033208) (lf 25840603750407) (lf 25840603750407)) (node (lf 10994736881380318609451) (lf 3359067) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 114912455598217) (lf 8265136760400524181660)) (node (node (lf 954862087250813060) (lf 140204578889967) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 132503030833297) (lf 3277179) (lf 132503030833297) (lf 132503030833297)) (lf 12322920488879339946054) (lf 1925349))) (node (node (node (lf 22541129293831) (lf 16980418733) (lf 22541129293831) (lf 22541129293831)) (node (lf 14832345243) (lf 3326231) (lf 14832345243) (lf 14832345243)) (lf 516155) (lf 5973401623)) (node (node (lf 15944059559941) (lf 66528306045013) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628003282983) (lf 3350935) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342661) (lf 6107521051)) (node (node (lf 113810124955787) (lf 1153058410180837560) (lf 113810124955787) (lf 113810124955787)) (node (lf 3020251173) (lf 3490145) (lf 3020251173) (lf 3020251173)) (lf 58829979639883) (lf 69825364451359)) (node (node (lf 118209782161559) (lf 141304358969569) (lf 118209782161559) (lf 118209782161559)) (node (lf 466997) (lf 1294366) (lf 466997) (lf 466997)) (lf 122609439662223) (lf 15369543845)))) (node (node (node (node (lf 2483101701) (lf 62129454243913) (lf 2483101701) (lf 2483101701)) (node (lf 84628054252196339615170568) (lf 3318163) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4228309015) (lf 132506252353741)) (node (node (lf 110511187370119) (lf 69826438291535) (lf 110511187370119) (lf 110511187370119)) (node (lf 14966579351) (lf 3178789) (lf 14966579351) (lf 14966579351)) (lf 434205) (lf 1777753)) (node (node (lf 86321394720901) (lf 66528440279127) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241161) (lf 3457353) (lf 57727112241161) (lf 57727112241161)) (lf 113812943986823) (lf 53332555767885)) (node (node (lf 97316511015049) (lf 140204578660539) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112669538808283150) (lf 3309935) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 51132458688525) (lf 8265145767599913156766))) (node (node (node (lf 13221666949) (lf 108807751456828358694338600) (lf 13221666949) (lf 13221666949)) (node (lf 50031738740763) (lf 3326217) (lf 50031738740763) (lf 50031738740763)) (lf 9076653869361651826838) (lf 1794263)) (node (node (lf 1138699) (lf 131407411798191) (lf 1138699) (lf 1138699)) (node (lf 123155906789528) (lf 3309867) (lf 123155906789528) (lf 123155906789528)) (lf 8523341871) (lf 103972048106303450790821912)) (node (node (lf 17043571204107) (lf 1144050661371592886) (lf 17043571204107) (lf 17043571204107)) (node (lf 792726454291169416) (lf 3162451) (lf 792726454291169416) (lf 792726454291169416)) (lf 48933166948361) (lf 139103053766813)) (node (node (lf 10182836931263069331460) (lf 1153060609606975708) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781442908838841073806) (lf 3309943) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14027432077) (lf 17248821471))) (node (node (node (lf 10134560903) (lf 16846250155) (lf 10134560903) (lf 10134560903)) (node (lf 15944730714125) (lf 3522833) (lf 15944730714125) (lf 15944730714125)) (lf 66524279021593) (lf 16443449557)) (node (node (lf 11476787339) (lf 16175194321) (lf 11476787339) (lf 11476787339)) (node (lf 99517413531813) (lf 3178809) (lf 99517413531813) (lf 99517413531813)) (lf 1144019320927797406) (lf 8265118743802991411352)) (node (node (lf 81605370651179753903570950) (lf 136905775554777) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218878664843) (lf 3244381) (lf 96218878664843) (lf 96218878664843)) (lf 7969930299079227113608) (lf 1826911)) (node (node (lf 30238650343447) (lf 140204578693311) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080961229026328720) (lf 3416479) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12322920488879339913230) (lf 7852597349))) (node (node (node (lf 40134925950983) (lf 1135039063198040236) (lf 40134925950983) (lf 40134925950983)) (node (lf 17044242358287) (lf 3473689) (lf 17044242358287) (lf 17044242358287)) (lf 4228341803) (lf 6376054807)) (node (node (lf 42333143965709) (lf 13724918087123332661300) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628540203047) (lf 3473729) (lf 56628540203047) (lf 56628540203047)) (lf 125908377247941) (lf 14832853195)) (node (node (lf 113811198697607) (lf 69827377979451) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318390292645) (lf 3195235) (lf 97318390292645) (lf 97318390292645)) (lf 12175328519692063694858) (lf 105785658228184424664186958)) (node (node (lf 963870386419859607) (lf 141304224686305) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 958517) (lf 1638472) (lf 958517) (lf 958517)) (lf 8781587041621250719886) (lf 7047274567)))) (node (node (node (node (lf 4630618117) (lf 57731273269289) (lf 4630618117) (lf 4630618117)) (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (lf 7986405399) (lf 132506252353681)) (node (node (lf 110510650499205) (lf 110621361574202983892762670) (lf 110510650499205) (lf 110510650499205)) (node (lf 10671595673) (lf 3162407) (lf 10671595673) (lf 10671595673)) (lf 1024029) (lf 48934106505241)) (node (node (lf 112710479126669) (lf 69826975031351) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940888539839889416) (lf 3260747) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 127008023109831) (lf 53332555702301)) (node (node (lf 11879456909) (lf 2072701) (lf 11879456909) (lf 11879456909)) (node (lf 11142328850567594819598) (lf 3457393) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1495237412451287052) (lf 9371950412022486253726))) (node (node (node (lf 1006706695) (lf 7449960491) (lf 1006706695) (lf 1006706695)) (node (lf 87421711769739) (lf 3244301) (lf 87421711769739) (lf 87421711769739)) (lf 8120639543) (lf 5973385285)) (node (node (lf 5033271307) (lf 140203773255855) (lf 5033271307) (lf 5033271307)) (node (lf 1351717) (lf 3359023) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 119311441666201)) (node (node (lf 25839664226311) (lf 66528440393833) (lf 25839664226311) (lf 25839664226311)) (node (lf 1400875) (lf 3293523) (lf 1400875) (lf 1400875)) (lf 12101460469257547055112) (lf 139103322218701)) (node (node (lf 10182981059645553156100) (lf 69826438225983) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318524526761) (lf 3449251) (lf 97318524526761) (lf 97318524526761)) (lf 1695823) (lf 15101272273))) (node (node (node (lf 11208351879) (lf 16980467885) (lf 11208351879) (lf 11208351879)) (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 16443416773)) (node (node (lf 13624500363) (lf 17248952529) (lf 13624500363) (lf 13624500363)) (node (lf 125906229469349) (lf 3244349) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 6376104027)) (node (node (lf 113809185431691) (lf 141303956283577) (lf 113809185431691) (lf 113809185431691)) (node (lf 129204227498123) (lf 3244383) (lf 129204227498123) (lf 129204227498123)) (lf 972891882211803272) (lf 53332690001999)) (node (node (lf 47832447000599) (lf 9445881521099733975230) (lf 47832447000599) (lf 47832447000599)) (node (lf 483381) (lf 3359103) (lf 483381) (lf 483381)) (lf 122609573945487) (lf 7852564517))) (node (node (node (lf 22541666164741) (lf 69826572574827) (lf 22541666164741) (lf 22541666164741)) (node (lf 52228882882575) (lf 3244315) (lf 52228882882575) (lf 52228882882575)) (lf 8254873627) (lf 103367511432038939215052822)) (node (node (lf 42334217805837) (lf 139104933028021) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617059377319) (lf 3178821) (lf 100617059377319) (lf 100617059377319)) (lf 1026937276696404100) (lf 16846151899)) (node (node (lf 7600842271574581174410) (lf 69827243499579) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11611234469) (lf 3342691) (lf 11611234469) (lf 11611234469)) (lf 120410282221707) (lf 123710025162959)) (node (node (lf 13745439023113) (lf 1157564759124345056) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622757) (lf 1966192) (lf 12416622757) (lf 12416622757)) (lf 114912858317001) (lf 7449927719))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec5e88d7d96c62a0a6bdc86b17e535e60a2818e8d8b10e44b689670d8a35de3f2890c9aeb32ec12b82a317d935ce30c8bf69ae332ec12b8bed055a2faa6b7ccbb04ae35b65f682af17d135ae5f08a8a9ad31d2c5fc80f91a71359e5d789209a8f08ec6a386309acb2fc417f8bf49ac71f5c47b4d61807a01ac037807117e22fdc23386d512da08ac21a869303f5357e17683969abb28340034c45873a31141cb4d5b8a8a14fc3fb85109a8b001c11d8d451419228e45188a90fa5344e68987ac950b286c5424d5994fe08ea6abcadd094935565ab872a9aa32ecc59d4d3f83ba086265dc25717da08b40d480e319761c2c1394cbb803602ec12b8d3f030635440fe82bb04ea2ff423983f5197608e41f18a7d14fe10f45038a0f14b228340df80070d4e01b40ed8ce30f5d354e4578c790769354612b8bed17d60a7c5f7801b017634fc5fe822d0352038c23983f5197609cc0db83e30e1629642588a070372281453e8b67000e08ec517813d03c21d74545828c837306e43b187aa96232cb45f08b109a7f095c5f681a901c608b469f82729a4f349c0df4d4f8dca192459b8b3b140e283c52c8a7f1a9d187635886b317ee300430e80ab13e6309c6214d4f84760f7c0df4d4d8d12204a6a5c08b0431228645388a09a7f095c5f68be905422fbc1558beb1a7e2ff26a4ca2915f2136a68ecd1d0476351e59d8d45976629fa456c8ad11c9350e21c845508a230045f889f301560f446214d3f8e16095c05d801b08e60fd465d83e3096210f469f8d4199ba136a65dc3f508e632ea69fc6a7041a06fc52c8a0714fa2b2411d83e30eba12c469ec7ab19af335c26d4d3b8c3a2fda69cc86917e534de35e896c9a6b26d468b4d3395920f8a698c3e319772b245668a07141e296453f8cbb037d34be61e8006952728a45494d2d8962078414641b98f5e1eac321875d037234ae3188a59178e2cda452c8ab114a34a643287d29a4f0f8c692ca591a472f1c5644d21915622943e94d1f815a2fc268ec69d0d4e18c268dccd111a53466667818e9a2f259c342896e9a2b1ebc689c18f1a232db4687cba114a5333e6678a529a1b28ac57d4d0b80e60bb410c8d09864229dc556cba11559341e4b68c009a0b1acc4178d0399ce1eba680ca07166e18c267fc8cf19fb32e43d548a191421f4a4b2c965180133ee4b78c0099c31d5c6708bfe99f328bc5ef89c699ef2f8455f4cf5813a003a679cafb0f5633c65158b7299df08ec1f18a7f17662b32676cb690f5533ae31986370e9933a63d58ce79972234a672cba1173d338e10c8ccb16d533863b48767180a2fec45689e099bf2fec4568bfe93db27b46004cdd95f2336e5148b6f0f5d33663d48cd795f233565b88b6e99a71bc411d4cd1973e333e5d08af6999b2bd4665cbbf14e933265d28cc7864233165158ab099872f845ef4cc1973e233a65fca27173e32aa65ecbd717a932ee316823a813f027c5fb4cb9973e2e845b64cb793be301265ac6f50ca632ce34086389963026c0074caf938a271c3fd8920814f029c5f84cad924e25b2520ca13148132ae41888d2995313bc2af4ca78852108c4ef4ca587ce0fa42344ca380160b6416e836907d631e44948c7c99431e0c45f816b0c1a17ea64fc49b193b0e245f94c9b91fa23fc47d863907d631843c08927099a278a64cc9b711fe321463cc4c718f1302e605858f01be0ef2641c9891905325e39d872f0c7132563c08c93924e277a642c8fb190a318449389dc9923186c367855c991f1e0c45f89e0991b126c645c86f17e5322624d8c6d05aa2b245e38a96990f131c4c589de990b23f447d863918c2320e3be89e099031e0c30687c298ff23ec4b34c7d916a261c4ee4c6f8d7631ba63dc9db13c6262c63cc4cd07d531de4db896f1316309a63ac1ab035e30fa639c4e309be30fe0038c3f0c6131c6493869498df1b1431c4c6d892e12441f1416382c605740074c6b87c62b2c5668a0b141e2a845598c6b07320e7417d827f10062722635c3510f92210c17d89c704fe0e7a634ca091596001c1f1834902920e72633c06b010a021c5f88bf7079a239442d886510d6315c3e988091016156419b865500721402618c3d11861319643188590fa5318e4ac833c98c322d445d87d298bf23a44aa4c5d8abe157427684ef0fa614740074c5b8c2230842af855d0f8613ac344863898b318dc294877b0e5e1f0a62bc8490abe15743f38c5590121f4a629c5a518a32da4627cbd7164931360b581a69897183c3d3876717f53126601886717f1311e5be87ca8e5b1cb431c4c458ffe0bea621cc3311c931060038a171429307e60f8007187f2cf461ecb95142130ee4878c3993b6301261bc71f0e4230d65fc885d180530ce424833d06761fa440587d29863216443187d3185f229c4724a8797ae2a1a616ca8b17c22d9a615c8af180930a64b7896d11fe24b41f54c2788c611741f54c25905a2552611c82f12a916062ae855f09d613b431c851909de146c3e9800f0b020382610c6b90d8618e260fc7110e3618c2154c2a917d1307639087ae9837191c47c4c1989561d7411b82890516011c0f34c17860e0b5c1f54c1597e20c0c5fa4c138bfe13bc2f9857d001d304619c8bf0981f20b4357853c981b144c2788638981703642c74c098be617ec06c858c980f151429e80450a21) (q (ReplayFast.packedGroup 6 0x28fa6f6c6970f5937ae5118b150a8932fe65f8b6c9bd336dc5784de78d9a23f44b74c2b897212d46154de595222cc65d08b309bc7193429f4de18daa25b42ae822b086a1a4c28b81fa9bbf1d9c1454ddd8f561ebc334875d1baf190c6dd4dcd84c20aaa6e2cc1907c52b665b5826f977e2c520f5c40d09560f8a0dcc26f037207ac6eb8ad89927129c25a84b719262fba6dfc3bf07760ee417f835507d52b6622a8c0108722b645f6474d90fa233a0f5cbfd04de06e410481eb041a1c2c3d78b6d144e294c0c78b9f16d2287c5ea8b25087a07f40c183f11806373c6b4874d04aa0af23a6c0b9003606fc69a874c9ad3373451e4d358c9a193c31688cf134a166c249883b0b8e0f8c2bb8acd17662c720f5cbff03d634d45f680f51a7134d621c845518022b666b78d3483d72ffc0f5825501ea35ec3a941eb97fe300c21c8455180235bc104820d087a1c2c1f88bfd03d61644506c01b0f5e2db42498a2707c6294c564818f140e02e451e874d893a041a0f5cbfd18061c2c00d8bf90e9a03a437a86f70f5e2dac5b68dcf0926288c51381bf07c62c54529864d159e063c50981351422001c0258141027e14fc5fd8bf517ee22c430385f883732ff413781830e1610e40d48beb1b7e2b646b48bff141a30040dc825501ee2fe43a287330c7207ac5fb8dc1905a37020f5c0ad0d7e08ac0f582b89b831abc68141b9887e2fac38583f10872095c00d81a917da06dc3a4874b0e6e29645fc8639140e03a40dc8a0515922d9c5b6800707c628bc5138a8b173e37146d88bf7015a1afc115829f03a62fbc09e82849b6320b44694a0d9bae2fac38583f10872095c00d8bed036e1d243a5873714b22fe431c8a0701d21b0414f81b9140a2fbc5b380071b62283409e8a2f1b8135a66eb8d689bb701c46ecc141031d30ae6158bf49ad335a45f64dd781ea03dc6eb4927924e301256cc26115b1371e3b289c89a4711641f18d2315ad2b665fe8c030e162fb46ec87470e6a2b6431c4dc58956371256cc3f1003606dc52c8a071592095c56c8dc683732fb45f581b91b8933c603885430096063a56cc3f1036e296c5058ad917da0c4c5f58439127a1b0414f845912da2fbc208840d124e30143b48289152a33c40dc4dd987e2006c0db8a59140e2b245028c0304ae2fe407480071bb2371e600843f1b8d37665fe83f1036e296c5058ad917da0c4c5f5870b127a1164208840d053e2fbc09e81b9185a0a126dfc26f17e209846df4dd797f237564398bf29ba7063c6e8cd110f55373e52c8dcd940e2b246e34dad97f236b45f94dcb9b6629626e3c49307c536fe2298c0108762fac5fe83f10872095c00d8bed036e29645038a0515920f8c6e387490e961cdc5fc863901d21b04003806f053e2fbc255813d1b62063c6df8dc99ad629326e3c3f10876006c0db8a59140e2b241f184931805371614f8bee84df09841374c93980a1e4c6494dc387c6286c5694dbf85120a2c0238007140a28245038a0b14b2299c0de862b03cd1d565f5843903521a5c3aa8dbf04553706545828a9b7f10c419d468d8d021a34115475597d610e40d48697045607ec031833a8ea71d5431a87529b7b190c34c8dbb9a5606f26dccb671b6f2f845964db5800e28f46d9cbc71409283625c8a0c9b631da45064dab97c22bc260cc4ab1b5630643184daf8cee079a6d6c86b17fd19c6142828b0ce2079a6d5c76303c60a226cac769097236543d542a597d60a945f44da98f5e369e65c88ce9b4b234465c87ae9ae3289c5cf88d2960f222c468426f97da3644155826f08aa30046b88bed08722c1c69ac7371a6a18e26bbc35917e92c1e12b8bfd0e1608041068d97180a10f422a8c0108a22fc46b8820903fa2fa41f884390036038c6018b070c6e1be46bb86d701561ebc5b38a2f151612745f983cb067a0b5c16d890d12ce24a449283eb0fa611b41ae83e3091a2b242538a07050a28f405c81009aef300c2288bf108aa300421c849d17e60f2c4b7896d124a35dc6d1c2d712060e246d0c84f0fa5367e0df87cb14b22f1c5ba4b079806095c5fe870b1b2e30146b883f10872006c31c874d0cce249c2c8896d0d7a2fdc3d78b6716d628bc5118a8b162a12740848a3d147e281c5078ac9160e29741f181bf0956193414482850a7e1d9c0258d5a9b3b0a1461687ae9b3719343d78b6716d628bc5118a8b162a0a14025853e9b3317d45fd4d978ed212e43d48d95985a0a226c9c0b905090aae5f48bed05562faa658c08f196136465f48bed05422fba6c7c2e9073d363644688ce82c305840074cf5812233d26c5c33f01c136261cf8d85919e35d655f8be1173135c621c8d6f8ca619744b74d31905e232a656c80505f528366568c0488f3063c1ce827799ee293212bccbb04ae2fb405d822d003606a40718d7517de09cc3a18c0304ee11e425884991a6109de6b78cbb04ae2fb40d480e3045a09cc00d80bb1ae235d45f787431806361413b8a0d09b5361e5fa88a5914a239253ec85b0fa5283623983f51a62075c5788af5145e288c5458a75051a1bac11d8a7d14fe281c5078a59141a06fc003864300da086213bcd6f04ae02ec00d813d04ee061400384db140a2bd45038a2314b229d410c8643093206fa6c2c43d088e124c6984d838fca1f4a6a7c6490dca353c3184d81978629e65b88a789aff) (ReplayFast.packedGroup 6 0x3a407c8bed17e602b414781fd08aa10f4228820d041230045f8875517fe287c6018dff04e60aec1dc82950526090411f824310de0efc5fa8339000e28145038a59037e19243d78b6b16da288c5138b1514a62f540a3818e867303e45f9803d027e003c0c782d914aa28a45d183390866233c43e888d13c7278c602486f90de0b640078305067521be199838905fe213c1b54755879a0cec19e82d705b61d541dc82ba8eab0c1c53e43b987d60904139428f97e62fb41f88beb036e296452e8a07141e28145648adf000e0a7c5f781eb027a30f4037804300822fc41428a8b152228bc5138b6715860a3c6ee83bf0e3a2fd42528471072d0a3e5f783f11c262fbc5f583f1087206a434b86430456074c1428a8b145e2d9c6ee870d1b76199c3aa40ad820603dc074818303722ff412b801b077202b40fe82bb01ee2fb40d480e301f22fcc00d83f101d201ac5ff8257015a115421e820d143e300c1398c0110de10e42288bf11bfe0a3c1488293048208fc12183eb1a6a2db46348a270b7e294c0c7814717ea0efc17f8dbf076610dc6308359100e230269ac3f108721ebc3d686490e1a06fc52c8a07166e18c433387610c72301447e892912cd31a603580f917e603a407b843900362dac5b68a23144e2c54529818f17aa00f409f800f17ea00b41df82ff06692f561f88439000e28145048a071416296458481bf0c5618ec32686391ab624bc69b8bf6943f1c743d78b6916da373c50f8a27037e2c945ea8a53173e34d40c74c3d87e206dc52c8a07159207ac09e818f149a294c5178a2715162db41458e130f4637721dcc10301f22fcc07b8bed01d2060c0dc83f108722ff412b801b0352038c05681fd087a11441068bf1057621a460183cd00d616445fe81830e3a1ebc1dc8bf5114a30f431180a50132003c11f8272987b0f34458817910b621943e984ff86060cd41bf83b687732db45138a53031e124c09f82a1987a0f8a056c06b17da0fc45f581b714b2281c5028ac9166e001c1508bf1015a2fdc14f8bef03d604f41dc8e131bba1c346de43b996ce2dac5178a2315162c5414582850ec61d7402786311b7a378a150c3f1036e29645038b37159229945f58bed08760a7c5f7813d031e29345298a2f144e2a2c5b68dc50c86384a081c4ff054237342288bf1041a080421e8be907e22ff407183b917f237e45f78c6917f6180c6268bf51baa098425a82570036123c1f18ac9140e28f452c8103037e02e46ce4c4d878a3132702c87d111636fc2688c049bff23fc6fbc2d70811366e3018169034d364e702857d0af61af462e4a3f99822bda1dccbfd03722fa46e682a109fe11445f88455180208241068201087a07f46fb8bef18d22fec6cd8dff17d22fcc1e583f10872006c0d480e317da09cc7048bf502d6069c3048bf71c262d9c5178a8b147e12e4602833b067a22fc18083b8947f095c6c98a3e9c271ebc3d686490e1a1d8c651cd2b037d28fe12b801b020228f451f8a07141e281452e8ca29c132fa45f983cb07e210e412b84b51c1202e405e82851522289c561839705d20cea704c2570036040451e8a3f140e283c5028a5d1c1136763248d9c9b372fbc1f88257003603fc0768d9b078a384c5fa4dcb800e372c0df4d9b81da03fc5f783f104ae006c0718e1717ea05ac0d3860917ee123c26c83e315922b3c5038a1314b22844651c1bf000e19246cd43b9894e12e41dc8c0501b6121c651800e9c2f0fc4709c4b5091e0f8c5648acf140e284c52c8a111c1306fc0038649029e36720b0c15b02c1365e45b8bf49a4b34940df4c698ece083410083f104ae006c70987ad01722dcc1438a9594562a5250cc0071436286227fcbe91b9a11445f88cf5016e027405582a108aa3004106820103720fc421c8bfd04ae006c0718c6917f237e45f78e1317f6180c2be85bd10da13fc32a865f12dd31a65fe81b917d237341508e0917fe11445f88cf5016e11546008209041a080421e81fd07e2095c00d8df717de384c5fd8dff17d206945f48cf502be02ac5fb8d9707960f145f98c6917e9384e3b387ad16ce28bc5458289050e07ac0a88c3c9b2f2fb45f48cf5016e02ac5fb8257003606a4071815f1c262fcc0808a3f04e621bc5078245048e036c52e8389037e217c19382d70c7619243e983eb0c72365c28f892d102622e645c8c049c27095c6348bf51c2621f445f88cf180a2e643b484b9145e2a2c1444c698b7e095c00d84b51c2621f44678b99173a2e7c5178a23144e2a2c55f8b1516da0a2414287af0ec6053c2cc8c691ab638565058b089c272fb400d81a901c6123c13983e3048e037456485f90bee281c3448a590c7218ec0df4e1189960faa707c88f119d38361f187cb159e382e5ca8b7a9c1311445f8809d08aa300421c83d1034a381e472886910c631944058807066a259c47f82e69c0b15f42bd857918ba380e364863885430a846e68261180610f424e83f1003635a40844dab9b562afa6feca27162d0a865fe8c031b9a08341008be904ae1c743d78b67145e2a2c13082a117de37f4700c0b909b20a12150c2a117d937fe12a82b69bfb10f41f8801b093a35a40804c3d800e30f45674dfb87722fd26fccbe91bef0a846f84df5886a07e2660ca27198137ce44788d093bb27746024b7d942a2d8c5be4df184c22fb26f7ca5d1766))) (q (ReplayFast.packedGroup 6 0x9ac33282af055a02c405784f10a960f341c4832710b6235440987d29bf31b146fc826b0cc937e611f800d001618d43198df90f860abc156879f016202bc27883cd185e29f26fcc00b0c322f5643284fc942f27e463789688d8b0ab436243f194260fc2362ca170cc6195c31a8bd5120223f448286c4941f239442d8c548d8b2fac13982af0546283c129800b001a02c430c86c4941f0a8c5f782af17d209cc11689f917d601ac241848b090e1b1430c860b016a2fec1e6814507120c9c46b83b5141e2fd425a8d791b7b372414546c593f21f0c6fc8bf51b7a11443628bf1079a239442d88070fa537e61e188a49b7b1d5c1518bef055e2fa4139822d096a050c1458a8b145e2bc46f74bd58cae197c5ea83cd079e02d430c8dbd015e37c602d85549b7b285c3318635001636f26f7c4db096a371205ac0b5001202ca5eaca170cc618d45ea4de383d237763188a671b9f2f2c59c4b7d8f962df40034bd584e636f406d8389080e2f526e6c7751b8b0a8c5f74dbd84e60a8c12983e717a934964f88c0508aa12dc69b4c3d8d6a209c2a24a17855a00a4088800f00b6047432b865f142e30f2553c40705c9285e50b80290222003c02c8387079a0cd250bc2ad00520444007805b00aa016408e86570cbe01ac6928c3c942b285c29f8a1509c6001a50dca1b154d36be1f181e91b3b2b2c5e58a669af7244c4888a649ad306245268a2f165a175c2ea85071ac314145644d25879a349408e8be90806038c1518bef1ac2309c5ea4d61887235245fa84b51a6d35261aa83b29a6f21cc0c84d258806108c235890112b20a8c42d87d3102622ac45384d6987b02d430c8554983312d41454bd590d221944844b7b929a200c17e4b799bfa2f025a3c3c317fd2cde17e83e315422f2c5654adf8052003a569c0950142003a564c5630aca299631887cb1c162cf251ac07100fa001a507c7570eea282e4f08c04940f35e4471c4b910e7352452a486f900a1fe42a1486791c62ffa25fc2eb097e0e7a3aac341097a0e723a2c1e9043119fe1a1839c8ce3158c2b38c730b4910362d28c4f149d0fc65bd87ca84132de43e542018f0a2fea0f5c5050bad06e63a287330c7106de3b484b90515040e04b80a3001d02b65fe810307e2095c00d80ad036e10f4100820d041206e45f78873031e29345298a2f144e2a2c5b682850f5e07ac32482631a490ce60df8303942e29820dcc1b7015a2ff408181b906722ffc1308209041a10f41f8801b0606063c6898a53144e2db43d786490dbe06fc52c8a5d140e283c5648b5707c6124c395430381720834228843d17f20fc400d830317e6041c6b48c3c8607038c05c8bf907e2006c18143b98a22001c5848bcb14110ce60568bf9020630640db845117e207f41dc80ad17fa040c0c181b9087206a40718bed0eaa2fcc104843d10cd06de0568bfd0206060c0dc886f17fe0ce40db8255057106de5f783f104ae006c0d480e317da06dc52c8a5b14ba281c5058a0f14ca2b2459b8a3515be2d5c0f58ad3081a001405b80e71ac22a2c5478a2f144629345b38b99168e063c6ee864904e635ec1f184a50822104c21d870f011a18c44698dbd0a661d8c33f440d95a60fc400d81b714b2281c56481eb14ba283c5ab8a5b14162d2450282570ce210340038bd500e201043248285151628bc5b3849d091e1cac1f1862f0eba10fc35b87ac95a702e40c2840c90df2ff408180ad17f22b4c69b886e9af711b424982530dba1caa6b0c285051610446d74d3797de2fac1f88257003606a407a80e7036e29645038a0514ca2b2459b8007027a2f543248d37151628bc526818f1ac2123c600843f07c534de0f58285082237125eac3f103d637745b3848f145e0f8c545841105092b4e5f5829f18322fb242ec089031d0ee60568bfd02060fc412b806b077210f4100820d10ba2fbc439818f1a26293452987630eba28bc5138a8b16da0a143d781eb0c922836569863114362d02439c3f1003602e409e8007140a28445038a13147a2b3c1f1848f04c2041a42ecbfd0372040c05683b904c22ff4106843d00d62fe41f8801b10ba2fcc4398c031ad2041c05c818f14a6289c5b687af0c92373c0df485d97fa2f545ff820d08a210f40358bf907e2006c07180e70606063c5298a2716da28343d7430397da06a4506813517e21ebc5b68a27173e233c43e8d3717ea0db424e82731806090411f829310ba21b41b487d306060ef269bc13f000e28442478a131a6b2b3c1f14c69800e05645048bcb14892f565fc8bd5183303d46bd4bd597f235ec21e806b10cf0fc400d8867141b19245ea81be90cf083421e8bf907e228344338c02877301ac5f5833917de0ee45f880950142003c05b8261081b0fc412b801b036e19c452c8c19140e10442068a05000e04f40c78dc905090ee603583f104ae006c21d83b918d2001407280b9036e063c6898a59149a1d8c5038a2f14ca2b2454581e703d60a12634c43b07e230641308670987b21cc6014c1987e2006c07a81b717ab29645038ac9143f123c1f1486f9af62fe2338c01b020e37bc0db43b988760fc412b801b0c8606f452c8a07140a29945648b3703d60f8c3388007027a0ee460c4671800a02e433883b99b92063a19ccbeb053e37c2147c8310a8902b65fe8103030606e41f8843904ae006c0d480e301ee) (q (ReplayFast.packedGroup 6 0x300c5fc8e3b8e3a1eaa65dcd7507392a2e0a18a2f8ed2344a511cb6716d628bc5118a8b14ea0a1c65d821285ff0bfc1f28dbf076a38e602a80d7001d38de035833a9c6b0cec19a802d05cd38ce042879d8d66344a3cdc79b0c6e1e721ddc7d106160ed41dd80d706d138c622984da9c5f01ac38f8e2d9ba20642715c029025535be6b78c009a9335245fa4e29945629ea713c231045e0a82589c1d916252cf659e863085630ac45f44e2590ca22844724d1f87fe0b92157cd1f17d502ce059873d17da18cc64b82ae9c47076435082189c3b03640074e19816a0642159c27505652f560058bd49c272c9c5d08bd89c2325cc4ba8a64963328a458c4df98c16382a6f7c4b7138d37166008c05124a204a480c901180134a6283881b0a85349627085a498db115469b4bd5801a02c2589c631167a2e540ea8a11000d29f62eb8b110a85289e119822f18e5283e2708c3d0b4a313c589496d8baa35842eb48a58a0a30fa428c9b718051e7e25384da8f0b283463646c58d8a3012363c05502f91b16600892512d9186607b8d3689ff20242aa44cb81a6003a262c4a707130eec5fa4359940a001a059c0b317da21a4157c49f180502ce15780b306b20e243058e0b1a510e26151838887872fd42628e1087130e245f78271055e2fa45fd814507860e2436280b301c618d403586650d8e29f45f588a50312294c5138af70f7e387c61584da87870d641c4812900522f521dbc45f08ca0faa1acc0b307121b1431a8633184218643e182a304e2199427883590f3e22841c288e486b30e1470440b3941e0e24014800f02521b1405986c7038a025c5ea8664816b28ac52b40b393e2301450783890052003c02d80590252038c05982af17d218d40358beb1c2e02d430c84cb17f621443c28bef0972136c57b8a2714a6061c0a18bf5078622c41db85f706b21632265c2af17d2385c4f88dc4816b02cc1578beb141e0e24014800f00b201ac05a82af17d2038c4fc8c011a4a2fd41c083cd11aa0eda1c4c4cb11be132c30b86190d8a0e245f586c7038a19940178bd4871318d436280b3055e132c30c81fd016a22941e686330c163884507806b09fe0cb41978def0712216c43288d706aa1f4c70e83bb184e204c1f589370396134412982729bdf0abc5f483cd0c162fec1c4885b10ca235c70e87d306d6204c1f3846b124a37161518c05140e2fba27fc4cb0c3218d436280b3055e07f405a8be9114a182c5fd806b05462fbc46b83cd10b621943e98a1709fe2fd250bc4b510e635e2452ce1908aa31bc60044cb855e2fa450786c50c6a01ac6e28df915a62fac2658e1f114a216c43284390fa6201c50b8e12914b2fec1e688a517ea051c0c78ccf1bdd387e1e688e48997283c6e28ad317d6386c5fb8e170995386e0528099001d132e05988d513e227e46fc8dc5141e1b14319852b0996386c7108e2300b2003c017802b1c3d388e1e6833510b6219470e87d3126e204a710c05b0a4938761f283e9084636fc1b54e1b879a0e22509c3b717e9132e5078dc51bf223544358bf917f60f3405986c500d600b4193800f007a27e460086b5055e2fa429589f1180a27dc601859117aa387c0d481cb1c36086c5fa8a75076e0eec511835514a20fac20584cb0932124c5f783e3028a2b3c0c48a1301e6284470e4e1f8f82199270ec0e9000d386e25b8df09bf337140598a0f0c6a382c3db88d50bf221ac6fc4e198872115467d4e1793f2384e22a8c0090a317d42fd88510b19382e1e68e0991ca21944514df18d6a086c6e6cccd09b537161578a0f14fa37140e281c90cc202d46f8800e9b8b02cc1578a7d17d2283c362863500d61994017800f00b2373404b8e0917f637144f887c305461d5c5f781451af229345178a8b04e608b4129828b0906121c25a8c2b077b0ef45fa4dc597f62fac1578be90c6a18cc6028dc50f860a8c3cf4dc593f2300422a8a071b8938262758a0f016618d47058df990b616326e6c2af1a530ab405a4a7d8c6a308436380b481670a8c3628a0f00aa003c017802b0cca1b1c31a8c21055e1f04059817b079a1efc4524a0f855e044453e82ad17d602dc006800b00d62fa405880af1a520f3409a886b17f2283c1394a71851a0a2c0ea8d44941f0a8c5f786190c6a308412a81a90cc21554281885b10d2219460187d3141e14544fc89f117f630046028dcd08aa12e424c84931bf228bc5268a710312084407981d703aa0a826fcca8b165a0a3414585d103ae158c6774d29801a002c05880af1bf20d7c69481110016003405880af1bf2037c53e86351842186470483071c2620242aa866104e5384e1e68be900d623941bf89f1066a301415187b708722fbc2fc8a0717f537e61e686190c6a308453e811101c237e427584f10a96216c2c587d3115223943db8c089bf321ac6fc85549c13044431a8273039619841f5886b0aaa0d6c0708df990b621942c585150fa529f6088800d0016036c12282af14fa0fac15680af079a0b5c1c44a7d81ba21ac06a82af17d208fc5f7806b1c1229f430c885b10ca1f4c406892d1266201c6008c050bee2fec1568beb08aa281a53ec11101aa0abc06e80db001a002c31a8e09184218646fc82ad015e0f3470585550a2a0e2416d8a7c9c1713c42a588a30bed3826006800b055a02c26fcc0db0222003400586c51bf2) (ReplayFast.packedGroup 6 0x2fb21b4c36d06d10d961c5836d06c90d761ae8bf29aef35dc5f943ad875a2fd21d0c3a117e90dde1bb8bf286f70dec5f9435f86be2fca1abcbf306ae2fd21b0c36117e90d8e1b18bf486b70d6c5f9436787160db41b3436b87160daa1d8c3b117e90ea61d48bf487570eac5fa43a7874e2fd2192c32517e10c9e1938bf0865b0cb45f8430197ea0c045f8430f86260c3a186c30d17e9305e5f88c1717e50c261848bf086230e2c188430b86162fd2183c30717e10c161828bf086570cac5f8432986522fc249cc93d127107ee13a81fa83ef07f413a81f683f307f40fc41f583fa09d40fa4c79980a31e45fa446983fa0c4c234446b927a07f4235435597ea0d545f94c87980a300c6438bf4932f265c60249919322300a124c24917d9131e60284c717e913564dc827509a90ebe1d78bf487470e8c5fa429385262fba26bc38b04ea26e426b44d3871609d426944d1980a2fbc2688bf4899330142648bee856709540fe8183056517ce2f98bfa8bf717ec5fd45fd8bfa2fea650cbfd180a2fa45fa8ca117f513ee27d8bf889db2fe42768bf68b7716ec5fc4c1397f22fec6098bf689ef13dc5fc45478a8e2fda275cbf909d62fda27cc4f917f116d62da8bf889e713cc5fb44ef97f213bc5fb44f189e22fda27ac4f517ed153e2a78bf6940324f446387a11372280219ec33d17e125a64b48c00845708ac5f542b197d60ac45fe4c4397e2310c5ff496b92d630024b3c9671801156e2ad8bf6985330046148c028ab315645fb455f8abe2fda2aec55d17ed32466008bf717d232445fe45558aaa2fda63bcc0117e2300c63b8c0491cb23945ff4c99980230145fa8c0319322ff2645cc8b180518962df88c70a5616440c186248c431e842df8591118e14ac31046238f42060c2c8852b0b7e188a314c7a1118e14ac2c881830c51152e2a58bf681332fdc04c8bf081572fdc5f480ab17e10cbe1978bf081472fdc0518bea844f089c5f540a997ee2fa40548bea813f027c5f4409b97d2026c5f540a597ee02945f840a197e202845f54195832a2fa2157c2af17ed02765f8809d17d102465f4809117e1068e0d18be8815f0c4c0fe8183015d02c60c181fd0a5602c21eac31307160db446383d485cb0c4c17242e386260db417145ab8b562fe22d7c5af17f1161e2c38bfa8b1b16442c64c0b8b7e302c5fa458f8b7e163a2bfc57f17f116b62d68bf88b0b16145fd45b18b622fe22c5c5bf0b22162a2becbf90afa2fea2d3c5a717f116a62d48bf882630db412a8591026104b61b68591030604b20bec5bf030609d40be417b871609d40c1817a82ff0e2c13a81830b7e05fa14ec29d17dd17e62fc8bfa8a03164428041d184aa07420e7c1fd039d1af65fb86bd18011aee5fe86bb180107ce0f98bee9bab2fe46ea8c0286f30de45f9412397e6048c5f6411d823a2fb2090cbf917d204845f943cb97e62fc41e58be8877f2fd45f983bf17e1049e5f9812717f104665f4811917e50f065f98be907822fd20c0c38b04ea16fc0c1818087af0e2c463818306da0f5a1e9c38b0626060c1b683d287b30e2c1898183118e0f620d3c1a717d104965fc812517d9180e5fc8be90c062fea300cbf917fa18045fd45b38b662fe22dbc5b717f104565fc811517e5043e5fc810f17d1046e5fc811b17d118565fb8be90c2a2fe2624cc4917fd184e5ff8bf70c262fe230bcbf917fe185c5fe4c6f980231bc5fe474b8e962fb22dcc5b917f11cee5fe873b18051d26601874917d91d0e5f68c030e862ff264bcc03192e2ff2399cbf90e66300a3a3cbf90e8e2fb239ccbf90e722ff24d9c9b318051cfe5fc8bfd0e7e300a3a7c2550b221e843a747518f42267c12a87508e6f300c39b8bec8e6b2fe439a8bec8e832fe45f6874117f91d4e4cf82550f4216443a947bd8f7a2ff23c7cc050f1e2fea3bfcbfb0efe2ff23c0cc050f022ff23c9cc050f262fba3becc050efa2ff23d8c7b117f91ed63da8bfc8f2f1e8413a85bf0f2d1e6e2df87a1137209d43cd47998f4226e413a87988f172fbc3c58bfa8f232fbc3c88bfa8f2b2fec602879517dd1e36602878d17dd0a5614a8bee85370a6c5f7429985322fba3dbc7b717f91e1e5fe8c050f0e2fba100cbfd04022fba3e1c7c317f927fe4cf87a1118e26e44ff49fb933e24f44dc88c713f527f64cf89b90f4224f44fe48b7916e22f43e94e659092235443c44fd8fce13f208ecbe9023a2fca4b7c9e711fe25ba731c97707c52ef635984550f5e254c5b589e1977e2ef24edc9e1085e276a3a5cc030e962fe24efc7690f5926de4ef89e1136e249447d8e6190921f4a701c9871312380c47d88fd0fa618e435e8c289c07345c7018c769cbf1d0c3c188bf1932262c4c48c27193631bc4b489d31cb53976044808517ee1b463688bea9cb72784641898b184e326c4b74e59810e064272bc9871166278272ac6cf0da62fdc0438bea9ca705140c64e518dfe2672726c50f1b9f18c46e78b0894ab04dc7264a2994aa0c845148aae9c9f086c6c089549c9b03941178187019a29345f08a38958f0bbc1768b7c8beb15f42fa4a2b94562b1a430c86117e5392e25c8e49828a1dd41464e478af617d2722c5130be9390e4688e41831a38fe5d18e3d96e2295256fc8eb11da2832067c0cf15bd1cb639c872c941b28341f1486b8d661eb2434c86910d6)))) (q (q (ReplayFast.packedGroup 6 0x30144c48c02917f2fec5fa88bf180931fe6008c0517ea2ff464d8c0293af275c60249d993b230124c5cc051316300a267cc05099e2fba266cc05099a2fd24b0c961180125764ae8c0088bb300422e8bf088bf300422f8bea88c730042318bf088c32fac2308bf088cb30042328bea88cf30045f8846717d516065fb858117f11b565fb8c010daa2faa170c2e117e50b6e5f982db17e10b7e16f8bf08aaf155c5fb4c31980631fc6004335866a2fc219bc33717e10cce1998bf085af2fc416b8bf285b32fcc16c8bf086770cec5f842dd85ba2fc2613cc01184e2fc2053cbeb014e2fa2617cbff185e301249ecbff180a2fa45f88c311805146e28d8bf683db07b45f5451d8a3a2fda291c52317f5024e5fb809317d1025e5fb809717d502565f5809517e1023e5f5808f17d109161228bec8497092c5f7423f97da08fc5f743a5874a2fd22f2c5e517f517be2f78bfa82bb2fd40ae8be882cb2fec0b28be882bf2fec0af8be882ef2fec0bb8bf482e32fd40b88bfa82b72fa40ad8bee82db2fd40b68bee82e72fd40b98bee82eb2fec0ba8bee85230a445f7416f97de05bc5fd416797de2fd40b38be8852f0a5c5f7473d97fa1cf45f648fd980223f460146cb97ee1b2c5f546cd98021b345f545258b7e14ac2924937927a26e449b478397fa30143c18bfa8a272fec2898bf68b07160c5fd457b97f615ec5fc45e38bc62fea2f0c5e117f5179e2f38bfa8bd317a45fd45eb8bd62fea606cbfb181a2fda28bcbf70a2e2fea290c52117f505ae5fd8bf502d62fa2454cbfb11522ffa66fccdf180922c65fd8bff11622fd20bccbfb17ea05e45f7416997f62fa40b48bee915f30145fa88af17fd0cc61988bf0833306645f44197832e2fa21e2cbf517e20f145f443cf97e62fa41e78bfe968f2fcc5a38bf4878f2fd45ff83c717e10f465ff8bf107a22fa246ec8dd17fd0f265fa8bff07922fa21e6cbf317fe0f345f8473197fa1cc45f6457997f215e45fd4c5997fa31646014789980a1e245fd477b97f61dec5fe4247848e2fb22dec5bd17f1316e5fc8bfd18b62fda640cbfd180a2fa46408bfa98e330046388c048447088c5f546d197ee1b445fe422184422faa114c22917d51afe5f586bf17ed1b065f586c118011ae65fe86b917ed30865fb8c2117f9154e2a98bf68aa315445fb46d398022ff43698bea8d9330043648bf68a9315245fb46c397fa1b0c5fb46cf97ee2ff43678c008daf1e840fe852b0dad1b6e3d0852b127a07f436d46d983fa1e8449e86d892c7258c600486d97f221b4601487197e621c45fc486190c22fe262bcc5717ed26d64da8c02935f26bc60149ab9356300a42fcbf310be300a619cc3317e10dfe1bf8bf287070e0c5f9485997fe2164601486397fe218c60148d991b22ffa46bc8d717fd21965ff886517e5216e5ff885b17e504a65f68bf902522fca08fcbed17f2047c5f4438187022fca1bec37d17e50e1e1c38bf2870b0e145f9411197e604445f6410d97e604345f4427184e22fb208bcbed022e2fa20cfc19f17d1042e5f6810b17d1044e5fc811317d91cbe601872f17f934e65ff8d39180517762ee8bfa8c132fdc5f4860917f518165fe8bfb0c0a2fda2a6c54d17ed17662ec8bfa8bbf177c5fd45ff97f22fdc2ff8bfa98972ffc6258be88c232fe45fe861117ed186e5fe8bf70c362fa269dcbfd1ae62ffa303cbff17ee181c5fd460b97fe2ff43058bfa8c3f2ffc5fe861f17d118365fe8bfb0c1a2fa2463cbff1a762fa2307cbff17d2183c5fd46278f42060c2c885bf118e189a153cbef17d60a9c5fe42a5854a2fba151cbef17da0a8c5fe429f97da2fbc14f8bea8f731ee45fe42a997fa0aa45f747bf8f7e2ff210fc21f17d506760ce8be88327064c5f4426d84da2fb2112c22517d50ab65f68beb055a2ff2501cd6d17f9066e0cd8be8834306845f447bb8f762ff20d2c1a517d127364e68c049397272c60247b38f662ff24d4c9a91805235646a8bfe91bf237c5ff48db91b62ffa4f6cbff13da30124f7cc0117fa27bc60249f59802300c4fa8bfc936326c460149eb980a2ff44f58c0293f32ffc60089f917f927ce5ff8c0113e6300a4f3cc051802279c60149e997fe30144f48c0292bf257c600495b92b630024f8cbff180a27c45fe49f797fe2ff44fb8c028f831f045fe48e191c22ffa484c99f127a242249dc93d133e231c3d08a0285cf0db4173413386da09540c18591026504ae12a8591030604aa0b1cbf502c62fa21edc36d0626060c46383da825f09541b68591030604ba15cc2550f4209d40c182b8857707f43d0818304ea0aea15ac2550f4207f413a818305690af612a87a1030607f415e48c18b7e231c4dc88c0918b26e449d45278a56149a294c5bf0a510e2e1c588c70b7e2312461c38b118e26e44614c6597fe31946014c61980a31845fa4875933e231c2c8887490f7267c1b6859110f521de4cf836d118e21da486c99f1219242e49e890a8bef17dc5fd4c83980630146418bfc876b0ed45fa4c5d97ee31745fc4c098b2230245fd487986da164446388789337267c4cd4999933e26e44cc499d937226724f2c9e5180932566008c05192a2ff2647cc0517ea2fec6478bfc84a30954128424f84ea095412742b78f4209540fe8275056d31ee6018c0518f62fd263ecbf5180631f4602427384e6) (q (ReplayFast.packedGroup 6 0x1d2439b86389ae72bdc5b687ad0f5e1d843ad87170c622cfc5b18ad1143e12b425983e2943f136c21f8a1e9367181c30ec8e50c2722a4632436d87ca0f9c3b2836d0c3a294c5d08b6d0f5a21ac3d58697055e11843858e6918860cf43098407080a1c7c428822b1096267414f80630c6e07ea30ec09d1892319469c80f9031a06440a3806b182a39a21b6cd39013a1d9435787ad16e62bf452b8c4901f2188c0c8806b010e1184621409d9d0a02ac05383e71cea02744d98d731d160db4741893d1892319469c87f111ca21f4454861d1d22136c5798af117ae2f845928bdf1d1e3a32748c403080e0cd2747c77505513a364e489c7122625c4428870b0e8603fc68f4d73984e35ca30ece8518ca26cc73a88e5115222ac04e80a71d1624f41f3861d1cf13a2e21c84551ae53a0e49e84b71d0637c64318bea9367235474280a713ee02ac4f986b508aa27a45f4806b06da3a0c26d8df115f206a45b88b6f18921ebc3d6871f0ed208fc4d94e8586da39a2741c4a7096e12e40b3838886db39d41b688e5101631921b6c36d00d602ac0538327065a27cc22a89e918ca26c460a8409096e06a46f8436d93d227dc4f98e751892319469c886306da204460a84b71d0a3a0c5b98e8995fa2bec26d84551d0f126c1554e858eca1da40b481169d0739fc3d64e818c6e1a046044e7f8d2e1abc2ae41178eae1d942fd410b8216045c0074e7d8af617e26f7c89d1bdd39ee60a8c649ceb39b473a4e798eca12dc73bccd70f5939d60d28e69118e187c73786af0c1e319460a8d910ece12d43d68b7315fa2bec26d8455055539ce515839e9ce30f941f384d313c6277437f87969cdf0f9c47f89f3184e259c734880f18c939b624d8d389cd7249463249b3821609cc0d289b311c939a619b83ff0675399e2008405066939962e1859a9cbf1d5c4f14e5d86ae043464e4e5b86ae284a72bcbd50679395628b85fa9ca324444e44db391f2001c6d98ba69c8b2da45b68bd717422c945cf8e449a3f169426f8d1e83ff074c0ff80690a06150a723c52119413916464883d0b4138de4238b9b17ae2e2a71acccb042938ae5d08b269c4b34440c44e2182322fa470fc00f06020cda70dc81b12a5385e41388f89c1703fc6c84e03816e003a6cec4ad096612e46d74acb97962b2c1f14d2183ce36741f14d1f8b4a16842708ac8980b13546fd4c03900e2312600c2d717fb305419a4bfb8936217a5fbc6bd0d9218e25fac191116f294c5d0859196da1eba295cbfb116e2fd21b6c36d0b22399227ec5910a5613f24b7cc01180625bc60249db93b630124dbcc01180a26dc6014bf198022fdc5f88c031c0630125f6cc051802300c5f68bfd17e22fd472f8bfa97ff39745fe4bf9980a2fd45f88c0317fa396c6004bf397f6300c72b8c04954f300472a8bfc937326e472845f597f217d45fd431386262a9a511c3131a3d02ce5ff8bf301662ff23d0c7a114452fbe5ff8e1717f92fae5ff8d2117e90ede5f583b718012f565fb8e1b17e1228e5fd8e4517ed09565fd88a317fd060e12a81830b2238aa2dfc5bf0a5638820fec1fd030614ac5ea48a1980a22845ff43c387862fba6fbcbf11bee2fca6a4cd4917e50bfe5f88bf505fe2fca704ce3717e1381e5ff8bf117e6382c5fd4e0597fe2fcc7048bfa9bf32ffc5f98bf117f637e45fe486997fe21a45f94dff980a2ffc7128bf287772fd41b683ba9beb2ffc5f98e1f17e1040e5fb810317d5379e1b68e3517e12b4e5f58ad317e11cb65fc8e4717f513fe27f8bf68d8f2fe43968bfc84eb060c13a85bf0d8d368e6008bf31b462fc26dfcbf317ea36fc5f84cf597e230046018dff17e530ae6158bfe97d32fa467a8bf099632fa46588bea8d1b1a345f540ad8f4202b2649cc931801366e5fd8bef17f2366c5f44de19802300c6f38bea9b2730045fc8bf71b262fea6cbc1fd1be931365fd8bf117d231345fa4d8797e62fc45f78e0517e906e65fc81b9180535ce5ff8c011806381c5f8416197d205845f74d6d98022fec5fb82751bc22faa6a1cbff17d2300c6a18bf699532fe46548bf69aa72ffc6c38bf28c3b2ffc5f88c030c3a2fa2456cbff180a22b45fd4d179a2e3002653cca71809329618981fd194933ae5ff8bf51aa630124cfc7a10b22267c6754c6797fe319c5f948b991722fea45ecbfb117a2fd245dcc0511762fd2453cbff114e3012455cbff11562fd2646cc8d1805326e6cb8bfa91672fec4598c04916b2fd445a8c04932b26546024993932630124c6c98d1805263e4c78c0293ab275460249879806261c60241c7838e2fb20e5c1cb17d907260e48bec939f273c602492b92563002498c931180927464e88c0493a7274c602493392663012496c92d180124966028925180109065f6824117dd090e5f6824317dd09ae1358bec92af255c6004c639802318c5f8495992b23002481c903180123ee60088fb180526b64d68c02934f269c601421d843a2faa1d9c3b317e924be4978c00925330044948c0483e307c45f748ff980223fc6014907920e300a482c9051801094e13a825283832fac0e08bec838b2fac0e28bec83872fb40e18bea83df07bc5f5445b97e2116c5f545f18be22fea2f6c5ed17f5176e2ed8bfa8a3314645fb451597ee14545fd451f8a3e2fea493c927180132166028c0318022ff46428bf49313) (ReplayFast.packedGroup 6 0x622760c85709120d9275fcaf515572efc5554ebd852a09ca75dc9ed12cd2b0e5d08ac29d730cec218822a9d6f01ac043845b0675294e25b8147113a1d940c68a5317422f8c57b8b6d1392136c4a287ac9d6b294c5d08be29d6734e438e8dac9d631bf42fb45938b2614fa757c4070fda0b9a756c5fb0bee1bf42c64eab97aa0cda754ca13071212041b44ea790ae12241b54ea58e0e094a5b7c1110246003a0ffcb6f03fe2322751c71d1a71033e02a80ce9d43379c3f6833495db2bbc5764e9f8852204a74dcd770fa50c4e3f683129bbb37740f34e978e06279271cc3b51c720e22747c055001d015e403833b00ae10da6b9c1450ba92fee0358089010a181c5924b27838a08aa592c6d50ab92c5e26883bc95630b5c2308c1091bf02144178251832238fc46841ff96e22e8a04ec0e307ce06840ce82a9054a058404e845115f6127c738871f03fe209441788311032126c086800f1562136c25382510f5e2da45eb8b2511be1b2464585010ab214745fd87d291bf1c7c46f855e84a31c7c34b869d0d4e15742af851700ca1374564859d164e2e845b687ab0eae1d9414e89e704a21c1c37d89b695631c7c5798af917ae2dc45928b6f1ae61a5c34e86a70aba157c74b851694f72f5c2af8b2511bd07fe0ff800f093604320ffc71f08a200340988e8f0d62022c3d78b7316da2bf45d08ab114f62c5c0ff4e8f8e3e340c34b8c8b10be1f4c28e855c9d172d8c54d41ff8432086c19082e903fd3a1628b8d930aba36643c58bf6973f145c2ae4afb893e39b2171c5170bed0a5e4f48c2e833f218c450409d85c6067c0b082a9033a06840718e8516d22dcc5b68bd715fa2e845928afb173e127c24d809d021a0484007871f1d163a6c747829b052e1e5474f8301071217b40344e9f896e136c74ec43906793a6e0078e691c1e0c0274cc5590aba19542804e8f9b32019c7344e8b8ac21682742c3e7033a0aa4152819f05c639bc3d782a90e3e39c624d81209cdf1acc6cf4e2f99be17ea6cfcc27067935ce38f87ae9adf16bc2ac4d6199be34663ca85fa96af1e542fc4b2d811620c419188d1162b2aac5df8b9c957f15ec55dc5230fa529765eb8aba85c70b8c24d82d694af30d43e942e38fd20b8c1c34a3593e62392517c49b0545287e24d8a0292a31b4c67d48df89ba169236dcd191c610db6529821b174229da0e1c1c311aa0db46324617824a003a1b6cc4906da3054734806b013a070c4fb89e913e60fb469c8e8b01f20abc0c886b314a62e846b9436d813a070c4fb8c4913d227cc25b836d1a723a2c07c86170d1b01ac63682ae8c2f03e41f68e69102239fc2ac8d7309ba2e845298b27031a167c09a81470ac217da1b6c8df03850cb657e8a570319089e2df8812838702741f283e7038623fc6138cfb1cde345c4b38227118a1f44403880d11ca312469c80f9065a21444dc899d0e0618d43df855300d61a5c31186d70bfa2b4c09a8a2f02dd0cb62a98d6f192e18e436b86230e6e1bd437b8ad31c5e17f43b4816e844f23fc1f38c271cd6259a0e1c09d1a72312407c836d185e235c63286170386089c385832d1cd201ac0c88a5317422db43d7854f8d5e1acc157432d81f20f941f38c15101e30e44ee84d312a21e52113c3e507ce21447488c15101e30e44ee84d30535070e04e8d39189203e41b68c2f11ae319430b89ab135e26242a7822708021014733833d061200ac058849b0385089e07c868d0c461abc1f68227182a0c2419684fd0db6021c230833d05ba003c05b8a3514222e545678a1f15ee2e845298e8503191b6e1f283e7032234dc529845509362e845b687ad0eae0a7c26989e289fb129c25a879513c50cb6193832d0811089e34686231cd2204c27e851f044e18e2346c931101e18e47338e6909fa089e33286db044d13f601784fc8a9f181c3468931101e18e47338e690aa6153c332468d87ca0f9c52e8c15028e06345298ba115ee29dc5b68abf162a118419e840509360a7c73884d30d1a278a58ac45510d6136c3ab84a713c52afe03582af064e0cb422a86b3081206a410d4a5d9cd215344094951894e0f941f3814709a606345298ba115ee136c24d872988aa0a7a30bc36d185e182c30b8d3b013a3a3c6328d3911ae126c04384550d6a03e40c88a53174229dc10d8a4f17ae2c943f883ed0e52347c50785a10b4a18ac2b284e31b3d1ca607c819114a22efc58a8a4d17c22cb455f8a5317422f045278bd7164a2aec3f883ed0c921ca42a284e109c606fc5308a5d16c6243c5d588f912a129762a185031d32129c40989e3182a12d43c347298c92209c394853f1ac2167a394c64909c6164c29681bf14b229745308bc717662d8c5ba8b5715361f2c39482d30dbe0dd441f85ce9d331fc42a185450a0613842718813037e0ba460a8a59028e2f1c1cb8b75068a1f2a74bcac909ba1672617cc2f18c93a3e73682ac86db02741b68e8f096e34e474d8e97199e3a6274dc0f918913a660c8818d028e050c4d98087054d3a5e26d849b08aa0ab274ac14703193a3e69c836d013a0f9c42c8c65115630544728e69189234ec07c8e8f1d27126c1564e8f80d607f422a83691a6e129c1da436d86da3a2c4d94e8d80b20c42745c6af013a0fb46248c651a7203e46b98ba114a606340c8806b010e39a460a8e8582863a0e24d829e9ceb))) (q (q (ReplayFast.packedGroup 6 0x2e4e44f820917252dde0428b769f171da43d54f89905a3dce71e8f519746234a2f4c5ff0be617ec2be8bd50bd13d16493878f18713b36411881707e13a1644188ce9c431d8c59e4da58322063c07380f1027a34ba6aece9119f52fc63bd85791b312f86017800e97af027c0074bcb8d6236925e4c143178f23445dfce3f031d2ece00787d30d0e202c0344bb18d42244c4a942cb967e2cf462382cb1a5d2e862fb8b958af216bc365c6bf0aad1a1608a8127001d17a62f285e90d0a304c2ac46bf8d961afc31c468580be145c3428b8f89da1562342c5790af61f4c2ae8559102613ac3428638971b13ac36585569717152c2fb4b8397d2003c418809e970305dc1c480670bf5240e16f890308112dfe3648ee696ef1acc417845711a62e945d18e29016a335410c818f04fe1eb25bacc151c720cea5b8c9e717e12d8e4048f4496c317fc7424b5b8fa23d425aac7cd1d992bbe0868e2095c72bbc5714a4b95de292a521caef148528de5778a3694c72bbc5314a9d95de2a7255ccaef157129be5778a6e967f2d8c59f4b5196c62d825a7cb6316b52c865b18b20961b2d8c5864b0396c62c0a536cb6314d92c7e5ca8b1e96172e545854a99972a2a62524cb9514912ad65ca8ab495472e54551420997660822516cbb314590f8e5d983e2968b2ecc6ae4b4397662ec2566cbcb159928965e58a24800f2f2c0034b4197962f2257ecbcb16a9296e5e58a5a94772f1c51d4a9f978e2a7a544cafd151103365b880cc96532dc45944b3396e22cca59ccba1167128265d08a0888432efc2104053977e014a0c0cbbf0301211e5eb88468fc72f5c3f146f397ae1bca328cbd70ca1009e5eb802694732f8451c4a2197c2288250ecbe11439211e5c5884696772e3c4234b39971a211a3f1cb810fc52b565c187e28f972dfc3e54acd96ee1f2a51dcb750f951bce5a886f294732d3c379465196861942518cb450ca118c65a08630945b2cec3184a25967218c2210cad508410f8e56683e2819b28ec0664a2194720332029ca3100a528765168052804f28740134a09944a009a0c0ca21004d001e504800682ff0604006817e98d713046354ed98f9a3b625f8cc2717e12fe64f38bf885bb1f3416e4f459e8a145263bc9e718ed3a160ba8e849ea318dc7b94ecd93d23b3263fc9e718fd2fb64f78bec936f279c4db4057860e015a642c9e71909312e625861e9933279c64c4e21878a388217fc3bf05fd361e4478d869df3154c7a84eb7818a3be2600c3bf18013a860448eb69b2717fc6c944fd896e13f2456c9ed1159382e07c8e0a9a87231c6a14e919d223a825fec3c517f930660a18c1887770fa41dd4c8987e63222611c45318453e1e4f68dfe9f0b181c7024c8393d6320a6a9cb471aa524f64f4893c9cbb0f0472e4cf588c633d26a7c25b1a9d32564f78c949b2f1a4c6cb4f8383be08627c0c93710253dfe0818c5c9efb05cc00746178226185a7bdc7470e6a18e27bcc16f001d3dde0268de29eeb15f42fb4f738f0224c42424f7189d618e27b7c98b10a13db616183749ed701540bd4a7594ea2efc528818e9ed30d045684f6783b21d8c14641e383c60a327b2c2e7066d3d8e35989de9ec3262461c4f5f8d0615627aec7890c712f7e5f08bde9eb714242a14f598432086c0eb81d5035a06ac15046718ce216827abc91512a53d565f0890f17bf2f7c4e44f538d8e16f22ddc5bb0ab13d46049809f0aa2003c08785bc9e9f218c5f588e49e9b1abc5fa4f4b9e920a3216ecc15066a0cec6f382dd1c713d2653a8bbf151d3d1e0a287671e7129a65d98a68985b30b44ef4f45902214741c483b501ae05f27a1c6af0f5d3d063578d129e7f05c40074f3d812a3cee180833a9e731c7479bcf130f553cd638e8ef49e67243c4e44f3189de1562797c1d505f538563e5850f1c2a2dda796c2ef05d63832795c71d0f5d2c065ca8b009df3051409e8ef90aed21ee3e887cd10f53ca634086d89e4f04640074b3f967e18c2792c7830bf53c8e1c383369e4316842b3856516f93c7e0eb82189e3b0b5c64e4f1b9052317a745cc67010e34ea530c2d51d16298278cc0850321281610c8e230436075c0ea8007140a28245e38bcb14b22ebc491894f11da23ac0df4e09810a38226e5c64d1b953c5e2d085a50aca159c27084e316f93b2e3f08eca9e2b1da44344f13865a2dca731c7691a2221a2567c439121e341a508c1d703aa07640038a0914222f2c5ca8baf159e398c6574f1196da1eaa541ca8316c62ada787c6b1010e3c363b381451a253c2e30588b111c93c2626f85a49e0f2cac55ecafd15793c1617783209e07158c2b38d469e031b3c2af4eff8c9a008c0df4efd8dde1b9c1434ad195a20f8a77dc5550abe016c2944ef994322c8a77bc0b517b93bd66e88eee9de71f944864ef18a261552777c0f90321121661c89e3090a266a776c441064134ce5e38d3286b32f1c1ac4eeb924a2592774cbf70c723b9e27585549dcb16b42bc8ee397ee1552770c5771aa318c46a88b1c9dbf38645b94edd8286063276dc3450aed3b6636a8ec7101a341a76bc16f0bf13b563bd86389da71d5c3b4892518713b462d087a70ac21d5c2f94ecf92ce341c47e86d69d8f1554763855c9d9b2284492898b13b93b2e3ec83229d930ba418d4ec7805e1402762c7690982050c1454ec3810a) (ReplayFast.packedGroup 6 0x1bc489bc2fb047635f455251358cee07a2899c73f093e1d02898c693053944be24f873ea25b36647bcc1751ef1431626890c4a2570c8419182ef058a311a894c0b5031d449e0d58d2ea24b24943e95123895e0bac1cf5121892a34d288fc75f0eb244763518b3ea1b71b0486d51118d121a3c61c46fd8dfa444288dc8e70d2e259288cc0a90daa157a7afcf5f0abd445e0728a191f321eac3d78759222b1a94318511397ee2592888c7031871443e81a8dc2a21b02143598d14a217266c4f2510994161a2c4ee5107a0a234d2882c43b088a32bc2568d34925f24bc31c510381e23102880c0a9164943fe0a982ed073d43f62478ad08483090424650fb80e204fc0c74bd78a9e39fa55dc2c5064513ee0498bd689f307a46f18a670366001a27bc4fb0c7213e427b8abb001d43e60bb800ea1ef404c5b650af905642ba87ac43909b543ce3b481431ba543c635981031cfd3dd63b48179022d24d60b88f748a43022c1524307860e24d440944fb8a3e148427d87d2a1df144c7c880930bf61a042ae50ed99520582875c6b3015239fa874c5150fa53f6e4bb8975141912f625e8fdaa1cf0c8c19082ed20b9439635f8f7ea1c723f431c50e18a0a1a7c2a150df846212ec14550dd924e278a86dc9271a0d436603e8c40a1af1a5c3e150d5827e434e09c8d2e83e707cc0344acf89b62b3c4e24d4d91fa23fc47d89050c720fac3e98c7b06163532868c955129e206c49150cf8d9a18e2482c927125218e448283eaa19b0c244928c1100b6204a865c9970dfe0fac49489e2a1931e3431c50c789360f32862c79313c53d567aa8d06a1871e4c31c50c191360bbc2ea839b019615d285fc029015d42f66678e30a17723ac3548954a17310cc18750b7921e253a85ac07d004d42868508ad0a167333c0c650b1967e2f444c150af858a1f8a856c07d1a5d42ae2478e0ca153021c14f50a78faa1f4a76fcedf0f59429682e831ea147406c76b50a18686310236dc0890db5427e36882af0ab9427675f84daa13702cc31c5099884611aa1a4c00706922b2a84bc49d13ed076e50c81db1b85317e4138c5ea12b04d40a182010bf1424e19b833d084a0c42823d0470bf142462a8857f0b79423e03583369a5b2d1469683e2a11b25cc4e35003a0060bea845c4eb0b5a17cc76ac77f1da942262aa85bd0af23082514ca29031d421e451875f2103406483c9080a0ff421483f806f00f62862842c0e702760632841c49d13d1420645187590c6141fe0c8818f01ce03c40a08a189a3305e468c507d82f22d5a83dc13502862d5a83cc6a50f5d077668081dd06b10a46148827296bf1de45168b5ea0ef284c6fd907588560c3a02fcdfb00be0ed2839c00b001a02ba838c1771e7d41be3ab876902f217e2836ccc516e541ae26089c8a0d30fc47088d35122a2712833c32306420b14563506595262f92831c3f1188e2cf411a8c40a0c334cc52c81bca0bf1a9459e505d85860b04150505b873e41665618a9091471eac3d6869b20311e463c888a2a0af06ac10950558d662fd2829c3c31b7d414621d904f8966136a826c135028a0f0c1c4504b8eae17e2824c43912cd411e2be8ea8a08b299c0f34f699bba2cfc7b48d5ea0870f0c0b68dfa9de7309c4b346578cae3bca80bc7ad202e1eba6a8cd510ae941061be8336a07f0d5c569503d9a920faa81dc37d07860eca81cca6d03cd40de0038c4114ce2b440f389771226271281ac43f206712bc26d50318992133c1f5502f85ae0cca6dacdb5020d3fbe7f781e6a05b003c569902b85b20cf2814ca9b05a9409e69a9025887e408e25884daa04312542478d34a03f12bc506444d91da113280ec0f114313c4e3b381451e261eb2226c44d12a913ee27d800ea0371e2c3c88638a0331c643878630a02f1c6438790158ec218c2809cdfd0a85404666283730645403e1808173071140363b0875b1419402e5848d5aa013039c62050079b721742802c3e708d5400e0038aa0a0030d542464fff8a0a29927fec2db04a93fee37a87989ff33cf40074ff78e321d8c59f4ff5826e039c0c64ff38afa17e27f8c49f13e53fbe5518a6a9fdb1d943d64feb893636427f4c48706d12d265a486b69fcf225c7284fe5893e280a7f1cca902c53f8620d81e69fbf0b2c1914fdd8a06175a7edc977138d3f6611d850f16162a027ebce71023d3f560a58e1b845e0a2a6bdcb3f1af6386c6234fd38356020410d44e991f213a47e8cb0317553f3e22781ad04353f3628385ce9f9711fc11d4fc988a2136a7e3c4511ced395666f87951ca93f1644d839c9ecb39a47b24dad837e0852624cc491b593f0e15b80a89f830fa41874fbf895612c46e18bb912453ef625a8e309f7705a45ab4c49893a31227dcc08b04320c8420d82ef12453ede3c0877d0c713ed604482509f672c8455b4fb194322c8c2ba4faf9252341a7d6c4eb184218e47d5c7810f853ea604386b51f453e9e02f805d086d3e9660a83369f4720b42a24fa1810e15725f0c05517c13e7e1d98dfb10162302147c06b01260244358828e9f3b20b404382509f3722244418c469f331c6c3888630974305dc04b85ff0a2e2e827c4cf8903213e5e0ff886a821f046c087800e9f2b05dc1808388916722e445987d29f272cfc5db89209f2305940af800e9f1f07fc3d54f8d98822864623897b0c61)) (q (ReplayFast.packedGroup 6 0x1574911c51518c948860ec80470ed2312443587ad0f561a9c3868b3d1a5e46f44318149118e2fac1e48a34a43f11443b486b11ced487668684da9f873f0c0d34d6783ae07645658d66a437173c2ea804b0a1d48661ab858ca3930c2c6fd835507d53b261468f6703ae472240ecec9093620728e4cb3f08e646e624a8ad0903b47241558cf3103a27a425c8e3115f233547b14ec99a72207667991c918924844359881d15f233547954e978a2a36b642d88650fa520768e4881d0ece183c8e38757093a0f3c67989fd18923ef4718816b094e38041c48dfb0bf22e04408830f01be35dc2198e970b1920768e4849f0556207431691c9093e124c24c8cf313fa312438e84530d661ea45b48b7316d638a46628d0d13c23ef47188f1b115e129c2588ad1060636b410d81bf0022008476491b89b5b2c0c627862d18921c74045807f00e6139c620856b0b3520762498499093e33cc4fe8c490e3a114c90c86b30f522dcc5b58e291a1a278471884b115a20c0c6d68adf12aa253c40e8fbe9b5b18ac71181d900fe36b290cd1c92421485e0398a18a42b166c2d09213803e139a906cbd1130933ce62489f313da1c743b48cf32419484624f82aaa41b27b425c89f32392127c26d920988a20aaa8e4cc49241227cc4f6871d09721da43d58b73016a2a54686920109b610ec22284931a6a46f40db8dd300de4722904cc4908a648144f484b90ed2136c5788af715f235ac6878cd524021eac4ef87170e1a1a6c59e8631237a0a340c6818f008203a450c520588a63124902875d0ec6482414184db15ee2be46878cd524023cac8de905ea41331249048b731e561a9459f8631241a2bdc687818d031e03a4037920fa4022862906ce31096212ac905c49915a1482662480b51a1a48040c6818f1c6203a403784b10956481e24c82a0a40b312438e87ab16e602d46868e31096212ac24c8ad11a6a48048de8dd3031a01bc901c0e91881480603d80f3032147fe6b2833aa3fb02148f04f1f88823c7a160c32106361f6c1608e0c9a8f031c23d8d46a37b04f48de4b49944a2d228fdc62b09be356a8fcc6af22b147de2718544a16b08cc11780f7144e2cf485a8d2ea3eb10140e851f3989218dc31a91f300721fbc28051f38abe156c30391f19022019c294435d86ba12323a7c6f50e9d470e06591c2a3df1d9c3d551ed84662cfa8f5cd771bf547a603a8f58a3cf06bc32851e58f962ce64b9856511222ce28f1c633118947860a1818ea3bf21b445951dd973632aa82dd05b051935d64668d75073d2ca65948ba2a3b712e425b8166a3b31a643af87aca3af29745cd88d29e4f0434793511f8f56447c3d751d593e63782850c341214147464d58966a39f11ec06382a0a3931da43d58b69189e11cc5688c41017603242d04f07896a05541454e018eae1d9c3078e2e837b3c1c1ba4077888a10ec18c808900ee020c04582ab054a0ac48e78c490e3e38048e88b6916e6313c54a82611c4e124426c8ad114da0c0c62081bd0c5619340f3859d018a0a12700c2b105560a948e78c490e3e380438f91c8a3a71d8c34c87a6a39f473c8e98e0123931364713849115a231048e48b730f5e1eac334875d167d47265448a9504d202e414582850eba1d8c6ee4e019c4e18ac35191c903ce12443d78ad116d22dcc6208a87152a380413451d3a39e339c8e8c7af0f5619a4351875d1b75473e388871b09222b4459f87630d32473667387aca39702e461f51c994ce124456551c78ed21d9c66f51c58dbe191431851c3908a15dc7d98352a383312409b8145027a3e1462080f300fa06428dfc76913be1a6c3d5870d0c6146f609b8d2ea377262465b51b982c60f241c451b790c221c43e94e419c82234a8dac8fd12d146ce41888cca36324544e451af8c9625328d6c16d001d46ae71e8ba3234946a67b98190839b07341f551a78c92086a8d2c82511a5468e43f88cea3431c6c35387aea33f38f45d18caa9b5f106c0268dae966f0864437841b009a2cda8cec6771bc5466e6309131924a2772345c68b2261300e31c8c032321466636488fd19f5430e3c690c2a32f38f45d19186a32b259440988fb0fa5464e31c91918d92463e47e8964a31b06340c8803f02b201e45a28a46a31744c449c51898eca222c6d3886aa30f222c467517b88ae45ea8c2c517001d460e71e8ba3119d46065b6886a839b241c0e68408a2ff21b4295517d80da01e4620517b810a1acc0c8821922f3332c5285177810a45d63598edea2e71eb48b8c87d1b4d3fa606d8fe8a2df2e74469516988ae02148b48320a2db322c3e95047810a063a73ece7d208d45ae7b98f18a2d32abc71e8190a2cf12e47185165893a31928b1c4b909b5458635681bea2bf075c0ea8b36a2bb343c57b8fbc8def1bdc2c64d218ed2050c762828d08e63482869d0fb01ee12448698190a2b743ec07c8eef091e434e0c6807d21a634d28acc833011215128abc75b0ec22cfa8aac6a5187d3df60b68f7ca2a71acc22a8d40a2a332f44d2514f955a2f028a6c06f1881452e1a18576a293145c8a3c0990ab9451607c8eef0b4a01ac26e855ea287194c36c51418d9e316c3be87c2a0bb417418d513f88a20c8a89ec49f055944ee0f48210a273115425a8147113a1dd426d8af11ad633dc6618e4b05161d541cf839d1bde3f9c0ea81d70686) (ReplayFast.packedGroup 6 0x2be407980e91a1e33540c7813f1a5e3a8c0428d6d0f561a9c34e875b1679459616c909289eb13d4170803aa2371154042917722f634dc8ab90fd882e431e24a90fc9d93021469b4eb188aa136a6a7c57701960dd2679ccdd1c6132ce45b8f1891c710a446246f9992e1f0a14ac77b0c0e27e414a432d8a2a459214ac7c305661cc2014c0290a2a45946d640378e061bf44ed89388053181c0178029006e30843bd82950be6160c3e98c65093a219214ac0370c0e00bc36886cf0052002c66f88b104aa13d42ac8bd5013e319425b8e3115ee343c24f91fd054503263828272806f181c017800b006e095427a855900d6028c5ea809f18921a5c00888630e3a35b201bc607005e00dc04f80c90ab217ec70084f3196500de303800b189200dc091c5f71c0221342c640c98052181c04f80c90ab2048c2f940378c0e00a40178697006e17cc14a855900d63124632884d0e3a1f4c37c8864852b181c01b85f30052048e27a884d0fa50326303802f0d0200a4005809f02d605a42ac84b5007213cc31c878901920f44472812311c500de09a80290c0e00bc008800b001200dc0818b250d7e1e2c3c4817b0972353c1e388e5024727f46324037826a1d5c303802f001600dc2ac8bd50576406c71986c8806f13cc15d901a8053181c017800b001231243e888a90052156426e803909e600dc01982951d0218e46798e01065a17cc80d878902f612e409191c6865b04d462487d10ac21bdc382827318921c7c07b859d065a2caa700ceb10bf533ce6248607005e1f444548e81052a00a42ac84f3007233cc36c82a51c022394114881d0679380614a8cf30c0e00a42ac802f09e631243e888a91d021b6415283c907a212d40648ec903323802679c607005215642798c49005e1f444548e810c720a5401c800b19e6406c3c488e3097203241e84cf38c0e00a42ac84f3189200bc3e888a91d0218e414a8039001617ec2f9816b02d212d447183d119e6032449286fc91c7239440e89631cad0a5630380290ab200e426e88a9005e30843bd85fb0be6158414a81990f82239214ac6d10d9e181c4548c210016002414a8085238e05ec15190c70c0e238c47242958016002414a911b02f6471e1e38fa4a2370a8c43dc8e30747126c6fc42959152115409a8c4910f60e8c15180f7030e293c62785a2805322a4303802f0d2e002c03580a317aa027c0158029052a1b3c61084570ef617ec1d181790546238c47283d32441238e24f89f68747002c004817b0f8204d41d18c4890f704d422b88a900160024624911b02f61f041d1c8e51aa60e8c43d80f9030e238c641511b989205e4151872713ee23941e98d38852b22a462482bb22361c2c38f829104e60a542fd511b80223b466248d6d8f5e2dcc6868e29016a114410d821909b634540c883f5082e11bc02380e905411c1e2fb86350b191be677780f9149e343c6278b6d1da100be2ae802f0aa9070628a85fa82473b248e387670ec61d743ab80111892048c07c81c109b634dc5798af715f202246278d0f19aa181c0c68135237a17e459e85610e2e167431f87ae8383048c76487670ec61d7440e843b08a611142288439189203e4008800b0936123c0e08d3515a246f459f818d0e2e343c5b687af0d46040c3038d6c82473b248e38757019220747598d3910ca216c90287d31da624944b884850df21c1c88d84db08a2127c0e0812304e5446e5798af9197a33544d2911b0f5d3b260088ec916e62a54686921f09b610ec222922b244e46f469a8493091e34e2910c49f1a71487e7648b731a1a3f22764c81d0192488457b8d0f1892487c3d686b11d9202148fe8eef245b35e4914c6071aa53b2690f881d019248843d686b10d2e312491488c7013e157c2ae84f5114223941e483cf0f561c743868c650a2a05545788d6b1d920a2a90fc81d019248845788d6b18921eb43d5871d0e2e1c3438f82ab0022487c913cc490516489c14652219892136c71884390f5a1eac34b871d0d8b1b1463240c9819235ac5788fc90ed203246b58b67245a2a446878c4905561eac910818d01f23aca916cc490e3e1eaa914c7170d4e1ea2658c83b1305032662480110ed232c40db828d244e48a406484db08a248ae57d82aa81931da40088c4915e62be46278cd50f5a1eac34b871f055607543588d2f118e027c06480bb0abe13742cf5229a4522be466a87ad0f5619bc38b870d1679489e9138b73016a34348df922989b610ec22284731a69489e3d687ab0cde1c5c3868b3f167a46fc6878af709b610ec222847315a146fe0c6818f01d201bc6974d4f98921da47188af715f2343c66a818d031e1eb4074806f0d4a28648df4cb18ed200446248d4f1962489c718813d026e2be450c8cd5237e1c5c3d552278ed231247188af919aa1eac38f82aa9963353c3b48cb124431da46248e3b0f5a1eac38b870d0e3e0aac90fc6970022002c8de8145167a1a6408192178c0e4892658c01116e62d9c6868cc309b610ec2228cb1055646f45da8d3508e611d414489c50cfa32ba658c1350022002c24d849115a234d48de8cb1079e04640d3860f02a2052c6204d4f8ed2312422884db15f2335471d8451243e136c57c8cd52442114426d8af519962be466a87690022312414480c10f5a1eac353869d0e1a353c3189217042148860089220a44b))))) (q (q (q (ReplayFast.packedGroup 6 0x107420d9064a5771fe440188d113924ae66618b98a4b71da444684c102863e2c8798f8f16e62d9c05a8a951456330c0c68ec5051a0e7c4e480130176010418b87f9083a400a865c7690972496a497c92f1a0d30a64fa90cb18fd264624380db04a5263e59985d6931b115404386b51c9d1c163828252925f26443e9898f131a24bc1f549919256264461449d593aa1a5295bc989131631bc6138faf9f5e0faa95ac35507694936231924ca5672bdc958cce511954a664459298a1171b3c3088871236e14ac28a908b0aa94abe21e925ea07f04d40a28143117a0efc60a8a13207e0cea4c8c9910c710e0e19d838318214ab61ac8a3301194aae63c83b4a5530b6c3e952a7a39e1572952c1d504214a8e3e592a19042234a94fc8cf18914a7641088caa53712ac2588d34a5331dd46b9529791a6312294acba511a54a4e0fd822a9f4f31e46308dbf077e017c6bb83550fa60fac499845b1f4d4a4641688c8a51f07541464a7d8ee2141453e4b1196221502946cc6f0f7e2fc217cc39d073e0d44559820905f22d12945cab90c614a263b981d920cb2724832828ca50f33045f1528580da34ba941c1d520054a068c1818e835b06b4108527f89de16f293ecbb7124549ee308855ca4f32214465527789de028c2ab52758c02473c49a52739c462cfa938c13d247149be44591831af149b61aa8c9ca4d726fc465526990e214aa933c5150bd149965cc88cea4c70e5c1cf883f06a149864a687df05a9497e248925d892e2b4292dc1b7051246f43378b3ca4b31fdc0228b7ca4af21c46305255877e0e24929cc15236d49463f891b6a49f15e42be857b21c9493660091b6a49720bc469524992522772923c7ad0f561a647cc50f98bee24d487c5245827a01bc6e952438e4233fa8c9c9e71312464a920c145028622fa91fc4b5117d48f647d8964a47722e48db52399ee6063a91bcf9b119d48d620a82fa8773201402883b8a467262c1f545a98bfa16a42fd522b81ee03d490fc49f1ba92dde3b387570bfe48142bc857d0af62ddc8724c138bfe17ec2ab817718252dde3b38757240a15f42bc85ff1892487c2f485fb16ee364c5f08ee2a43f1d9c8e752058bfe17cc8e7c515236d1b2e2ff886110e21f4c28a85f30af216b43655045873e0e7417582ed239e0d248228284a30b222c3ba85d6a28b0f3414b4dbb8c9a008c6dd4fff8a0e3ffa841c1ff0f5941be33a87fb14c9410e035854309f538763b48767117d23862fc85fb0b0e4612098d01b0bf217ec2c181238a2618e2068c12311c222c4014881d1ef2181c70e80d1142637ec2158f350a2e04c279ac5fb1c17168c80d40d19c3a22c43038c4901a200a440e8f79109e3ab4007835701be382c2fb85f90a2a1e2c63287d30e3a1f9c2af869719661afa70ec8b10c0e00a440e8f79189238744278f351d5b003428b8eac9e6b31243038029103a22c40688e1d00d63de4007835701be17dc5ab906f0a2a3cd46324e1d9ef2284c6fd805908563872068c8b1005220747bc860718920f2406884fb01263644841904307ca3872841c49b06ad38765098dfb061e0a6c0e041318a2a0c3a068c1a71b2202741e18dfb0702034409846558e3a1692098c4fb034e04c46c845a38aba19542ac4123903a00a43038c4911aa168c007851702ea048a2d1c8d5103a1c1c303816f0b4617dc28a8c651c3a128c6c84e1d903a05bc30388d50b4617dc28a8c6521061e2c3ab870718921c7477a8e3b010a2da45b986bf189e02d48a245a3903a420c3ab8e1d0e0e181c62485610bc212dc741845109b62bdc68785a31b2203e478c45a395f233545798c4f01fe1c7c2d187a909ba1a5c2aa5083903a05bc46a87070c0e0cb42fd4e55810a415270ed0830e0f00a430386191c0a1c1c66f9233103a36b43ca8e550a2a38bc70e85f28e0f1c1c30386191c0a237646a886891b3003c0818b9e90d3181c7028d3913fa487a383ce970e0d1fae6f182108e0f181c30c8e0513f212dc383845109b62be466a8c4913e61fac34b8f2a8fd7181c30c8e0513f212dc383845109b62be466a8c4910ca0954763863510b630243ab88688e0f181c30c8e0513f220745fd89f28c33181c38392050daa186412a88a911ba48ac3f5851711b244f462c47eb8daa181c59285550fd608944a8522b8c3223744548255240a1c1c36a9235096e0f3c3038c49246e23ec4b28cfb0872117c26d88c515ee144c687922aa46f481438386d5246a0f3c25b8bfb18921c740a1876921e638ec03d8b73152a489a5fdc49f053d186690287070daa48d425b83cf0c0e312469c8dad11c2219490f871d0a2a2fec2aa8ec721e6197c67d829f0872186291ac607189227b46d688650a2a24942aa8ec70cbe2592902c70724424812919ccdf243d48161e782ad053e481469c4e5582ea3952918ceb30f5d48ae2ae806b1a6e478484dc0f7053d3a3e7478c4891b3181c289909b24551c1e46c8706a45f244c33b89c8a4573084606855e8e0f1c1c90fc0290c0e31246d688650a2a35b46108e8f8aba02cc7634d6d8c6a1dec70085010be6036474785588e0f35b41e78c4908a20214759870701e6415469b84b713da3b4627e8ea3924a36b2383c3cf010a181c6248ed11b5a1a5c3e887cd0a2a15742aa8ec720e62f843834d6d879e3124228808519be12dc26d8d3715ee) (q (ReplayFast.packedGroup 6 0xa5462487690982050c25e88dd14a603cc07480f91c0e27cc7598e3b21e62dcc54a8d0d051a136c02082032559294e0638c490ed213040a1818d1e72293468789f31ad62bdc5b68e07051a136c4ef87ab092a123c208866f0e2e294a46ec295097a031c62487690982050c46e818d149a343c6b58af716da3b14146902509b6277c3d584730cde11243528a538e1a283246ecc4901f2381c1e688dc897b031c62487690982050c44e84bd1fb2294c6b985d701e603a42cb90f322a6011495644bd98ce031c4f984bc98cf22740638c490ed213040a18f391c7603a407c8b7316da2d9c54a8a2b1662330c2498499051a0e7c2eb841b009e31aa25ec4bd018e312479986970daa3c4c07c8c66897b031c6248769028643cc689871d0d2e27cc7994295818e34ec14a8d8b097a27e43678f33818e22743ba8c490982050c799806b0aba140c2eb8b35166202d454a8a2b1a1a2f8c0c6828b051a0e741cf84db01d203e423d841b00820fbc6354f33913a1dd42608143031e281c52684391ea92fbe7998d06897b031c69d8d8b052a22743ba8c490982050c7ec8d730bae159c2b18503213e3ac489c8af115ee35ac6618d0f097a3a2c0c744bd913a1dd406384c1028627dc5f78a0700f212f45384fd9913a1dd40638c490982050c59a8b31016a2a545158d0d17c6063c0c6828d073e40947f380f301d201048014d8b852a22743ba80c7189213044348085055921a60a191e108f229346de8d6b19ee36dc145828d21fe0e7c6b985d708f60bbc2b1867b1fb10a5606384c1052a27e44348e3115ee343c62481430e0e03e476182ac90d3031c14a89f710d21f0469d849d10ca3a3a434c4c1018e0a544fc82ad1d622bdc6878af119ee00a44fb81430a2e144c0078ffd00d6061c24e80e3079a02cc434863910fa17c42f182471b160e727fec0c7093a145c28a83cd10d23ff48494295818e34ec26082ad052a1dfc24e8e068eff47f42288872852b0ab40638c490982050c14a8d3115ee343c3bf8085030e300e07c8d388eff34ec6248e0701f200a40c3806b0efe1b0c911855910c614023bfcd3b24490a563a182ad018e34ec36782950f861dfc76a9199232234e421488c51806145447285a307a60cc2832cdf90c323e127f0c9130ee627226bac915081e254a063c4c10286223406392ca9a633ac41564bc9986a23c643687d2818f031c8f08e3d1a61031e5538bc9105a081483288f10c2220bc84f80c724b622342608143255a010c020839f158a2a4c7248e93239d2f26238888d0982050c6ba88f1018e2a9c92d888d0982050c5e48043168a001c53f8a6711a22e945cc80b5152a330c0c6922b216648bc7f050b3850a4b041464d3197463632478c4c1154e3ac4227caf7083b33946c640c7911a13040a180bd018e0e7c1a4cac51c7a0632063c0bd0286031c526818c818f02f4063834b068600141028aa724b6223426081431ad6330c142828b245e106c3b7841d069228946988acd089e079c53680bd21664b52227c82111e2113c356895525622f02698c143017a22343fc8e42883b106c446922f14ce2a840f3841d030e021492882fa883b223471e8ba324a234c417d4205911a050c964925b111a13040a1922b01d203e410288cf174a2e6405a8a951456330c8f0839f008631045a28007156e29fc533839d083a0f8423e847b1386271c142867503cd10761a888431386271c33a841d0ede079c11d8284a5ab136c812847107de2b42102c88d0982050c10292caa5a328fc75852cb9b0a0e72102c0e9154e496c44684c1028608148c188cf174a2a54142828d08f64b72102c0e92306075c0ea814323fa47841018205119e2e945ce8a2b13c20e7c80187f91006254a553d25b111a13040a192cb1b1a2e9405a8a2b073a0e7c96f81d503ae2a9c0c691fd01d203e480187c50f9211c417c4aa7a5964b7c0eb81d5111a050c2608d8d174a28ac1cf839d173236dc05a925b20ca063491580bd1b6a1d048fe91e1200601ac0438aa7100a18448c2855f25a24b5296fc88d028613046c68ba514560e7454a80b52596496c142828d08f6031c96ec76f028606348f0922b00da351296dc825188d4b66273859ca5af063407480e71ba94b5639f89f50c221b3c471c7c30efe1dec76a84eb1dc646648c8851511c54b4e5668b87106d4b4627584ef09da16b49688ed510ee157462b884b0a2e144c2fc800f0c72035438452d189d613b42d6854b1daa21dc42485f2a59f11ec14252cb82862234965922b25914b3647e8ed4a597419415652c9a3060632963c8cf16521692960c76f04754afe61a886d21d14af6119876f05154a264899288a577103c20d8210836b06d43928268a4b722348c192c4a0cb223426081430ed2496c95f92bb20ca4b0495e92c5149a343c71e8d6b19862db45d18ec5051a27244ef88d10dca19bc31e89411f254b160a1818d00264782960c769111a13040a18dbd073a2b1471e8a93031a02ec7624dbd817a031c6de818ca57b050c260888d0ed24afc83292bd05da001c53392c111a2420c5d280b5152a47f414692c38cde079a960c3172306478295fd25b0ed2223426081431aea0e7c5628ac3152633545f18ec5051a277c4e486e50cde18f44a087f5083e3e4a95ec769111a13040a192bb20ca400c021804d23c237266e4828ca0cb) (ReplayFast.packedGroup 6 0x114424e874310b20b1c34b87c30ef63b5447e8cfb10a232944ce42c7966e3c7c82e429581f20224305819114a2332c5268d6b189e125424d849d055a1d0c14a87570ee61dbc3e18f550d2e3c7c568429585160a340eb81d503b23cdc56842318c16184c51a41b5828613040638295059a02245458231036a126c3bf82ac84631b6c4fc41b5858e0a541668089018e31240a1818f14a209bc5268cf71ad6293c6278a871516130417a82ad2456078c55b8231036a00146af82ed08e2498a118c2ad09821dcc14690df03ca49720dac4c118920ab40f18ab7257a182c1a483a3036a08c492e41b5850a079c6ee8a67036a001a1d1c3e105d6498a1a4c4c103c64af4001822f05160a143ab8349074628946ee8b09097e356c449889909c2311a1d1c4df0e4a47ec2a2859d1612207c415856d15990d2634b87c30e1609a424b8dd683c74af40f18f090ee60a2c146822f0cde19ec50a41e3a57a3c243b981e28593112c164832285eb0b34260877e858f0a541668089018e31240a1818f149a36dc67b8d6b14a213043ba889d1c9243fc6b985d7051611e41a484bf0ac61594282847b18e60d445598a69145a0f8c5a281e703660b1c0798180859b0a540f0807100fa031c62484c102860e8c3b482cd16e602d454a8d0d031a0a2c14684db01d211cc1f7841105410b360f082cd07461da40638c49052a0bd42508071010e01f471d87ab0f5a1c5c38686970d5e1a6459e84671a5e341c67d80e914a63c5443384bd98ca203c74844a1818e0e8c14a84a1092611cc4f98ec50d5e30b2250c3a30ed2031c14a81e100e201f462484c1028612f44f986af13be2dcc05a8a951a1a063414684db01d203e422484a0897b0e8c3b480c7052a0784038808700fa01ac62484c102863ce471d89fd093a03a45b98467079a3104515833b156e0ba493144a198822adc568841b206a36ac93142f5852a01c403e80c7189213040a1889d0692310417a8ab71522343c5988ac3031a35cc1ce80f90aca11c41a84349828636f4074834907390e8e166829503c2021c15642f5852a01c403e8d2f150229ac44e8775010e031c62484c10286392414582f5047618bc2b181e71ae6106c7398b3485eb0f8423d81e7073a14144c78ac4859b0a540f0807100fa031c2608143245612f40c68a4d1ad633dc6db82cd05160a341178c41154a21ec44e85d7073e141c20d82fa859b1dd443d41e1906a12440f0425b8e4a06bc13441e18286130441a80c718920a540c78a4d1ad64af4528826f19ee293c62784bd2456128416681e107461dcc12d828503aa075c568827b961a3cca12dc7730eae182c6658c49098209ec7848ad104b635b42708a2705ea014c1cf850b1b77224c6234d6d8b4a312212dcc490e161c9c12d89f721ae084a1d1c28d03ae07647848ad083c3031c41a84bd059a12840a184c118920a540c78a4d1ad64af4528826f19ee293c6278a87245635b41d1828b051a08bc0f281e118e6097c2d243a39892130495e877307463d0413d82691b7616927a0cc4904de35b426092bd050a08bc2d085a509be289c59e82f5163e0e7c44985768747312439389f7074535b626092bd15a2370c69a8b2114da2a8c6b687731e132cfc3928f089adb130495e828b051a08bc6b6839f112622642bb87cb09c2167a6b6c04d05f6079c337886e859b050c2608835018e0a540c78a4d1ad64af467b8775113a3924145839f059a106c6b644a18286130441a80c7052a063c5268d6b257a0f742508775113a39246b682cd0515128626080c7106a12f40a1818f1a1e2bdc7a084a11bf13d064fc844909b5128625088349adb0a540a1818f149a36dc67b8d6b09821dd444e8e490bae0e7c027850705f614147f74835818e312414a84c10286063c5278a4d14a2343c6278d6b19ee09bc57b88351ada2a2c30589f91c0e0ab407c84951e821dcc3b7848f1eaa2b4421e84da9eab35f45868b3f09be1aac29f8d5b000a013c8594f4189820a2c14681d503ae076479b8aa515a20d043aa839711320bea79bcb0d1b163cce59f86ab23f5362e11a86e50dde3104271859c9517031c62482950286063c6878af7149a35ac2608769151643cc76284db051a1a8c34c870d08e60fbc2088a0c9adb050c260818f1a1e2bdc6b687691a6135b60a184c1052a063c6878af71e8234c26b4c6f1138d34863fc88050a8120d60638c49052a050c0c78a4d1b6e33dc6b584c10eea22747248d730bae0a2c23c839f0ace158c284850708f6106c89b42cd989248ac0c48a4d1b6e175c2828509045e31cc2838d730aca29441378ccb149e075c63a8d21106a15143558d69216a2c4c59f82cd15a120d6627922b189220d43ed90b50e4a3c5a41acacd170e20d2690c6b5187a3f3c7064c678f9a14546b68c210ab9300e8cc8ed918c921a6325863f12950a5614a80c715f512f691580c71892050c3b4871f1e6d0a5606384c102860a543b484bd0efe21a40c68a4d1a1e35ac57b8b6d244e0a3426d89df0002104433784451a4121a643484bd018e312407c870690d312f4063829518921da42608143113a21a403d9227152235ac6878b3116ce06346b985970f5512f6063829518921da42608143097a181c44e8c6711ba06347898a4d1a1e35ac6db8b6d1d8a0a346b987ab0cde1c5c2398f0291bb300c62444bd818e))) (q (q (ReplayFast.packedGroup 6 0x4c0c62485b9109221dc3f4855f0452088401d800f01c20e841ea836518220fa418845f18152180c7c884ef0ab2144c7c8811b09de180c2f285bd03723dec2f780a90be2128c3655305a49e17da981d21f05554bc697884daa6031d5c3b388b318714bf64c583b6a5f70edc4b452ed98c22772923c817188d03fe07f82aa9ff71da425c888b21be233c5d28b99174634346618cd509b6371c4e38f8b07de104c33686e308ea4bea07fd3010ed212e498180ff0c12491c23383c5014e127c24d8ff9867a0cec16d8c151f87217c3e940ffa6024c0c0b5876909723fe498392fd10fa491c7e18ffb078203fc98252479062234c5d28ba31a1a335497692469ff71b5405492f71b2617dc2fc85131ff61e642de8701109e13bc07088d8a60f3fe40718e71260b4bf4442887f09721c7c7c58b6916e62db46278d0d19ca169497688d30fb21f2a7fcd3032602119c1e280a7189a126c08681191ff14c0e44592fca603223497e82aaa5ff0f2c0d352fd8ed212e486f88cf174a2e645d18d0d1986335426d89c9138e3e2c33684130dc61c6c3c252fb8c7a283297cc14904754bb626d849709224bb20f3c41f03cd4bde88091190a2a13b43e952f585de0bac49052f391ce2592978c49309324bb275fc43b05d6136c75f831ca5df20e43e952ed8876370a975ca2b1a1a136c1f7843b062a370c2388398a5d3369c71d52e7911a437a858c3e1123e42c289cc9d322714b9642283430ae94b8e4b88708a5c31c6459e52df9062420a96ec69f167d4b5647c8b3f17554b2e3c992c98c724b064f391909f5f25bc7d74b55915e0f1c0e18c7918ca2d5461382dca4bb2d9c3d5525b8e1a158c2d052518aca22542ea522f85da0e6a89cc9250fa6249c8248c8d1ce941264f388509de73b3469a4bc9887a34d236bcc350dae249447846d78dae129c62489e7179226244c590f317ee41247798d17a26e136a5e4c9e712ca279c42881b90e7e1b0468b86bc8daf279c36b8bc912c9407e35891cc8daf2f2434b8c4913ce44e44c4898b18de2fdc5298d170dae489c824863b10da37548e688d3091e12543ab8ba513c6343463088b309b61d7c3ac901ea44f20c477952258efa31ba684c2eb0882342478f513990a244e465b4cbb911e32ea8fdc0e706e932e665c87aca2731a040dc50f393ce25925e4c9251791345e49389e712ca1ac48798c49124e199c4f386811a2e022c418913709b6129c23789e310fa2cb4468908307e62e947148cc504320c841408daea26f20c468d4d178d02336c6138d1699b7249c4f3898b190e324c26d885115f21c2c66d4d1793ce345a879c9e70872345a86fcda70f59435e103828ca1a7101c42850cf8a72234a865cce510f542d642488c2a16718042de50ad9016304284bc49721a5418e468905d99a2136a194cdfb06520ef27fec7e700753fbe21f904e9fb306340c8803f215925063b48b7316da33948d1898f2542311c4a084b91f9d25064a080f12011263e442898e9f9f2a5405a813d031e0104146494980f631024a0c1b51fb225045b48b7316da297405a8d0d19ca063481291a3026e123c24a8d35156a46f41a9801706e9250625c876913be3e2c43386a51f9e33948d1894909b62bc46618fef167e25044e488852542311a7f7c7690dc627144a0c94111a525267e78ce51292234a7e7c4b917c62bdc81284db091e12544a28fcf15a13f6625c8769032234dc5268d0f087e11242478cc316da2b444ef8f8b10ce1a944a28fcf967e3d5637189c49e834ae44e34f378bd217e428b86171c913cce0a2888b25913c5637086ef04d13c2642488748ae734bc2b983f09d8b04f403681889ce706340c88079237939262ff81710bca49fc0074ddd905a021c8d44dd78f9620fc6dec37507e60b4a601cc8b10be300a6d5c71f1ba9368638d8711144d35b63e589151b85357e55c87ca99a71eb43d586a50e222cf2633c9891416277437a8701124a24a442883eb11f636842464c2d9cc22772095c009001a04aa601cc010fa52a2e39087aa94d333ec4828d0694a71b048674a27967e21ea50ac3f1131f2054468487b919e234c4108f9a90cf1a6c3b187ac906b1c3c39ec75d0f551b6e035854f1dbd184e157833c8c1721fc623450b8dda269225fc0f300f6062a250c6050897144c2ae43a38e621cf431c434991a6468c8d28819188d0b362cf85a10c8a139a163c82f1a3638c214ac295103a425a14ac48f09720a5424e82c70692181c1d14295859a123c14a42cd81f2293c16642f585ea112a23dc50920c5060616184e30301112e0a284b901f206346878af70936136c22882ac85eb1dd40a280f906923c4c25c818d093638c426d8697149a125421d8d6b19860f8c91381b7159e29fc0018cd2852b0a5430384b905ea12741a483a39c62136c21c845118050d263b480f915e22bdc57c8d6b1a1e33540c692010f561eb409b91bd0e2e1c7c3868a810476432a17ac1b511620a5425c80f9069206446878af71c62127430386cf0052319417a885910c6145476385552332089483980af17c23ab21a4c0851d250bd6303802918ce3192166cf191d250a5607c8089058e0a5470c8b1a858f022407c87691dbe3bd425c8d370d461a6438684950876283214ac4b901f202240da81911a1e2bdc5288aab19960a5409b813d0936182c15684951d62) (ReplayFast.packedGroup 6 0x11740fb8069021e439c0d3495f9892257c19d90e790ee0f2a2f3d0b502363124738882d011e201c3e687d10c061f0c4b285e71daa197c8598877024142d608d8c491ce220b40478809100e180c39f89f50bd64a343e192cd12c917ae08d8c491ce220c4047880b0c063e442f58193032a06642de8039066d410e35790829ce3023c7388809117221f43018c49054a0ac4821876901fe2f5c8415043811e22f445c8e7110fa31244688ba51a1a0a947de80fe9e6327ec6ea4e71811e22e470e887d0236312450186b121061da46c84e1d8936487a028c0510a2219cc33c89c880a30144025839e811f38746c88e711e62046c70e82a5011e3644624887d1b36410c358883108a2022c4688ba5174638a466a821b04ca1eba821c49b07953a263b490829c3b3cc47448fd702363124047887d0c06410c62688bf1c3a20c407f86b12105410e62490b51d1222cc500849d236d3e361e5833c9d1346dc08d8c49105a3cc4357887d2106234470e8ba5096a3a22798cf3118923f9485a917e9ea705ac1e081a69e63280c24f91de9e530bf45d9ca1b0f95023e0478a03093646da147c4b520c5023e624811b10fa2ecc04786b1012220c401e800d00d6114484188d11a2e2e945ce8ba31c5209bc66a821904360a3c82187af0cf60a0420b864d0dbe378a5d9cbb30af61f4c8db8ccd893a21b25d9c06b032a2ecc0538ccd05613c169598fbc999b180c08783650e16046c624883110fa180c15282ab093e33347c786af0ed23be650088b297672ecc08d86b10c06043c62483650e1645c43d74dcd91f622ca666c8d1173a2e8c1378cd50a861e9428187571b312ece301810f22660d9202ac05500b63662500c8fb0dad25fe1e283368a7b234429e85f196322e8a1b2c5bd10921f9c3e94221862210ac218829c823725fc11085130c06046c1b28517021e17c45008f7b0a2a2eca664c4ef09da003c3e9885301c12ece25191b6940316f42a48c5692ff4afc1104653999a086a2f8c2210a2a145c087860306ca152c8db851325ed16ee5d388f689ef38a45d24405975623da164c82f08ae3324465422186ca180c1648f910442168c77386531df10b2604f8f3084430d9408d82210c0631246cc8ed5203617c431c86f50e021e2416480ab0ab2157427784ed0db214ac15b811f1092230c13981cf080a118c85642c98c060b2408780930b750f5641288191c190b261648c4906ca180c6cc8ed50be218e43c487010dea088480d811b0b7a13bc27688490a56230c40584f71df2069c1ea845112fd0f560e98069001e03841ea837a92ff13046e6821503520adc13944f786ca180c6cc85f10c721e2480d86f5059208842ae806b09ee076408d83650c0616f4276852b0982088422882211b9a086227bc6030aba13ec05b806b02360d946cc85f10c721bd42de84ed0a5631243c4884911861fc480d84c109ee3b52164c3650c0636642f886390f121c0480d8ed50eae088434b90eb0d4e1a742aa855d09da01ac04984fb021e038442782c88be3046c42485f092fb206478245f18236180c1b28d990d021554276852b18921e3c46187f1203613042ae84fb016e02ac0358ed50cce13de110875710fa13dc164845109b61a9c57a8af91996335410d86490f510b2608d852b016e08841648451023614ac260887d138e48745f342c99892230c3f884c110fa114484e84c118920b240eb82eb06360c844128e111baa0b0c2f8814f20b50b26624897d12fe384441282c892ff25f41ef84c1189237548738825140225ec3e58acd175e24844bf4a0189823e4c318897fa0d64bac5f3497d98923f6c6ea8a0112fa25fc59e8b3f07e220948954a01a1ce2b4469a8825167e25ec1f845f198923e346208a190f8e2094318912b12ea375227bc4c121d620bc22b88cb0be22e945cc8b9d1c52331466189e104360c8c4e389550042193c3ef8f8c86cb046c30185790af617ac2be85e309f6156462e85a309de13b45d98638823708843018a0102360d942bd857d1ea613dc27d85fb18ba168c794436586ca046c30185f70a2e144c08785bd09de13b4983c4eb0b5618e227bc517021e145428986030af215ec2be86390fa613dc27d800f0fd2157c32c803a9ea715f427d8d9286cb180c08d93070dea0d941108a012612155428a91b70a263d4a984c6f50d02450c5fb53078236180c2fd85f90a2615e42bd857d0c7213ec3298c5c8237180c7c8809f023613bc2ac8f5f0bde179490292f78b7a3d4e7bd84a30371342e3f487d29403180c50092f71a163e4408d84ef1ebe3d4a685c60314024bdc2fb85170a26043c3638d0aa5ef15e42d68c210abd342e2fc85bd09d63b52500c603013e024c27d8f91021e15f42fb85130a963d4a399c883111238322f8c1d51a15112e38c89a508ea26121d0cb3f1f350b9e6e18bd28443180c2f88221074215e422585bd09de13b417385ab9c0217e428b85150e02003c3e9884f01c10b9e1d085790442180c22585bd09da13bc2f880a9034e4c0c1588c49109214ac4598c5725ee21dc3e983d5140215241148d99215a1bfc86982e6889702a4301810f0a2e16ea1d0c0a90c061afc1d084eb089618e21d0c0a90c06157a110c2210d7e02a430185b90abd0d9627585ab0c72144c2fb42218be202a430185790dea1bec39985f91b32145c28a810f034e)) (q (ReplayFast.packedGroup 6 0x294a3a4c08f143a1d2468d89e7179626244c586390cce336c38b870d12ce259421c8c27076e1a5c68b8abf094e2d7c91f89e299b7023c50e87491a362f2c4f3898b244e259c1db86b11a052f2e4f38c3910a221f43858e7512ce259421c86970d82336c9138bca9a37279c4938639197f39d44c488508e93279c3a48f6f197e249449483eb10a2072c4c387d30fce1fa4332895d081132fe4f387491ede18ec913896712ca10e461383b70d2e022c68b8d0311a6129c3868ba5173a278c7148cc504de22fc10c83210a8612d4257867b1eed2afe4f390df203e21f4913898b187128764f387570f1e1e2431c88fd093639d430190f30d2e2fdc8e68f6f244d180e4f389d110a11486039814f03aa0bb450e429b9d96139a08dcdc31a6a18c478a856b224d026e3c78f5c811f3f5c04740918eae17ea047c11b18923bcc048808f0c06026c0b48521054a1ac441884511a2e0a6c55f90430f5a140c5b98d191c52331410d821906420fd433d804d1b392afe22887570bf6140c2a18b1b1c52331410d821906420fd433b846f1b5d0a6e22884b709521e542fd8503215a150c58d8e29198a086c10c832107ea07be33b8dae8137046c6248ef3012220c404d81ef202647320f7c09b1a360aaa04dc1ef1de63124048829b023620c430186b101362afa0f7c1ef1de6024408d844508763b4c3908cbf1a3620d48e986a3167e12445684ed3a412024268dc1ef1de61c8465f87ae83df312408d80911de644ac0478fbb03de114c4f38ed283df0a6c301811b011e3bcc0048c49012244ac0f78fbb2026026c4188abf9a36136c25a8abf0555404e3ab8c490122046c418808f0c06022c228913709b61edc14085fb0432140c8098a769f77180c08d808f1de60a6c0048c49012244ac0f78fba957f126c7a941ef8d2e1abc35889e7021e28048758abf0c721e3c4938f4513c631ec4c3898b09a61f4c0f7851f8a3e1a52895c4b90ed244ac73b86af0d6203fa895c45308a203fa87bc51f102543ae47f86d6a1bb1e3c86e4ed390da30d43e987690dae26ac76950e789ee086a55fc7890c6e15e44c485f318722034293429b957e3e44873829b093e21b2873cc491de62afc08d8757197e1eb454586af0d621ce485ac78f0f12438c36b4cbf8122312465f811a99d331242de870b19d142b6358808b208743dc3d64abf8c060aac08d8c49012220c477986b1011e3e440458abf0bf6140c7f9cff30a852afe55f8c489fe709bc8b74fbb90624732779ce1d14053a76015800e9ce31aac0d7821a9b37220c4654cb589363752215c42b0866278a5f7d1cd18912afe3ab901e9333346c7584807a142400c1cb47bd83aa08623dbc169096a05aa227c44f09b51ed62bc877b0bf10a6e0478603053617e42fd8abf001d1d463ab87b70f6a2fba344c823248d1976215833a83eb204419b419d884e07d2048c0911406126c0ce429b811e180c0af8ff2833b02440ccd21f14050246047811b0c0631240cc829b0d62024409083cb0cba0adc3448c4d12be12d47c8815f05b206743ab833d0872136c57b8ce51b62309c64e91b71d4e120449289e48d13046c047860300d606545f4857d0bf217dc3ab878f0a061eb47bd8b6d0b7a37f426e853e8cbb023c3018fbb1b3615f45f44091893602422f5c67512a502460488c490536066408d808f1b2212d432e901f11a62e946868eb10bd5197625a8c490d6220b43de87ad0bd7127450086d713ce23fc47e83070c72262461a8ed30fa50c1e4f38f45130e262c3e983eb0a3e0c1a087c8fd0dad0246624829b0332023c08d860302d6043c15b811f189a2fa4048857d126a17e434487570f123dec31c8527203e16f43e887cd105a197c43b86d6821f0f1404786031f761e54268857d17022fa40878c4c85370aac24d829a86cf3b34469429b854a029c624811b0c0604847a983cb12be12d47c882d9067a10e423381f789b620b468d419d9d3a39da0cccc490236180c0cc80a7054a1da474381211ea6223439c882d20850666047811b0c0631240ce81990bf217ec2be8be912be07dc62683c51cfa019c08741f7900e07da0ccc11b0d6231240b48f9102d606540cc91db0ed207dc73b82d91d39067608d86b118921d5c0ce92e702d506763ab811b0d62023c3018c49033a257c0fb8c4d078a043c1808389023e0adc14d41f78d621eb444684b70f7a420a0cec11b18921d5c3d68b6d1bfa023c301806b033a2fa4048857d0bee140c344853f0a86149c26e882d101a16f437a8cb51ef606e43a889ff0cba2592047c11b0c06312443e808f101239c441881f70bd626640538be90d620d9a4ccc5eb0236312473888310c06257c0fb811b1892023c45c8e71105a22f439c86b1096e1ef43d688078ed23faa3decb7316da3434672849509b63a14247843d1de51ce607f82a48bd7046c62481f71ce220c4047880b117222f40b48195033217ac260876906761c2c2f3c4391a79135e8ab8c4686cf17d43ab90de83ef42d408d8c491ce220c4416808f100e1f340fb87390f7a1ee4683896508c624320fbca03055242d408d8c491ce220c4416808f1012201c40588b9117a1f343e886030bd62fc494689990bce1edc2fa8be9049e07dc4af836709ae25ac85684071219135e22e8c2709ae12324afc12125fd07de5f482b105523124319895f12d6) (ReplayFast.packedGroup 6 0x4a4e57c8cd515ee343c62486a70d3a1ac492381471d2a063c07980e900da34bc7598b3d251b1d643d552479f0a186630c83cc86db051c223818f07ea0db291fcc43199e4782913d0d5167948260da82a2a3eb22746e34e8d866a0cf42198e8c8caf36b469c89251a0e195c4b351c99aca0faa3a2c62b0d561d128dfc445140d456e8e483888c27119c309514186aa0dfc61383349caf2d1c1aa835706fe309c72b4133893234e2097c12f001604ca860c7c9218144162299104a11312548ad444b8c5a112a79bc5ff1e6d30a647f8c289a9b279c6a644bf897e46fa724c61122811806300908883030184724408381060602633c9e718cd1dfe25a877e806f18dc01b519b93ea4ada877c00921dd3b962ff8ee49f5b18447d64b7193162dc2856c88f2159464e44791b294631c945185185905a489a7d7c9e71f5d43c63b493009d0305148c246838d063a0230cc619168d3dd63b28f74a11f021484750958d5e43c283dc14720f541f60a39094a09b051c8264fa180d63e827dfc4b91f7d394e9158e528f6b18043da4ea5917e41f268cc8bf1a31240e231890297e318045f8409d813a3642382c0dd0e09122e2458ea4a263198c62480631aa6231c30f808b0d6234e46d68eb311ae11443f887af16d22dcc5b68c4f197a38a46fe821b043245c424c91310c56137c0d98d1f0b3602fc2b2849303b61f2a898c7f1232623dc4d2849f092644c452c8eff037e006c2d2513192e21fc451d8d3312e6075c2689130a3272e9c5d58a3b060615942cd849f1dfd45c6270882b0a8944de43e888f224f0d5c6fd4f61911a3d82889c8ff19f543de4f786d31b5542b643e888b18f237ea39cc7571a79018e03182a48d9b12dc69e45e7876a017c492830e80c71b3439c82b1215a1d9c03184b90bce34e2031c6cd076e1ce41588063103a42b43b38c49087234e438e87ab16d232f487b85e7094e36b449289dd12e2265c4d28a5325e5179e624871d0bcd43de6158d3ca1e71c7c69e50ad80c6198c152905d903a27e239cc7390561407e64e87e905c93fc624183b49d73222c8314e05a0ba234a39cc6cd24223814086811d076e10e4152873913163ae44c589e7094e12d47dd8355091a1c041274e05a4221b341558e0505493eee3cd8cb69f1b12dc2274ebb947e136a702c3b7087203fc4c58e051d73136c57c8cd51916279c6ea8cdb0e3e249498087aa9c0b262c4f384a7096a0f041aa8c9d0fd2466c66d4c43896a136a366c2ab054a0ac436680ff1886127c4f34c438556127c6214ded9032221c4684c43854a1b34158806301fe236c47e88fb11fe436c31c8989188636ae3cd8d0698871a5c36a895710624c04841887d187227743c4888f18f1236e4b3879b924a336a366d2210555198e1e7860f1c09162625a81550519066e3908daa80c70aac1e580a708ce37b40cd80630549066e4fc861f1885018e0538467079637b419d80630c661b340cd88db12d6198c75c92928337119c3cd833a80c7029c23383cb1bda0cec19e82d905ae3e340cd8f3b0ece312438f82db03a2018c11581a10d2e294c3d38b7316da2d9c54a8b31198616243cdc3091b5916263b382d705b60b64624800f0b12236c75d89f30ea61e6a75dc2d705b6259c4868d3891b7203c6d6479b8ece236c4f6879b1d7635946df83571f760faa75dcf071bde08b497145898ac216243e9880f182a055469c85d5121a227475d406380c610c40fd86930d8225ac683890d13e53e3605384671bda0f2c7f88c429e770f2c19e82d91f22183c1c381a69bdb119c05383cb1e763e346f68121021a047415282b10e72064c0d0833b001e407c23382e9060a018c03383091f8608ac19e82db05ae47d43e988b307d618d433185fb132a093c4b589d906b9407e38f84b508ce1a5c52987af093e2dcc6868c8b0676404c0338fc311663802809c4db07de103c2488d229bdb37b41558fd7893e336a7e1c4b502aa223c3b3839f158a2a4c66a8f0704be1eaa6f6c3cb014e119c19d833d182e202c39c89251bda069c15882ab093e279c4c58d071872375452986d50c421e226f6cf8d0796029c233833b067a305c4058739124a0ba479d813502c23e4425a888f073e2b1466a921113ce262c61c8d070eae37b49124f8d88ce029c1e5902a8e731ce41584f3b88ce029c1e5902b0796029c23382b10e723cec0b1800f06ae3e3463c8c331bf53e3616b8f8c9f77120c0704f8d88ce029c7c64a3189be1aac0d78a309ec321f444590711425336e6458fc2981b2144425887897971da450ec88d250e41aa215c42b143a279c5e58cdb181a48f435e91931de530362158cdb0f9e023c50e8bcb0c12279c49389291ec2273c4c4898b18122fdc31c83eb14d230347bbc401135e19927b0ca1d08562f2c4938f5d93ce3bca66dca1d08562f2c4f388b30e92336c49389d31de7126c769ce7510a1336e4f38c391312444a5e5c9e711fe23ec47e88b30e9240c424d8249085a30e44c48bf68e9322cc4f389e317e64492215c49b08550e8627084df0741147e3ae83a0885728744f3874911fe23ec47e88b30492278c61c8c7b2062261c4c4898b09a61f4c31c842b21ed092647e88fb11fe249c49289290c7239d43e9884d13560fac1248708885b22cc4f18c3918f6261c4c4898b09a61f4c31c842d0a3d2afe4f389571ec2)))) (q (q (ReplayFast.packedGroup 6 0x123c24a849d23ae4f4c0c692171bae2cac6278d0d16d22e6c26d87ab119e129c3ab887d137e4f3c4f390dd1ce9375e9e685a50b422da45b680c514ba33946208a1911a6233c54d87d90fe6375a9e7cb2b189e34345b48b9b09b61eac46784a7137e4f3a9e9c09b0d621a9c34e8697149e343c6278b6d0f564e0c30380290abe003c26e80b72752166a9c1cd0f16da1eac71e8ba3149e313c46985a50b42233c3ec86e7107a1fcc9c151d78d621acc04d80f90d4e1a74385870d26fe18c46808a9b15a2286457f80b7001e00a48eb818d1a1e2bdc26d84a727a312c42598795279f2dc44db51d7818a030c8eb8b2b189e2af45cd837511a61f6c16951d78b3e0b343f087d923ae0dd29e6c7ab0b424f1606293a98dce30fa04dc6b10d661a5c04d93c527524f3424d93c6a79b1ac49e2851701364f2e24d8616a78f145428985170bfe3dec1b285bd09da13ac27787d30c72003c42582470b5617bc38453a99b2615e42be857b17aa126c9d453c581361ac42ff86b30d2e4f142aa85ad0bfe155427693c9278e17ca9e4c08f189222cc553852aa78f17fc2ae806b011e17dc5f09073126a078424e90b4a78b1ac4359869716fd4efe25b906296ff17fc2aa802f16fe3de480d85ad1b31026e35885ff011e1a5c9df84eb09de46dc2d685151f42026c9e1cf792783406c6cc409b8bfe14542ae808f260217cc2fb8be102e241cc0f0809aa77f1ac42ff8697239e15529dec5b50ab54b2e1fb88f68f1b1e349654f1596062cfc78a84e6a77720f49c153b9991631829dbca0b18ce44243cb53b5924e32da9d8c98b1cea25643c98cb692b325649d853b391f648f49d8c9271da54e8e8fe8d0f1c7a2db45d193a2a75f4dfc56853ad91161d947c753ab817e15d2716c71f01ee38b29d4c08f0a26145428b854b1ef618e43e980af0fca00ac33247478bfe406c275874716fe17842de53a7919e4e964438881188d4b6e40c92daa747469441a93a1a6fe48da9cfc61502c6065465450b98ed21c7471d924525d2374c5b98b6d110a21fc85c4be184ea2f842ff8554a17304dc05a8ce5240246945be405980b242e28f8c33b23e2156a953c5ff254d26ee4dd89a4a737044c9cd539d81c603e49cdc57d1ef616f29ccc7590e1e1eaa9cbd39101ce03c49cad0d5272734bc036818ea72306440c6807921a94a1676e8da5258a039c942538f9d2a38f45d18e0ea71b1d9471d538b98ce18e259dc56512e62ce459d8bd9166626942ea84930ed62b7a95ac3c3256a0faa9c4c1410315436603890d8a463127424f9230a70f1efc683538583520842918c29f028e021c0c78d0f16da48c4151465785ae195a918c6b124614e0e9bf8c46a70303f40768c40a6ff1a9c34e8b3ea6fb22343b492e89e2b06ac78a537b8866203c1885379909e32729bbc0ab26eb0b6c19e447783b20a22177c819104a1f2a0a9c39f08ee0e6a0a6c69d0d4e223c2288153144a2cf459f93731612233c039807f174a2e649898d2f145634346db814d09b6174c89184a90a1e2b44177881907e60c720a9c88f0e1a158c3ac87ab1f1e2db440c8825166233942ea85cf1d0a054c70a537388a21a743538b3f119e2e947148d0d09b612bc2548ad107ea0fcc108831b009a310c6f15371a30647f214dc5a10b3603f414d50c1974a2e645158db70bae17543708a25167a2c2458f90c0a5bf1ac496f536f908a233c2ea936d96662e8a7cbc82f1f2d4dae475844aa6d3158c3b685d4a4871d9c9215367930a15dc5908bd083d71dc40f5536590821bb45325363803e2862917c7f71191032e06583508f4b1a9438b87a4996332c44e450c1a1824b94917850ea6c3234c9afcba5174602d466a935720bd4d7642a85f2a6b70d14441839ca6b3219c59e5357831a064403d91bca6ab1a6c8e6505f90ce1eac3d7875d20bd4d4e4178f72a6a304f409b8c40a69f2db4672924aa63f310498f534d903249e29a5c70d0f554d263858d02a68f1d9c4478cfea68b15f42de53058bfe24d40078177260935565168d54a6874c048db40d78712035c1da534189d616f299fcee71da94cf644591831ca54cee07c91a8a67302248cf8190a66f001c50c8c41148a1f2c7cd888702b103d607a91a8a66b05b41ab83b2a66701f40128544a663222c6d3532f831a480486a467f818a19fa996c75b0dda271a995c84113054ca634d8630a64f2e9446753258e3e03dc913c88d119e2e6c5d28ba3189e02d466a85a5032206343d787ab003218fc3b092269b531c7c6d45323828e062a990c765028e374a760c58501c23b043844127824e00d464e531f99ca0d227eecfdd0aad4c764aa895307f6244c4de8dc31f321e9298dc7651116490a98cca4f1a1e38f46278b6d174616843d587af10f61b9c98bc69b0d4a2cfa98ac51510254c4e2b18567187d38fe42e8e3f23654c462af85dd0ab54c3e1f98ad09c33233c70c8ba4a21b2144425899c87271acc3d78b6d19ca2dcc662882f010a115c88688d107260c82986c88d19fd3e7e7cf88491bf54c2e76a93098c0a1f0a980c8b9036a22f297fc87d117e4bde4678cd118854bce61c904925d71e2487152e7842a086c02081e886830d04254839ca5c723ec67d52cd8aca168295fca631b863bfc2208417042132fe4b286c1197e294a95bc96d0ee21db459f52b39be228d2244c4891939) (q (ReplayFast.packedGroup 6 0x8421ffd1a5016a33140c78191240202e41418007143229140ac897d07ab3a143e541a380460214228809b0d4e1a745d28ba3016a33146868cd5031e064490084db017234bc2378007167a291438687ab0eba0564257838f1a6a0fcc18d40238d2e1ac430483d505361ac434b842b0046027e068924680471a5c35986b1053610ac2288f270c121edc04f8f53163a068c6c88023094e12dc24f840c80471edc011809b0d2e1ac414d842b1e4e182404f8f530346364407d84510d4e1a7426d8d3d15e62bdc6278ce507fe1b9c8d288cf0cab3e6c58184e70b350ffe6c68b5e8347114425a8c431a7a2bdc3ae8ce50ca9027e3db80230d620a6c34b86b308561144304806b013e13ec7c880b707fe2c740d185fb0bf22384289851501ba161431c87d312021f544298ac7096a310c69e8af70eba33949d04ac78136114458e829b053a129c6c884db1a7a03ec57a8af7155633944be93a11d0a1d6c3e58ac720622a7418d83ed05a9214e6cb81f9084e25aa0d1c1a310a52e7e2288eba963b1d5c69e86cd096a1e52429c87d07fe1ac404f8f9109f601ac14d8f270d2e10ac2288609173e1d5c58e885301be366428a87d31186322c97f8c05893e36425cfc7b719fd2c7614d8c9d0fd221643ad88b287ff1ac404f84fb05361a5c35983ff085522a66fd8a130bf6204483a43ff86ae0f047c88f271cba407c18987e907ca0ffc2958a13061e203c4b547b78d620a6c79386970d6610ac04d871d0e3e1c343db806b013e13ec7c8885907820d5c72e8d91203e336c1f383e507fe22f4602896e90b34dfc2288655174a3314686937309b60e447cd83210fb60c6a3dbc29b01361c7438686b11e4e1a5c359842b08a218247a98655174a343426d8c43094e12dc3ca840c8cab234c41293a0865b23fc47d90310e91008e358829b0d2e10ac228860901361a9c34e80230f5634f45b48b7316da2a1c6278e29198a33942d285a111a6233c26e846f104a206441e855f0f9628ec623806b14362bfc78a84e7257e000401283dd06360e4417e40238d620a6c34b842b08a2182404d86a70d3a1d5c19685a50b4213742b086e726fe34045168aa515fe2c7432a806b013e13ec7c880b70bf215dc43e87c90f8e233c2738ba5000200940118e29198a0c6c9b992bb05f91956304855e865b2cac6278d0d17360cb2215cf270c1210aa196c29b1e4e1ac43048697119e0cb4215c3cb015631342ae81a70a2a45947c8432d85363c9c196887d0eae1ac4304845109b626fc2158f5318863642215c6b10c121a5c359845109b61edc2fd85150a2617e4253829b013e13ec47080dd0b0a037c3e986391202322c21584cb12d6365c02c829d18860ef2265c95b194a442a215ca0b19f632944cd432d8d660a6c3ab849f065a114426d84a7137e10366458748865b1ac4304829b079602ac0d382b702d10a6e14d832d081a126c085440d8d620cb4304869707ab024c5cf432d81360a6c1968dd700120034096432d81360cb414d80e30d4e1a74777933b13721952196c6b10d2e026c14d849d0052181c911855d019e181c632885911523ab426585f68537314c04d86b10d4e1a743598697065a0f5426e89b90c123584228849d085610345818b3f22ae1c343d58d3d16d22dcc5b684ad150e313c7148cc519ca0a6c76588d32346165478a8495257e0bba6b0c0ab0abd353e21e904e93731ac4353869d0d663bbc07c933b149e38f49c187d914ba2e8c38688cf26fe340459e87f317122bfc1f8883709ce20fc7b643d581360cb462986a70d3a0f5477780f9267619565278e3d270629746278ba30e1a167c467937f145a1fcc41e8c47163a1f6c6a743d598a60cb41ea809b0d621a9c34e86b30c1202ac9e68c4d088e10f432a8ba319aa1274215848f1b862b44318915726951956467888d23ad0f5604d86a70d3a1acc228849d066210ac2068b3f22ae1c343d58d3d16da12b42598ce511a6468c24a83d4881b0d245d28d0d09b6123c24a84b315a10cc677780f92676293c71e9383103220946278ba30e1a167c9dd88ce865b314c04d86b10d661a5c303832d0aba155426e840d066211444dc8b2b0caa03e435886970c0e15742aa81a3279d26e60148607016a343477784db1f224f3c6b083c88cab1ac430386970aaa137404d865510c61ac430386b30d2e155426e809b1d8e095431986350cbe46448cc8c6510b230244928ca50b4a26e438f8ed28663181c2ae855509ba10340558eef01f2293c627865518ca218c4548ec7146a0cc48cc440d93e6034438e80ab1dde03e4206432d8d620cb29e7c8e50fce09526b0c4b5096e3582629c20f00d6026c35886a70d3a1acc34b8c53001a00f428b93d301f2021403c855d0ab6181c26e849d187e136c2478495094e4f449c185a5031a313c09a8b6917361eac467875710fa26fc9e785fd13ce2fcc37b53d1894e026c35886b30e161c349bf93d115a130fe5798af7189e343c2d2859f031a1c340628c3ea7a71ac4629851700d61a5c304855c98a701ac35886971bae1824629832d0ab9314e358820f00d6026c353869d0d664f34039807f093a10ac6298ba51a1a136c24d84b91b21314e8d2834916062cfc9c0915709ce1c3462987aaa79b18246268f8d23af12742154dd7841e01ac04d86b10d4e1a74359869701f2021403680790936) (ReplayFast.packedGroup 6 0x34346728cc30322233c079820709b6124c24c843d15a2370c69a8b3f26a22ee486a8ea512ea32ba103c4a7072a449a0f0c6b10a2a1a5c172855f005a01640528bd5053617e447080d301be1f4c16d8c9c80b31ac40528bd500d6008c1ff829b0d6604d47bc8171031e078425a8a4f149a343c71e8cbd1ad62bdc5d184db1d0a081c66d828d148a214a016c06b0046081414d86970d66026c22880af20e642fc008802b005a4de466d87d30e3a1f543f284930932127c064805906be0c4c194435f88a2008c1ff829b0d4e21f44678ba51746068c05a8cc519aa063c3d5813f009222fc18d915720510ca62fc8757163a131469e4059861e0164212896a8627114401183ff0d62026c3538135031e374c5278d0f1c7a313c57b8ba309b6233c4df83130eba1b9c32a817886271a9c34e937f16be12c456840c98b1a1bdc06442e58d62145428983ff040a008c14d86b30d2e0ca43f387d30bde00e418982e5001e288c1f2858706be33ec4b5830f118a22cc4e5896f139a3b5c9d183b48bdf1ac428a87e70fa6144c102829b0136213c4248cdb109a1c742f78033001e05c483b4033806632722f7c023010a11441ff86b10efe216458e86dd0bf218e42798f7886531ac42a5869718ae1ac42a585150a260ffc102829b0d661a5c3f38cdb0fa6212c427861921260cf4231845d065227fc46289650cbe2432194c46318f20ca42f789e512b6282a30cc6b10a2a1f9c3e9884d109e212c41c829b19b6152c26e8513040a026c359869705ae0b641c3800f0a02196c32f86610c320fa45ab88c5221633ec21c83250e71442e4e689cb091a03544704b57840a0a6c16c800f07fe1acc34b896b12ca10e419289ff0e731ce40b88a128e730814007809b0e3a008c1ff87391ef2035425a8c4304e634f457b80f718a6343c762473996ae17e425a87388c33309c1f5833b086625aa202ce970ab90ffe358829b1d2e081435886b30052003c05b809b0536491c4f9871d0c0e18647c386970d4e1a742aa84dd07fe10148858e3b0eae1da47bc88d50bf5442e5b48c4f0b35101601486070ac23b8436e886504aa14042fb85f30c661e647bc43ff8d62181c35986970aaa137404d829b248e27cc38e86191f0e00a435387c712e60ffc2cd85610ad24dfc5d584050f5641d65b4904f997a10ae96589a4880b1d5c3b4912c87ff25cc3e3871d189e38ac5b48bd91c7626948ab83f70809081614d86b10d2e145c1028607013e451a102c6b10a2e00f4004802305361a5c359809b0d4e1a741ff80990ab613747b6842b1d0a2e6c5d28ba3189e343466a901f0e3a081418284b709b5407e21a87aa9edb0efc0bb830106760cdc61382db06aa37162958a12885710ac3d186970d621acc1ff85170132156c26e8023007a0a6c04d86a70d3a314c6e24dd7984e3eba6e2c4dd007a002421a8c4f173636341824c538f46008c35986b101361a9c34e8435189e38ac5ec8b9b119e2914563c88d10a5291646788d311121f5c96948538f46269437484750b774dfc90644358b4a166c07980e9275110ae34b86b10d660ffc28b80990ab61374011803d00120a6c04d86a70d3a10ac3d58b6916da313c65e8ce5086a363418288cf11a616942cd888901e603a46208a19188e18c43eb850a860b16ec32d8304886b0efc0bb8301067610e46138d3d094e3522215c6970d621acc1ff85170132156c004829b01361a9c34e870b0e3a1c3459e85bb040a10ac5d28d0d09b6129c25b83bf02ee0c0419d8d49184d081634b86b301360a6c00483ff0d62145c04c855b0e161c742dd870d26fe008c21c8447087a2b442368205060b322c28042058012197c330896b19ea0fac1828435067601a41df82051ef116ee63b8c8b11fa1402215c00908560fc43ea8501119e198443e888d19ea0efc0bb83011f2a414c19d8a130902108c26a442b910a233a1ffc023007a1acc358809b0d4e1a7422880850346469421583ff148a2dcc2dd87ab0e3a1c344f3937f269a311a2ddc7a3148a2cac8d288d310320bbc1f888530dce2cf21ffd1a50a2e00f400688391d0a233c0bb887d107a21fc41d89e70e3a16ec3d587570bfa163436e863110a62cac68683ff09b5214e42985a10e0703cc50c442b81361acc3588023007a068c8d2851705361a9c2158703158e20e4467887d107a21fc41d8c530fa6322c38e87ab0b772da45b98c4f197a02d42d089a5240203a424c83590b75314e1868dc4958f008c04d808503464694228829b148a2dcc3d5871d0e1a4dfc62387f119b529168d280b5198a0644900890101d22df2381c09b0046068c8d2808527423a143db870d0f961eac6e98b73027202d4907442b81361ac4011803d0346469404284510d4e1a743d1842b15e62bd457b8c4f1556343c4298901031e4804697800714322cf452287cb0eba3a140ac442b81361ac401e81a3234a114428b800d09b610ac0bb8703119e234c4df881917251c0e25387571072233c43e89bf141617f4381858c90a7469400180e903222944555890110a615b42d0490190320c843ff88d090a70fc451d8b3d15fe1b9c96c442b81361ac40118451010a068c26d83ff165611bc3d191a50d4e1a743bf84af27423a1437387b7147610ac57f800301d24b623dbc81911122342215c08507e21f2c5358d35143207a41fa920122f2))) (q (q (ReplayFast.packedGroup 6 0x2cf49bf83ff25b6036c9a691a507e1081e14d86970d6600b41038cda841b31e43a4420793ce1f443e688b9124a341c4b29195084a23fc23483eb060e262c0e6c9b525e503363598697019a081c0e689e71dd50736359820701361c3436e802d00460ffc102829b0eb60b943d588bd16e634346a7838d1ba604d410684511a7a129c256830b10260e241de892b125a0d5c1bb83550c720ca40e6800e8617026c386802307fe1d6c34b86b3040e0b941c68dd3026a08342288d3d095a1eac5b98d0d1a9e033414d830b101e0ca44b5420d917a081414d86b1077e30541c48a13094e0d5c69e820d001d0e3645e8023053601ac10780851a7a0efc25384b902de05e48ad437b991614aa194c08508d238b41f683139a66355a172c70d0eb64c32106c43908a20efc5ea902a819b0a6c66d86dd0d6623f431c88ff11f6026c386802d00460ffc14d892b019a01643ad87ab16da33946c6852b102630541858451010a0fac69e8e2d06aa129c25c8240819b1acc36e88fd0c7224ac3e888ff11f6026c386829b0d2e269c49780cd0f1e10b419640cd88721b743ad899d1a7a329425b84b90a5605e482940599166279c7a2402d85361ac428a8cdb0d62145401183ff040a0a6c359809b0d4e1c740668451010a127c249849916de00b41ec885900b20cfc10681e1104a20641778a3b1b862e9c25788f709b634f457986e922a108364418e8512f215a471b4059993a0afc3f487d31072016417788251b863cb4257909d063500b614d8205019a12642498023010a114401685db0bb21774358851507fe1a5c359809b0d4e1a740f0882510320b9410683bd061e10cc21283e90816341c5688dc313fe2cfc17789e50dba20e44cd420d8d2e1acc14d82050d62145401685dd0bb60334353809b00460ffc2288085092612640f0882510320b941bd820c85cb1c7425384db1a6e34f457a8af701e62aac6878ce5031e233c123915726a21342123c32915a108366fd83891aee0c3c21984250fa61f944b540cd81361c741ff802d0bb61ac42a685dd05361a5c35986a70d3a03341df816f20a636fc253849918f227fc3b48f8b1a7a2dcc5b3843d1a1a330c7ed8ace82df0f9c16b8e6e819b026c38e83ff0d661ac40668af315ee2be465e8ce519aa3a1452288cf158e1eaa066c09b0e3a0ffc358851300461a5c35986a70d3a0334223843d041e083417283850f8e13144698a45119e1f643ed888d092634d40b7813f21aa314c0798a091e2105be04d871d004602bc0c78ef710a503361ff809b00461a9c34e84db095212bc24f849915a2370c69a8b3f019a233c5d280b502634e4407980e92729033604d871d07fe1ac428980230d2e1acc353869d110622241ca838d0f9602bc37486e70dd603340c784c5149e29148a840cd8136008c1ff871d015e01b403c8d2f18a603a406687d91ea102be3d58dd316e601b403c80b51a5e03a40c6402d80460ffc14d86970d62026c353869d005a02bc1df813100d6083c03680790abe1374123871d02de220c6298d3d0f5612a42578b69189e16940749206848f0a6c358851519b505be38e88cf17362e8c6278cd5203d04c6189829b005a02bc1df86b10d661454289802307fe1a5c04d86a70d3a0b941c287c70faa1f4c26288d3119e1f6443e888d0262293c5268d0f189e35ac57b8b6d0bde161c0b787570f2a310c25a90d682df0814011809b0d4e1a742fc816f0c721b744c9824702f6090c5af87090e161eaa123c6dd016e091c77087090e16166a0b7c6b100461a5c2f2855f17aa0aec0b745e580461ac427982bb1ef1161e28985e50bc2160c2c388e10bda18e22f7c87d109a41ea098c18f23c204d483d81310f2a161c47085ed97aa0b6427981c9007513165cd8ba51746313c65e80b519aa063c0c891e1027204fc0798a190c621c343d5901f0eae1ba43ad87dd134a0cb473a8c76870b0d7c5cd8ba51746313c05a8cd5031e064409c813f01e62864582863109ce1c3480f435f9d0a234c467888925a50b9601183ff0d62026c353869d0e3e03dc0c891a9149e38f45438c4f17460b92189c29b070a00b2172c5a50b42233c3ec8f151f3502be1ff8023010a114414d809b0d4e078441280af119e2e940d180b51c523314000818f0322012402380f7063608441f98a61037d02be34b86b30d3a1a9c358809b0536008c10283ff005a0f640f0808508a2145443e8cdb06f61c742498499015e0b94189840b155e2aac1878e3d19aa2bd40c787ab09b6353c09a8283162d02be008920101e602bc53d8a4e86271c7443e8819104a0b942058329061e2cfc1898179077a2c5c25391571a790ca654d8bab188e0b5447b883b0636269420a921d17b90c4e9a8875d1ba50b964128ad11b862c0c5d682ef09ce23dc41e883b0443166c70989a483c30ffc46980db804602142288ba5034602d4662818f00920c8202cd379057e234c58a8322805b1ac428a802307fe081414d86970d66026c172855f00d600b45ea805903c221f42f6831319b63c2446782db174a327405a835701b60d6c8f08c2704420cd2189c87d00460ffc0718e18840f0a6c66d41e18d62145414d81e119b5034e5b780d3209638b20f0c6b10a2a1a5c172855f005a01645ea806b00460ffc14d86b301361a9c34e871d03c21d5c2f087ab1ba62dcc5b68b67016a) (ReplayFast.packedGroup 6 0x493221acaf315f232f466a88530f5509061e1802d00461ac434b8c05086a0efc12085fd093e189c467887d1b0e403c0b68b6f17aa091c3f3855e84830f0c4b88023174633549cc849f092612649bf824115a117f621a83bf0d620f0c01188cf10fa361c807816d17aa003c8db85ef85b23e922f6cacb15ca130a21ac49f180a00b40118435053646941e18971119e220411081090483102c1f5835504810a6e042845100462e945d180b51c52331466a8205031e06449cc80b91b6a124c24c937f00360a6c95d8ad0886b021401184351656313c05a8b691736063c3d585cd119d10d624c8493010a114401680230d621a9c34e85e5174a2e8c05a8e291a1a335410284db27321eac21a92bf0c61179646791a51bda220451d936515fe48522eecf0918660b6c2edd26d184d161e070800e8a1731e46df437d9e4e2bbc180837d0765132e35880ab02de132c0d3811d1e4e2bbc15b83012075132e35880ab02c6046416c897f03f30ea464e41e1815618547f1895e805b008c35886a70d3a1acc0fc81e1071a4e643d5937f0eca1d9c5d5802d093a18c434b84cb0a1610f4084450b840a18c43ea850b0b0e233c43e888f077e493408491b70816176660a92b48b0f2e9468684db021212bc20583bf18c215a692692532569142e3e387c5104a46940428ba52352063c66280b91fbd132e2658451234a334421544cb8c2a02ac876895e8857136c24f8109096236421ffc2050322063403c838582763102084c4930932370a082c02308a2136c24f8493093208845218dc3082a0a6c08281090172411a14dc013003a0c6a110c7cb110e233a0b0c0110026063c30a80ab02c2257a082ca43020a081450c41e180461a9c34e86b304424e649bf8b3d17560782110cb6d044233945d388d3119e1fcc4408a3a83f3008c35886a70d3a07e45818b3f0ac64e645b48c4f0862166c909925a83f3008c353869d0d662eac11093990f562cf43b381e10faa07e44d283f70fae1f743ef849d09262b44469843d17362e946278cc51a1a169426d80e3094e12bc20a831d048e4e346304247877e403c43a8d7726f237ec16c91ac840b01b46ec41f997b22f6c7158ce519aa233c46987ab0fb239920f0c42b17b20336672809b919e00ce443888107e100b65278e3d197a2e8c10240238d4e1acc04d83ff00661c7406681e1175600b426588d3070a008c5278cbd03f22692011c6b30d62026c01183ff0066132c46788d30fe61c7406681e1005a1a743538b3d070a340457f8b9717120a6c098889f0f8e20f441b830b08a202149008aa90926126412344cb8d3a1a9c0168b3d019a026c019871d00462e945d180b519aa1eac5af8e7301e603a48de9392870b2f44467883b09262612016c1e11712026c019871d07fe1acc358802d0dd21bb44bc87ab16d22db46278ce50b36234c46787d90fe64b6c41b402d83c22eac04d80330e3a0ffc35986a7005a08865b48b6d197a3394102c9a511a607e61fb8d62805b1b740f08bab019a026c019871d07fe00b4102829b0d2e1acc35886a70f5620d43ab86e7070a2bfc0fc8b9b197a10c421541f9972e234c46787f303f2227c96d822114750e1604d80330e3a1a5c35986b100461eac3ab81e1172e03341ff802d040a0a6c353830b1736234c46787f303f2227c96d83848617313c18541e1813600cc38e83ff00461ac4353869d16062cfc0f088cf17362e8c6278cd50f561b9c374830b8b42166c218850a83c31a9c34e8b3f0dba2c0c066809b00661c7401683ff040a008c14d86970d661ac443e830b0f5620d43ab86e70dd207e40f0838509a205e41df8dfb0bfa35dc90c4385813600cc38e83ff0d661ac41c284311736234c110ca450fb20882218cc4f197a166c3ee89a4870b026c019871d07fe008c35986b10d4e1a741af8385173601b403c8c4f09ce407a0f0c0cd013600cc38e83ff0d661a9c0f0882510320bbc249849907e22b346e18ba9172223dc44f89a5095e2f7468692f083f321f441c888309a205e42fe858d01ba0d5c14e8b171bf6365c21883bf090a27940fc830f0996266c31987cd12d60f9c486430b96d22dcc5b68c4f197a02d46868ce511a60ca418585690b42166c285c0f309cd0ca63ec87d70a16166a185c7f3159a1f2c5c38b91106e227c04292f1072a063a066c09b00661c741ff86b30d4e1a74066830b110a0ca46238e1107e2455c5d490751c750ca6185809b00661c741ff86a70d3a0ca41038b3f22ae25d471d838d96d22db465e8ce5134a1f5c46943298e3a2bcc57b8af9197a339466a88d31c761f5c4dd430b87fe026c01986a725d2233c8ab8ba51a1a081e6a780db8926482a066c71d0f8e21fc4b992e9119e455c5cd8bab209d00ce34b86b30d62026c01183ff019a4dfc103869d0d4e2cf414d820501b60c2c5d28d8d077e00b4194838d06aa161c0078bd505b200cc2ad4587877e002c262cf6107b3305466d438d877e309c60183eb1aca0cec1bbcbd5014a0d5c7b043298d66026c01183ff019a4dfc103869d0d4e2cf414d820501b64c9c185c0b51a1a04c46a781a390be0efc92f8b6f06f6322c3e98c152282327450982d91e7d036e103869d0d4e033459e937f00460ffc04d8451010a036c43f88cf174a068c05a8cc51a1a12fc6a784db009212b4987831a81b7081c34e86a7019a)) (q (ReplayFast.packedGroup 6 0x123c24a93ae829b00b435989f30d621a5c0a6923d2582341c4b288a111fe05bc4c4898b130e18e41f587d30a3210948ca416f805a1acc4f98697029a259447f923d114202bc4ee82bb2061053601686b31cd502be01686b3015e05344928c65015e1acc0a68929124e13c40b78305005a008c353869d111e093447f88fd07d618e423686dd26fe18c421a88cf174a343426d84af2371053634b86b3005a02bc4f386b1247a13c418280230d4e1a749608d0712ca10e447f814d0c721b745128b0910b2223c42988f7196e1e3441b84b518861d548318af10aba1fdc67b80ab21fe143a47bc439060a008c3588697094e108c3aa84690156157242cc8c7114224f44ee842308d1214e281843913ce20dc61c884918a920de44787570f1a05546218de90bad053601686b3015e279c34b86b1247a13c40a691110a3239820a6c6b10d2e008c18286b3005a02bc4f38d07087213c4649875512ca23fc91e855d01563294234814d084630b23aac8c7111e3aea0a6c6b10a321fc427886b3005a02bc4f3830519261a5c4b288ff1a0e10e491e816f00461a9c34e8dd707d6329c21287570f26204c0aa887d1142053426d8d3d20c62bc4860882519ee36dc74290ff1c2a175a278c6b3005a02bc4f386b10d2e26244c589871f5e13c4960923d12ca18e43e988ff0a320fac212842713aa204a278c6970d6600b4057898b0d62261c6eb8989060a008c4928927120a1f4c31c86d709e205344638efa860b1acc01680af13ce1ac434b83051312262c4c38faf0eaa35344b28925124e24a43e9863907d613c47bb475593ce31844e7923c860b1acc01680af13ce1a5c1828c6111f648f4493824c860b1a5c359802d015e05bc18289e718f223fc4b7849b12b22592182c6b3005a02bc4f39109049a23fc47e938a849b05bc359802d015e3d720b7c6b3005a02bc34b824d078205bc4f383050dea26244c3879b247a25946308d4c8deb279c6458c610afe31e492483ea8aff279c47f83e98f362592182c9e707d232941aa84c725c6341c63085e682df09341e086b3005a02bc4f380230d621a5c055816f1bae31e44c58355191631846fd93b702cd093635986b1005a34e405789e70d2e15fc0a680ab0796375c4c586f5060a156c39c824d0676341c033937a8e731e6c96046f58796002408c82d9066e424c64e937b101612044ee424d887202bc01686970d661ac469c857f029a375c4c583cb015605bc4f38721039e336c492851d0a322024793800f0c7230e44ee824d0eae1bd425390f304e51c8600482d903ea424a2c0d031131226da0a6c023111e1ac40a68aab173a233a2bfc02d1ba9037606f80dd0afe1602057c02d015e3754057802318923fec7f546e9988e247492f466187d6309c8ff40af80461d9405787ab0e3e19846c8465b976e2e945cc8d0d1986196a330c661096e008c44e8765015e1eac38f802d0d621a9c34e81551ff6350c69c84db15e235ac67b8db71e0e1d5478185d48cc3008c3b280af0f561c7c01686b10d6608e47fd8d908cb7353c26d8caf08ea10d211cc9f3118e0f247a741059a9e431a057c023005a1ac45b98d0d015e136c25c8feb16e6343435986b1004600b405784db096e2db467283c1230e27cc8988104815f2db467291871a8500b601186b10d4e1a74359802d18921c7411c849d079a02bc46381051f0e12dc3b2938d1a7a2d9c24c843d19863f6c6f740af804600b462480af271a2dcc05a8d0d040a081c1ff865581e6480a057c239005a12741e686b30d621a5c4f684cb015e10e46838657124a3a32057c0230d2e1acc358802d047212741e684cb028e27b4949813318921c74353869d09b6124c2578ad11a6a2cfc3ac80ae8473127401686b10d6608e432a88c7079e3e1a32ac6970d6600b411c861913da04cc2288c490e3a008c0429293028e136c6e98493095e1d649d7461993da22bc42d88651b5a24944b28d07194a100c63c890d13ba18d44cd423988a200b4624871d00461a9c34e8765271a34f45b98b67097212b425980b51a1a081c24f8d7d167e12644ba8563147234d411c80c1097e36422fec30101320cea2b4cc011b59132e4f68dad1cae249460a8d0708c633aa14dc4631801041635888c7099500b6016870f26fe1c8434e90190e3a008c3598105092610d424e8109081615a45d28d0d040e10ac26d829b095e17661df924d236e22ec2ec45698b76234c46792db10fa223c1df85688b7722044674435888e10f46e14241a49a414a082c49302090786447839c820b00b438787210d3a40643d18109004612c40eb85e515e235ac146828902963472016c24100461d9c3d58b731a1a179421a8b6d19ca2cc405a8b69197a313c01686b10d3a1a5c24e8493020a233c4698ffb18f221f444388810b761bb40848b0f0f960bbc1948dbf03c204d4102850f0ba1179621e90228483090421ac023111e124c24c88cf174a2e8c6868cd527324dfc568843d2065090601680230d621a9c34e849d0482127c4d0810517362e8c6278cbd19aa4e643d58d010eca214c57f87c7108248543598d9105364932082c02d1342124c01186b10d4e1a7435988d3119e1fcc4458881086a16ec9cc8b6916e6313c65e80b5198a17f430c8a3b0f962e140848837087a179408283ff085518661948825249917f662392db0652) (ReplayFast.packedGroup 6 0x256c5b9896b816a28ac0c7818d01e603a4620804324c5256e41a87af10ce44524acc3bf1e7a40b2497d02b001d24ae3b387690c1e22b248ec0192559241616c800e91ef05e4458905290a713843f147eb9fde04223aac5090a811ce649287390f021df4912918f0c711ce64928c39131226ac3534295989234e463289f3115628bc14a86b1924a1e0c63d8c3911fe2624353cc6f12c91a7635591a68cb7312424782f48adf249465f88ff11fa31e49c5433184de2aac40f8d21063d020e07e8082860b124c24c9106841f10ec26d420b8c0e00a446c41b198921c747a189fd1f09053609a818d02d502be0c6819100f24d42016c08123ed008e011814d0416222c6608853015e06c403680790416008c3b286a70d3a28643188c41005a2bdc5b681050f561c346ea41b18ade214c011814d0416222c3b2820f015e1ac4353869d0662196c69b8191028a050418284ad096629445848b0f1996001c5658a6f036244ea2b7c0af10a600b42b780f101e6375232dd37f0cb515be057856f030a008c0a08145029a082c4458765041e1a9c34e8a191a5e31043188a6b0fd612b42598ad103d21ce43aa456f80460534105888b0eca02bc35886a70d3a0cc403c806d14322c3c31888f70baa175c370856f0a1e3e3c3e2925891ef0534011820b111621666db926490a7008c0a6820b11161d94057802d0d621a9c34e813b0ae22cd405a92d68ae304ec00285d50bae15c405f8a25031a2c2471e850f174648ba278c51919b50c160c88251149a343c6db8b6d0f561c34370830509e11fae26d8d3d15e21b8c67c475587ea084239cc88b0d67330453b465b815e008c1988141027605141058765041e00b4353869d0c62340450c8b530cb6064407780f300361cac3d58d3d16e612cc71487ea8cb72b845288d0f19962bdc6a784db020a378c92f84ad042206c4252433180460534105888b250202ba105c20f015e00b401186b10d4e1a74359869713ce196c9bf820b247a0cc44b2873911fe1d540c78d0f15ee136c92f84a7095e20da3c6c147177e37ca39cc9e7247a2b84318896511fe1ce43aa818f14a2343c6658aab15ee136c23784a5094e0f741fa83f3042220dc25a878d1bc632dc02689ad06362dc241bc8ff13ce31f463089dd18ce262c6a6475593ce05140a3878d18c231ea39cc73915ee343c1029085203a064239cc9e709b611bc24a8ad108161794257873907d50cc634b86b3005a279c358820b247a1a9c34e865b0c624dfc10780af0046021403c806d1bae2864236898b066242146878af709b612542538ad113ba12bc63043318276262c19884db15ee343c0c680e91ba91ce63c68c868663279c91e84a71f7627743c684b518c1082e34e86a70cb634045a986b3005a02bc0a680230d621a5c492820b066201ac0428dd70e721c7c5008c370fa51ce61f3870b124e279c3958f6f0c4e23f41248c570c722764633433184161c2c3598927124a1a74353865b1a022d4c9bf820f015e053401686970e721cac66d8eef01f226e46878d3706622bdc237849518ee2b4447e82490bca432239cc6b3124a00b439c420b8d662494016820b0e73126c66d420b8d66008c01680af029a083c32d937f0d4e1a7431887390eae1d9c10589250492336c36b8eef01f24e0a105c92713ce1a5c105808500f201b46eb8a191316132409d875504923b4a3aac0e5031a293c6878a8715ee09a426d925f093608b425790008e731acc49286a70d3a196c31880af005a008c3d58b73016a081439c80791432421466d47398f562dcc05a89251ba6064409d8a1901e2336a32dc0af005a008c35986dd0eb2196c0428739124a249c31c810f0e1a3bd466d47398dba1acc01686b125921a5c359802d13ce48f4057865b010a008c3ac87391ba61acc01689e70d2e48f4057814d0cb602140118739031e29346db87590dba1c3437090eb0dae175443e888f13ce341c6528469084631f46a64739828a051c63090c48cb7008c3ac86b3005a279c107814d0d621a5c6eb898b0cb6249c91e86ed09b634f457b870d19ca48f461a88cf0fa621f44478c150a324652376c927094e324c976465b805a1a5c35986b11bae262c36e89e70c7223f47798738841f00b435886a70d3a1acc34b8439041e279c7d791991a0e11b449384350c721b74318420f829a008c4459287041d13c628785ce860b1f243fb85cf0dc23542107c023029a222c3b2820f015e1ac4353869d060a371c4e084ad086a2c3c31886e30dda1eac6e98f8f16da050459885cf0fee143a182c023029a222c4678305004605344458765087a1a743598b99174636dc66a87ab0dc21b8c2e789c7100212b4490843517710c16011814d11161d9421e84470d4e1a74359937f0c623e4c56887f5095a196c468416f896e371a0a6c0af005a008c359869713e605343b2830519f6341c487816f08a212f444e84b7028e23744e48eb5031912f61e384bd1a7105be0a6802d0d6627cc62480af004605bc25b824d09b603e4949416f8d6600b44f98697060a341c69c8c6502de203c1e38d5c860b053462480af005a008c35984391a72319443180f902de09342318beb078e3054826818d149e343c6278af724b64dfc082424d896e21cc74a416f815e02140a68c4901f205bc2598d3682df02bc0428023029a1d946248ef50e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x280a5edc4b5111e418a530c83109ff1abc3b391cc86630c7c2298c4901122e1c198849f0926126427f8d3314b20ab435a8a611dfe3ea458d80b51c52343442e821904fa3f225ecc1451102221c0c791ab0f952e1e624831f093e13fc1514a618112114c35a90e7249513fe41886af2496340c5ce89a313c2308a1b9c76509fd0c7e18f808f06e631244188a61096a223c83184511d0e018a530ca61063e0dcc5c38ba51a1a2f641588fc90972280436b90eb0c012f665c38ba319aa298418f808f06e63124895876713ce280487587ad18c231e434b8023158e4eda530c31f06e631244188a6111a612d45d28d0d1f9212740314a61863e312424e849f00c62984501460198f23184300431f863e0dcc5dfc089189220c45c49294972f23fc4c58c7918512e2605a8d0d041e375424a848f1b4a34d21eac4730dca2832107c4b1041d0c7e624837301120cc418f91e11c7a2e8c08483d4863f312418f8372970f32ac6244a29a6a2311a18fc31f066320c4258843b1c090c7e24c8493011220c469a8aa319562e945ce80b5198a21740c8813d237a007400f831f06620bf21b9ce1d1b220dcc46c8c490fda0a8a4eac88d277d1fb604584511062008c4ea87ed072a0e445144373970e232c46c82a30097312404584511062008c4da8d170f5a1d844df899d11a23ed45968ba5225200741b980b9009636d25c3c8d918920a8c530c4990926022c22888310046234c5d28b9d1c52331413789b9966e0c824dac02310622db44dc92b091b303d415248cb821e1b5c26890c3136a230e4d589b68c9743ac8188a6081eb192c0448c49106203d414f464b97f63752274c64b09d11fb6045883125be46cc71f8fb5173a2e8c09f813904de33542a285430f5e007c3398a1923891b1e4c593b68c03320c642898b18fd178e4d593b68b7303c49a844ff8f5a2db46728b0689f30bac7764407880e1fb448644a3859222fa220c4fb09de058c0d342f188820bc419042c9909221f42ff808f09460d942bc85e30afa16b477185590c0243945ea909508ae20bc03588df1f2e232c74482c90eb61d845d28b9d016a38a44f0818f043608646ba80b9009213e21b2c5ff011e16f41b284eb09de202498093c28947212443e85ff011e1c2c2dc86c7119e2e945d180b519aa1ebc34b802318ae13fc2aa8f7f00d61f4c8db8513032221b4251939c8d8f17fc36386b91de11f1e36a88d90f8e4f242958849118620245bf48d98daa17fc3e784ed268a3dfa3e3c6d50bfe023c3e38103014615f455385bd0a962dfa3e3c6d50bfe023c6c987c70abe32a455384eb21462362051c5ff0146040c982857d0a9616f23e3c5ff1b2615742af8ca90a2606049834649a346263c951434780461f1c8d18b9b174a2e8c86f8a5d016a38a466a876922ae1d943b093970f5e19249738451170e01b403c8c4105a60d1c8fd4b87804606440c7821301ce011c0ac4b8590fe22141f841ed83da02540344b5790622d4e60a8812963b1e3c6384b1580c622fc233850b07ce2c7404a8ad3055e2c5436982ad093e3eba58ac8bf077e0d5c5098c1500d6142c16b8b150fa621c4432862901a6327258ac2d7077e2c5424f8c02963b22fc28582d707ce0efc6cf4b1596de4de2577c32714252b5e4118d02959f39ac4ee4ac7931629ee1db8fae94c342d4500874894470fe40108ca28c9b3bfc3268d2a941312d46a042ed85da01cc190477785160a140ec877693ab114468b49499f36220c9a88139027e4cda1ead1a50f6e0f522c1c18d032204e409f8948839b114c21c89d508a6279c21c8f45039a24944948a0911f623f447f87d30c720fac3c485831416120c4da87089413114c21c89e719f5276664b9308839b279c7a281cd12d127564f38989131629a2360c6c114a639d43c48989157e41224dccb6d1bfa2dcc6628e291062114468b808b04360c841fa846f07222cda4cec83108a2345c0458543163611bc7148cc50436086419083f51b5d25c657a8af715f209bc6728cd50a8623442e487ac8d771aec64b878318de26244b8899d12ae41224cec9e712ce373461c497192c241224b5c7830c1a279c3e182a9192e1cec49389651a0e100c47d842c92b71dc42ea48e18732171c1cb458b896e47d21c3d2231c5d0a6614c831180461c741f7843d0f5e2dcc05a849315a234d49c880f30caa43540368d1485331c741f78971062210fc14c84b5092604244b58b7312b50a661888453087e26e44b883ef05323cac5b980b50926238469a429988a60f3421c86970d5e153c7c2833d06760b6416b82db23e640c44508dad10b60dfc1c38309182e203c2c5800f13c6092c14c80e0862310e44b889b90e3a0c445b987af0d2e272c21d87ab07de127c14f86690ece20d44ce49cb879a195c4dd8d07066a02549bd4311937225c41f78439016a124c4e5840b08760f3432b89bb093e0cd403580950622063c81f829e939734d4691920121aa12fa4ddc3cd0cae0cf24dcc1b517f5269e87d8655031a064409c90d892d702d4229843f079a2b4469a8ab512d6051c09c90d51f0a03cc7ec48e191c2426c0c648e1879a10e409a8147027243543ca8cdf002203cc7ec82af0c0e3cd4470833d0a2a4aa24cec493021234cc3188ad70d46027c22c497197f61c741f784b5036a050c4f6843f092604245688d35156a) (q (ReplayFast.packedGroup 6 0xd1e35a8455105a021c583888b174a2e7483180b51c5209bc6ed821921c2367205cc2a31c3a02e218fc67516bd02e61a386af189220b405c829f010e252c18f837309ee1e344b884db08de17b218fcc49068e20b414f894b010e1abc05c838b10ba0c7c2478d7115ee29dc5b6903504323d0c4358dc30cee1b7c5b28778863f217418f8c49068e20b414f894b010e1abc05c83e111b211bc189494b87ea0fdc4c648d9810e136c73b8d4115ea2bdc36f8ccb1a1e086434e90fb23390f8635783dd07c240d425784e9094a2bd46a08ae119961b7c34e8b4f0e5521761c5831f053e021c1a386af189220b405c8dd5092a123c6b88af714ee136c10c8645882e17b21c5c31f053e0d1c05c885d1baa12542478644863f0a7c04383470d5e312441680b9004a127424984990716252c46c8109063e2b424a5c179117e134492a438b90ba04241c545d988b611841f543479c3a0d1c2ec874b053e252c08786d721d6430c81888c29297008c3a2cafd189117661a380b91892124c24c829f010e008c2ec81091a6a2b2c5688a67063e3b342dd8881174a437c05a8e290eb21d7c6ed87450c61176662480b9068e2c640438025081617640a384af10e6063a2ecc49d0bb113de04384e9004625c426d8417043229dc6878ce5031e173446844e9804639dc3d6841719c50d1e70e80b918920094274864b053e21744a581791baa12542478dc31a6a2b2c5688b5d14922a6453384f710463b344ce834689ef008c0438c4900961ebc3d686df0e56234c27b869c929721740118087096e136c73b8d4115ea2bdc3ad87611996343c10c869d21f6378a42ec023010e12cc6a78d371cee350457a8af70eb61d846658d0f0432086c34e818f008e006c8e544e981723124012849d0926126442e829f010e008c27488d902122b2c5688a67063e208c21b88cf21be2e9405a8e2921f644d410c48d9804612bc26d8e771a822bd4387871919963e0c5af485d8932124c05c8c49053e021c011885d021234d41988ecd0715217601184b31a9e34dc73b8d4115ea1d8438c8ccb2032086c531801b037d02e605c845511b1202e1df8f3c8c8b1abc624882d1b862c3c5ae8649173a2e8c13789e119aa3d0c3d686df0e561d843228647180e24444a54437910622243e5438b99ce405a05ccc490172217456e808700460e2c248843515fa232c0a38d131a2a1d7c7cc438b95ba217405c843918921d2c58c89e7021e1b5c87588cb218640c412489b713c6261c4c5838b1016341c76783eb0d0e10da58cc02315fb222c575c76521bd2b7642e8cb5053d217605c83ef1892127c249829f010e10f401184351a6a2b4418f8ecd0b76220486f8ba30ebe335480c87ae81733124012885d0c96236421e80230172208c40b8aeb111a2b7492f90df119e455c5d18cd523412b7642e864b1892009446c80b91046205c575888d087a13641f78afd086a34d45658d3315a21f2c5248a9914ce2b741a384a495fb31244468023010e123c238847508f204fc57e8b1b16e62f9c3d787ad13861b7c3b08f93124219145db8b0d1ab52bf66248087111a11e409c813f004a02d47148a2b03220e646da82fb0036007c552821314da07a433e867b138614fc58c8be495d705e421e864b07de31244ce8aeb091e10d469a8acb15a21f2c5248a9914ce0d1a575c17906f609024cecc4910fa2e1469a848f048102e60118087189202e444688d104a2420c5d28b9d17461d8405a826f19aa43ec0c785450f5e04e49b191c4817331240118087133a23441289083174a2e745d18761016a09bc66a8cf1031e15143d780b9238a292c0ac499d8046021c624888511a647346818ba5173a1d6c3b080b504de33c42a185450a2219146e748d99c3a0a7a04ac0951ed921761f78c49004a127424f8493053e021c21e8023086a34d4568831f1d9a0cc4274888321be233c5d28ba3016a38a466a818f03221ebc86a901900361f7e33b821289d305e445f924d0a150cc680b887f1b4d0c7e02587af0f5a40643398ff280972dcc5b680b51bfa063c0c88cf10a8a02e400f8c40804b012c6248831063e009404784ff066203d665a8a02809700941988bbe804b3124025808f063e03d48c98b9d13c209bc447833108a620c446c808b0d6a2cb44aa8fa307e61f7c01284e88b931abc4479063210640d47a191d909521d641dcc647141903d6025808f063e312415282a90116114c41886af1a2e29841b989b508de130c3d691d90b91012e624804b066203d43f683b88ca70afc64e404b80960cc41dcccb50545012e1dc831f0d6a02242298c49106226d468b886b08de2984025837323b2130c2e4c99d15ca172456583f31659012e1dc831f189226d47a186b50112114c0258b8704ca194a025cc49063e0ee44da886b1e861b7c418845301121ad468b8a6108de0cc402584c315ca2bac57e8b510e5618ac3bc43b9854e022418f8453189220c435783b906e625c4718846f14c2130c5728acb07e60fdc191914f18450ee618f86af0112114c6248831182e2bd457b8af9155609bc6878cd506460c842a1885d03221eb4999867301720ee260bc31f18920a7c5c3c83108a602243578e3114c211bc24b8acb15ca130c6558ba5173a2e8c66289e119aa4c741914a61882a1064190914f12a50cc6198808f063e312424f8b8714c2) (ReplayFast.packedGroup 6 0xb8c6a188cb048204d40b9816d02ce003c6ae85ef010a13a40c78ccf0d6517be01283bf236e2f542f74d5d9aba0a7a120cd431196127c1204d5d893e232a120cd4311963124171829f1b22090453ac02308a2021427486b315ea2bdc6658d0f19ca086c102818f032246942dd8221003604ec50c46b388a2008c26d8493093217b420b86b3043113a6042802309d22bdc57c8d0f19aa063c2e687ac89d30214228802309b6124c24c85ed09d2105c2e68a750431355e2288023010a086c13081909a87350c011874505c5354644590de9a87350c6ea4d4da6360a7a6a1c29f18924c6c171c1791a8612748bf8d4d093600942ff86170b620b8a6a6c49d093600943a38c3510da43a42d44d43a4d237546a1849f0251350e24f8179004a1d1c8db85150b5134ae275901a9a4325044ef44ff98824e92106c6ab0a622cfc2e988450d1102e609a9238804b3484106808f189202e401284ff143d34866ea849f041a280c1068025011e02e427f8c48804b08340128a1f1a42312405c8025093608340478767111e34741554d219a42104c10680b9189200940478a1f163203fa690c49d004b3754106802500c608340478c49111e02e424f8a030ece347601190de804b375405c820d00c6023c24f80251746335450188378ece008c3d64025804a0834090924d0932124c1e5808f189216ec94b8ecd1a6a102c1f58355193a233c16c81632159083641b8c49041a20b405c92951a23123c24a80b51a1a409469a8ad11b4a3fd486c4cf9810e1ad422a8f9d03222d6469b8a5116362f144a58ccb0a86254c71187fd1f7d20de41b8dd4997f11848174cbb86020efc0bb880b0bb20d546458dc4906f312410680b9106e31fe41680870d6a4a545acc455016a38a4686818f043209f475844ff905a13fa41bc49f1892083441680b9055a1abc46991cd1a062e943b18d0d20320dc68128108841b312405c820d106e12d40a18371010e063c5268e3d19ee2e8c9ad8b5886e3312405c820d018e20dc24e90eb140212d40a1849b07ae00942338c7f111e0dc476e8a4d19ee363c6f343719892223c05c814306e232ec4674c7f93ce43ac36b8a01021e42d477c86c117cb09242164837906e37525c3c3071d9d20de05c820d096a050c6248837010e2b760c784931a1e38f457b8ba309b610d45c348378172083425a8143004a127c2498499055a20dc0c78a4d1a1e35ac67b8af716da310c41a8d23081e10441cb828d050a1d8c6a386a318fd20de24c8493093e083462480b9106e2dcc5d2883511a6233c411853b1f361eb47fb87ae906f01f403880b9041a12d40a18025016a28ac686818d188636d4691840f017a0e5a106cadd041a104e0878a010dae43ac63c8c6118ce18e44938836841b083462480b90826021c93745b980d649ba106c0b915ba083465f8413010e16e45d28be48de34d4437845b9816a34340c781910b7204125f2c0b9097231248d18b5991a6123c24a80871046205c76686890f9634d421a85e51a6e2bdc0788d0f131b4d440c7420d940243ac10646f1988e1a2493c4413997e126c1568cbf091e125424d80b909722b743b48cf90de22e945cc8ba3016a34346618cd51b4a136c4ef8f8b16b234d420986a31eaa1caa378ccf9197e2b7462480b9004a468c3788e3d031e064409b813d01e22632378d1a30ed2123c24a84b917ca2be426d8d23082610444e288d31d9a2f3c4c186e30de2365267cc0b90ed232fc24784950972009403e8cf9174a2e645d18a951a1a330c66a84db13be3e2c691841308221a6435189c5051a1b8c8de8b3c99f301f403880b90ed232fc2478495189200948d188d310461a2429d8c4113be039c66a8ceb89722f9457c84db1a46104c20889c9110a311c9a88dc9031933460a2818d1a1e2bdc5268cc31b6e35ac6684ce380463c4a668c4b90eea222c7258e8109b6271c4e4850707de11d46b3420da16a083265fcdd515bb127456e4c539ca60ab256ecc4901722b740438c53194705140c78d0f1c7a2bdc5d185e50b76234c411881718ab04243e54c53804a0efc8db88bd182a4504509817702e21a1462a4b758972021c46991a9174a2e645ce80b51a1a330c137818f0bca081c09e9351161a126400f85450a821a7c35585111fb6221440089c295bb00941df846710e22564005924d18a62b746308c7916ea46da56ec0b9004a312456e926e85bf118c734833d182a0b7c3e94c93902e208c7668b9321be233c3ae876317462cf466a8c7f8e321eba63ec2830f5931ee6888e5892e30b644b84c71917e0efc2318c270a160d540bb817118ab241464e4c53804a21c41df80b92792314c0128a6298a72b4c0b88357236e30de60a8a129867119c58a817112b10f868759031021e1b5c3a583e0985b01d47ad4ae5883234d456583f115ca24442614c2991da11246124c1f811e305e58c82a4977f3a147664b8791a6208c21b88ce96cb234c7428688969f2e1469a4add80d6298e2338a49a4a623624cec88f1be6420c5d28ba30ebe02d466a8e950f5e039460f448782f222fc3ca84d1071237ec60a8d6507d6262c243918b13c92636620868911a525c660a83bf066923661df833a9187339494b485d828e223c721433186621f2a27bc8d104a22e7400f8dea8173387405c8d9087c3430c461438ba5c21eba05cce1d0171))) (q (q (ReplayFast.packedGroup 6 0x223c0a38e53149a33dc1cf8e3d1746343c57b8c431be60c5480943d7804a028c0dc858b18920374156858f13ce1b5c6ea83d70c7a37541568767014631244479347119e437c2f78ba5016a41fa31ec6d508ce3a443098d071d5e00249bd458f9892028c0dc858b111e12740a387670e1e12d4249849925ee0f86691840f0822416a0dcc63d0b1e06e424d80dd07c118f62c7849d0371163e06e80250c221b3c465912f054506e60dc82bd1baa06e462480a30b16051c447858f010a4a022c7c1b90146162c624888f0b1e460c74a458f9892223c6c284990926051c2c78581000a02f405f81e1073612bc5658aa105f61fe440285b99be64db42e9458f804a31248c181608b03008c6da810700da290c6898d150ebe40620dcc0dd0b020a7c24f89e7021e1b5c87581b9218626b481893b48b03009436a80dd053e127c4f3810f21d6430c81885810c72249c5638cb68b17037405180250b1e162c24d85b90efe12744f386d7216a3be41248c390e962dc22dcc58f0b16126c06e80250daa16e44f3810f14021b5c87590b517c916e624e858b804a17fc06e858b236e1e243c785151dd1163e06e864b093a03743ca858b81ba00948db851511723b9490244e98f2a46dc0ccc0250a2a22e42f440f58156324206ec0dd226603d40478aeb01ea066415442418046114473c41999892307c07ac0dd2266028c0cc8147189212dc06e870b111a1d949908f8f1a7a1eac18c8b7316da2d9c07a80b514562cc4661807900da3a540f085d5017a4dbc9968fb08333028c0da80dd033206e424f8f7a8333009435e851316fd03760cc824101ba287a0ccc0dd0332090662480dd011e3fec06e808f182e312206ec0dd0936487c06ec0a3036a0a8c62480a3111a009406e81470eca1d1401180f50482375427487ab0ea218f45f1858b1bde19b43718b4881eb028c0a381b501ea0a7a06ecc49014612dc06e81b5111a00942c7873f0f8e1c649e580250b711cfe5cf8c488e33037405181b5004a31243e386850b7305d404b85171b262e349e0458f814606d42c7849d093616e40128c490c2e1d1c61a886d0592499c3e9458f814606d490f858e8b73009404c8b608b1f009462481290e8e46dc164926681bb028c0da80250c2217fc06e8b4d1d05104e0118fc68483028c3b28c49111a009442c8da70bae3fb49cc871881bb487c06e40f5814612dc3b28c49111a009407a8b3516e62f9c2eb85d51fda1eac996866a81eb28ac6869013073d037601280a30bfe312430881b516320a7a013c1ab004d028e07a841301463f9424e80dc8443140c093cdb70ba1037605180f50442049c24f89ef004a1b3c308874102520ab43e1877d1f5a16f4430858f01b241cc06e4127804a03d412081270566298a093c025014627bc36786110e8204a492687c31c92495c285877d17aa03647d685bc81eb049c05180f5093e049c0518a02824f312412084b9004a028c3678611024e16e4445849b0e8212744fa87c30e7e1d466608c488e7f2f8c57b90f50ea116e601280a30d9e18442dc873f13ea238a2dcc49d024f3124110888b048200940518611024e49bc035808510b23a042818b2484430094051908a824f028c12080251892422c2dc80a3004a422c624824109721b3c3088a490aba10e428184db1bd23a02051c241024e0adc62481270146023c12080250daa03fc24f89e7140243ac5d041278482028c047876718920aac41b8b7316da34345988ce5024e179411091a5092a123c04dc09b1a69088608f80250c2a023c05583c5034e04d40ae939f08822fdc2ac87350a0616f42b085d0824f028c155812708a2090404788371baa2db46728b731a1a023c62485bb234a10ac11041278782047c01286150156257c926866102ba058c1aa844105b2049c01d40a381460aec1204d63864a0ed26aec02309721da44ef8a41092a123c5b9843d1a6a2b4405a8fcf1ce62d748044a8b887231c4520c4b90ed239da38dc515126a2f52051c241004a028c3b38aeb148248ac7298f131a1e2db454587ab021e280487587110e36318463c8b490cce4e2a520c24101462bac5208412974331845638c79276d290624e824101462e843878dd48e3319ac3d5470f804a31243b3814503ca124c24c8d351aba233c5208ba5173202d46db818d031e35cc00980bf020d0796258843b041e39dc69e8af10e1e1c646b58b4903ca0a326aecc491102126424981450ece00940848ad117b20bbc03d806f11a647346208ba517322e8c05a8db719aa063441a87ab017e350e33585d097430094531c2af14c52bae7fd8c488cd719ac31e8b488147090415c80250bfe1b5462480a3117e326c7bf81130591028e01280a30e572e8430b40a3804a1b543958513278e3dec0518d928e5700942ff9277260909061208a2f0e55232e3c389ef0f851cae90f824105450b8e99a8bd48483090443e8c49004a1cac6a1861505c6232c63084ed119e44645d180231ac6335460e42e3848221f41718d5d00462baa6aece830e55350e3958d5d1d052bae5758c488e5709046a1925684830904395849b1ac736446aec2e3169a12744654b5d80f203c40c84b4d80463fb45b980b51a1a4214102810522060ffa395ce83048117be31e8025169a2d7435b862f0e5513a65b98b6d016a339483f91a5234637b43e542419892) (ReplayFast.packedGroup 6 0x24c06f913714261334408830e833701743b380a3189220bc2298bdb004a02a430a856100ba0f0415581a7026a066a122c21f01463124083882f01721584281805d054a008c22b8245111e23445d28b99173a2e8c6868db713c233542e789550ebe1d640118e31206a1ebc25483f70771091608380a30172087c1528457004a1854624882f00ba0f040b381a709f607d406f8dfa843f028c6248107105e02e42b0850300ba088c1228dd510c246dc4068811043d09166248107014620bc05c85610a0601740128b77028a17446db8b9911a5088e44781470b7107d62538eb909a1045606f816d1425041e05c8025020e185405583cb12be018406c800f05b207d48db4107820e02e42b0850300ba312412291b7101a204408a88611baa017410fc5610146312449d821f0445091605c85610a0601740128b77028a401c41b410781721584281805d004a0abc083861512be0a9409a87670556066e2e8819b1b6e4972083c0b90ac2140c02e80a3189205fc0838dd510c246dc49d821f101a2044111c4d10dfa302a10fcc4901461d9444585cf166a36dc6868b670fd6228a083c0b90ac2140c02e80a3004a2ddc0a285d1166a36dc05a8b671ca6063c0c68867002637548408a3714860234002810682ff312402e8115911e051c42c85d2817302e408a821f1baa028c22b80a302fe312210fc1150046028c62480b9105e017404283731e1a375492591cd24722e942e681471a1a1aca08ac0b91892028c22981151baa05fe9258ba51746343466a815b80ba028c2159086822b028c05c8c49004a37549258ba51746343466a849f053e2ddc10781091145040e051934f189102e60518025022a21848db85191022147405c8bd5001e31741c184ef05b200ec2de9143044502e68db8811004a045405c850300ba312408180ab12be045c09a815b111e1d9c42c85d6820746dc40880251baa045405c805d1892040c011817f0a9616f438587af16da339470780a3077e035c2539152820700946ea805d18920abc55883830206176208ac0b900ba312405180250c2a15342a38115004637548db880d102214741c1817f001e0b6401d833708020efc235888f0b1e24ec2678e5f21bd05fe011805d189202dc08b888f028e233c5d28ba3016a335474a818f183a004c2c04117877e0d5c734810e822b00942a3854d0c2a02e402e8c491baa46dc408851d15620e0c2ec8103001e0b6410f803a82070d6c081810f02fe2fea087c3bf2555040e1ad850b01c2223c12592430489033e44781470bad02e605c80230e8a0172063d2531cd102e6624805d012337547fd8d4c80bb31240518025011e17fc087882f00ba038c34281150a2e031c04b80cf012221f42ae88d10d2e2e9484180b50eae063409a8d988123009428b80910171033e01285ff1729031e02e80e301463124087882f22d6023a05cc08f004a17fc05185f30bee1d5c3c4878f026a033c31c8e3317190246012851701c6023c2ff84e90bee045c2d785590146009403591750205017602e82c9247501760518c49021e20bc0478025018e16b42bc86bd00ba1afc04280910f2a02e42d44091821e028c012805d011e1a5c624882f16ee473202ec5ad0d7a15f42bc857b018e028c624810f105e023c01285ff00ba155c0358103004648e48e681350121017601285ff09d613bc2768639001e1f4c3c789310bf6017434a45ad818e028c624810f105e00942ff92050eae1e243c78f7119d1031e0518c49021e20bc04780250bfe031c2bc857d0d7a16b436585570d2e1afc8e680850172045a365cc490146234c5d18cd5004a01ac081923910d604d408b40c781463124087882f011e00942ff92050eae33a427584ef2036031c87c86bd804a473a343cb8f1165192e01285170132023c2ff80a30bd217dc3ab87950f121e3c0bb8edd0c72343c8c08b8c8c7b00942ff8d6e89d305dc0da817487af1a1c00787d3061201a2164cc49004a0b22087d21f011e043c9a183d7004a13a42be803503722f548e785ef804a17fc05185e90b461e3c36c44e9825200942ff920509471e243c78f7b268218e21ebc1291892009416483d7011e312408780c7004a17fc05184a3236e14542f489350d022f542d186d8894700942ff91b70e360e2a1ebc08f1892043c06381290146009415791b705921b2c1c58515182a1a044098383085224da1c5c025254d043e08784e8837300942ff838a821f06e40878c49111a028c22a84b71d750e2e2bd857d17aa31720dcc129004a312425183bf02f204a401285ff20a60b5c64e8357236e2f5428a8f34821f009401a81b90d7e043a0dcc129004a1e2c39a83652409043e01a8025055e04a42ff91490abe32a42ae800f09d63de428a823f2036332490241078026041a01ac0250bfe493a018ceaf006a00c413940dd919e437c5d28ba30eba1d8c05a8cd5250a0e2a051c0dd0146280c24d8dd501ba3f94051c0a318920374047888f021e008c0dc876721bd06e60dc849b07ad162e4f38bf712ae46ea1ebd21f037303746c8410f81ba018c24d82ab01bb06e41eb82b301ba3124051858b03720f5c2c789ef004a1b3c308888f0e821f0c3ab87810efa18e47d6810f093a04a42de8561119e4db46b9458f896a1d9c01188371e1a39dc5b98203152a16221ebc1b90b16028c62483d7096a)) (q (ReplayFast.packedGroup 6 0x24401285ff00ba06e404b80a517aa3de43c88f7b27360d945c54097804a17fc8a48ca90abe15740078f7909d6144c11f901b1ef63b0431c409180ce0094048857b0afa06e404b8bd50125025e01284eb09da152480d852b0bd1024e01285ff01463d7c2ac86d90a2a145c32c87d3001e1fa401d409182f200942ff8ea50f220b247bd80911a5616f2048c0250bfe17a42fc85131ef23dec93f408d804a17fc8a4861680cf3a0c02ec0a300ba023407181210252024403387671e26394c081869b0d4a343c3d58af70e22083c3c240679892028c02e808d01c60484048882f10ba45ac051809108a631240468121105e1a1401e812901c6017403388d104a2418c5d28b9d00f602d46628d0d13c2063409d8491092e34bc6208d3515363fbc20c92610335019e051809118920234090882f01c6017403385cd1c81019e02e8c49111621f4051808d012220bc22981f50d0a05cc012809701261f5405c8379162e019c5f780a3004a1a5c2ad85b51cfd02e61c48dfb061a3a6a049cc49014602444179355189201740198091011a04a4051810319a5024604681210252038c02e80a301221d9c7898e530d361a946878af716da40943d587110f090246624808d0242038c02e938f0d0a009404c8301077e05cc73483bf078641041d9408d9892028c049887d012220bc4688ba319aa2e946868453011a056c6ea4091811a024c02e80a3012202e43b384b501ca008c22a8e7681cb02e46248093011a02440128615079602ac02e82ab1f860ba419d822918ad02e6046830e8123009430a80ab12be0ec40b182d912fd0236049887d00ba3124051808d105e114c4689063174a2e745d180b51456278466a846f017202440a391230f1a3a5403d806f02c21ebc4aa899d1346091205cc05d0ece092a048c46f1892028c049887d105e23445ce89e100ba0394011808506e6298411e8954811b3124049887d00ba02343b3824b264d0236049805d1892024443e815301190246624809300ba21c463087650122008c6249173012701741ad87670172024c62480a30772008c22a8e77096a057441791cc82bb0f0401286150156257c0ae84410ab10ee605c930286b702e4187d21f1b2102e662480a3004a02e45bb830f105e092c94a430f804a02e45bb830f00460d6a187c0b9004a2ddc187835b8f5a092c5b9430f804a0abc04980a30d2e2f5c2d9855a8497312402e80a31a1a37541b888a316da339446180ef8b76205441087ca8173017462480a3017220bc077888f028e37cc5e38ba5173a01ec03780b5145634344f08e952246114c71884a902c2420c4ce89550ebe1d6456f824587ee0c4a0b0cc49014601746f98ba319aa2e646db8ba51456051c44780250d361a9488b8db5017e02f42b8822307361d644028e4c81df312405c80a3105e039494a80850146115c011805d016a38a4102818f0322086c09d801b1aae36d2072cc49014620bc0778bef0146312441780e52529041e718841908de130c4918b4315cd039605186a50d3603bc0b08c4900ba20bc2298025016a331407288d11f1e2e645ce8ba31b6e278466a8571020e0504122850f1616334c14f42458f8a2014400831d064225341f9807b134636ca083cc49014620bc5e3818d00f601bc1338db481cb312401288870b96063c0c6807b00de143c58480e5000d03be0518453189220bc02e8765020e23448318b9d13c211bc077895312aa106411ec3f70bd903be62480a308a620bc083906311a22e942378cc517362a1c02e87590ebe1d9435287a3048a18c409d8141150a0a7c50c819b047a03bc0108268820f028c624882f252a01742e68c490ebe028c417810719ce3122122c05d0eb21d7c05186a50c6202d40c7818d00f601bc50c80e581ca0a7a0b0c0a308a63124417805d004a05844688f8f21062e945cc869b0d4a33146db85d70b9e15c40a086e10c62286403d8251003a0c8a0b0c0a3189220bc8e6805d1892222c4438881014620bc34d86a502c204ec0a081030f564a542298cc51a1a38c4237819b05961c4414f419b863a0c8c20a807b098634bc574416181461a6c624882f02064a54083c0a300ba02d40c7818d00f601bc88b829e817302e4083815380ba3124447932700ba054c0cd875f014611540a38c49111e008c01280b51c5228ac68682051d2a40d475881610952087c5858d2f0a1e02f4402839a843f29ac69a83f525cd066e02e8c4902ff223c68e415380ba051c624888f004600940bf81530f5e233c5d280b5040a3a5405f826702c236d20a9cc49111e1d445b640cf819e36e43d641078172008c02e8c4915fa0efc01284d1236e30541da80df81ae0dfc75540b980ba312405c888f011b037c046932681bf312402e888f02fe4c9c0518c4901be208440a805d028e223c01280b514563a540c78161017e4ab4021839b02a621146af80ca811b312444780a3004a343481a8147016a28ac74a808d031d037e02e81471892223c05180250f1a37cc5d28b99016a28ac6868db71d2a40d4009808d02fe175c37380bf255a010c1cd8153108a032c7d993aa811b004c02292ad011a02f4519839b153e32b205cc025055e0efc8db8c1506762ac422d92b48127017462480a3004a140c05c8561020e087c30a82450ece066c4358b6d1662173c2e8888f111604d41e081a709f6) (ReplayFast.packedGroup 6 0xf6c03280e322ee45ec8b48495091e07ba032c179004a17fc033803500ba023426887951d4a346445f83891bf601945c0857d0a2a3f041b4408d806a023c0428c4900ba028c41780232692115c16480910af615f475482e906422aac8b7403b894e0b1a01ac03b006a023462480a3011e20dc5b68ce516e6343402e90252542125424780cd1a69023601a8e8700b900d601d805d1892028c0468143006a1d9c44780cf0336126c07888670f5a1eac3528d550dca1b8478380939bca175201ac08d0076312405180350046024c9158edd1a1e38f45b68ba310ce36843d74093804a17fc01d81b501ba05742be81b917aa048c0498558824700942be8bd5037213b42a488b30bdd0376011803b036a01740128c4901ba21f40ad803b036a017409180e5804a17fc0da8c4901ca17a42fc85130a2e3dec0bd85bd01aa13ac276863910ee212c3844035807602340da805d006a126c0cd815d82a6038c30b91df0c95054e072886d0332295a046c03b011a054c3b380ce82a7312401d805d014602340118d21056a22fc012815302b715f40dc8bd50bde1524049c0930a2e185a0a9c8bf004a044c072812381c6192c30b408d80ba126c01d808d03362bac3b380a301e2219c3d687ab0d4a355436e886d18c21a5c01d81530f2e048c31c41538d2e009415780a302a613b42d98c350fa614645eb4153804a21b461a87d30a32156a091c74b004a13ac0e28665136226ac4838c79141503c601d81450ece312402e80a3004a2dcc5b680b5152a2cc46729085031a063c95080f1255a01140208fcf0bae174414384ab274a3bf46be823a811b00ec15c808c8243468c950898f188d023601a8025011a22fc089872b01c9044e79b85e90a263dea072c0250bfe128a046c0350076017462480a31a42250434b8f8b0e160234048c0250bfe0b242de84eb09de13b483885f70b56048a01dc03b1fd6017201dc05d093600ea032c0250bfe15ec64d85f88077312402e80670146009401d80e30c2e00f40328091019e223c0a38e9510ba1d7c3ac8a4d1c7a20544108cf717463a146238e15159a2c840908aa10aea4b940a9867e8123009404c85ff0a2e05d40484065804a00ec30b80990226019c0518c49060205cc07280cf23121d5c268815b02ba01940f8816102da1b642db85a282db00949de8c5c82c313443e888b512722c5c42b89e482bb09b414e415b8132146c0ae40e582e6009404c85ff0a2e024631e8e0b1b3100ee033809101ca00ea081c29304e50396624888f02c2051c06787590ebe01740128c3510da233c3e98ba50fe202d45158b5d210a081450c8c41161e2c8c552850f02423ec4972815a819f312402e8023019e028a01dcc4900ba02440338023014600ec3ab80cf90d6473486f8b73102a208444080ce80773124051805d00ce024458c84d101ca00ec081816d033621b463087d30172305449886d90cb209cc1488fe9162d066e24e805c82db028c62488b5186a212c49d8a0a81cb3124048806b01ca223c0a3818f1c7a2e8c94f40e5812200945ea816d1892028c02e80671632134411f80b700d6008c07287570db647343ce90df01e22054410814111022df2072cc490046028c14e81d308aa086453b8ccb1a1e33945b5818f119e173443540cf816a311c5ae9085040a310201dc0670122009401d80e5019e16cc2ae41619892017401180a3119e437c5d28ba30ebe02d466a8b5d210a081450c9080819f051c624888f00ba008c28180cf02421d644678ba5016a28ac5ae9085040a31047d88aa50f920d140add35b02a748d41cd40e5804a00ec27684ef09d6312404880671632134463090c301ca15742d381530c720574007816d047e056c3458b530fa50576180817303e5056e0b6823f06c603820a9cc4900ba019c58c810304861c2424e898881cb009401d84ef00ce024408180e48077019c0488103004a00ec2ad41039892017401180a30e164d243d7882116e62db405a8ce516ba421410284ff119d00ee2818c4900ba024403380230146009401d888f019e1d5c3af8759024215840818519119e2e945d180b519aa2d74842820514323ec4840883911e104860a38c49111e017405182230ba620544108b351b6e02d45cc8b5d210a08147428b7c82073124447802300ba1d1405188cf174a2e8c05a8cd516ba4e5c842820514322cf4840863b0c72090c4c48708812f0c0460a85288077312404880670046009457e84d101ca025c3c986910a321a3c08187d310da1fa401d812102a60e941d8833682a7028c624893b21890486135829c820722d442589e4812f0024624809100ce008c57e84d100ba025c29487cd1176203443b80b92186072475e40e598920244033802315fa134401280e50f261a4428d800f02da08fc14e40e598920244033802315fa025c081800f02da0392081c05d004a147466687d281cb024462480a300ce008c57e809709a20174294800f0f9a22ec60a880d047e21dc1de836108aa02e43ab90c31cee125424785ed04e6102c0e583ea817327944d489e2812f13443e888b5109e14a418081730779024601285ff0122025c0528bd50aa23de42be87912735025e0338097012700942ff8f5f1ef6024a04bc0250bfe019c05184eb09de13b42a4901b0db23de439685f507ad024e01285ff0b7a15ec2be80928123)))) (q (q (ReplayFast.packedGroup 6 0x38a46fe8cc30a06086410d853f1dfe296451d8d3312e624540ef89c50eb61932089c7bb018d039e0668135027605041c484a71d62004c5798af7189e47943818d1e819b004c07886b5092603342598915020603cc0738b39112225cc5f189c2820702f40c440e78026311c07486550a12039a078c0130d6a138462f8b791879039e00986b50f96076c10c8a7714f22cc46fe8bc30a7e165426f85d10ed635ea066c01309261ad40848d351532039c3e58a0f019a03cc16740e78026224459d40cd802613844138c5f11d21f8c5dd40c7802636b460a88d7077e031c311817911ee0e24733849f0205031e24f82a2817b004c5278a51189e332c68f8d3f1e2d028e1df8091078636b446b91c7182a0dfc1da409185ae023e8e38dac80cf253c48992e680cb00cc94d4055905e45aa009c055196a004a02ec9111ad9015624f8012808b20545be40358922125c5654025826e386a00ec49f13d5004e01a82a30146004c624801d023e009409480e3105e0514721818d1102221c6878e3d15ee2e8c8128e31234a12ac24a8e0c804b009400e86170a2e049408f80e3002600d405180450da230845f881351ef205dc8ae8ec2808b007401286170a2e00d4308933f006a009400e86170a2e49ec30885b100a9007601a8a0300ba00740a280131892028c4179239010a011200ec01d006a1d04012861104021e0c3bd8ed5018e024461084eb0bc2155200ec01d006a019402e8a03006a023c0098c49014620bc0a28066811f004c62480a3105e00d43a080250c221f0c50182ad028a021424e8bc7111627aa032c0a30026312400e882f006a280c02e814500ca019e5ff923880cb05140098c49014620bc01a8741004a18443e182ad00ce02144f58bc7031e2f646878af706e10076009808f006a0ab404282a31892028c417845300ca3ef40a18af515ee2aac6878ce50646061c6cd801d017a039c83340bd806a1d040128611019a023c03282a30286312400982ad010a028c7de8af71a1e061c417845315ea2aac191801d05da2bc467b84b5071636d483980bd073a21f435e8f6b0bf5033601280350c2230842bc83650b7a15242f94065806a1d04012861100ca033445f811318421f0c24e89ea819b3124009808f00ca0f6c02e80a308a620bc01a8741004a184425c80911c6215ec2bc857d15ea308455587c3055a27ec042886d064214ac3e982e91cfa14540bb8c13001e00ac13989911fe2094a032c05d006a1d04012861100ca22fc93a811318421f0c1c589eb01e20332089c025006a18442bc87b5030217ca066c0cd0c7103c61c58025006a49d43a080a309d642cc35e88710b5205dc007802b0cca24241f3870504e5033601a80250c2222fc047851317c217ea032c0350e82009430880a3189202442bc8c211e621f0a009c05d008a00d43a080a3004a019400980e3023e04a430b8099019a051424e818d1a1e2bdc75884b90efa27ac62d40cd804a00d4308877b1daa145c61084eb0aad004e032804500ba028c6248013096a3ac457b8ce51c1e031e01a808f036a1e0a009c0650eae017401a8741004a184450180c7028a004c24e811313d61e043be8fad184218e42af85bd00d615840c78ee704422932009c0350e8201940638a03004a18441df80130f021df46108639019a13ac5ea85bd06ae03648db88bb186d031e01a80250ef61e0c61081b90121019602e8045006a0094308806501c6047c0948617013203c428b80c70bd206d434340f19892028c0a2818d1a1e38f457b8ba3204a3ac495084ab01cb125404d40c7804a026401a86110a2e05dc31e8d9880cb011402e80a31892019425a8eb115ee3394707805d006a009404781b5033246dc078805d011e06d401a8741004a0d94072815280cb00d43a080250c2201940638113093a27ac3e18c210d72045c61a898910da056c3e990d3182a3b4c2018c108227011402e80a3189212e444592d0818f00d401280c701e315e461081b8818f00d43a0802506ca044a032c03514061d04012806501e2308400981170246031c438815b98f231844f18a0b1326265c3e9893307d5031e1df80c6824700d43e04117804a00d4610861121222f52009c05d028a312402280a3004a1dd425c888b00263ac4944881510422bc457b8db71986343c7409299138e08144208e1481e300d4501874100ca01740a28c49008a028c01286110f86019c4f580cd00d6063c6878e3d15ee2e8c8128eb10b7612ac24c80dd91a634d4067c81510420fc2066c025006a184443091b71176305408b8c5c80cf312479880a280cb00948db8515117a17a202ec0350545011601a82ac802731244688bc7174a2e6405a8db7031a17542eb8013017e01146da4035989200d4051882f00ca03343b3805d0046473202ec05d00ce3a1a066c08f00cf312401a80a3105e019c94a408da6ae2cf2033c0a3006a019402e80b51a1a083c718849d095612545c48ad11a6a01ec0378c4101ce4d5a032c05d093636440328067019e1d643af80350146115c0118c4900ba20bc066849d16e62f143d78c230c8e3552032c067011e01940518c49006a0e4c22b802300ba20bc04686df019a2e945e291a51d0a234461189530c8e41ba066c085016a404478c408d806a028c22b802318923e5c71983951ced019601a8067011e312402e80a3105e) (q (ReplayFast.packedGroup 6 0x126c38f8f4308ce12dc25789e724be447c0f4c32d11b505b6063819b03d2125424781ef02da0a7a0f7c19b03d2031c066815d15ee136c25781c9053d07a606380cd033605745b681dd002607cc26c83ef03de031c066819b02ba2bdc5b68bc103d229dc385870d0e2e0a7c0438023087a1eb4189875708da11c423a81f513ce322c0fb8a4d14a233dc13781e116be0cb43a486732092150c4e9918483c3051c0f041618026057453b870d0e2e021c5b680230f5a07dc528826f0b3202b40b0853f042619ec59e41f78026008c0988191167a02b43ef41f582ba2db43d68be3111a455c3b089c308f22edc59e89210fea13dc86a41f383de031c066819b02ba2bdc53b84db095e12a418983f5053e07c60438023043507be00980c7019a066c0ae8b6d0e3a07720f4c013105a1abc7a187ad0e1a1c5c3948c2512a627541fb85c9063d077e0fb8c25095209120eec7af03b7008c14f419b8336126c0ed419999aa06640c641dba442066a0e9c5a5002507260098087091e12548448d331596294452c8a67199609bc0d8c023043608640d88eff03d2013c29f41b18436086477f867b0a7d066e009819b019a031c0d884b7095e12a44f681c901f2127424a908915a2293c6878c65189e2db4453892509fa476488f925b0e2e2cfa0e4c19b018e12dc4f68d392462337c76841b18026066c06680c7036203e40e281c9087a0a7a0e4d0a91a6d0716009848f092a42246998ad114a2343c52c8ccb04de2bdc5b684db1a46021c01187af0f5a1c3438b8b3f0ce619dc29f8eff042506c60098eb31a720a6426d8af315ee2be40b98c4f1a1e335469b90fb031a01f40cc417395ee2be46878cd521f61ebc01181728337004c06680c70d5e066c25784a909b206c424e84952112370c5688a511a1e2eb44f08b6d1e861eb43868717167e19d44a9894f104e306a0d8c0131d663d0c5b980b5134e04cc568419b833606c20dcc013091e12548448acb1a6a42845268aa121aa33dc62241b182b60a7a0cdc013019a031c07c8eb31e862dcc68684db053234e20ccc0130f5e1eac34c86a30a6e4f142ce41738026119c07480f301f234bc75987af0f561a5c34c86a3167a1d6c4f689ca819b031c06682a3033212bc254849702e60a9a0ccc2a3019a031c1538181802603dc24b849102f7021c0b68d3682eb004c46684371a4a138438a872525ba15120b9c1611a6905b60b08bc882bb05740094161802604c471e8ba3177e234a0aecd0f19ca269c5b240cd945e03320adc08718d9033669c80c7019a48c44fc8129893a37e2066c49d019a0a9a092c01309c2137c532410385ae4de2066c1230d6a115404380c7032234dc52884b704de27c46fc81471a5203340814123802603dc151411389a21e1c6308124818f04a400980c702260f1c0738e3d174636c46878b6d15ee12740914113818e044c74141538da627d488941299d06031a092cc8318de2fe208ac0130f0e13442318c272336321c64a8c8f12ba325c31288ca8227004c06380e71c7a2e8c08a8db11a1e2db457b81130247233c43e849b0546008c3d787ad0e161c5c3ab811f09a202e600989b70172262c4c389ab1252346c6eb887907d61964481411fa2ae041208ac1150226070c1e180c71be2045e16e8c64822b044c6f880130226070c1e180c70936319460a83bb071211ac0bc8a350c460a8a089c49d018d039e00980871ddd031e05180e719b6305402b83bf018e327202bc3bf05ae0b6402b83c31efa40f2063c0e719b6305464580a3077e0d541bf9141066a20b42ec8113018e3184295894b068d015e6b283c3077e0b6c16c8f7d20a60ecc630852b06ae35dc02b88c081cf004c05183bf022a21f478488cf05b62e945ce80b51c5209bc4f08c9d06aa0eac19a8337228210e42ec806b105a377435a8fa901d203cc07b8c2901cd045600980a3077e045408b905305ae118c64e9379067a0cd41ab887506023a744814117877e3df416c8c9d0752450208ac01301460efc41680c705ae32749bc835710ea1f94089833d066a10241808e9c8227004c1f6882d11a62e741378ba51c5202d421c8461010e377435a8fa901d203cc07b80e7843633c46e540c781460efc82981351efa0b6464e835507520fac750923880af003c40481f100ae0cbc03440a39a72028c1df80c71aa636b446a8c1522820ed414d83c2818f004c063871d01460efc3578f4316d22dcc5b58e2913c221946d68beb0fe230546fa89fd09a2403c06b83b50712003c1bf813502f200448e3833500d600ac5698439020603c410c821b01d203dc12b84990522267c2df8813121e253c47581bf14b228ec0ee85650eb225e437940c78146031c064c9f91aa5031e00980a3077e219442d8dad17d63054063820102f223dc2fc8e67022a127c06440c7814621945f58df513e236b460a87f1077e031c1f283ed05ae0244600806b193a10e4230833f01e20334089866701cd044e2df8f80819b004c39382a2818f36b460a87f110ca2fac1df83c322b6413495a80d7076a3df4750833f06fe471c19a8ad3005610e421488130b7e199c06384990199031e009870b0e4e0a42051c013077e028c0358dad11ae1fc460a80c70226188c3a9899f02f223dc1c48a1307ca0fb460084a709a2450421c8461036224dc35780f109262dcc5b68b671026) (ReplayFast.packedGroup 6 0x18f2323c82f11a23e3c5d286750c7b34340834629905e254c4a6869b0d4a18a48d287dd1736313c0e946298c2e23447c78b9b278a189e62782448c2f2e4c41e861711a51896417829124564d82250c6072446092a1c8d22b004a12843128e6d08a620bc153808522d2237c1c88d368c4b0094250922b0c490026004823e8c4b12d485e8edc8c4706bc356821a8943128473645ef96060b2416644a1804a12842f78621905e394c6878e3d15ee2e8c7188497204a469446884ab006634d2250c02508a617d44f5922b0f0616cc2538d3700d62ffc25089d88c2b4e9446645ff89ba074a2d9c8bf0b6517d601285f50bfe39b2308c769097234f22ffd22b052217fc0c8806f031a13b4229882f092e1244308925f1a6a31040628615170a469430bcb29048918564688f8f20c62e6c5ce89bd22ae313c4f0886904d9184625982c68bff20bc6878e3d15ee2db45d18e3124d61eaa2fac5f51cd9166e45881790402166a2fac0250bd217be153922b00a917a625c82c68bc3181c0148c6510c61454280459b9a7607046324025804a39b22b8c3c71a7627dc7a742e3878e22c4303802905c627dc63288631a72305428a8f651eea1b6a25dc7d711f10b8e458860711c9011625d847103c10096022802524560a442b88191031a04e409f859b206a12bc5799153189e0b8a2cdc491092e497c6e18c410032074c2cd8c4f086e2e6c9504549911a0a442a488cf0eb633f22d5c8151042311a012c045052248ac01285ab0b97126c02bc3bf07b2015c19b45ab80d641541574025808a0a4401287671ba2394a012c04509360efc01288bf0b560abc2de85c98b6a31e22dec3bf1f2a0f642dcc0d7001e0b642d045ab877e0a44915802322a61ebc2538b73016a16aa012c29124561da47c584b90b322da45b99153189e2a547e7802505c74ab4030c01903a50116915806105c617242de887d0b7222cc15387d508aa172c2ee8af71a1e33940c8818d1d0a234403c806d027201122eed035092e136c2548d348b9704c471e8ba31d0a28522e4d22b271d16f630282010b7227ac2d982a7094e3ac457b8d0f031a04d483e85a30bf500de01b8c208b73223425b8a3f1d620a9a2d9c9eb0b3d0b8e030922b09360efc2d983d900ae0b8c19b45b3877e129c2d983c28b5b0efc1ec80570b4110a621489331a163042030d22b00c23b746878e3d092e124457b8ba3204a037674280dc80c348ac2d68e531a1e38f457b8ba309364cf42db874d00c116de1df84a718f21a3475885b587b232fa030c3bf07b20ed41c480d71aee0d540be8bd50bfa01847348c8b07d63a7c3e945ad89360dec1df922b0b5a27ac2cf84a718f216ce34685af85ae0f6419b45ada45612e434684b90b5a48ac2d785b187b223622d7c4b9077e10e421184db09aa2bdc1aa8d0f029a0f6450945ad877e48ac7ca85ad07b2035c48283328b5b0efc21c84db15ee343c2d5c14d0b530f641c445a79a6a2e8c2d2cb85119d168e2898515006e30844ec459f8f0618145f98c830b3d0d4e42283528b43035c755459f9842092c194c51313b1060e0fe818280270ca4009459d987e004a2cdd2c700251666716801286230c4400942998532004a098c13100250b9617280128b2f4df400944318862004a2cac6550025164e9c0801281a7034c009458f8bba004a123c2470025020e04180128b1b214c009430b8616004a2c0c7a5002515f69c680128af74da4009402d805a004a2bcd33b002515d685c80128ae34c64009456d9b52004a2b5d1710025159e997801287430e8400945659462004a2b1d3130025156695b80128237046c0094557a44e004a2a8d2cd002504ae09580128a9b1d3c009454b981a004a097c12f0025152699280128a8f362c00945379e12004a28ed2e90025146e92d801284b7096c009427b84f6004a28cd2510025140674c801283c7078c00942cd859a004a17ac2f5002513fe756801289fb1a0c00944f79672004a277d1e5002513b6900801289d73cac00944e59a4a004a25fc4bf0025138e71d801289c3425c00944df8dee004a267ceef00251336338801289473c0c009445b9e42004a220cec7002510ae76c801288133d1c00944039e72004a1edc58d00250f5e72280128307060c00943bd8c52004a1dcc62100250ece31180128763189c00943a59a3e004a1cdc87500250e5643c8012825b04b400943939592004a1c5c96d002503e607c80128703165c00943798b32004a1b9c72500250da6391801286cb137c00943638e2e004a1b0c56300250d6e38a8012868f1c4c009432f8e1a004a076c0ed002503ae0758012863f15ac009430f8ace004a074c0e900250b762708012859f15b400942c98aca004a07ec0fd002503ee07d8012856b139400940f381e6004a14ec4e300250a4e38e801285231c7c00942778b36004a136c59d002509ae2cf801284a71c9c009424b9812004a122c5a10025090e6398012847f1404009423d802604bc69c42238ed635a20b6c16d044330546d6419b928a27120c5c3cd20a637ec230835712b105b61e6833a81ef004c0c58a4d14a236dc13785930ba103361c083b2818f004c06380cd0336057457b8b6d02da03dc38f8f430f5e1eac011875708ce126c24f81ef202607cc4f381e903ef223c0a38e9504ee0e7a0f9c0130eb64c920f7c013093e))) (q (q (ReplayFast.packedGroup 6 0x2d7c06281bd8cee19d424a81bc85a7066c01282d3075f3ac414f42d383360094169829e86a712546e142d381f2066c06f802508aa008c24a848f06a6063478c8b5d075e17b420c8417037a03148c685c50b8e437a0dec02308aa17241b181bd17362e7462789e104d6253c3ee84e7160216720dec36308aa4a842ce8a9916020b4c27381bc8b931ebc62882448b3b2ea452f802306c6306c0df8581929e360410a43af96ba03e478c818d091e125458c8fef231a370c69980c3018a192454b8b9b14ba313c1ba8dbd0fc209aa1a9c02314a2343c71e8ccb13c22db45d1886b0f5e4a8446789bf06c617b420c8417129e085410c88f9002a0ce45d5419b81be0d4c079819b237a0ebc57c8cd5020f219c08343af8336051409a8581004a0d4c07c859d09b638c43148439055e18f20cdc58106a603e42ce80df0336063c1d78659058e01ac1df85c90c950ebe035858106a603e426d8e31087216c20cdc581004a0d4c07c859d01be29346878cc315ee2db426d8e310c520abc1df84751916066c630864b18f219941d78cbe8b0312c425c84a706a603e4079859d0b02051409e91bd26a2195494d8aa508a620bc32383f707e619722c0c0df0b3a0d4c07c8581096212e4253818f00d6192c229882f097e01bc94d859507ee0fcc552865d234a23449d286468cbb2e945ce8cc513c22dec18e464b877e19542da864a8b0312e42538d0f1c7a2db45d188670c8e1d9c2c087ab065e185659f85b791a6233c41093a486a7167406f80250b6e06340c88135028a01ac30a83530ce2136c7188629087218f6236837b0cca0efc31e865d09a919c606f859d0b6e06340c8861506a601ac09a8af919aa219c32c92410cca4d5c083d05f065e041a332c3bf0b6a142a32ccaf919aa219c57b8ce50ed23e2c0908581065e2cfa314d02509b611241894353826e04f416392ad0032005c247814506a618a45798a5d189e0dd413581d3065e470a314d0252241185606f85b7031a06442ce84a70972490430a863d105e4d5c4698ba326be3354197836326b11856255861706a704dc8de8019002e2ad40de8b9b14ba313c1ba835304d506f695088d3119e20541f8883d107e06f413545b78b3a037c0128a4f149a343c71e8c4f1ad6330c57b8b6d17464094433861509b638c42248629062611d4239819b0b6e19540a28dde8cab22fc31e419b8ed2066c4ef4629a542234c24788cf102a34d431283f08c2b037c6878b6d10ce2bdc8128e3d1746167425384b9095618a43238f130ece1a943d5832f167e2b441f6864b105e469430a464b991605f61df8c611f4e36fc0be8cdb182a035a323c8bf249618f615783bf19b630541c183b506aa1762314c4ab0972343c5b6886715ee409471e8ba3149e313c95088d3119e2054312860b1725189641e8245065e0d8c24a8a0c8b3b0aec06f40558b06008c22a8a4119c6015445f8e73029a167428583ed2536350473b832f06c638822cec583031a04dc0c880791d8a2864739802308aa185c6a08e771d620d8c3b191c50b39185e25884ab2241160e011845514a2343c6658af716da3ac42f2886b10ce1ebc255875d05020d8c59f821507ea2b4206fc0250546037c01282ad085312d47588af71a1e339476e91e101d245f443d40df804a1d0c06f842913d60a8c01b82ad105e021491c4429804a037c2f482a281bf00941568583004a0a8c30b80f9077e322c630874313d600dc06f818f00d6188466d885f182a2d8c4098e091cd210a42354621877e31e416b83d9211d185e2c189eb004a1d0c01b818d01be0ab201bc135028a49043c186051e4a17e43e18515006d037e2c180251a1e38f457b8ba31d62179425384ab0b66182c1df831307da336c60a88bb01be043a305d2a101c9160e01285830546009407980e9055a17d625c8eb115ee343c67281210b8745f44c64583804a0a8c01282ad0acf12e422a8eb11a6e2bdc03c8d0f19ca06344c7935111a6233c410860a87f720a455d4391967a1d8486f410786c62cf2012ce6d004a20bc08383fb174a469446887b707210fee229922b016a34342b385dc8723114c91588831f360fc42c18ccf0bb9041e012882f07220a442fa922b07f6170c0838ded110e2e945d18f8f04a202d466a875f0eb201ec037818d0f5e04ec8aa45c3905e46948d48d03173601ec037869b0d4a313c2b18244820f20bc148922b020e01ec03785c3274a23445cd8c4f08b5170e5818c4102760c3c0c68a4f1a1e313c5b6826d0f5e1a9427341078c4220bc2298291245606442cc8251149e2944687875f0b861d640198c4f13c22bdc083826d235e2cf21fdc025105e0e4422982910bea48ac31291a900f601bc9a9818d0c2e1f141fd8aa9155e2aac5568c4f19aa2e745e087af0f56234424b869b0d4a1fec9e2894d04da23e47e884e687f748ac01285f507220a443128453105e46a403d806f26a6063430b87c90f8a18a44689063173a278424b84910bda2b9420a83fb063918a691580250bea0e44148862508a620bc8d4807b00de4d4c0c686170f921f143ff87fb266e0c7406283fb0c4e2eea1fdd22b004a17d41c882910c4a114c41791a900f601bc9a9818d0c2e1f144a9894d0d4a0fec47c8ba91532126c16a4617905e114c31e8629178233948d2861711a118f641786470c2e46946818ba50d36) (ReplayFast.packedGroup 6 0x3a5c68c418b80ce0054149818b028a1d9c3d58b7316d602d47148d0d13c20ff46d687f106fe01ac1578bd50a9e062422a80b701e628121bfcdad182a2d1c4578e69238e0dfc08743fd9c6212fc1c3c4992535062e0338b47115e13441c3900f1b5a30542dc408f83160abc7be82d9011d0e1e03384d1168e22bc00a829f08a60a4c01180851caa1ebc68a80f316e62dac09a8141198a27841c485951e360ba454d8499043f0b5418d4067802a0a4c14c8067028612d46218d3d15ee2be43b38d0f19aa181c275905f097e3a5c5eb406780ce181c66f879500523de40e08dac81a345f49054067802a0a4c0339153053d019e00a8147095e12a40338d0f1d2a063c074849915a245f414f406796da13ac9cc83af02124ca2012c6b91f5500562508015004a03e41c384b500ce3a54687848f15ee40d410f8d3080cf00541c384b501f2019c06889e913660f4c1fe438781f2034400a8067004a0a8c1c38e951a1e2bdc5b690350b52431a1c3c6070f2a00a47bc838681a30344250c0671a7103460128067002a06d415184bb09420f4c06889b2897703e474a824d1a1e10fc8638b6d0b51128600a84b701f2019c1fec68d0bc10ebe1b19078820f0cbc046c3632029005603380151a7100de25f813b028234ba00ac01500ce009407c808d006e134425d84db1a6e2bdc687818d026a041c042829e820f22bc1e38e7b071100de033808d13d203e400a8037020e0f1c0e182e318f2051425d88730319041e7188af715f2343c66a9357020d0b8e30383c70c39023601b82e30eca023400a8025075e2be466a886b053d0b8e1fe808d81f2005401b80670ed2023417181451e26063434d86a5092a29346878d6b15ee2db40db902507aa1eaa046c4531c6229043088af70d361a941978d0f0119005603380151a710fee0118085043500561fd84a7006e019c012849509420054457846f0bda102c287829f01f2019c78c83c70386045e23581168a1f00dc2508015092a0fec03384a7097611bc2f684170832009414f8d0f16da167452889e11996008c435821512a6253c3af87d70c9e4b52267c023043112ee457843908a6045e1e38116802b125407c84ad0966370c56885a916e602d4267818d210a00fc6208015003213642d48b6b13c22d9c6618b69189e12542879317189e143c5e9876509760d8c328855104ee23bc02e89830b8e270225dcbad0c62244c4a984bb129d143e197836104ed12861fd84a700ce22c428789e90f2a2fcc50589890941143e1fd83fd81f200dc033802505c60a7c07c802322360d8c65943fb806e019c69c84ab0962087e07c8067092a2b4430a8b73016a133c0c6806b028a178206fc4a7097216ca01bc0670ae200944fb82ad010a0a8c22980371d6234dc57b80f91a1e48b201bc0670ae2009469d874313ee0ab404282a308a6129c25c8c2b096212ac2d98c83006e34e46bc8c2101f2293c5268a510f8612546278db719962aac3ab8fb71a6a2b4471183fb0c762c045858b3f0af60d842e887fd0a1e00041664067804a037c03383fd17362e9452e8c4f016a2a546869035043e3ac426d8e31089217141898473053e16060a182851dba4784962804101d24ab210fc0df00ce0ff45d28d0d1746335471480b5004a12d414f84a9096a40d422a8023026221ac10f8d350cee0fd410a43fd80ce037c012887b0b020ff43148af919aa185414f4629804a037c033887b0b020ff481a84db089217ac1898473053e050c30a8b73016a2a5476e91e1050a01042ca461590ce05643528b3f065e1cf20acc7ad0f5e1d740ac45eb891e03721fec30308aa008c75891531cee2bd419783631996278459f86770cea085410c894f00f20ff40df45818bd6019c06f8025096a0a7c0118455095212bc25a887b0c2a0c4c1fa83f70b0216a41b68b7300da02d42ca8e948b03008c5368b510b022dcc5b58e2913c20854973867d129d1606011886b0f5e0cbc3bc86770cea160230ac4a9095e4a8424a8733119d0b4e16987ac837b39dc0de8d408bd7009403381b501be12dc0cd829e8b8b03e424784cf1d2a06345688d3502722c8486a8019002e074c1358375065e3b6a0cdc1211d61019e012819b00ce0a7a2d4c59d262e130a2cec32f2519130e3d687af0eb21d7c0acc363167d019e03381590336037c0128455004616742618eb122a639dc57a832f06c627842e285a916be20bc2f545c58ebe18522cecba5173a2e8c68689e119aa1712261d24b00ce05640cd80250986066c0ac806701de16a2033c02502b2066c06f829f08aa04847f78eb1095a019a090caf715f2339466a859d0241019e011831307ea0fdc0338121173a2e8c4f08cd5129e26f44354067804629b42ce8b7316d638a44f0806681df03bc46945c588aa008c758886b0f5e0cbc1b184c30c621d7c33a85a9105e254a261c46f15c62bb425283dd098516a61df84d102f222fc2d4459d804621ac169c7af037b0d8c8ab41598336009414f819b01f20b4c5798c4f15ee339406f8d0f031a064401f81590b3a234c40a882f119e4a8457c8cd5004a2d7443591530b9a0cbc1b18b9316be20f40de4159a54219248c38121149605645818003018a0b322cec19b004a0a7c1698af719ca234c41788cf01f2037c687818d15f233540cd802500462d7443587af137e17341978363231a)) (q (ReplayFast.packedGroup 6 0x45f425d40d18526454c0118629096212ac5b980d116b101561028123006e048421488bf002a0154302878307fa04d409e81370bf215841858e73032201e450c8b05070e2bcc57b8c4f19ca4a841664387870e3ac2185c455149e29446878e3d189e332c57b8ba3048a09ac1b888d3068e0da458288210c620c2c27343fd824600dc090842908aa081400a818d149e29446878e3d189e332c57b8ba306e2234c4678b05102a20845c983fd107a0d1c1b482cd04d618c4185c0191c45048620c922b0246005401b830b05460a4c01181211a061fac40a882106610c2e20c922b0546048c22a841901e6081400a80370526454c01186291a062da45b98b6d102a208465e80b51c52343467288cf0926126432388eb13420c2c0c7821912921912185c0f301d2048c00a803700da45f450c85ab160a20f41854419802a127c00a841905260a8a20cc419024600dc00a85b9102a208415180230c9110662dc854f006e208440a82050246005420c87cb159a2e44325818d032245f409c80c51726091459488ce8c97343c71e8af71746233c0849035113d10660918037083200522dcc123002a00dc4698ba319aa192a2a7c123002a00dc2d584198546008c31485c916da20f466043fd831a293c71e8c4f1746091441e88ce842f08bc12d4205824600dc00a83fd068e0da420c88210a9e05142dc8217031e063410283ff00f203a41c093a51432256c318464f9116233c5d2863d816a34342b1c3ff040d106622a88d3174a2e7405a8d0d13c20ffc75884930932268c56884191299153e2a7801487fb048c01b801507fa18f42db83ff0b72153e24f854e87fb048c22a8037002a234c5cd8ba5173a313c05a8d0d13c208141ff8eb109261264568841912a6253435686a11342193c07480f31432158c1fe464f83a609140c880190ac5153e00a80370246153c325c629054518f601b8821102a048c22a801517362e945ce8c4f016a34344f0820507fe3ac455b8c47274a124c24e849905922b441228277206a106407480f3069a28644238b051342139c356894e87ff08141ff4629804613aa2a7cb7316da02d467282050b6e0ffe2ca83fe8247005431e8015227a153c0918629006e005468184eb102a20845b48b7316da192465e8d0d19ca0dc44678b050f96191c41d883d11d60c2a2a7c123006e00542a785b90b66314a324c4eb16e634343f583308c8f2694249849910761f2c8878b928283050448e4629802a18a431ec29304a60ab2314c123006e005431486a5227918a689e869b0c52234c5d28ba31a1a33541b888350c6118a634d88151042251c314883516d22dcc65e8d0d134a0dc44bc87ca8c5318c459e837107e22bcc57b8cbd19ca269441d88ce8b8b220416485d2842f2cd46db8d0d1732085a2dccd0f1c7a2bdc5d182168b670a4c8f7454f96e62db46868ce5042f0dc4077412397f60052037c015006e20bc4698ba5173a38a466289e100de115c04283230642048c2268f1b12aa23ac8d480e901e603e491582d5152e2a6c1ac8303009a06fc10b4123806e005441788d3174a02d409184ed0a9d048e0378023010a00dc4178123235116a61498d0280df01bc9158015006e03cc14f854f905e234c5d280b5058e126494d91bd097d01be01b801500de0a9c41788d3174a02d49ab8387058d01be41788d3174633545d280b51736313c1498d03075e1eac2768191031a091434d806f2789143e2ca84930932105456843fd960a0c2a06cc06f271100de00a849d006d019e5ea8e1e80c3158426e826c806f005424f8036808318cc11f4037806e34ec03383fd00c206d491488b1008236b4014850f0f9a145461087b30a0217cc70080d917a90106033806109720ff400a8499092600dc2298e3115ea2bdc6658d0f09da153c0428d37031e03a48de84bb14be075c020454f8da2143e69d8dad0f9a145474743fd802a1264249803700ce01841fe82ac897734d46998d2f14b2075402044a1828a1dd425c8d6b1b6e392c14585d103ae0d841878cee87fb11540a284b91d62281c5788af700da35ac6878e4b031a075c047c59515a1018601b82a2808308448b08218806f005424e8015093e005403389fd07fa48a42be8b73152a2da4627829300c2051472581b70926126401b81d503ae0f8c5688a7f0b2a146c122830f047500de033801513fa0ff491487650afa2d9c661806109723f9c0a28b73152a06dc725803716da2da414984930932010407480f31a5a29fc559823b069a18bc316897506c213dc218906880830054033857d16e602d45b48c4f05260624020824503a60c3c48e406180ce00544fe83fd245200dc6a9857d16e634340478061094205042ca8206894303a400a80670526454c2498023052612cc0688d1480c3019c00a89fd07fa0184914408f855e024446b83c3011d018624c84930afa2dcc68680b516d2313c1498fef031a064469a813b0282018469740378afa2dcc68680b51c6213b47f784ad093200dc69a43fd80ce00544fe8293053212dc26d8d3d15ee2be43ad87610eca343c66a86071c0e0ebc2768b3d21aa12fa033c067093e00520c5cd3b13e20f346ff4067802a019c15182ad093a34ec4f88d5313e23a2c22a8a1720c9019e00a849d00ce22bc5a3818b24520ff440e80291b5a0dfc60a85151c72273440943fd8c0e) (ReplayFast.packedGroup 6 0x5436780d713ea005c0578a4f1c7a313c5d191870c0a080403487c313b2029438585131ef215540308d98815f005436780d713ea005c0c6819100d601a40a385ca80d3181410083290ab9005e00a81410ed212e400b801900d229346878e3d1ad6330c57b8b6d1746136c1078f8b13be46942228363065e2d24337866d051227242398b4e80d3050400b8019044a00540c6819126ae04dc5408b4b00d20c6421d84451a6a2ed425c876911a647345d28b99152a330c2398475051219bc882406989721da43088a4109b60d8c1978af10d6e35ac661866f0cda0a247e589c48033008c2288a40802f089479984b902821da400a8aa701ae02bc00b8a4d1a1e35ac6618b6d1f16277c1b1832f169219bc336828d051227144e4813708fe20ec6bf8982802f005455381411e6602bc233822509721da406b818d0322053409e8137255a0064159801716562dcc5d28be704d6074c4ef91a306c61b8477085770cda2c7c4e28bcf091e4caa00bc0d7002a119c159813d026e4ab400b8011055e12e455e8a951a1a0dd426d8495091e0cfc691840b08220a2411680e1001a0c0428b81ed025a01a473a821d04e5038636a800f01c218cc289855b0fce08fa070c1fb04562c9c13886390b0a0382159d03f19b502be00a80d7004635744ef8a41077e2dcc21c843d0bfa02d405781a2844b05043b48015154e035c148849b0b323e2c308806b16e610e405a8d0d0922125c2d89357041e34d20a0c4b90282089415684511d91089600a8f3301ae0acc0c341dd8876497a0c3c6cf0c0a27d40c38b25044a46649718440830f181436789f50a26145428b8c590c7246448cc845f11890506799814101ae1d0c00a84b90d9e27d430282ad261618cc8c891990872117469b88c50a2a3e820a0c4b901ae00540a087751116394c2488497149a343c71e8d6b1b6e330c57b8ba31c963a044e484db11a21fdc20f8d671a45050600a86cf13ea18148a482b308ce427c6f0842b0a26316431c40d7802a127c06b814103ba061c151849d05261c1c2148e95149e343c6278b6d0f5e1eac9cc875f0a39061e0a081dd01ae061c2048324830f07740a18141093e0ab4042818705df343c57b84b51f9107760a0849f03ba191c15141dd802a035c0ee89ed08061024177440381ae00542744325893a1c1a0eec14103ba16ec2be832516e507760ee8141093e035c151849d013d07760ee84090b7507760a0801501ae41741774141893e100c2f9829302823a542048d0f16da07720a0c141002a035c24e8419878e27b445788e50996154c1bf41418be6100c2be8b73016a2da4627829303a60914187818d032210640a045f381ae16ec24e818a8b77035c24f8015054606d4274c49d0191100e00a80d7080627b41774403802a035c30383fd08321b54157849d08090ff600a89f905df127492340d7893e0ff406b8293081217fc1fe80d70812127c0ed84e881af0ff424f80d705de0a8a192c0b51a1a03640c684ed027634bc18242ef828a16e40c68ba51a1e16ec4698af705de083c08440d7893e0a8c00a86cf07fa127c0a2938f031a38f45d188cf0b76234c43e888b110e4b4c4f787d5093a0efc02f8cfb1a0e17f4493892516de01bc3e9810317aa4de463c832701ad017e1df8463184e31e41aa810f00be0c945b78c9c80df318c03791f087fb127c1fe8403052610a42f9829e8c8f0a4c2ffc429053d17d65278d0f1c7a313c5b68ba303a609143d787ab119e234c41e863f22ae4b6a2f9c3fd08060a4c21480150b722cac5b981d30f5e1eac41a863f0ec62d222dcc0b51a1a4d5c10785678926126469a454f852615d47c5861116da0c646b84429804632ca201c3fd093e0ab430280150d9e114404281911a6e38f42538ba3119e21f420184b90545100e4f7878321ba0e8c3e143fd893e0ff4274802308520a7c0118293002a3b740a18a4f0806313c3b1875d0a3b074c31f8b4888530ff42748023055e1a5c2148293002a153c26e93110a39153e0e98b2b016a053428ec49d162913a614980150f5e16a42e48b6916da313c67281d3119e1f6441e87f325a510a6149849f002a106414f87691f1614745b48b6d110a21fc6278ce503a6034446944198526008c3d785c916e602d4686818d0322081c062917c87fb005424f86cf0c0a0ff490489ef0f060a8c3e18edd0e160e8c5278513189e17fc2aa43fd893e005436782ad0c0a0ff445f89ef0f061f0c1d187310a263d142f9885504950ff624f82a3093a127c00a86cf0c0a45245b783bf092612641fe8a4f1a1e38f46278af71746353c10388cf11a634d4590888510fe2e1406887d503a609ac1cd834726f215dc16c8e0287fb00540c681911ce601ac03c8d351e02179426e87e715e60e6c627883903a609ac1a38eb6870f181c20240c99a760322102c3c71e15048e00a8029116236b401b8c152282284a090c8cf11a6221443f80d18fb24b4a037c65f080d01560b89126806f05c4274800e802b04840918037002a159c07480f30be9005602a922b002a00dc091812100aa03a4068842900de03e41df80e3040a0c2c0e3813502e205dc0c7800f05b2423c0fcc3bf03f1071e3c18605077e22fc2fc85fb0a16144c28b83e705ae0e8c3828c9d04e60d5c0e3800e861703cc074845514a2343c6658af7204a3ac4255849915a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c100cedd199e310a0f6c9e70872073497188b283bb1b544f388bf03da39d40ee820b040231e447f846525c6152a105ce7513ce1e2431c88fd1ede180c97d41fb802a005c030800900f2035c0fd820b0f2a0cb410e8c8d0e91087636a89e709920edc67d420b9dba343c71e849709222bdc5d1820f234a1edc7428e0c83f7126c0ee88bf0daa07ec63c846512dd07ee3cd81fa84031b544f3874914164bf497141fb93ce4b042a689e283bb22fc0f686d503b907b636a89e7158e3d120eec8bf13ce336c563892525e501e60118451010a10a40c88d3706c60cbc5288d0f19962db410c87ad0cee0a045af400980c2035c00a801713ce01e436a8467055e436c8cc92e319f6341c492814107622c942af80090a51050631c8789065a0ae4124407980c2005c06b801500f20504671938f0277279c26881870e6e39d45fb89270f2604ea0c3cb71209226dc47e90c2828301e400a80d7002e279c09c81410f2a0cb40a68463184e40c49d88f6e829b279c8cc8d1b12cd0506030802301ae005400b89e71dba12d40a18a4d1a1e35ac57b8b6d1ece17943d687af02b2431c3858c8b16e21e6c878413993ce04e439b8e7517ee249c3c7813b990e375a09cc8bf027231e447f8b71209104e64f390dd16e2412497589b680f30184011801701ae0a443d78b73016a06440c6813900f2338c268849b277216b209cc13922fa04ec257925e82770a4401192af1a8101e6030802305221ebc5b980b5032201e40c6801701ae22fc09d84d1093616b209dc02305221ebc5b98d0d0bca4d4492f40c58f5a1d8c0ac923680c3005406b8017018a0ab4030803f054e04867298d0f1c7a2bdc5d1811f841e4694068c4970922026a062c061002a035c00b803f010a11440c88d37149e294471e8c4f19962aac5d18021092e03143bf82a280434694228890108de026c20b84150432084418d86430042034416a88cf09360ce49d240d1952e2a6c2f78a3a818b1b3c4f383ed092a322c30083e880c3035c00b80150d9e375c4c583e7007e4e3c63c8c95192e326201fc6cf13ce1e0c30287c313b21cbc2898927247a22cc02c89870495005e01f80d7002e005403080c5149e293468780af189e35ac5b680d10eca16743d687ab06c60a445a4866f1c960a7a083d199047d01ee03d914c81c304ec06cc30f0ba1034600a86d513e6181c92389b30416488c1e981710aaa22c426e85f70ac209aa062c03f00c2035c00b80150322063403580850daa485c3b280d9028a34e404c8af919aa1eac148829e813341448634061807e035c00b801513e601846878af70132031415381b50cb60322062c03f01ae005c04c8015010a1144503824d0546126c0644099802a27cc1189247030e0f4c22891630b350186030818d0322051404282a680c3005478c8186807f00fc6878b6d15ee29346db80d7002e00540308099018a051c3b2859d113a1eb43d585d7004619aa062c9f30c0e491c06082af24462c92060c02305a6041204cc9f305c61d943d686970046119c67d808d897a341a030c0d7002e15c40da8e6d054500fe06b8017002a27cc0c8806b007e1b542338cfb1a0e12f474a85e0807f035c00b819100d601840c6803f002a27cc03c8023011a3a5409c924722fa28640828af919aa1eb408387ae811b035c00b819100d60184011818d026a00544f983c705c6070c67183ff0eca19843d6812d16e634340824061802a34ec36785710aba3a549114017802e222c8c18017111601843b2808d01ae00540c880d9010a2f444678b99174636dc6618cd50b3a3fb43d583630cd62d242e7866d0592371c4e084ad1305005e0468061002e0264057829f052217d2057cd0f16da2bdc5288ccb010a11440118d4f085234dc10d87ad06c612b41fa900c813302340308017031a0644276803f010a02644468139188202bc14f4099807e31a414f8291018a09146278b9b11a6124418c82910182031404c862715e5026626d84b3092e0a442e4824516562a24134864320c10236046919700c20234070801701ae3a540c8806b00ae2d3414f408d81c2018400b80d7011a343c71e8af716da2e8c14f80150046353c3d787ad06c6455c08f8d8d034602647b6408d81c2005c14f806100460234172888d026203441b1839081a30b942ab408d811a0184011819100d6063400a8017231a02dc06280c302421724082836322ae1eb48e690df16d221fc4428c4f01a209aa061cf6d077e24ba046c061032201e4011818d007e10e406182e5096e04e473b8d4114320232061c015184e11b423180610046063409a801701ae463406180c5025a17241b18121092a0502090caf315ee313c672812104d505060118d4f023e34d43d691cd21be2da45c28a5d0fb60dd2096c3c3077e0f646a440e180c20a440708765111633fa070c061052200540708a4f1a1e313c5b687af0f56008c3b0875b0a39038603080d7002a064403580e108ce126c2a485b081c301840c8818d0522035c01187af16e634346a780e1025a04e48be925e825b064403580d7093616c2070c43909b6129c25b849b06f616f2030c01700c20a8a052d10d194a4662030c061002e029415340d9831a13b406c8384815f233c5d28d0d03ba136c259925e814b021422881911a6e124424b8e3d096634d45d18069a34a1692030c0170546) (q (ReplayFast.packedGroup 6 0x249420c80c9248e021401186191e1a1b2426890c313c50036004922b00de048c0ce829f00de048c004800d033a0a4c04f80e9002a050c0e38b73174a2f7441a87ab0f5e469474287b70ec62d241f88641179e112a0cec293004633741264123801a01bc021c00924560a8c3bf82ac801b01bc004922b01e603a40068123111e233c5d280b51456343402182688247027c037800d0526002491580e9002a06740918269853e0936249829300460c443d784db16e612bc24c80b5026234d20cecaf71a1a339474284930339048e037800d013e0a4c06a8143096a002407980e9002a124c62183ef1a46103c6c48883033a02d409192ad031d06765d28bdd16560d7c4698a450fb2004c13b93671349048e0a1922b01f203a454a8a2b1f9e1604931875d150608ea06ac29300460c44504400d802a01bc04f8009245603cc074800d111e233c5d280b5145634341518043828e12d46bc8493073e136c02183ef081e0a82006c9ef0d9e00843c18605055a0a8c00687c30746144c4938b1d033a341a037c09f001248ac074806f01aa048c1268a75053d09360a285b3038e2dca091c0d500de002491582a302460ab20e3c0b51a1a0932091c145010a35e491c8d0f1c7a124c24c882515ee2e8c2f2809a81ab01bc04f8009245603cc0748015117e03541498123053e114404280230f5e09a468a4123802a002404f806f117e48ac06a829301e603a406b81c7048e09345278d0f1c7a313c5b68ba302450936107818f00f6036a123c20f04434d4406d41ed99f6341c4928d82838f0a4c5798af715f2313c6728cd50247469446788d3106a1ebc3d587f30cd22e4c5a4883d0c7e09da06bc451010a008c6a08d150f5e09f412640d58d9e27bc3c186050f860e8c3988513124e3d149ae848480df027c004922b01f2038c00a806f0526035c06a829f09a2008c3d78b7316da02d467283ff119e4e9443e87d5048d035600a800901c603e4915809f01ae01bc14983bf028a1d9c2d98dd316da01ac6728123119e17f419d833d10fa305416d82d705b21f4c63c850b0cc2003c4ca80d506b9035e1df88bf18e217f406b8c7905ae043e64e83a7066901be004922b00de0a8a081c3bf08c6309c63c83551ac63272037c00901c603e4915809f002a1b3c4f78103077e01bc0358bd51af20d5c71e8ba3119e21f402f8cfb1a0e24946d18c9d064e043a037c00901c603e4915809f002a1b3c4f78103077e048c67d8d07124e01ba091c3bf0b1e017a081c2a3004205c40e3409f801248ac07c8103013e06d415182930532048c38387650d99048e04f8103001203e491581b505460a6414984b702461d9469e4123813e002408184b701f2181c1fe829909b62be466a84eb0d2e008c1578404813f040c004922b01f200540648123013e15f45b980b51a1a158c14f857d16e6343405a8145097e0c12091c103001203e45a380150246119c15782210675048e00a8103001203e40648b47024615f431e8b7283b724844e14103820622344678ba319aa06d4004922b0546076c275410383da040c998857c820707b4081854f001248ac07980e9053e09c61498451010a008c68a84eb04d331a4023824d96e638a4267410383da27fc00480f9002a0efc126864f0205093636a8467055e184c67d8d070676101c219880f23c5040e00480f9077e00540f680e3004613ac2d48b7316da005c6728179119e21f443f888520a64b4c2318c010206429a0f6c1ed04630024116d22b055907b60f6800924560a8c04280f30972005c7e48ba515ee233c4698d0f10fe063c9a892da83db002491582ad00120054367922b0c9e18148a482a30c9e002407c83bf002a038c00b8ba5119e234c43e887f110a4b4c3ea80d7024213541f28d6506ee1982090c0f9077e038c1aa8483193a0e6c16c884d006e161a06bc3bf00aa2f5400780c305b2118c2d081f91b7d0086302914917aa003c2af855d09e6144c1d1930a802f03cc07480b51a1a170c1034009802a035c00b89e70012008436a821d14f604840f6822d1d2a343c57b8b6d04624ecc4508c65124a341c4ee843918861322118c0610daa29ec10e89e705221eac3ab87670992282c64688a0845b491c1e989b283db005406b80170042002436a89e708ce1b12090c01501ae005c01080090daa29ec10e89e7115e131c5674021802a035c00b800900c20084011812108a202142148079264634dc1b682911a1e11bc257831316da130c8634121802a035c00b800900c2008c01081211d2a338c6878af716da1ebc261870b1d66061c25384db087a431a090c9e719be26cc2f08c650656249498a4061833e0182010c0d70012005400b88af1a722d54228808500423c6469b8495091e2944665806119c61914267406193ce1ce4632402181ae005400480171a722d5403c803e801307b49c7802102420a7c01081ed0012018400a81450ece3c4c0c68a4d1a1e38f46b58db716da2e8c2ce87ab234a37b41b1866b16921714070866f188e0a1c6be84730475048600a80d7002e00840f680090242126c112c4d1043a279c9dc879b13b9087636a8ac683f71b544f393b914f60f9c4c58c6720924424871402183da0024030802308a202140c88d37149e294471e8c4f19962aac5d1821b07ea00820f6c00900c2005c06b801500f21b540fd81dd03da) (ReplayFast.packedGroup 6 0x193418f84ba827f061c915818b054604fc0c38009105a1abc6558d03173a0de413791588317061c0c5822d001204fc044882d0d5e0b1c91c8283239904fe0c380e30012031c0c580f301d220b411686af03be3c3409f8b0924e2001a0efc009030e038c063818b045a1abc07980e900e2436450c8b0f027e1d9c65c85b6827f002409f818701c6031c0c5822d0d5e03e44168cdb11a6340c8e687f1173a0de43b1826f180d061e0c3800901123e220c3c187043a00240f2882d040615e414f800902ba2bdc81a8bc1043a04fc35a845503bd080e0f2818704060876004882d02ba2bdc7b9820ba06a138400441e5830e00244168f731db9061e10581e50012061c063813f105a064412885791c7a21f41df8b6f1746403c25384d102b62c1c65d420b83ca061c101d0a900110796004882d235200240f281fb852237020f2c009010e0a9c0c3c009105a061c3578d03239a234c1b1832f0ec62e940e3cb3d016a04da0c3c1c7030e0ab20e3c009105a234c24b8491174a02d46868137204d061e004882d19f104fe09f81872456071c1514187830e2fec0e3c009105a234c5d28d0d204a071c07480f303ba088491c41dda04a002486c80da838f002441688d3174a068e6869025016a04dc2b3418b98fe00220c3cddd0011043e071810e828f002435a8087199609bc4f0821b005a42ec0df41378012063409b8fd8827f002441686af0b5104f625c8e04824f23fc4b240a58afe329c1f54085861e09b202cc743209223ec47e83951f6e21241248c3880a7325c010d049136e23f47db40158bce278a006c2e118c1002600480f9001a34e40108009245603e4006801500a6021436a82ad043a322c0528059053e223c25a813e80b3279c02c88b31cea082c97982492091029600a800d00a600249158085055a008407c80f301d2077411281450ece029409e8127087611140c28b3516e616743d583811a85049e26d8d3d15e20e04197866b024d04fe074813d0ece48ac07c80f31d7610ec2228185264d04f63b38f0d1cee0c648e640a593ce087464584a70dda39d40fd408580a6008400480f9001a0054052813d027e02140c381470f2a04ea0c3c45101e63f2475d8af7129233948d2413b894e1032042c085031e04ec68784a715ee3f2209fc02323fa343c71e8b6d17464694062413d814a014c010800d001248ac00a803f0546223c9b840a5801a00540298021001248ac07c80f301d2029401180d709a204ec0918b73264e1eb43ab85cd0819048e22880b51c52343409183ff07f63f2457083f508de129209dc451004602148238d1314a2343c71e875719962bdc5d18c8b07f6133c7e491a50e920fd420b846f0135035e011808501e603a422880d706c60cbc58984cf14ee332c6878af516d6411c63e8fc8814b279c367874319324ee403dcb9707d1014e004922b014a0a7c1188021001a002491580f901e603a400a8769097204ec21d8445027a04fc43f8885030a2dcc5d28f8b234a0d8c197866b188e2d24469859500f64d443378315031e014c5284185952a3f3c697831314d611cc9618288827f12e43b4922b01f20c4c46784751e8104f691580f901e603a40648131030a2a541898473036d04ee25c82310ed2008400480f3002a290430884db06c60cbc5788af7169235ac672866f269a4694467828d10fe28a2052c021001a002491580f9014a008c22881311c5234341fd8d4f1f920fd4256831282632dcc5d293270f5e1eb49a691a510fe0d8c26b412388a2021405a8e29208e011e267804718d103263b489df1a262db409e931e814b0084004922b001a00544fa86cf0e86027c064930a813f18d447e80a48043003400480f91a720054004922b01f2003404f89e70206008436a84671b55040e4f38103029a466447f90c3206209242c58d068207279c2318c2720624ec40c340218576008204fc09f001248ac0da829f096e223407980e91d76111c21e9327016a28ac0988d3508e211d41ce8399027e400c3fc880311a24ae44e1409f801203e40068d390042048c011800901f2038c006922b1916005404f89e718c204e409d81031e1a300c0a686210bc5027e01081230046002407c8015001a027c57e837b02f2336c14d90528247002407c83bf002a003423382af1ff1027e00a800d001203e41df84b900421da4071802300de277c5208a8b16e610f42fe8fcf0b2a068a010c00d001203e469c8015001203e4915800d13ea1d0c3678021241200fc5b88c77111e336c47e88cf124a3edc5d28d07196e343421c879e80430034004922b0e8600540108b711931008604f8021001248ac064c06f0545027e00480f9077e0054367800d13ea119c1578d070676203c66d406f91164c9c25c80b5152a34346bc8e4b0406136a010c00901f20efc00a86cf001a27d4915837b0042336c036c17100870d5c61b400d801248ac07c80f301d2005404f800d13da491c099806f028e010c149829900da0a7c3b384b51a79010e064804300dd0326006800901f2005404f89ed248e01bc0a3813301e603a40c5829900da1b5423389ca80db0a4c01187af1a2a2dcc0368d0d1a5e124c26d84af1a6901be006800901f2005404f89ed248e04cc91580f301d2032420c829300de0a7c0a28767092649140f282a080df005404f800901f200344f688af1b5a))) (q (q (ReplayFast.packedGroup 6 0x2dd40c88d37104638f42498499087a169a070c9ab12ce274c4e789d10171028e62387cb167e370c34f8f1e809f008c0048c7b13bd01361ec8e66809701340c38729009e002402580f901c2028c7a6832f0322343c5b683af0d5e1eb457b8495206a13ac52889e104de123c8638dc3167e2eb433986750372150a025c0e10146013c004813f1066114c02581a306f247e458d80b5198a34340c78321071e38c20d1c13f08a6002441980a3009e038435787af1a2a33cc5b9838f198d012e09f804b08a600244198187014603840c88d3714a212a425781a2827f013c070804d027e00240638eb301c63d32070c04d0012021c04480c7036603820dcce17129d038602680090146021c02786af027e3acc3d78b73016a3434105829e8147002402786af009a028c07c80e1011220cc0c884531dbe123c24a8a511a6e27845308953137a17b2070c0a301f2013c004804d018e04bc07081b90322343c57b8b6d01820a7a0dcc009010e06e2070c13f078e03840e1804f009a002414b83b3090d06e602680a30012031c0d9c12f053d038624e80a38012013409f80e101c6028c69c804b88a600244198089009e1abc14984eb19e6012c53080da81c3013c00486af01c20224419845303223d3469b8a5105260a442378a6103472aac18983f30645038609f8d39009a0024063804f0526127c5b78f4d027e01341808009018e2d1c0358f22817b15a447b404f809e126c02682a2809f013402782a281432d1c785404f827e4882026c04f00120134044915d23c101360278143027e002405080e901f201343578eb31e8634545b98d0d03ba34e2026c0a101f203cc074804f036a04fc4f88df91a72124c24c80bd1af2285c5268a51087e35ac67b826f021234d455a804d1a5d02f602784b5245603e407980e90286002403881dd21b234bc5788ab715a22a046b58cf724c6106c2c482850eda08ea050c04f028604fc00480a10d5e06346878af716da40d430a87af218e3aca050c0a11d26013c0a1818d1a1e2bdc0da813f13e237e481a80e11a72013c0a1818d1a1e2bdc528826f149a33dc6b584b5092612641b88d3515a22a8c55a804d017a0b2406588e108f2226c17d40bd828600240c68a4f189e09ac16e8365017a050c004818d149a36dc6b58a4f189e306428c85d10a8e3ffa070c04f036a04fc4f88df91a7200240278143031a343c57b8a4d1b6e293c627837103ba0c3c13583650a5e038405ec76d0ee218c2026c04f096a050c0048509009a16243b687710c620d94354853e809b001402692628143013c0a18009010e1ad40c48a4d14a236dc665826f0142115425a848f092a086c711821903ae075469a8ad11b8606e4585829d005a06cc61e8d5b10361f2c44a8558814300240278087036a04fc4f88df908aa285a027c13f034603e469c80bd034648ac15680090d5e013c04480f309320a4c6798d15237a4a6a027c13f034602f402788af01f22d1c0718dad182a0dfc0508ad31c720d5c78e8c7881e322bc5a38dad182a0dfc0788ad2800f03cc0748009000e090c805404f827e068c07c8d3903ca002435789df16e6343405a89fd027e068c07c8b470926126402791c11fde2b42027c0bd0932124c00486af13be2d9c6618b6d1bfa2dcc54a8b69197a1da414984b9034648ac07980e9036e0a346968a7f047625d44e2891515a240dc4d290d9009e24fc2a141a38012068c044883308a606445288d0f155609bc4f08af716da0c848b381e50d5e1854433895310de409493e41a3830e068c10e813f078e070c63c89e9001208943578d391a222dcc30a87ad218e33842059232844b02f4156421d834604fc00481e50d5e277c5b98d111a71068e00481e50d5e13ac0d18b72840b02dc4ac4203801201f4038862f0a0a03846a241e5817a061c15641df853a074a0c5c4b12536389c697830f1441061e09f8afa828f27dc102406d9b5a01b44ac40f182e2396a05ec13f017a03e40c38d3908aa48ac07980e900121ad4043862901e22dcc5b58e2913c2124c502881b028d061e09f80bd01f234e405e813f01f22d1c9158009010e03c418589f11af23c2a0adc14500120a1414686eb1a8a1dc411d850914fe14fc1b28a2c81e312e422a80f301d2002435a808701e2061c665826f02b6086c10c81451a521dd412b81d50516165450c8a91188e2cc42778845112235ca0c3c4b915ea3ac20adc455245603cc07480090d6a021c665826f0436388c10c81d51a5e001c52f8b091ab6126477f40bd817a115c00488330d6a021c0ad819122d229446658aab04de3c7c10d82190646456443781d507f20bf477f8a5b1541056e05e8457001220cc35a8087032229446658aab04de3c7c7e98323025315ac64440bd827e002405e81291a72160c0734129825218a41498b6916e638a424981868253115400486b5010e0a447a18b73016a38a40c484cf1fa64d440eb925e817b04fc1e380bd0386056c4578c791a72045e1e381c318ca0eec08b40bd8926127409f845500121ad4043815b13e204a40a2818914a2332c10c81d704de34a471189e1115e36b41bf80bd16b630542df834710262b7c85b4129827e04a20adc0090972056a0a3c0090d6a021c66589e1043225540eb88ed1a6629640a3418788aa002435a80870432075c711821b189e09140e98499053a) (ReplayFast.packedGroup 6 0x48e45d291bd198a343419184db07e64a6a090c01701e600ac087800b0096279c3c1885f191622cc3e98749124a30e44c5898918de048426983e5084646d4216412193ce1ac2013c989004d043e00488310112017c91c8ba501933434123402b802e48ac0058009005603243b380d5021e048425a888f02ba3aec548858918320fbc208847306250486915804b13ce119c6458cdb18c2436c2b7410f8056032406a8767028a005c91580e9052616cc0878dd316da016c6b840d59e1e0022064c02b002e48ac07480e30016012c06480d50242043e004815d15ee310c5b68a91096a050c0258293092612643d7883523a6348c3518411145a356414240d588ce0efc58a817702e2003c56982d903f20cca064c00900560ef400b800b0096021c01180c913ce03540a1815d1a2a2bdc0b08c4281ab012c4f380e3001222fc638885f191607b43e984fd124a3b3a064c02b00460024043801701c6002c02580d5052616a445f8c711926345441c81350192142a015c01724560ab401581450096002c4f78017245603cc0748009010e35e45268a511c7a35ac67b8db704de2e8c0878c8b19b61fc439c887d18c223342bd81eb096a07841cf820d027a4b3c0ad413d83ae4a0a087c009010e328a015c04b0016005c91580c300560ab2061c9ef1916336c459873880570024043802b028612d456e402b8012021c00b80f300562e9405a8d0d031e1794110402b802e48ac00580e3009631c445f83bf13de002446988cf1046205c5c98839019231e47ca8c8f00aa4374061800f09160e8c015827281930efc071804b00120b5c60082df1b4637dc08781fd00563e5400740178162005a02fccab0011011613580378b821502013cb970d4d005e005804b004e005c02f80370402050c76e84b507de293467b80c902421d9c447804507c1048623389e721b6378446d8e75191618e445987891312092497940c980123b745268cf7149e313c0ae8b6d15ee12d40a1804b0522404c3d787ab23a613941cf86a30a3d00de005805f002e009c0278f130d2e322c025846712de00dc0be405f802e009c0058009052610240278edd02ba293c71e8b6d189e2e8c3d781d30a6a234a00bc0270016012c00480870046338c00b8191027e343c5b687af0f5a0d8c19787570ec62cfc3188c8b0e92129c69b843508e200dc0a18f9b08f1009e005804b004e119c02f90f680df27bc6d5405f804e44f2027c04b1865013610483f1156634d41a881d7045e0a1201bc3bf18f2013467a40278096002c00b80270012021c09f81911c7a2e8c6878af7119e21f401b84b5271e10dc26d86bb086a11b46eb403780961d0c02f8c991806466a013c009010e002c8d48009004e12d40c040278012021c0c88e3d1746233c40b813f1a1e2bdc5288ccb149e313c013883f107a09141358a5506b60dcc14e85351626099410940278bca03445c940178012021c0c88e3d1746343c57b88d3119e04fc2f28817093e315400480870322343c57b85e514a2332c5278c4f107a09141358369068e14d400b8447021218c40ec821301b60c0c77f40178012021c0c88a511996086c10c849903b21932005c0090972009c3b4804f01d203cc915800b011200644188575019204f421d8445030a2e94655400b836a012c1df8037002e119c0378c8b10be1f4c1598959182a063c0058357016a3d84993406f809e009c3b481b30241005e027801700dd00de027922b004e1da40da800900d6021c02d80370243339c271404f804e002404a8089009d02560048191027e343c71e8b6d17463e2c4ef8363065e1a642d28b3c809f009c3b48121009e06d4004806b00fa016c09b8291006f3fec0258467077e02545b7803719b63004330413780123e2c5b48b7316da0f5c62780b519ca1394378818c8243002414984e316d22dcc5b68c4f016a33940e990cf0321009e01380b124560ab4004883108a204f2058d3390011009e090802724560ab4037c1b5077e038c645885f0fa630540258009010e01bc2958137006e300c33083eb066a24b416c88130a4602c201bc3bf191614ac1aa8c9d19b60b6460a8037142504de0da83bf0972012c21c8c2709b6336c1aa8af7182a343c5098135031d009e01382ad004e04840da8137032238f45d1804b08ce0efc467895900160d5c2624137836a009c02d806b00960484469813d174a02d409b818d15b60fbc22c840b0096119c36989f5036a25640a98de11a0e40fc00581d1118a1a4c115405b8096119c1028186804f012c09081b5097200240438cd1032234dc5278a4d14a238f41f78439087a35ac1378ba3027e009c1898c8b08da234c29583bf00960024601866107d6359419a82d9006e02c417f8a1300b610bc6bb8b570fa5009e6278009010e12e4248925f1a6a078c54c935105a20a74013413f8012208c8d44121836a012c09f8017036604f446983ef174a2a542498d2308161044725804b08ce038c1df8f3d12b20d5c0d182db05ae14ac1f5812100a906ce025801708ce03a407181b5077e3cf44ac8357030e49bc0b881a305b60b5c2958055142604848e441a3877e32720c3c3bf001201ac86c833d06761a2416d8c1525dd005e0798009010e01bc5ba80171046205c5d288cf10fe1a243e59351031e343c0848af70bc904fe24f82ad0972012c004808719a2)) (q (ReplayFast.packedGroup 6 0x4dd200acd4f0b4a34d2005c00b092a126c013808d00b2005400480f900563b746878b6d15ee293467b8d6b096a050c0da80170096310c1078439011e1d9c789859d23b216243518f68811f39ac4f38cdf0d82341a013c0590016002407c802700550236015800b00b203e41778edc80b3012c02c84670016002407c802b1dba343c5b68a4d1b6e33dc6b584b5028606d400b849d0936123c4f3808d1cd6475486d89671a0e39d40cf86390d2e1b0455f86dd0e021d9c0188c190f4e31941b190cd0a4a204c17483971a8e080c28280f6811b00ac0da804b001612744f3849b00b2119c07c8edd1c7a2e8c00b88cf271e21f436090db1bc2341c0a08cfa80db30c44b38d071d9e228434089ab18710166005849b001203e40158edd1a1e2bdc25a8017009617940e2402b801600ac02c8017103a023400a806d001201640448451001603e40c88a511996005c011821903b2075410d826f0ad63c7c5558a4f189e126c2478495218e34d459b8303161a0c8418d8eff103e0b0c6ad857304d501b6025849b1cd6023c63c846500d9023e45789dd131626245298a7a811b002c07c8009011206446878b6d15ee005c3b489df041e1eac24784950d321a8c1978a0c80b3002c24e804b00b2119c01583c70016070c6328863182a379a02cc00b002e00ac02580091aba008c0738b551a1e0a4c2c8402b801600240158089106215e2015c02b0016126c025846700b20054036c04b13ce436c6f0863913123b4c47d88ff18c231e46334059802e002c07c8009012a01f402c86990d4614ec4698137174a0cbc0e340598012005c00580f9012a01f424a848f0ed2012c4ef91cd21be3354411887f19d500ae00b800b01f200240438d5d0046039c06a8579027e293c6878e3d102e313c57b8b6d174617943d688cf091e1d8c3128b92804f467c76e4017802e06d400a804b004e0184156800b001203e400b84b5092a123c0bd40278936002a00bc0171d26002a00bc017009600544fa800b0936123c3a1802b00b20bd473588af004e326202cc02b002a005c02582948057002c00b80f90161005e004800b01ce29346618d6b149e313c00a80f90096126c2478495002e10f426c8435218e2f4c5dc802b16aa051c7258775094205140ea81d90516141c4908caf0a8e32c2015c00b092a123c00b843d1a6a126c00480e71c7a2e8c043801501f2012c09f88cf00662e145f640178012002c0738a51199629346b58a4f189e021c00a80f90096005c5aa81470972392c3ba814503ae07540ec828b218e151c59f83650d3a074a00bc00b0936012c00a89f5002e01648cd898b1312118c6378a68802f002c07c84b91a6d005624e800b801634e4046802b0096002c00b905d0012022403686970046005414c923e802b012c0048b471f0e0ecc5a38f87115e023c23283b708be36b463c835522b6177c00a406d814203cc0468293002e002404487af00da3452050c017011a0a4c0048089032216e46878b7315ee1ebc41a91d3041e1a8c0848630811b002c69c808d2279023e7518d06811b002c69c80170efe00ac005804b168e3e1c00b87bf0c3100ae00b8009011212e401581451af21dd45268d0f1ad62bdc5b6828b011a3c346e991d9237e083c35183d4811b002c046913d1a7102360158017001202246bc8d0f15ee12e47e4402b801606d4025801720ba028401580f31a721da400480890526138c6e9806d81922dca015c04b0016005c82e81b5014200240448e630321005e005804b00120f3400b806d07663e1c0da8d5313e6124c00583cd00da005c00483b300963e1c0da8d5313e615f45b980b5028a00ac233816d00d606241498959245612646d687f101e612e43b38a9505162db45988b69016e34b453f8ab304760d34317862d12ea1bbc27b843108f61742036c04b0056119c00b800b13f21b4c04689cb00d90236005804b13f200ac23386d312a206d404683cd1b5a219460a8c01067602cc486402b802e051400583cd00960024043802b0ece0ecc0118f870f5a035c712402b8096002c4fc80170012021c015806d079a36b44928f87142e10e49c3406d809627e40048d39115e36b41bf892516b63054113402b8096002c4fc8017079a06d46a9802b0266235c6d68c1522820ed4509808f00da0e0a047c00903fa09d2036d22b01c60024043804b0872309c236848300da392c547808f19964e12047c7bb04e501b60eb81d5011d00ae0058d390972005c3ba81450012021c0c48a4d1ad60a340ec81d503ae330c5278c4f0016012c099802b112e13341b483471fb63e4c4e2402b89721dd40a28d6b051a330c6db804b0012271c2eb89c912ee141c6b340178016012c00480170056119c03689ed1a7226ec14980f100d60a6425a8d3702e6310a036c04b0056119c00583cd036a22c4036402b8096002c00b80230056038c06b8d3905261ebc5b98d0d021e0a64621410f879a27b46d68c71182a195c19a40d781e6008c00589df1a722dcc68680d726a2081a06bc0230012277c5b38cc316e62a547148769097203cc0748087009606dc3d0825714220fbc0f8402b8096002c00b80230012021c69c829317e9005e4fc8df88017002401580890016467c6bc400b802e48ac079802b0016002409080d7021e21f49208e3e821f043c02586c1039a002441880891956) (ReplayFast.packedGroup 6 0x31020c2c1430156001c8a480f58e4205d40ae808e800f001c07a4183800e25aa0c0c0071ac105f6003823882f7001c9bb4179800e0df20bbc007125505d60038f2680c7001c0314173800e3cea0b8c007225505b60038f5282d7001c4bf40ff800e03fa0b4c00709f5059e003921082cb001c8804163800e43ba0b0c00723b5057e0038b8282bb001c7c8415b800e05920abc0070561054e0038192828f001c0b44145800e0aa208ec0070239050e00383ca8283001c1e040a9800e02a2055c007015504fe0038194826f001c0cb410b800e042a098c0070c1904be003861a8257001c3044123800e187a090c007118d0466003860e822b001c0d04113800e0692088c0071941043e0038c4c814f001c053410d800e2fa2080c007078903e600383d081ef001c0b1409d800e0272079c00702bd03c60038c8081d3001c15540e7800e0f2206bc0071895035600383ce81a7001c49e40c9800e391a063c0071cb902f60038bfc816b001c0b540b3800e059a058c0071b2102be00381008143001c0ab4095800e0462047c007034d02360038be906ae0f047cf4089800e2fa41ab83c1193a1fa419385371425021e1b286ab0a890206040807d80ea310203cc0071e4e04345f48f6c809f001c0278c0480e3001c152405b800e198a02cc8932119013e025849f000e0aac14984b922a5012e0038fe48093001c0558386808f001c501403d8d3e29f2015c1d9042900562218f56801703ac6204009800e02ac19b82db0a01001e004800700163a0a004c00700160a7c0049221245602c2004c00b000e0a7c00a802b0012002c06380e3007a3a546878b6d15ee0ecc003804b05221eac24f87570eca07bc8a2901303ed00f6003800b053e488400a829100560024005804b000e119c0ae8b6d0f56127c3ab81f313ce07a2015c00700160a7c01583bf00960054004803d07663e1c00580c701c6011c00a82910012064409f8d0f1c7a2db45d1911f274d011e00a829100560efc0258009007a0ecc7c3800b018e038c003805b11a6002403e8071002a2e6c5d28ba3189e02d40cc403d800e013a015c04b000e119c004800b018e005401e802b12b21d94088816d00d6166201ec01500120ef401e804b000e119c004800b018e011c4058b6e808f00543b280070522166402d93ac807b001c005829f001605e400480c7000e005424f812b007a01ac569837b01a500f60058179077e001c1bd85b520a500ae00580070096119c05e40078012021c00a8049000e114401e808f01f2002c01581c8800f005402c832f06c6002402480e71a1e2db407c803d0046021c247800723b2130c31890c7086a00ae2578d36800f00ac00a8023001201240738d0f16da1eb402c832f06c61c2c0238863000d00ae02480f9007a123c24a802a80b300540118009009222dc073404980b2012401e801500121fb469c4059807a067400a4049807a00540118009010e002c06380e30322343c71e8b6d1746011c69c8e850f5e1eb43858363065e322c00384c30d121e32003c757000e012c00a80230012021c00580c701c606446878b6d008e279c196874916be3dbc8248667184e274c767404789d6005201ec009010e005401e80e714a2332c0238451099e343c5b68af701f2001c01180791f92130c87e4047801200f40738e3d1746343c5b680070016134400a80230096031c09787af0f5a1c2c149875716aa233c43e80b8807b001c00584d1002a008c0258009007a011c4f38d39136a1ebc3d6870b0eae322c4db8c61130e0162023c007007a114400a80230012021c005804b052634543d7842900922dcc07480f3168e3e1c71483b3008d00f6003800b09a200540118009010e031c1df80e30322343c5b687af011e0a4c5b793b9201d001e00a80230012021c046803d096e0254228808904823f2473b8af515ee1d6c3b0826f1a1e43ec0034095812a0054046803d011e12dc0118009010e002c02580c701c6064469b8d0f087a111c5b683130f5e11c423a8363065e07d47594095811a00f425b801500460c4466b84ea811b005400480e71a1e2bdc5b680c0807b023401e808911ba023401e808901e603a400a808f0046002c0918130811300540048087015e064201ec015011e008c00480870016031c0448b6f14a2343c01e8ccb04de2bdc5b68d4f0f5e1eb41b1832f0eca1d8459e8de31616133c1098d5b088e1932047c2bd0029023600a80230012021c005829309d62dcc05a8d0d011210a42b184ed01d209c2044c00b0012031c0718190802b002c151849b0029017e1c985ce80b344944f1401580160a8c910800b054e016400a800b0546002441880892456396424b8491149e294471e8c4f155609bc5d184f924be370c0ba405980b2002c151404988a20024418808900be48e48d48ba5198a34341908fc90092143a02cc015001220c4044922b1cb22944555913f08a20c841378ccb149e313c005849709222cdc34f8daf042206ac13284e505aa322454b8a9d05e20bcc1ac87cb059e091200ac00b054e002c151849f1a72124424b80090016031c07180150057002404381911c7a2e8c742817b004f12bc00bc3671a69005600582a30012002c063849f092e060c248823d0012002c06380e3010e064471e8ba31a1e2bdc00b813f0029005e02589f5077e002c0048113022a)))) (q (q (ReplayFast.packedGroup 6 0x33947148a950aca06547c9925f03b2020482b8c40820f050c055817b067a0b6415b89f5025e041c7804197802a130422741958292386a0c9c023148105be00a8455032a126c0b781930ed204ba0cac82d13a9064e0b7876f0eea005444684c11d622bc46618fe115ea332c67b84550156050c00482e9073e04d40a4814f04fe023c63a821502ea1a5c8a440098156050c19b82d902ba00240c8c08f0a2e05d20c7c39d031e210c23e8001000a0be20b7c015111a13047588af719ca2bc46618cf71ad61154728804320d6271c48a816e831f0e7c1ce82fb10862eca0b7c015111a13044ea8e8510421f2c50d8ab905f60e7c1cc814908fa0d42060cdfd14ed010e0a7928e807300148f44015802a010c0584015808603a400a804f0072008c0608101038631944318c1502de379a060c04f002a34e2021c015009e39b200ac043002a02c2048cba51746343466a80c080af008c3d690df16e62e146868d4f2041005601c8ffb00721da4021801500ae03fc0118a4121be473421c843d088e21fc2478d351d9a04ac055809080af12e432c8eb101d1010e24d8015809e005402f804300ae00e400a8063009e008c3b48d51008506360808337031a023a0b7c4391481025e10a82570511010e0808c8b10be1f4c60a805f016a0dec0218a1306aa1982021c10d06ae02d4080837b15de031a00ac0150162005407484b9033600e200ac04f002a010c02f805680870054059804f008621f402f9052808700e41488043105a07fc7a14015892e124401c8291009e1da425c8f8b16d22db45b38c4f1662330c00a888b0126371c7f38fe1138e245492f8dc3161a2f4c02085cf24361424620829d01f609b2020c361265500565b68ce50072040402780b5008620b4948887d10fe005465d8c8b10be1f4c60a8a1306ae0d5400785d912e100563578b6b13c22db46fe8455002a2ef45d88040808704ac0214093861e05ba01cc03900fb126c0234039809e00e469c405f85ae031c08681010b5d017656883e3167e2f341b28373265609da021c0ab02da05d404a809680832444568805d161a0b746034039828a00e40c780430082011c03187751116013c248849700fa017c21e843524be0f8c5e98bad17720204559834d032223445d28b99173a2a54661826f1392271c870809312421f244c141919a6a222c0278823102e3b3404d88f305922e6c5cc8ce50aca211c6db8cc312f6173c4e485051f2500e6021888b008200e475d418f831e010c020882d160e2e946868eb102ad063e021888b0082051402380390eea124424b84db20c62bc457b8821198633948d8809a81270d84119877500fa020495e828902a2359c6208507053a2c442e7407d861e3f540a5809280eb02047ac8a771bfa30b40168c4080bf1dd44458491092e017c4648b9b174a2e645ce8c4f1c522a546db8cc304de3f544e480750cda1aac0c787c51ace01f4146418f892e12443ba818f0f92141c37485cf06c22cfa0c7cd67071601f6144815104be097426640758eea30b47e98c4124be075c48f807480bf125c24887751116013c411881700be27244e38d67031e01f403ac191151a2a3c6278ccb0432085403a826504c213320c8c28d0512054412f825904ba133410a8e291655063e33685350a621aac1c985cf165e2cd46278a9504d60974144407d892e12443ba862f0a0a247c92f83e3179a4cac2e78b351c522a547e982191faa01f202fc81710462f9c5f18e29152a2cc47ea818f1eb239c4298869f00bd063e29980810b9e0236164868880af02cc1e1808d00ad063616c80f680f302ac080808f02ea05e484c85fc8087013c020813102ae010c0ba809500f23ac457b8ce51b62025e1808101012d010e05a810106f605b4645885f021a010c3e940978a2e0022020c4b9028900e60558101025e10e40ab8455000e3c0419d833d0fde025c01c804082df052c2ea40a1968a291c050415b803203a205fc51709fe1f3c28040918202043c19d83010215013e24e804f00b3127c058404f809e018c025801900960164149804f00c6008c3b487a916ce330c5b68b3116e62a540c68499092602440aa8589113a05bc2eb88011acd024606a80bf06ae0d5408680910cc102fe24f811d01aa32746d682d91156305407b8a1280b30634027805b20ba012c149806300461da43d48b6719862db46fe8b731a1a2da465e8c4f0972127c08e818f0322016444c80bf00d6043405580b7040e353c0848b210f960b742a28277002615da05fc18d0232013c02d905d01aa064424f811d031e226425c804b0526018c01187690f522d9c6618059092612645b98a9516d2313c0b9808f02b6258c09a815d138a01247b3801112ea049453881d3017e09da0c8c18d009e016c82e849f023a063c24984990232012c149806300461da43d48b6719862db46fe8b73152a38a425c80d51392271c4ba815b00d6043405580b70322133c6ca843d047635f406d419183ae07540ec827b01b5056e031808f026a056c0ae828d05b2359c3f89092831f046406a80b5116205b46d680430219063602780630096008c57e849f0162012c02780630032012c2cb80b5093e04740278063004613ac5b98d0d052602240b6812b031a22146a7810915ae0cc20c6c04b009e018c0118da709d506264e4839f1006359a0c3c521045e) (q (ReplayFast.packedGroup 6 0x2db473b8dfd088a10ec03b856b21550106034805700021dd425c809f020e01045788af91b6e330c66a8093138e16744ef86a30c622a147e5809f0002015c0208af919aa167408389df0d4618c453784b915e2330c6e38d6b00321dd40db828902a2079a020c107013e00540ad801900c6015c000809900822d9c2ce911d13bd010600a815b0032018c02b820f0972123c24a8dc317722f4c083809f00021dd40278db71986371c02089c6820f027c00c80570002056c00a806301fe1dd425c804f02fa04840aa81650a06175c59a8a95145634342c4912321fe40e404c409f8032015c000815b002a018c07f87750972013c315862f013e4764282869916da2d9c73b8b31198611142e78dc7138e123c164817a813f05f4090815502ca140c2eb8b351b6e2a545b385890cde1eb2034c15b0142006602b80190029015e0ab804f02b600043ba84b9002a015c091806902aa3f245788d6b19ee330c783889d0b120e741cf89c9138e088c23f81d910864bd44c18b41175d01a607392b280af005400084b911162e7a028c35b06c20912000c05700e201a425b815b00ae018c0008107002a013c3b480511126226404f8af315e22be46618cd513be1eac34c86a3065e2cf45168d01144a04941f88bcd174e2ebc41582c5215e3afc47a80bf817e32ba04fc06900a2226444980010ed200540ad805700c6041c0278c430132083c24a848f00ee34d469983f1174e20ac16280830d321a8c59f88f5065e163467640838f5a2b642b5405180021da403484b7002a056c02b8063020e013c24a848f00a22bc457c8cf7198633544e489c713be1eac34c86a3065e2cfc0bd8bb7068a4bd41cc405182b6015c031848f092a027c000876900d212dc00a810718860264107807706062c346e18bb902e2014434c86a3167e06ec19787ab16e62d9c5b58a95198a28ac66180831392411497a8149029e4292028c069096e000408387ad20862dcc5b38a2b1986014440089c882e32ee4000876900d212dc00a815b00ae018c083882b103e0c543e5834507322b145618cd517c6277c4e486991241028624d806280d300540ad8057020e0004027819302e201c202bc001020e056c00a804f08a2022c0118057096e006468b84db1cee06145788af515f21d843ad8cf719962aac1378cd5043615ac3d783630522455c5118323103e36ec050405782b6013c03480570327046407388b1146901a60008015020e056c027818502e201a20c2c9f300b5041e0ad804f020e061436a80a9242d061604f8185016102862288495091e028418b8daf099d02861cc839f06860dbc18d807f00e602820c2c0150002061425b845109b62bc4661810702b600a40ae804f02561da40c9887d18ca218c28a8e010bf62fdc3cc86330881064e083815b0052057402789f3030a12dc09589c9121e46444318255047e319428a8e011dc5027e24d809e820f061404f800100ae041c0384185813e00040ad804f02fa015c07f8e8280af000400a8451004602448d288cf0692015c4df81bc813f00040ad8015009e018c69c8451032601a60588001002a008c22882910f5e35045b68491092e12cc67280691a69000603e809f009e056c0a284b913ea005402d8063106211447e4808b20c6275457a8af710fa21fc44280b5008e05046658aab19ca0c8c19091a505d21f2c1c48a13153a120426a840b1e5200040ea81ad05a9027e023849b009e056c4fa8157002a061476a87b1013d06164fa86cf13b2144c09887c30e76322c220416f8de62c4a0adc15b0162126c0b7815b0162056c03881850522341400a415b802a06140ad81850522061400a84530c21063e090818e830b011c24d818502dd01d6248807524bd063e0738f4e831305d41868cda830b05142f48014817f0f7c4c1405d816a05b40ba8095017d005602e80b109360052020c0411f9a248200ac04f002a34e20bdc98321620b9a00ac05d00e20174058805d028a005401182910f5e10745b6405d82f6065c00a804f00ba063c4f9819502aa1dd444e817b09820614023802314821eb42238b7316ce2a545158cc30b120d040c4419581f206520c7c18f02f6065e24d80e8832b046430e418f802a13047588af919aa06147b18046830b126c0bdc05d02df013c69c4049815605cc1148048820f22343b480ff21be2f2c4a28f8c80bb0174074805d002a223402387691a39017624d805d020e1da40ab410780ba018c00a888d0982055c1488f8b0c223e3c5b3894317bd017624d816f002a223402781070ed21dd43b9876f02f60614223843d00ba23445cd8b9d0922497c1378435161a2cfc5d686ab06e606bc1b28651180e1f14479405d830a10f4223888d0982013c40b8823031e06547428b9b189e124401a805d175e076a0cac823102e06620c2c4c109b627545798af515ee2a1c6658ce51d0a1a2459f8e71010203ac10b417b82621b3c0c24107802a22340838d1d02f5041e027801502de065c21c8107087a111c44684c111a22e945cc8b9d0922497c54a8a2b198609bc69a8043032a34bc635802d05121aac34f91ec82f7013c0b789f5002a065c21c8107111a130440b8823143a243c4b38d0711ce31bc36e818f0d2e05ec4e3418f97c633940cd417b887a05ec0a7804320b2063a0bdc43d02f6066e74281998f96124421a417b974a) (ReplayFast.packedGroup 6 0xcc5e7400d9062022c02688871102223c01b8b1b1c523314051832109ca457c0064037a1c2049401b8276809b39c40608086808b04943aa82ca8043127c010849b009900fe086833c806b438409280448043127c003888f009d001e0038144801b0984108400780020034003812300c2127400080d51f0d001e0ab80470936000401081310f06001c00689ef093e00fc42f805301e2325c333808b106211444668ba5173a3314137832306420ba4031897d09f20bb401a8b090a22150414e82dd1911018e0008141016a22fc50985f906ae137a029c0010d7500f60af816c8043011c24d80010042127c006803d0f023edc4eb8c9711fa412201ec0010042001c24f800d13de00f40298ca50846029423489d3024d014e000806e807b0004003849f001a27bc34b8c6f0d9e1b7439789891062022c7eb8925187222ec0aa8d09007a014c473904880a720c44668ce524be159459f4021800e127c0068053194a000403189ef00d21e047db8c9711fa25944e8802080d3000403189ef014a261c4c480690002278c4b288fb11fe23f43e983eb0c722024213869480d300044c3892522d9014e006800100c627bc6838faf124e262c0294063800231bc39789890041001e00381448097000445a91ea800f00040068007024603e4069849d1f0d001e0038046804b000409786cf13de46646838fb7124e1be2003c49b0002012c00689ef0286127c01286cf025e001c05581811bae1c84645823f13161cec47e8850804b0034025849f009a01a4012404d8002030a012c49102aa018c25a8079189e00946f98ba517322a545158db7073a0e7c2bd81eb092e013403b812500fa074c13583732516032a03ec0fb01d6097409e828480ef0bdc2838d350ba62ad4065404d859217141a58509048601f2012c06300f2313c0aa84b5102e208c24b8077166a38a454a8a2b073a0e7c026834b0592009412f8267050a09ac14e813c80ef208c40b8c4f011a3b3403b8ba911e5023616485c50a5a01f613b826704d501e60aa84b514e62a345608b2f17360e742bd81eb119a125c40b8823041a01342e2834b0a663d62034c001093e003403486bb030501de623857b03d6156409286ab06e6479a034c04b02aa0034031843d088e12d4248925f119e34d45cd8ba517322ad46278a2b1b6e0e742bd81eb167e0dcc1b282770592032a025c047001a012c027c49b000227bc00e804f184e131c1aa898b091a00840638c95190a1bec1278ed2809f007405e8cda804b208c40b80250a7202040468276804b3d6434f83a501d639c47ac83930a6a09da00ec00105b20b6c16b80f718c2142a006c145001a011c00e849b01a9007600e800d004a126c0a0401d801a126c0a1400d808e000400e800d028900e622986b51a950036000804b001a048c617400d8072114c417828f001900964178f04801b011c0ab8039105e114c24d800d0d6a022c59688d120c62e945ce84b11c5209bc7e98128801b00e4417845320c600e4417845311a22e94662800d00d605a419182bf018d00360008039105e012c06f88d1174a2e646db8cc5094e114c027813502a603dc034800d075a320c01287b1135e282a012c001184204bc01286390f8613cc3ab8fdc801b00041da800d193901a617483a90ca60c72027c12f011e062406640398002012c01c812301a500e6023804f105a23445ce89e1174a34347148b9b150e012c24b902502ae115435a8eb11fa630944a984ab24be00e46e18e2718822eb4075825b11f21f1416e8fbf0cf214f2027c07d000201a425a804702ae3ac45788af71ad633dc672804f0eae1e0c7db8f070b1218ec11981d9144d013e055812f009601dc0478135073e0ba4097804f0002055c0558c211312000419d8e69194e11aa03bc175025e01dc027c04f0f8501de00080ab0f721b0c610898910a21f9466d890b061239a2034c0470936012c0ab80ab025e017c03c815310be322c0c68c150fa5013e055812f0f72325c278855c808320b44648ba509262e744f090bb04de2e646db8a951c522e6c62786b5185a30a4016895312aa317c02780411236268c02b84cc808334d4697814b0081015e0eb891b1232025c10a83930eda193413b404f89624a6c5688d2f0606024c0df8281042901060f580198af62b7a00acdff0003013c00080410eca00542098018809f0004020876502b6005402784a7096e058425984ad00ae21f4448888b112e05f4073838905d234e400c84510046022c160906d0f59015e02b8019803201c202bc06900ae12cc00080410eca006400a84510046022c3d6849b16e62db47148d0d1bfa086c08283f514da0c0c0d8406980ae12dc00080410032056c027817d230e02440384057895a12cc25b800100821d940ad8015009e018c22880230f5a2dcc5b68e29198a37f402b89b50116020c09983131a6a2cdc7e98a99043d015e020815b00c600043b28023096e013c86f817c8083051400cc00102b6005402784b90eea015c00c806301fe010444e8891112e05f4034807715e62bc457c8cc319aa16744ef81250d462cfc5e88bab176e311c85788f507ba02fa03bc015000212e43ba805702b6006403180411122225c07f804f113a05f40348099041e136c24a848f00ee370c5d687cb10560b1416e80830d462cfc47a859d19aa2b52034d1d90d32))) (q (q (ReplayFast.packedGroup 6 0x3e1c02d81210266035c3b3808b16d22dcc5b68083189e38a46fe8f1f0436124c5688d350606127c77f8545103e0fc416482768027000c00284510526008c02287af1a82340c0a0849f092612645b689b5094e12c494d8819104a047467283f1119e026c41c887d016a04ac02a84ff0079001e48b88f90c5a000c416895312aa200496a8365181d001600180070046001425a801308aa34e48a98eb11cee0d8c1978af70ec62cfc865401380020014003814313ce004c010811d191622cc00c80ab0256023c0ae80f305b21c8419e8c9d26f200bc75384fd12c23b4a00cc0010006004c003800513ce06540108c8b096a008c00c88891106006c5b98b6d152a28ac6868ce51bfa136c2f288d3088e208c3448313086e2c3423884731436007c0a4814f1882020414e853f1ab619cc23b401f872e3cbc142401b8006220c44487af0f5a0d8c1978763167e2cf41d086891616234c2f88c068033000400188b313ce065425a802321be233c3ab8763174a2e8c3a48d0d19aa136c2f281590872111c568846d09a60f944948b868027001c0028d3900061d9c0bf4005800e007442f8c8b018e1f4c0868004800f127c08e80070026050c0228019024202ac0478135003600a40ae401b800612d43b385b316e62db42498499152a2cc47b38f070b1214640eb8d3307c6036c51e8bcd0002000c2d98b69197a313c149936b167e128c28d823504ee007c0574019800e011400980190232001c02280130032115424f811d0286216c6d687f1003605cc047815d01e60b6419b8c9d084a40141b5401b800600041498f4316d627845b98e2916d2313c011806b021a086c05b8a050036077a00cc0030002115401182931e862dac4f08c5f16da2cc45b98a95096a126424981550ece14647b3858903ae2b2c6e18baf0f96434444d8018800f001c019c001115e050c6d6837f182a043409f8e5a800f000c010811d003a004c14981431276001c0198035007204ac4168bbd121e031c64e8047021a0e9c0b54039800600840098007006a047400e8143077202ac19b833d1aca305423587d3018e10047fe806680670004001811d003a050c45f83b901560cdc1d58c9c800f008408e80130066001c05a8089021d00ce08e801d028602ac04781f9066d001e00184550526008c3d78b7309262dac4f08b6d1bfa2a547148b69189e20b46148041005a001c6168c5f177a42ec019888708b6015c69a4013800600041498143004600e424f84b5008a3e1c4f6805b02ee048406b815516d22dcc5b68c4f197a2a545988dfd1e0e16240218f670a32075c6d684cd0fe202ec249810901b61f2c6be8c410476004c0164047800227744f186ff0912266a022c00300020a4c01187af16da33945b98d0d16d232f462784b5119e350468185e51d0a124c44484471a6a370c1f88bd3002626141c6403982860074010811d0056068c19e8357021900d608e801d02864de2015c11d003a050c2ed4021856e000e023849b0005003607388e480070004001812313e2035400a400382ae0514001804680170c4c1fa83f71c9d001e62f8c2900c9000e000800d000620bc22b800700561e0c01a80211f7a2bd44f0803915560bb46658af3189e2a1c57884b5111221f42488497093e27ac2cf804515a22b2c6e18b0d00162ebc21b850d009a18bc3168923023625343ee826c809b00045a88d6b08ae013403f8c41030e05243bb404d8c4649ca022c001096a102c0eb82eb09a610844c58c3a807300043c1800710fa1c2c12989eb01e21a5c6108953131230ea01ac001000e0034001802b02621e0c43e8111006a129c24d8037816a17e40a080551702012c1c4817507b620440b686370a4e05a201ac007001a000c01580b50262115c417887d1f922bd46658aab008a050401a8491092e0c8c19082bf0ffe031c8af8039006d01160008af719ca1e0c098800710fa02d42fc8111093a32ac4f585a2806f05a402e403580d6022c022402b88ae223c440849b0922125c16384b12536497c55a8033069e46945cd8ba51732313c7148cc50016014401a837304ca2cfc350802a806b09140e985c71d960ad4039818a8017098400580732549002e07d800a8007126c00180350042003424f80010156050c022815d02621e0c003887d006e1c844c38989049501160008131000e21f40c88f24806f00040a180ab02621e0c003887d001200dc3e0914901ea157201bc0011872276c407937b02c624e2010c00d096a008201ac00309360004003887d016a142c24f805e8007126c003888f003a127c00180ab004b336c002cc1502d5000e0068455000e2204447882d0d6a124424b802109624a6c03a88d3156a000c00280eb02962e641a7818a804320b44cc400d808e127c006802100a600044f7800710fa03c464b892721ba3d144c589ad09a6108c4b44021893e0034010849b000202d4098878313de001c43e885f00a605040788c9700c6437406483a71151003624d8007111e008424f800d00021b3c4f7800710fa0094652807b0de90036010849f000e223c2288887110220c4045800d06b600dc248849704ca47746278035163638a4662821122be0c8201bc35b0116013407d80eb04c62c4c1088a77155a37f419190e10089003600084970922114444091dd189e00343b6823306c21bcc13b898105ba) (ReplayFast.packedGroup 6 0x7c3b18011003600347de8af919aa2bd44f08aab1996115401188330c2a006200fc003003600bc006c0030002004c0058cdf0232006c40e800c8017000c009801b103a0014008845500461d9c41b800b1cee2dcc5b684ab096a12547148cc51bfa063c419808b1371006e00080050026006c08c801e8037000c0088455106e2dcc686800b1886000400988af01f2004400281c318f2045a008c00100221d5c009803119be006c4f6800b1cd630e44f1898b09a6108c8e84011800600c40088013006a0a4c01c803b0006076401a832f052200442288005003612d401684cf004205240a78a77155a1254247823b1a8a29fc16183e305d60c6a01cc003002600c401a8293065e0d8c0088005145a2cfc53f848f218e00e401dc06b0116178201cc00303ae00d419782910022114400d84b500724be401040398006004400d84b50046075c7a58f1e806b000c008801b096a008c66c8fc88063000c0088767003600be25a8412805b000c0088451003612d401181d91ece3d2410c40118002004c07c80110053046445640118022000400980050242007e24e80d280230004001801b02aa004c07c8177000a12d44f680290e160a4c1b18291065e0a5c0e18e6b005a00bc21c8c2708da3dbc46b8c65003e23f43f884830062044c08a833704e60ba40d481cf002200d41a1830f072e2b045628c4f16662a4c13585191ece049201ac003004629c45898e35151d00be001800113da01b2016c003065e0d8c0aa800501da03f41c08b130b122a4459885d10a122292014c00302aa001425a80230f4e2da45b98c4f152a28ac14680431ece12540eb84cd01da03f440390a11f89006e0018001002627b400d800b03261d9c73588af003e129c20940218006008c10c8f490511007e000800313ba278c4c489ab0f2e1a044b2401b8002004c002849d16a900664a98bb71f71004e002849b003e004c4168821102a1154417801b16e62db46868ce50bca3ac462184ab0c2e182c1f888390031006e001801f002620bc4168005093620dc30a85ab10720064014887a8033000409580ab016a22fc08784ff0215004e0008003003e00140098819104a114400d80210ec600b45b48b7316da313c7148d0d19ca00642f28c43119e123c8638b930b261892016c0030026007c4128023005a00a4062402d8006000400f801300421d8c011815925b620e43d7870b0eae20c400d812b000a12744f3849b016a22fc2fd85f909fe144c085839511f605347b790490e0a26241398bf70c72072c91e892908d1008600080030036114400f8825103220c400280230f5a104c86f8b6916e612c425a8a5d189e38a45c98019107a20fc8638b030b260dd416182cc8037000c00f8825000a1d9c41b841316da12ac2588ce501c9004e0008003003e001424d8023002612744f38021027200a41af87d70fb200b43ae8763005e2da45b98c4f1a1a310c00d8b3f06c6194405681d2805f0004001802d0eae007c00280230026127424d8021027200a41af87d513ce1ebc385854b16e20924878401b80360012016c0030002007c00280230026127424d8021027200a41af87d90fb61f54467887d1d0a12d44f387ad1cee2da45b98439087a29746278a95029a466402188ff218e0c1c59085930c720dd413586dd229500a6001800500462e945d18d0d19aa17943d690c70ec60562010c0030002279c3b390df10fa223c44087f325a61f540108c2708c6131c36340218006000408089e701560cec0a68c1511fe1f4c63c8987276d007e00180050046234c8e68ba517461d8c6868cd502b2006e2f290c680270014411801b16e62db46868ce5119e004c6218437091e10d2009c0010006001400d8b6d19ca233c5b98d0d0bca38a45b48c4f16ce205c41180130016279c24d8b93107220ec41e801f0e1639d413b80210cce0d943ae8b3f218d007e00089e7003e1e3c3c4863911fa3dbc30191848043000c6278005004609dc2e48365053a14e407680211a82086413c816e8043000c00280ed0046111c056821303aa2c4c2c98a39046e2b4200dc003102e208c009800b000a126c01187af0f5a1c2c1b1832f0eae1d8c59e8aa307e220e400f84b51d0a006c1a28ba5145634349ad83990bca053c17d401f8002279c45f80b9072a131c47d91392309004e001800500461d9c41b91cd21be2dcc4118817110234343e585e5091e0d4a005c49d000b004c69c8005003e008408e800b005200bc0a0802c805f12d4163402d800204ac45f816d02d200ec02a400b8006008400f8005105e115c00980231a2e022c25584b10015007e0098d39000200142288021023a007c014812b005a2dcc68684db1886129c0a088bf02da01540b4402d8002000c00f80290256004c00280230f5a1d5c64588b30e92129c7e48af719ca4694062885f016a07043e940298006008400284510026008c3b3883708262dcc5b684ab096238a45988ce5003246946f6831307ea085410d81d904fa01fc4678881274a385406c8c40803f000c0008013000a11440118d17136a129c41b87ad0eae103200cc003004601cc3de401380060014228801301aa006440e8493093e007c00ac1210029007e001862916d627845b68dfd16e638a4011808b10663c7c10d90bb005a113469340198002000c00980d5000a1144149802320ba)) (q (ReplayFast.packedGroup 5 0x6c00e8001004a0cf2002cafb001d000e00484b500062dcc5b68d0d19ca001481a84db08920374248800e800b00240018b731a1a2db46728005002634e2002cfbd092a40d424e85eb003e0062001c00900520034002800310f62e94686903524be003a002c0d5000a00ac00a400b80160172002c00500160122001c61500050006000850a8057207400140299e86000a013c001001622fa012c00508c1008e00280a88043002c095401f8016046200dc005014d006600080d2802f002c05a40118522000a006c49b001d002e00280e90936003c91080050006002c14880e880170014038800b001200345b98b6d1a1a3394812849501de123c6e1400b801e001c0098011001200345b98b6d1a1a339408f800b000a02a400e8024802700140b34011800a03a400181fb0011003e00280e8801b47bc0014009800a03a400280a0800f01c4002c0050162127c24d8d3900060004148800d00461ebc5b68ce516e6343424d800500121e540038451136a003c09584d1117e00dc68c400d8006000400280090f2a0a4400384510046127c24d813b1a81002657d80030522001c22880230f5e35045b48b7316da26d42488497189e38a46728ded234a026c20b84cf042a01fc03981af04c2154451d87cb15fe28642738084800f000c002802300121154003800d0162000c00082910936127c3d78b7316da3434672800f02324512007ce850bba033c469400d8026000c003800900460a4424d849f0f5e2dcc5b68d0d19ca34e4005c88f253a40d40684007800a003400180010202001405984d10096002c0198007077222fc0588389093e30548b640078006000400e80c7021a00240058005006620b408080b309a2115401180b1011e0a4424f8491092e038c0ba8095013a1ebc5de83d7201e04b45b68b6b18c20fac6fe89e10faa102c6128d351a660fc45d3800680170004080800509a202cc025801d001202ac19e816b02f210941808c1508d61f4c20084f5018e003a004c001000a002c00c87950012004424d849d091e12544f3832d0206005c38590491ede309c0704011800203e401440098006001400c81470016050c00880130522127c2488497002e02ac095808f001205d41848cda802f000c01187af16da33947428017004e350200bce85087a005a00cc0190936004a00cc0050032000c00580050046223c2b680b08033016469c4013800a02c2008c0010051002e0008005016613440068101003a002c613802b02f20d5464f400d893602c2005c101003a031c01f400580060014009801b103a002c00f800d093a00043ab8cdf023226cc2f08c65026e0702006c0030002) (ReplayFast.packedGroup 1 0xf0022001c0048003004e001400080290042008c007849b001500060068b6d19ca492c0a08027002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h16 h24 h30 h32 h40 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2589 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z568,(R Z3315 u96 96),Z568,Z568⟩,⟨(R u89 Z1317 89),Z3914,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z2058⟩,⟨⟨Z156,Z2790,Z156,Z156⟩,⟨Z743,Z3446,Z743,Z743⟩,(R u89 Z1484 89),(R u105 Z2197 105)⟩,⟨⟨Z268,Z2986,Z268,Z268⟩,⟨Z968,Z3637,Z968,Z968⟩,(R Z1763 u97 97),(R u105 Z2315 105)⟩,⟨⟨Z351,(R Z3127 u57 57),Z351,Z351⟩,⟨(R u118 Z1131 118),Z3776,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1907,Z2414⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z604 80),Z3332,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1366,Z2077⟩,⟨⟨Z181,Z2815,Z181,Z181⟩,⟨(R u80 Z805 80),Z3500,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u30 Z1517 30),Z2233⟩,⟨⟨Z289,(R Z3023 u57 57),Z289,Z289⟩,⟨(R Z1014 u24 24),Z3668,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1809,Z2345⟩,⟨⟨(R u80 Z394 80),(R u30 Z3165 30),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1178,Z3830,Z1178,Z1178⟩,(R (R Z1948 u40 40) u54 54),Z2435⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2698 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z647,Z3376,Z647,Z647⟩,Z1402,(R u41 Z2120 41)⟩,⟨⟨(R u1 Z205 1),Z2834,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z894,Z3538,Z894,Z894⟩,Z1573,Z2259⟩,⟨⟨Z307,Z3060,Z307,Z307⟩,⟨Z1044,Z3706,Z1044,Z1044⟩,(R Z1841 u40 40),Z2370⟩,⟨⟨Z496,(R Z3232 u64 64),Z496,Z496⟩,⟨Z1230,Z3862,Z1230,Z1230⟩,Z1989,(R u80 Z2480 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u118 Z2770 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z688 30),Z3418,(R u30 Z688 30),(R u30 Z688 30)⟩,Z1434,(R u105 Z2152 105)⟩,⟨⟨Z244,(R u118 Z2881 118),Z244,Z244⟩,⟨Z928,Z3603,Z928,Z928⟩,Z1724,(R u41 Z2281 41)⟩,⟨⟨Z331,Z3094,Z331,Z331⟩,⟨Z1082,Z3755,Z1082,Z1082⟩,Z1871,Z2388⟩,⟨⟨Z529,Z3261,Z529,Z529⟩,⟨(R u25 Z1261 25),Z3881,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z2014,(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2613 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z579,Z3319,Z579,Z579⟩,(R Z1340 u94 94),Z2063⟩,⟨⟨Z160,Z2794,Z160,Z160⟩,⟨(R Z747 u16 16),Z3458,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1491 89),(R u105 Z2207 105)⟩,⟨⟨Z273,(R Z2994 u121 121),Z273,Z273⟩,⟨Z972,Z3644,Z972,Z972⟩,Z1772,Z2326⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3134,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1142 u94 94),Z3799,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1917,Z2422⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2643,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u80 Z610 80),Z3337,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u89 Z1371 89),Z2082⟩,⟨⟨Z185,Z2819,Z185,Z185⟩,⟨(R u80 Z812 80),Z3509,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u32 Z1555 32),Z2237⟩,⟨⟨Z293,Z3032,Z293,Z293⟩,⟨Z1020,Z3677,Z1020,Z1020⟩,(R Z1817 u97 97),Z2352⟩,⟨⟨Z459,(R u118 Z3186 118),Z459,Z459⟩,⟨Z1186,Z3847,Z1186,Z1186⟩,(R u118 Z1953 118),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z654,Z3386,Z654,Z654⟩,(R u32 Z1407 32),(R u41 Z2124 41)⟩,⟨⟨(R u1 Z212 1),(R (R (R Z2861 u40 40) u54 54) u64 64),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z898,Z3553,Z898,Z898⟩,Z1595,Z2263⟩,⟨⟨Z314,Z3072,Z314,Z314⟩,⟨Z1056,Z3726,Z1056,Z1056⟩,Z1846,Z2374⟩,⟨⟨Z503,(R Z3236 u64 64),Z503,Z503⟩,⟨Z1237,Z3867,Z1237,Z1237⟩,Z1994,(R u49 Z2495 49)⟩⟩,⟨⟨⟨Z139,(R u118 Z2775 118),Z139,Z139⟩,⟨(R Z693 u16 16),Z3425,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1441 u96 96),(R u41 Z2171 41)⟩,⟨⟨Z251,Z2957,Z251,Z251⟩,⟨Z936,Z3610,Z936,Z936⟩,(R Z1737 u33 33),(R u41 Z2288 41)⟩,⟨⟨Z335,Z3101,Z335,Z335⟩,⟨(R Z1093 u81 81),Z3759,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1879,Z2392⟩,⟨⟨(R Z538 u9 9),Z3292,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u89 Z1277 89),Z3893,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z2018,(R u118 (R u113 Z2555 113) 118)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2617 113),Z35,Z35⟩,⟨(R Z586 u16 16),Z3323,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1344 25),Z2067⟩,⟨⟨Z173,Z2801,Z173,Z173⟩,⟨(R u80 Z752 80),Z3464,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u32 (R u30 Z1503 30) 32),(R u105 Z2211 105)⟩,⟨⟨Z281,Z3004,Z281,Z281⟩,⟨(R Z988 u81 81),Z3652,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1791 u33 33),Z2333⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3141,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1166,Z3820,Z1166,Z1166⟩,Z1924,Z2426⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z621,Z3343,Z621,Z621⟩,(R u89 Z1381 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z189,Z2823,Z189,Z189⟩,⟨(R u80 Z821 80),Z3515,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u32 Z1559 32),Z2241⟩,⟨⟨Z298,Z3042,Z298,Z298⟩,⟨Z1032,Z3684,Z1032,Z1032⟩,Z1826,Z2359⟩,⟨⟨Z473,(R u118 Z3195 118),Z473,Z473⟩,⟨Z1193,Z3853,Z1193,Z1193⟩,(R u118 Z1960 118),(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u113 Z2719 113),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z669 u73 73),Z3394,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u32 Z1411 32),Z2143⟩,⟨⟨(R u65 Z226 65),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z905 u17 17),Z3560,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1599,Z2267⟩,⟨⟨Z318,Z3076,Z318,Z318⟩,⟨(R Z1067 u17 17),Z3735,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1859,Z2378⟩,⟨⟨(R Z510 u73 73),Z3249,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1246,Z3871,Z1246,Z1246⟩,(R Z1999 u40 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z148,(R u118 Z2779 118),Z148,Z148⟩,⟨(R u80 Z708 80),Z3432,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u30 (R u25 Z1452 25) 30),Z2177⟩,⟨⟨Z259,Z2962,Z259,Z259⟩,⟨Z944,Z3614,Z944,Z944⟩,Z1752,(R u41 Z2295 41)⟩,⟨⟨Z342,Z3105,Z342,Z342⟩,⟨(R u30 Z1103 30),Z3763,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1886,Z2400⟩,⟨⟨Z555,Z3298,Z555,Z555⟩,⟨(R u25 Z1291 25),Z3901,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z2022,Z2575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z590 u16 16),Z3327,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1354 25),Z2073⟩,⟨⟨Z177,Z2805,Z177,Z177⟩,⟨(R u80 Z759 80),Z3493,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u32 (R u30 Z1513 30) 32),Z2228⟩,⟨⟨Z285,Z3008,Z285,Z285⟩,⟨Z1009,Z3658,Z1009,Z1009⟩,Z1799,Z2341⟩,⟨⟨(R u80 Z387 80),(R Z3152 u121 121),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1170 u24 24),Z3826,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1942,Z2431⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2681,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z639 u9 9),Z3361,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1394,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u1 Z195 1),Z2830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z3525,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,(R u32 Z1563 32),Z2254⟩,⟨⟨Z303,(R Z3049 u121 121),Z303,Z303⟩,⟨(R Z1039 u116 116),Z3699,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1834,Z2366⟩,⟨⟨(R Z481 u9 9),Z3211,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1198,Z3857,Z1198,Z1198⟩,(R u118 Z1967 118),(R u80 Z2474 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 Z2762 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z677 30),Z3412,(R u30 Z677 30),(R u30 Z677 30)⟩,Z1418,(R u105 Z2147 105)⟩,⟨⟨(R u65 Z233 65),(R u118 Z2870 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z921,Z3582,Z921,Z921⟩,(R u32 (R u30 Z1607 30) 32),Z2272⟩,⟨⟨Z326,Z3082,Z326,Z326⟩,⟨Z1072,Z3746,Z1072,Z1072⟩,(R Z1867 u116 116),Z2384⟩,⟨⟨Z519,Z3256,Z519,Z519⟩,⟨(R Z1252 u96 96),Z3877,(R Z1252 u96 96),(R Z1252 u96 96)⟩,Z2008,(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z152,(R u118 Z2783 118),Z152,Z152⟩,⟨Z736,Z3437,Z736,Z736⟩,(R u25 Z1459 25),(R u41 Z2184 41)⟩,⟨⟨Z263,(R Z2971 u57 57),Z263,Z263⟩,⟨Z955,Z3618,Z955,Z955⟩,Z1756,(R u105 Z2308 105)⟩,⟨⟨Z346,Z3113,Z346,Z346⟩,⟨Z1124,Z3769,Z1124,Z1124⟩,Z1899,Z2408⟩,⟨⟨(R Z562 u73 73),Z3307,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u25 Z1296 25),Z3908,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z2027,(R u49 Z2579 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2590 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z573,(R Z3316 u96 96),Z573,Z573⟩,⟨(R u89 Z1318 89),Z3915,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z2060⟩,⟨⟨Z157,Z2791,Z157,Z157⟩,⟨Z744,Z3447,Z744,Z744⟩,(R u89 Z1485 89),(R u105 Z2198 105)⟩,⟨⟨Z269,Z2987,Z269,Z269⟩,⟨Z969,Z3639,Z969,Z969⟩,Z1765,(R u105 Z2319 105)⟩,⟨⟨Z353,(R Z3130 u57 57),Z353,Z353⟩,⟨(R u118 Z1134 118),Z3782,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1911,Z2416⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2640,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z607,Z3333,Z607,Z607⟩,(R u89 Z1368 89),Z2078⟩,⟨⟨Z182,Z2816,Z182,Z182⟩,⟨(R u80 Z807 80),Z3503,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u30 Z1520 30),Z2234⟩,⟨⟨Z290,(R Z3025 u57 57),Z290,Z290⟩,⟨(R Z1015 u24 24),Z3670,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1810,Z2346⟩,⟨⟨(R u80 Z396 80),(R u30 Z3177 30),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1182,Z3831,Z1182,Z1182⟩,(R Z1949 u54 54),Z2436⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2699 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z648,Z3380,Z648,Z648⟩,Z1404,(R u41 Z2121 41)⟩,⟨⟨(R u1 Z206 1),Z2835,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z895,Z3540,Z895,Z895⟩,Z1579,Z2260⟩,⟨⟨Z308,Z3061,Z308,Z308⟩,⟨Z1045,Z3708,Z1045,Z1045⟩,(R Z1843 u40 40),Z2371⟩,⟨⟨Z497,(R Z3233 u64 64),Z497,Z497⟩,⟨Z1231,Z3863,Z1231,Z1231⟩,Z1991,Z2482⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u118 Z2771 118),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z689,Z3420,Z689,Z689⟩,Z1435,(R u105 Z2153 105)⟩,⟨⟨Z247,(R u118 Z2882 118),Z247,Z247⟩,⟨(R Z932 u81 81),Z3604,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1725,(R u41 Z2282 41)⟩,⟨⟨Z332,Z3097,Z332,Z332⟩,⟨Z1084,Z3756,Z1084,Z1084⟩,Z1873,Z2389⟩,⟨⟨Z530,Z3262,Z530,Z530⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3884,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z2015,(R Z2548 u54 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2614 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z580,Z3320,Z580,Z580⟩,Z1341,Z2064⟩,⟨⟨Z161,Z2795,Z161,Z161⟩,⟨(R Z748 u16 16),Z3460,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u89 Z1492 89),(R u105 Z2208 105)⟩,⟨⟨Z275,(R Z2996 u121 121),Z275,Z275⟩,⟨Z980,Z3647,Z980,Z980⟩,Z1775,Z2329⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3135,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1148,Z3803,Z1148,Z1148⟩,(R Z1918 u97 97),Z2423⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z615,Z3339,Z615,Z615⟩,(R u89 Z1378 89),(R u41 Z2085 41)⟩,⟨⟨Z186,Z2820,Z186,Z186⟩,⟨(R u80 Z814 80),Z3510,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u32 Z1556 32),Z2238⟩,⟨⟨Z295,Z3033,Z295,Z295⟩,⟨Z1021,Z3679,Z1021,Z1021⟩,Z1818,Z2354⟩,⟨⟨Z470,(R u118 Z3189 118),Z470,Z470⟩,⟨Z1187,Z3848,Z1187,Z1187⟩,Z1955,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z658,Z3390,Z658,Z658⟩,Z1408,(R u41 Z2125 41)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z2862 u24 24) u54 54) u64 64),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z899,Z3555,Z899,Z899⟩,Z1596,Z2264⟩,⟨⟨Z315,(R Z3073 u64 64),Z315,Z315⟩,⟨Z1058,Z3729,Z1058,Z1058⟩,Z1848,Z2375⟩,⟨⟨Z504,Z3243,Z504,Z504⟩,⟨Z1239,Z3868,Z1239,Z1239⟩,Z1996,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨Z141,(R u118 Z2776 118),Z141,Z141⟩,⟨(R u80 Z698 80),Z3427,(R u80 Z698 80),(R u80 Z698 80)⟩,(R Z1443 u96 96),(R u41 Z2172 41)⟩,⟨⟨Z256,Z2958,Z256,Z256⟩,⟨Z941,Z3611,Z941,Z941⟩,Z1749,(R u41 Z2289 41)⟩,⟨⟨Z336,(R Z3102 u116 116),Z336,Z336⟩,⟨(R Z1094 u81 81),Z3760,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1880,Z2396⟩,⟨⟨Z545,Z3293,Z545,Z545⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3896,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z2019,(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z2626 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z587 u16 16),Z3324,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1345 25),Z2068⟩,⟨⟨Z174,Z2802,Z174,Z174⟩,⟨(R u80 Z753 80),Z3465,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u32 (R u30 Z1504 30) 32),(R u105 Z2212 105)⟩,⟨⟨Z282,Z3005,Z282,Z282⟩,⟨Z989,Z3653,Z989,Z989⟩,Z1796,Z2337⟩,⟨⟨(R u80 Z381 80),Z3145,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1167,Z3821,Z1167,Z1167⟩,Z1929,Z2427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2648,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z622,Z3351,Z622,Z622⟩,(R u89 Z1382 89),(R u105 Z2101 105)⟩,⟨⟨Z192,Z2827,Z192,Z192⟩,⟨(R (R u80 Z824 80) u96 96),Z3521,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,(R u32 Z1560 32),Z2242⟩,⟨⟨Z299,Z3043,Z299,Z299⟩,⟨Z1036,Z3686,Z1036,Z1036⟩,Z1828,Z2363⟩,⟨⟨Z474,(R u118 Z3198 118),Z474,Z474⟩,⟨Z1195,Z3854,Z1195,Z1195⟩,(R u118 Z1962 118),Z2467⟩⟩,⟨⟨⟨Z113,(R u113 Z2720 113),Z113,Z113⟩,⟨(R Z670 u73 73),Z3395,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u32 Z1412 32),(R u105 Z2144 105)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z907 u17 17),Z3561,(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1600 u96 96),Z2268⟩,⟨⟨Z319,(R Z3077 u64 64),Z319,Z319⟩,⟨(R Z1068 u17 17),Z3742,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1862,Z2379⟩,⟨⟨Z512,Z3250,Z512,Z512⟩,⟨(R Z1248 u96 96),Z3872,(R Z1248 u96 96),(R Z1248 u96 96)⟩,(R Z2000 u40 40),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z149,(R u118 Z2780 118),Z149,Z149⟩,⟨(R Z722 u94 94),Z3433,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u30 (R u25 Z1453 25) 30),(R u41 Z2181 41)⟩,⟨⟨Z260,(R Z2968 u57 57),Z260,Z260⟩,⟨Z945,Z3615,Z945,Z945⟩,Z1753,Z2300⟩,⟨⟨Z343,Z3107,Z343,Z343⟩,⟨(R u30 Z1112 30),Z3764,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1887,Z2401⟩,⟨⟨Z556,Z3301,Z556,Z556⟩,⟨(R u30 (R u25 Z1293 25) 30),Z3902,(R u30 (R u25 Z1293 25) 30),(R u30 (R u25 Z1293 25) 30)⟩,Z2024,(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2636,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z591 u16 16),Z3328,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1355 25),Z2074⟩,⟨⟨Z178,Z2806,Z178,Z178⟩,⟨(R u80 Z760 80),Z3495,(R u80 Z760 80),(R u80 Z760 80)⟩,(R u32 (R u30 Z1514 30) 32),Z2229⟩,⟨⟨Z286,Z3009,Z286,Z286⟩,⟨(R Z1010 u24 24),Z3660,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1800,Z2342⟩,⟨⟨(R u80 Z388 80),(R Z3156 u121 121),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1171 u24 24),Z3827,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1945 u40 40) u54 54),Z2432⟩⟩,⟨⟨⟨Z87,(R u49 Z2692 49),Z87,Z87⟩,⟨(R Z643 u9 9),Z3368,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u32 Z1399 32),Z2117⟩,⟨⟨(R u1 Z199 1),Z2831,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u80 Z828 80) u96 96),Z3528,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,Z1567,Z2255⟩,⟨⟨Z304,(R Z3051 u121 121),Z304,Z304⟩,⟨(R Z1040 u116 116),Z3701,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1838,Z2367⟩,⟨⟨(R Z482 u9 9),Z3225,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1199,Z3859,Z1199,Z1199⟩,(R u118 Z1969 118),(R u80 Z2476 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u118 Z2764 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z678,Z3413,Z678,Z678⟩,Z1428,(R u105 Z2148 105)⟩,⟨⟨(R u65 Z237 65),Z2874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z922,Z3585,Z922,Z922⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2274⟩,⟨⟨Z328,Z3085,Z328,Z328⟩,⟨Z1076,Z3747,Z1076,Z1076⟩,(R Z1868 u116 116),Z2385⟩,⟨⟨Z520,Z3258,Z520,Z520⟩,⟨(R Z1253 u96 96),Z3878,(R Z1253 u96 96),(R Z1253 u96 96)⟩,Z2009,(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z153,(R u118 Z2785 118),Z153,Z153⟩,⟨Z737,Z3439,Z737,Z737⟩,(R u25 Z1464 25),(R u41 Z2185 41)⟩,⟨⟨Z265,Z2983,Z265,Z265⟩,⟨(R Z960 u17 17),Z3619,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1757,(R u105 Z2309 105)⟩,⟨⟨Z347,Z3119,Z347,Z347⟩,⟨(R u118 Z1125 118),Z3771,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1900,Z2410⟩,⟨⟨(R Z564 u73 73),(R Z3312 u96 96),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1297 25),Z3909,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z2028,(R u49 Z2586 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2591 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z574,Z3317,Z574,Z574⟩,⟨(R u89 Z1322 89),Z3916,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2061⟩,⟨⟨Z158,Z2792,Z158,Z158⟩,⟨(R Z745 u16 16),Z3449,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1486 89),(R u105 Z2199 105)⟩,⟨⟨Z270,Z2988,Z270,Z270⟩,⟨Z970,Z3641,Z970,Z970⟩,Z1770,(R u105 Z2320 105)⟩,⟨⟨Z354,(R Z3131 u57 57),Z354,Z354⟩,⟨(R u118 Z1137 118),Z3793,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1912,Z2417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u80 Z608 80),Z3334,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u89 Z1369 89),Z2079⟩,⟨⟨Z183,Z2817,Z183,Z183⟩,⟨(R u80 Z808 80),Z3505,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u30 Z1525 30),Z2235⟩,⟨⟨Z291,Z3030,Z291,Z291⟩,⟨Z1017,Z3672,Z1017,Z1017⟩,(R Z1813 u97 97),Z2347⟩,⟨⟨(R u80 Z397 80),(R (R Z3179 u54 54) u64 64),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1184,Z3832,Z1184,Z1184⟩,(R (R Z1950 u40 40) u54 54),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2700 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z652,Z3384,Z652,Z652⟩,(R u32 Z1405 32),(R u41 Z2122 41)⟩,⟨⟨(R u1 Z207 1),Z2836,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z896,Z3542,Z896,Z896⟩,Z1593,Z2261⟩,⟨⟨Z309,Z3062,Z309,Z309⟩,⟨Z1046,Z3712,Z1046,Z1046⟩,(R Z1844 u40 40),Z2372⟩,⟨⟨Z498,(R Z3234 u64 64),Z498,Z498⟩,⟨Z1233,Z3864,Z1233,Z1233⟩,Z1992,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u118 Z2773 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z690 30),Z3422,(R u30 Z690 30),(R u30 Z690 30)⟩,Z1436,Z2169⟩,⟨⟨Z249,(R Z2891 u116 116),Z249,Z249⟩,⟨(R Z933 u81 81),Z3608,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1731,(R u41 Z2283 41)⟩,⟨⟨Z333,(R Z3099 u116 116),Z333,Z333⟩,⟨(R Z1090 u81 81),Z3757,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1874,Z2390⟩,⟨⟨Z531,Z3263,Z531,Z531⟩,⟨(R u89 Z1272 89),Z3885,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z2016,(R u118 (R u113 Z2553 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2615 113),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z581,Z3321,Z581,Z581⟩,(R u25 Z1342 25),Z2065⟩,⟨⟨Z165,Z2796,Z165,Z165⟩,⟨(R Z749 u16 16),Z3462,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1497 u94 94),(R u105 Z2209 105)⟩,⟨⟨Z276,(R Z2997 u121 121),Z276,Z276⟩,⟨Z981,Z3649,Z981,Z981⟩,(R Z1788 u33 33),Z2331⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3139,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1163,Z3806,Z1163,Z1163⟩,(R Z1922 u97 97),Z2424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z618,Z3340,Z618,Z618⟩,(R u89 Z1379 89),(R u41 Z2086 41)⟩,⟨⟨Z187,Z2821,Z187,Z187⟩,⟨(R u80 Z816 80),Z3512,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u32 Z1557 32),Z2239⟩,⟨⟨Z296,Z3034,Z296,Z296⟩,⟨Z1023,Z3680,Z1023,Z1023⟩,Z1821,Z2357⟩,⟨⟨Z471,Z3190,Z471,Z471⟩,⟨Z1190,Z3849,Z1190,Z1190⟩,(R u118 Z1956 118),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z664,Z3392,Z664,Z664⟩,Z1409,(R u41 Z2126 41)⟩,⟨⟨Z218,(R (R (R Z2863 u24 24) u40 40) u54 54),Z218,Z218⟩,⟨Z903,Z3557,Z903,Z903⟩,Z1597,Z2265⟩,⟨⟨Z316,(R Z3074 u64 64),Z316,Z316⟩,⟨(R Z1063 u17 17),Z3732,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1851,Z2376⟩,⟨⟨Z505,Z3244,Z505,Z505⟩,⟨Z1240,Z3869,Z1240,Z1240⟩,Z1997,(R u113 Z2506 113)⟩⟩,⟨⟨⟨Z146,(R u118 Z2777 118),Z146,Z146⟩,⟨(R u80 Z699 80),Z3428,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1447,(R u41 Z2173 41)⟩,⟨⟨Z257,Z2959,Z257,Z257⟩,⟨Z942,Z3612,Z942,Z942⟩,Z1750,(R u41 Z2293 41)⟩,⟨⟨Z340,(R Z3103 u116 116),Z340,Z340⟩,⟨Z1095,Z3761,Z1095,Z1095⟩,Z1881,Z2397⟩,⟨⟨Z547,Z3295,Z547,Z547⟩,⟨Z1288,Z3897,Z1288,Z1288⟩,Z2020,(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z588 u16 16),Z3325,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1352 25),Z2069⟩,⟨⟨Z175,Z2803,Z175,Z175⟩,⟨(R u80 Z754 80),Z3467,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u32 (R u30 Z1511 30) 32),Z2221⟩,⟨⟨Z283,Z3006,Z283,Z283⟩,⟨Z998,Z3654,Z998,Z998⟩,Z1797,Z2338⟩,⟨⟨(R u80 Z384 80),Z3146,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1168,Z3823,Z1168,Z1168⟩,Z1931,Z2428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z633,Z3352,Z633,Z633⟩,(R u89 Z1383 89),(R u105 Z2102 105)⟩,⟨⟨Z193,Z2828,Z193,Z193⟩,⟨(R u80 Z825 80),Z3522,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u32 Z1561 32),Z2243⟩,⟨⟨Z300,Z3045,Z300,Z300⟩,⟨(R Z1037 u116 116),Z3688,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1832,Z2364⟩,⟨⟨Z477,(R u118 Z3201 118),Z477,Z477⟩,⟨Z1196,Z3855,Z1196,Z1196⟩,Z1963,(R u80 Z2468 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u113 Z2724 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z671,Z3397,Z671,Z671⟩,(R u32 Z1413 32),(R u105 Z2145 105)⟩,⟨⟨(R u65 Z231 65),(R u118 Z2868 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z908 u17 17),Z3575,(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1602 u96 96),Z2269⟩,⟨⟨Z320,(R Z3078 u64 64),Z320,Z320⟩,⟨Z1070,Z3743,Z1070,Z1070⟩,(R Z1865 u116 116),Z2381⟩,⟨⟨Z517,Z3251,Z517,Z517⟩,⟨(R Z1249 u96 96),Z3874,(R Z1249 u96 96),(R Z1249 u96 96)⟩,(R Z2001 u40 40),Z2522⟩⟩,⟨⟨⟨Z150,(R u118 Z2781 118),Z150,Z150⟩,⟨Z724,Z3434,Z724,Z724⟩,(R u30 (R u25 Z1454 25) 30),(R u41 Z2182 41)⟩,⟨⟨Z261,(R Z2969 u57 57),Z261,Z261⟩,⟨Z953,Z3616,Z953,Z953⟩,Z1754,(R u105 Z2303 105)⟩,⟨⟨Z344,Z3108,Z344,Z344⟩,⟨(R (R Z1118 u24 24) u54 54),Z3765,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R Z1896 u33 33),Z2402⟩,⟨⟨(R Z559 u73 73),Z3302,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u30 (R u25 Z1294 25) 30),Z3903,(R u30 (R u25 Z1294 25) 30),(R u30 (R u25 Z1294 25) 30)⟩,Z2025,(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u80 Z592 80),Z3330,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u25 Z1356 25),Z2075⟩,⟨⟨Z179,Z2807,Z179,Z179⟩,⟨Z776,Z3496,Z776,Z776⟩,(R u32 (R u30 Z1515 30) 32),Z2230⟩,⟨⟨Z287,Z3017,Z287,Z287⟩,⟨(R Z1011 u24 24),Z3665,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1801,Z2343⟩,⟨⟨(R u80 Z390 80),(R Z3157 u121 121),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1172 u24 24),Z3828,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1946 u40 40),Z2433⟩⟩,⟨⟨⟨Z88,(R u49 Z2693 49),Z88,Z88⟩,⟨(R Z644 u9 9),Z3372,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u32 Z1400 32),(R u41 Z2118 41)⟩,⟨⟨(R u1 Z200 1),Z2832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u80 Z829 80) u96 96),Z3534,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,Z1568,Z2257⟩,⟨⟨Z305,Z3052,Z305,Z305⟩,⟨(R Z1041 u116 116),Z3703,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z1839 u40 40),Z2368⟩,⟨⟨(R Z483 u9 9),Z3230,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1200,Z3860,Z1200,Z1200⟩,Z1972,(R u80 Z2477 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u118 Z2768 118),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z679 30),Z3415,(R u30 Z679 30),(R u30 Z679 30)⟩,Z1429,(R u105 Z2149 105)⟩,⟨⟨(R u65 Z238 65),Z2875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z923,Z3598,Z923,Z923⟩,Z1712,Z2276⟩,⟨⟨Z329,Z3088,Z329,Z329⟩,⟨Z1077,Z3749,Z1077,Z1077⟩,(R Z1869 u116 116),Z2386⟩,⟨⟨Z521,Z3259,Z521,Z521⟩,⟨(R u25 Z1256 25),Z3879,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z2010,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z154,Z2787,Z154,Z154⟩,⟨Z741,Z3441,Z741,Z741⟩,(R u25 Z1465 25),(R u41 Z2186 41)⟩,⟨⟨Z266,Z2984,Z266,Z266⟩,⟨(R Z962 u17 17),Z3620,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1761 u97 97),(R u105 Z2313 105)⟩,⟨⟨Z348,Z3120,Z348,Z348⟩,⟨Z1127,Z3773,Z1127,Z1127⟩,Z1901,Z2411⟩,⟨⟨Z565,(R Z3313 u96 96),Z565,Z565⟩,⟨(R u25 Z1298 25),Z3910,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z2029,(R u49 Z2587 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2612 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z575,Z3318,Z575,Z575⟩,(R u89 Z1323 89),Z2062⟩,⟨⟨Z159,Z2793,Z159,Z159⟩,⟨(R Z746 u16 16),Z3452,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1490 89),(R u105 Z2200 105)⟩,⟨⟨Z272,Z2991,Z272,Z272⟩,⟨Z971,Z3642,Z971,Z971⟩,Z1771,(R u105 Z2321 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3133,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u118 Z1140 118),Z3794,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1913,Z2418⟩⟩,⟨⟨⟨Z61,Z2642,Z61,Z61⟩,⟨(R u80 Z609 80),Z3335,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u89 Z1370 89),Z2080⟩,⟨⟨Z184,Z2818,Z184,Z184⟩,⟨(R u80 Z810 80),Z3506,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1553,Z2236⟩,⟨⟨Z292,Z3031,Z292,Z292⟩,⟨Z1018,Z3675,Z1018,Z1018⟩,(R Z1815 u97 97),Z2349⟩,⟨⟨Z402,Z3185,Z402,Z402⟩,⟨Z1185,Z3842,Z1185,Z1185⟩,Z1951,(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2705 u54 54),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z653,Z3385,Z653,Z653⟩,(R u32 Z1406 32),(R u41 Z2123 41)⟩,⟨⟨(R u1 Z211 1),Z2840,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z897,Z3543,Z897,Z897⟩,Z1594,Z2262⟩,⟨⟨Z310,Z3066,Z310,Z310⟩,⟨Z1052,Z3719,Z1052,Z1052⟩,Z1845,Z2373⟩,⟨⟨Z502,(R Z3235 u64 64),Z502,Z502⟩,⟨Z1234,Z3866,Z1234,Z1234⟩,Z1993,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u118 Z2774 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z691 30),Z3424,(R u30 Z691 30),(R u30 Z691 30)⟩,Z1440,Z2170⟩,⟨⟨Z250,Z2946,Z250,Z250⟩,⟨(R Z934 u81 81),Z3609,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1736 u33 33),(R u41 Z2287 41)⟩,⟨⟨Z334,(R Z3100 u116 116),Z334,Z334⟩,⟨(R Z1091 u81 81),Z3758,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1875,Z2391⟩,⟨⟨(R Z536 u9 9),Z3291,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1273 89),Z3886,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z2017,(R u118 (R u113 Z2554 113) 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u113 Z2616 113),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z585,Z3322,Z585,Z585⟩,(R u25 Z1343 25),Z2066⟩,⟨⟨Z172,Z2797,Z172,Z172⟩,⟨(R u80 Z751 80),Z3463,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u32 (R u30 Z1502 30) 32),(R u105 Z2210 105)⟩,⟨⟨Z277,Z2999,Z277,Z277⟩,⟨(R Z986 u81 81),Z3651,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1789 u33 33),Z2332⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3140,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1165,Z3808,Z1165,Z1165⟩,(R Z1923 u97 97),Z2425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2646,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z620,Z3341,Z620,Z620⟩,(R u89 Z1380 89),(R u41 Z2090 41)⟩,⟨⟨Z188,Z2822,Z188,Z188⟩,⟨(R u80 Z818 80),Z3514,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u32 Z1558 32),Z2240⟩,⟨⟨Z297,Z3035,Z297,Z297⟩,⟨Z1029,Z3682,Z1029,Z1029⟩,Z1822,Z2358⟩,⟨⟨Z472,(R u118 Z3192 118),Z472,Z472⟩,⟨Z1191,Z3852,Z1191,Z1191⟩,Z1957,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u118 (R u113 Z2714 113) 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z666 u73 73),Z3393,(R Z666 u73 73),(R Z666 u73 73)⟩,Z1410,(R u41 Z2127 41)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z904 u17 17),Z3559,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1598,Z2266⟩,⟨⟨Z317,(R Z3075 u64 64),Z317,Z317⟩,⟨(R Z1064 u17 17),Z3733,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1857,Z2377⟩,⟨⟨(R Z509 u73 73),Z3248,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1243,Z3870,Z1243,Z1243⟩,(R Z1998 u40 40),(R u113 Z2507 113)⟩⟩,⟨⟨⟨Z147,(R u118 Z2778 118),Z147,Z147⟩,⟨(R u80 Z701 80),Z3430,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u30 (R u25 Z1448 25) 30),(R u41 Z2174 41)⟩,⟨⟨Z258,Z2960,Z258,Z258⟩,⟨Z943,Z3613,Z943,Z943⟩,Z1751,(R u41 Z2294 41)⟩,⟨⟨Z341,(R Z3104 u116 116),Z341,Z341⟩,⟨(R u30 Z1100 30),Z3762,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z1885,Z2398⟩,⟨⟨Z548,Z3296,Z548,Z548⟩,⟨(R u30 (R u25 Z1289 25) 30),Z3898,(R u30 (R u25 Z1289 25) 30),(R u30 (R u25 Z1289 25) 30)⟩,Z2021,(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2634,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z589,Z3326,Z589,Z589⟩,(R u25 Z1353 25),Z2070⟩,⟨⟨Z176,Z2804,Z176,Z176⟩,⟨(R u80 Z757 80),Z3488,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u32 (R u30 Z1512 30) 32),Z2223⟩,⟨⟨Z284,Z3007,Z284,Z284⟩,⟨Z999,Z3656,Z999,Z999⟩,Z1798,Z2340⟩,⟨⟨Z385,Z3147,Z385,Z385⟩,⟨(R Z1169 u24 24),Z3824,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1933,Z2430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z634,Z3359,Z634,Z634⟩,Z1392,(R u105 Z2106 105)⟩,⟨⟨Z194,Z2829,Z194,Z194⟩,⟨(R (R u80 Z826 80) u96 96),Z3524,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,(R u32 Z1562 32),Z2247⟩,⟨⟨Z302,(R Z3048 u121 121),Z302,Z302⟩,⟨(R Z1038 u116 116),Z3697,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1833,Z2365⟩,⟨⟨(R Z480 u9 9),(R Z3207 u94 94),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1197,Z3856,Z1197,Z1197⟩,(R u118 Z1966 118),(R u80 Z2471 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u113 Z2725 113),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z676,Z3399,Z676,Z676⟩,Z1414,(R u105 Z2146 105)⟩,⟨⟨(R u65 Z232 65),(R u118 Z2869 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z920,Z3581,Z920,Z920⟩,(R Z1604 u96 96),Z2271⟩,⟨⟨Z322,Z3081,Z322,Z322⟩,⟨Z1071,Z3745,Z1071,Z1071⟩,Z1866,Z2382⟩,⟨⟨Z518,Z3253,Z518,Z518⟩,⟨(R Z1251 u96 96),Z3875,(R Z1251 u96 96),(R Z1251 u96 96)⟩,(R Z2002 u40 40),(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z151,(R u118 Z2782 118),Z151,Z151⟩,⟨Z735,Z3436,Z735,Z735⟩,(R u25 Z1458 25),(R u41 Z2183 41)⟩,⟨⟨Z262,(R Z2970 u57 57),Z262,Z262⟩,⟨Z954,Z3617,Z954,Z954⟩,Z1755,(R u105 Z2307 105)⟩,⟨⟨Z345,Z3109,Z345,Z345⟩,⟨Z1122,Z3767,Z1122,Z1122⟩,(R Z1897 u33 33),Z2403⟩,⟨⟨(R Z561 u73 73),Z3304,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u30 (R u25 Z1295 25) 30),Z3907,(R u30 (R u25 Z1295 25) 30),(R u30 (R u25 Z1295 25) 30)⟩,Z2026,(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2638,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z603 80),Z3331,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u25 Z1357 25),Z2076⟩,⟨⟨Z180,Z2813,Z180,Z180⟩,⟨(R u80 Z804 80),Z3498,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u32 (R u30 Z1516 30) 32),Z2232⟩,⟨⟨Z288,Z3018,Z288,Z288⟩,⟨(R Z1012 u24 24),Z3666,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1808,Z2344⟩,⟨⟨(R u80 Z393 80),Z3158,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1173 u24 24),Z3829,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1947 u40 40) u54 54),Z2434⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2694 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z646,Z3375,Z646,Z646⟩,(R u32 Z1401 32),(R u41 Z2119 41)⟩,⟨⟨(R u1 Z201 1),Z2833,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z883,Z3536,Z883,Z883⟩,Z1571,Z2258⟩,⟨⟨Z306,Z3054,Z306,Z306⟩,⟨Z1042,Z3704,Z1042,Z1042⟩,(R Z1840 u40 40),Z2369⟩,⟨⟨(R Z484 u9 9),Z3231,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1228,Z3861,Z1228,Z1228⟩,Z1977,(R u80 Z2479 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u118 Z2769 118),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z681 30),Z3417,(R u30 Z681 30),(R u30 Z681 30)⟩,Z1430,(R u105 Z2151 105)⟩,⟨⟨(R u65 Z239 65),(R u118 Z2880 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z924,Z3601,Z924,Z924⟩,Z1723,(R u41 Z2277 41)⟩,⟨⟨Z330,Z3091,Z330,Z330⟩,⟨Z1078,Z3753,Z1078,Z1078⟩,(R Z1870 u116 116),Z2387⟩,⟨⟨Z522,Z3260,Z522,Z522⟩,⟨(R u25 Z1257 25),Z3880,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z2012,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z155,Z2789,Z155,Z155⟩,⟨Z742,Z3445,Z742,Z742⟩,(R u25 Z1466 25),Z2195⟩,⟨⟨Z267,Z2985,Z267,Z267⟩,⟨Z967,Z3632,Z967,Z967⟩,(R Z1762 u97 97),(R u105 Z2314 105)⟩,⟨⟨Z350,Z3121,Z350,Z350⟩,⟨(R u118 Z1128 118),Z3774,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1906,Z2413⟩,⟨⟨Z567,(R Z3314 u96 96),Z567,Z567⟩,⟨(R u89 Z1316 89),Z3911,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z2057,(R u49 Z2588 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
