import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s700516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124410592) (lf 57349) (lf 57349)) (lf 720660063086346376) (lf 46734412161093) (lf 53332690051161)) (node (node (lf 40134926016521) (lf 3490077) (lf 40134926016521) (lf 40134926016521)) (lf 123705863938201) (lf 13893197963) (lf 62129454227529)) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 58826892337163) (lf 132505178595533) (lf 140203907735783)) (node (node (lf 9346855575561) (lf 3506545) (lf 9346855575561) (lf 9346855575561)) (lf 483381) (lf 123709622395033) (lf 8121131097))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (lf 12550643867) (lf 56630687899719) (lf 9445746397716005191840)) (node (node (lf 92919001391241) (lf 3522857) (lf 92919001391241) (lf 92919001391241)) (lf 10773348927599370608644) (lf 12249124504285601103884) (lf 7449960491)) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (lf 1351139264859291684) (lf 132505178546321) (lf 1974385)) (node (node (lf 97317584773257) (lf 3473785) (lf 97317584773257) (lf 97317584773257)) (lf 12148056213) (lf 2056347) (lf 140204713140459))) (node (node (node (lf 1543577607) (lf 3211535) (lf 1543577607) (lf 1543577607)) (lf 10537361557) (lf 57729259970569) (lf 7852630117)) (node (node (lf 2885902347) (lf 3309875) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 43435743043599) (lf 59930564993069)) (node (node (lf 43431850270727) (lf 3473761) (lf 43431850270727) (lf 43431850270727)) (lf 3154468903) (lf 6241820693) (lf 1153054011731607728)) (node (node (lf 10182981059645553156100) (lf 3408255) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 483371) (lf 15101304989) (lf 14020088513050675347548))) (node (node (node (lf 11208417415) (lf 3211543) (lf 11208417415) (lf 11208417415)) (lf 88521357582479) (lf 972888033719779464) (lf 7449927751)) (node (node (lf 15944059559947) (lf 3211591) (lf 15944059559947) (lf 15944059559947)) (lf 7046766601) (lf 114912858267791) (lf 62129856929839)) (node (node (lf 113809185431687) (lf 3228009) (lf 113809185431687) (lf 113809185431687)) (lf 1071953480082833550) (lf 66526963769431) (lf 2023543)) (node (node (lf 100065759912070) (lf 2064508) (lf 100065759912070) (lf 100065759912070)) (lf 16979959965) (lf 69825364418639) (lf 1153061709118619886)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 972865490711134344) (lf 11953940565911115702276) (lf 193520556818524)) (node (node (lf 84122371432583) (lf 3473695) (lf 84122371432583) (lf 84122371432583)) (lf 1008894837821505688) (lf 51132458688581) (lf 66528037642281)) (node (node (lf 86321394720907) (lf 3359055) (lf 86321394720907) (lf 86321394720907)) (lf 102816082665643) (lf 114912858284177) (lf 140203907735727)) (node (node (lf 149534722342920) (lf 3228021) (lf 149534722342920) (lf 149534722342920)) (lf 1532087) (lf 123159866572952) (lf 141303956283609))) (node (node (node (lf 10000343173) (lf 3358983) (lf 10000343173) (lf 10000343173)) (lf 1286173) (lf 12027736550504854511622) (lf 843877)) (node (node (lf 6198790635083801870468) (lf 3326251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517145063557) (lf 112713566560397) (lf 109412288176133265261412394)) (node (node (lf 6346382602072256233604) (lf 3342681) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1351139264859242508) (lf 8855378520966094717072) (lf 1657386792662171752)) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16577388711) (lf 68725987057749) (lf 139105067163835))) (node (node (node (lf 2617368583) (lf 3375377) (lf 2617368583) (lf 2617368583)) (lf 14832378013) (lf 12101532526851584983048) (lf 7852564517)) (node (node (lf 9597722763) (lf 3277113) (lf 9597722763) (lf 9597722763)) (lf 127004935774343) (lf 61029271330887) (lf 68727060930637)) (node (node (lf 43432789794827) (lf 3162467) (lf 43432789794827) (lf 43432789794827)) (lf 7449468943) (lf 6376071255) (lf 68727597867093)) (node (node (lf 98966516727957) (lf 1245208) (lf 98966516727957) (lf 98966516727957)) (lf 8254873643) (lf 139103322218701) (lf 16980549853))) (node (node (node (lf 13745036271623) (lf 3408153) (lf 13745036271623) (lf 13745036271623)) (lf 8191075032088930599054) (lf 58829174317131) (lf 16577847527)) (node (node (lf 42333143932939) (lf 3408201) (lf 42333143932939) (lf 42333143932939)) (lf 97318121824393) (lf 131405532717199) (lf 69826572574799)) (node (node (lf 96217938911371) (lf 3178861) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849709) (lf 53332287332425) (lf 1684415537923154022)) (node (lf 1677910025) (lf 138550948757660) (lf 12913288357382309134366) (lf 1148555360443678942)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 32437673631771) (lf 125907840311429) (lf 141302345490649)) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (lf 1351717) (lf 51132458688525) (lf 108807751456828358694338600)) (node (node (lf 112710479093899) (lf 3539279) (lf 112710479093899) (lf 112710479093899)) (lf 129204227498123) (lf 123709085556937) (lf 131407411798191)) (node (node (lf 88520417992841) (lf 3162487) (lf 88520417992841) (lf 88520417992841)) (lf 434197) (lf 1810635) (lf 140754200477912))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (lf 1279038238836817932) (lf 113263121064070) (lf 1892581)) (node (node (lf 1138699) (lf 3506477) (lf 1138699) (lf 1138699)) (lf 810742502202318980) (lf 990906280989769924) (lf 16846250155)) (node (node (lf 7527046286980775231620) (lf 3244383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11611234469) (lf 712789) (lf 141303419363537)) (node (node (lf 7674638256168252833928) (lf 3342715) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 434201) (lf 68725987057693) (lf 17114816699))) (node (node (node (lf 79187223900077411688054791) (lf 3490065) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 17044242358287) (lf 119310502125765) (lf 15369543845)) (node (node (lf 10403045515) (lf 3309887) (lf 10403045515) (lf 10403045515)) (lf 1035927981531652230) (lf 12322920488879339946054) (lf 68726792429613)) (node (node (lf 43433863667727) (lf 3309923) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 6376054855) (lf 13724936101521842143284)) (node (node (lf 47830836387863) (lf 1409068) (lf 47830836387863) (lf 47830836387863)) (lf 2056379) (lf 1135030266232406172) (lf 8523833455))) (node (node (node (lf 40134925950983) (lf 3162395) (lf 40134925950983) (lf 40134925950983)) (lf 999886538786652302) (lf 1486246156383641610) (lf 16577781927)) (node (node (lf 42332338626565) (lf 3539273) (lf 42332338626565) (lf 42332338626565)) (lf 96768366002312) (lf 8781650092566125297862) (lf 61030076637231)) (node (node (lf 113810124955783) (lf 3285391) (lf 113810124955783) (lf 113810124955783)) (lf 97318390276241) (lf 66526963769417) (lf 140204444672183)) (node (lf 5972893717) (lf 1040443) (lf 140202833862863) (lf 141304358969585)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 87421711769739) (lf 1630279) (lf 141302345441489)) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (lf 29140078338053) (lf 12249124504285601153092) (lf 7315742795)) (node (node (lf 112709673787525) (lf 3277139) (lf 112709673787525) (lf 112709673787525)) (lf 1053944578930204810) (lf 123709085556881) (lf 140203773255855)) (node (node (lf 114910844559503) (lf 3309943) (lf 114910844559503) (lf 114910844559503)) (lf 7852171285) (lf 2056415) (lf 69827377979451))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (lf 10478164980977407000588) (lf 40136939708425) (lf 7315726437)) (node (node (lf 5033271307) (lf 3162419) (lf 5033271307) (lf 5033271307)) (lf 25841275035655) (lf 990904631520952460) (lf 62129722712141)) (node (node (lf 25839664226315) (lf 3342687) (lf 25839664226315) (lf 25839664226315)) (lf 11879686285) (lf 7852466261) (lf 140753663541456)) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (lf 991257) (lf 68725718491165) (lf 14020088513050675347548))) (node (node (node (lf 13355786375) (lf 3227925) (lf 13355786375) (lf 13355786375)) (lf 6375596059) (lf 119310502109321) (lf 7986815079)) (node (node (lf 13624369291) (lf 3227973) (lf 13624369291) (lf 13624369291)) (lf 57727112241161) (lf 12322920488879339913230) (lf 110016824868412175078228012)) (node (node (lf 96216999387275) (lf 3424615) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 5839052823) (lf 139104664461493)) (node (node (lf 87421443301511) (lf 1687630) (lf 87421443301511) (lf 87421443301511)) (lf 16980074653) (lf 53332690001951) (lf 141304358887647))) (node (node (node (lf 40133852209157) (lf 3293467) (lf 40133852209157) (lf 40133852209157)) (lf 88521357598865) (lf 15772262603) (lf 62129454243913)) (node (node (lf 24740957888517) (lf 3293515) (lf 24740957888517) (lf 24740957888517)) (lf 25841543503883) (lf 8781650092566125265038) (lf 110621361574202983892762670)) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 797232803100295312) (lf 103971162662587912732344344) (lf 139654554501302)) (node (lf 119307280507029) (lf 3959808031) (lf 14966972575) (lf 141304224751841))))) (node (node (node (node (node (lf 90117) (lf 1157564759124345056) (lf 90117) (lf 90117)) (lf 7969714099905612644488) (lf 55530505183301) (lf 1585320401457348696)) (node (node (lf 40134926082057) (lf 3522845) (lf 40134926082057) (lf 40134926082057)) (lf 123705863938193) (lf 129206509461643) (lf 62129454227497)) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 32438747488267) (lf 114912858316945) (lf 132507192058063)) (node (node (lf 1224988445433233416) (lf 3539313) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 20535787572) (lf 136904298930329) (lf 8121032793))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 102815008776331) (lf 47833655336967) (lf 9445746397716005126304)) (node (node (lf 110511187435657) (lf 3244331) (lf 110511187435657) (lf 110511187435657)) (lf 99517413531813) (lf 121510062301387) (lf 8255266891)) (node (node (lf 112710479093893) (lf 3178841) (lf 112710479093893) (lf 112710479093893)) (lf 11068532857727317475340) (lf 132506252353681) (lf 62129856946281)) (node (node (lf 114909770817673) (lf 3539321) (lf 114909770817673) (lf 114909770817673)) (lf 16443154597) (lf 1126021967398912154) (lf 17114833147))) (node (node (node (lf 2617319431) (lf 3244303) (lf 2617319431) (lf 2617319431)) (lf 10537361549) (lf 57730333745161) (lf 7315693637)) (node (node (lf 5033385995) (lf 3326259) (lf 5033385995) (lf 5033385995)) (lf 127005338443943) (lf 61029271330891) (lf 68727060930661)) (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (lf 3154468879) (lf 7852433477) (lf 140753663295664)) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (lf 483355) (lf 16980353229) (lf 1711436585663037532))) (node (node (node (lf 13355901063) (lf 3277079) (lf 13355901063) (lf 13355901063)) (lf 87421577519247) (lf 972891882211819656) (lf 7449927719)) (node (node (lf 24740152582155) (lf 3260743) (lf 24740152582155) (lf 24740152582155)) (lf 10920940888539839889416) (lf 131406606508239) (lf 69826572574823)) (node (node (lf 96217938927759) (lf 3309929) (lf 96217938927759) (lf 96217938927759)) (lf 1071952929991475342) (lf 53332287348761) (lf 69827109511271)) (node (node (lf 100066162565254) (lf 2080894) (lf 100066162565254) (lf 100066162565254)) (lf 102266662387868) (lf 52232641437727) (lf 1153061709118619870)))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1138821) (lf 1138821)) (lf 972865490711117960) (lf 125907840344261) (lf 193520556818520)) (node (node (lf 92918464454791) (lf 3522847) (lf 92918464454791) (lf 92918464454791)) (lf 1008894837821505680) (lf 59928551710789) (lf 62129453998121)) (node (node (lf 95117487743115) (lf 3408207) (lf 95117487743115) (lf 95117487743115)) (lf 96218878664843) (lf 132506252353743) (lf 132507191861423)) (node (node (lf 149534722326536) (lf 3277173) (lf 149534722326536) (lf 149534722326536)) (lf 12483739828) (lf 136354476007576) (lf 1153058410315284696))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 15944730714125) (lf 127007486189767) (lf 876645)) (node (node (lf 7379382255801213173892) (lf 3391789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125906229469349) (lf 114912724033677) (lf 16846282987)) (node (node (lf 7526974222789667537028) (lf 3244381) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 97318390292645) (lf 8855446076609906966672) (lf 202317723713644)) (node (node (lf 7674638247921714299016) (lf 3244411) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16577388695) (lf 53332555767837) (lf 16980598971))) (node (node (node (lf 4764852231) (lf 3408145) (lf 4764852231) (lf 4764852231)) (lf 10537312397) (lf 12101532535098123534344) (lf 6778560549)) (node (node (lf 10403029131) (lf 3326265) (lf 10403029131) (lf 10403029131)) (lf 100617059360903) (lf 52232104501263) (lf 68727060930605)) (node (node (lf 43433863536651) (lf 3195235) (lf 43433863536651) (lf 43433863536651)) (lf 11142328842320922066958) (lf 5973401671) (lf 68727597867061)) (node (node (lf 98966248267908) (lf 1277980) (lf 98966248267908) (lf 98966248267908)) (lf 8254873627) (lf 123709890863261) (lf 1153060609606975708))) (node (node (node (lf 22541129293831) (lf 3424537) (lf 22541129293831) (lf 22541129293831)) (lf 999887088878043286) (lf 43435877294091) (lf 16040911047)) (node (node (lf 42334217674763) (lf 3424585) (lf 42334217674763) (lf 42334217674763)) (lf 792726454291169416) (lf 131406606491847) (lf 69826572574767)) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (lf 97318524493969) (lf 66526963769429) (lf 1684412239321022550)) (node (lf 5972893719) (lf 138550546104476) (lf 15101321423) (lf 141304359002361)))) (node (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (lf 1270046982769180699) (lf 112163609419908) (lf 141302345490641)) (node (node (lf 110512261111943) (lf 3309861) (lf 110512261111943) (lf 110512261111943)) (lf 29140078370853) (lf 59928551710733) (lf 1925227)) (node (node (lf 112711552835723) (lf 3162451) (lf 112711552835723) (lf 112711552835723)) (lf 102816082649227) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 97316511015049) (lf 3211639) (lf 97316511015049) (lf 97316511015049)) (lf 958517) (lf 2056413) (lf 140754200461528))) (node (node (node (lf 13221601413) (lf 3260681) (lf 13221601413) (lf 13221601413)) (lf 10478164980977407000588) (lf 126457260597382) (lf 1925349)) (node (node (lf 1006739467) (lf 3522861) (lf 1006739467) (lf 1006739467)) (lf 1026919682362613892) (lf 8117504253868195217548) (lf 15772246187)) (node (node (lf 7527046286980976582788) (lf 3277151) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 95119232770189) (lf 22683500628) (lf 141303419363505)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 991285) (lf 68725718556749) (lf 1144052860663447738))) (node (node (node (lf 9597689991) (lf 3522833) (lf 9597689991) (lf 9597689991)) (lf 2080595991) (lf 110514274869385) (lf 134155788124324)) (node (node (lf 11476787339) (lf 3350935) (lf 11476787339) (lf 11476787339)) (lf 1384489) (lf 12322848423038629232654) (lf 59930162339885)) (node (node (lf 81604190059559036492267526) (lf 3342691) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 131403384971431) (lf 7986733143) (lf 139104933028069)) (node (node (lf 1252017190694215686) (lf 1425454) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 12550758555) (lf 1826911) (lf 8523833439))) (node (node (node (lf 13745036271621) (lf 3195163) (lf 13745036271621) (lf 13745036271621)) (lf 88521357631641) (lf 13893214411) (lf 15503777959)) (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (lf 96768365985928) (lf 8191291231262545068174) (lf 69826438291535)) (node (node (lf 113811198697607) (lf 3309935) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833321) (lf 53332287234073) (lf 136905775440055)) (node (lf 5972893705) (lf 385055) (lf 123710025097375) (lf 141304358969569)))) (node (node (node (node (lf 1409392645) (lf 3326211) (lf 1409392645) (lf 1409392645)) (lf 102815008792731) (lf 47834058006599) (lf 123709622460577)) (node (node (lf 92919001325701) (lf 3260711) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 12249052438445024641036) (lf 7315742763)) (node (node (lf 95118293082253) (lf 3293523) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422538) (lf 132505178579089) (lf 9372026984762366017742)) (node (node (lf 88520417976457) (lf 3342711) (lf 88520417976457) (lf 88520417976457)) (lf 1482917) (lf 1826971) (lf 68727732002875))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1279072873654419468) (lf 48933166964745) (lf 7852597349)) (node (node (lf 1812062219) (lf 3195187) (lf 1812062219) (lf 1812062219)) (lf 1324114368224616454) (lf 990906280989720716) (lf 62129722712109)) (node (node (lf 43431850270731) (lf 3375457) (lf 43431850270731) (lf 43431850270731)) (lf 11611185293) (lf 5973385237) (lf 140753663541424)) (node (node (lf 29139004465157) (lf 3539325) (lf 29139004465157) (lf 29139004465157)) (lf 8120508441) (lf 12839492372788570325020) (lf 1711436586065756268))) (node (node (node (lf 10134610055) (lf 3277077) (lf 10134610055) (lf 10134610055)) (lf 52228882882575) (lf 972891882211819716) (lf 7047274567)) (node (node (lf 13624500363) (lf 3260741) (lf 13624500363) (lf 13624500363)) (lf 2751766537) (lf 131405666967755) (lf 1957999)) (node (node (lf 113809185431691) (lf 3539303) (lf 113809185431691) (lf 113809185431691)) (lf 1071953480082866342) (lf 103367511432038939215052822) (lf 138555110105268)) (node (node (lf 100615985504407) (lf 1835104) (lf 100615985504407) (lf 100615985504407)) (lf 12148121757) (lf 69825498701903) (lf 140204578889967))) (node (node (node (lf 40134925950981) (lf 3326235) (lf 40134925950981) (lf 40134925950981)) (lf 123705863954585) (lf 13758980235) (lf 62129454243881)) (node (node (lf 42333143932933) (lf 3342667) (lf 42333143932933) (lf 42333143932933)) (lf 58827026571307) (lf 8781650092016033906830) (lf 140203907735787)) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1080961229026328744) (lf 103972048137830297584173080) (lf 2039929)) (node (lf 119307280507017) (lf 8523210783) (lf 17114587295) (lf 141304224686305))))) (node (node (node (node (node (lf 90119) (lf 1157563659344281824) (lf 90119) (lf 90119)) (lf 972865490711134356) (lf 42336097181701) (lf 1585320401457348696)) (node (node (lf 79790579942186610048679940) (lf 3359007) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 123705863905425) (lf 1053955576194228362) (lf 66527500738633)) (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 10994736881380184383498) (lf 123709085573321) (lf 132507192058031)) (node (node (lf 1224988445433233416) (lf 3178869) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1499317) (lf 136903761928345) (lf 13872496543863466164312))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 10671579275) (lf 56629748359175) (lf 9445746397715736690848)) (node (node (lf 110512261177481) (lf 3260715) (lf 110512261177481) (lf 110512261177481)) (lf 95119098552453) (lf 114912724082829) (lf 8255266859)) (node (node (lf 112711552835717) (lf 3211609) (lf 112711552835717) (lf 112711552835717)) (lf 1351139264859291660) (lf 8855446076609906966728) (lf 1657386792662171752)) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (lf 16443154581) (lf 1810525) (lf 140204713140411))) (node (node (node (lf 4764803079) (lf 3293455) (lf 4764803079) (lf 4764803079)) (lf 14832345243) (lf 12101532535098123534404) (lf 7315693605)) (node (node (lf 5033517067) (lf 3178809) (lf 5033517067) (lf 5033517067)) (lf 100616656707719) (lf 52232104534031) (lf 62129722662989)) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (lf 7449468971) (lf 5704818709) (lf 2007157)) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 1007675) (lf 14832738461) (lf 16980599029))) (node (node (node (lf 13356032135) (lf 3293463) (lf 13356032135) (lf 13356032135)) (lf 122606218043535) (lf 972891882211803272) (lf 6912794663)) (node (node (lf 42332338626571) (lf 3293511) (lf 42332338626571) (lf 42332338626571)) (lf 97318121824421) (lf 131405532717255) (lf 62129856897103)) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526761) (lf 66526426882121) (lf 69827109511255)) (node (lf 1253401) (lf 138550948823212) (lf 69825364353055) (lf 1153061709118554334)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (lf 1269787) (lf 112713432342661) (lf 193520556802136)) (node (node (lf 110510650499207) (lf 3178789) (lf 110510650499207) (lf 110510650499207)) (lf 1008894837821472912) (lf 42336231399437) (lf 66527500509225)) (node (node (lf 112709673787531) (lf 3457359) (lf 112709673787531) (lf 112709673787531)) (lf 129204361732267) (lf 123709085573265) (lf 140203773485263)) (node (node (lf 88520417992845) (lf 3309941) (lf 88520417992845) (lf 88520417992845)) (lf 1482805) (lf 136354006106264) (lf 140754200477940))) (node (node (node (lf 13221568645) (lf 3424519) (lf 13221568645) (lf 13221568645)) (lf 51129237069837) (lf 113812943986823) (lf 876647)) (node (node (lf 7379454313395251101828) (lf 3440941) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125905424130181) (lf 121510062301325) (lf 16040943819)) (node (node (lf 7527046280383705464964) (lf 3342685) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 11879686315) (lf 8855446076609906933904) (lf 202317723713640)) (node (node (lf 7674638256168252850316) (lf 3277179) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 135252212498582) (lf 68725987057741) (lf 17114816747))) (node (node (node (lf 4764917767) (lf 3440913) (lf 4764917767) (lf 4764917767)) (lf 8117288054694580748428) (lf 12101532535098123517960) (lf 16443547845)) (node (node (lf 11476770955) (lf 3211583) (lf 11476770955) (lf 11476770955)) (lf 1035923583082487942) (lf 61028197523471) (lf 62129722466349)) (node (node (lf 43432789794823) (lf 3228003) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 7986683991) (lf 68727329169461)) (node (node (lf 98966516703364) (lf 1294366) (lf 98966516703364) (lf 98966516703364)) (lf 1532075) (lf 139103322218653) (lf 2089087))) (node (node (node (lf 40133315338247) (lf 3473689) (lf 40133315338247) (lf 40133315338247)) (lf 999887088878043278) (lf 58829040082955) (lf 16040911015)) (node (node (lf 15944059559941) (lf 3457353) (lf 15944059559941) (lf 15944059559941)) (lf 96768366002340) (lf 122609439662223) (lf 62129856700463)) (node (node (lf 113811198697611) (lf 3260781) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 53332287332377) (lf 1684415537855905878)) (node (lf 1677893641) (lf 483375) (lf 17114603743) (lf 141304359002353)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 1270046982634954762) (lf 125357748953220) (lf 123709890961617)) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (lf 24741763391493) (lf 59929625468997) (lf 7449976939)) (node (node (lf 86321394720901) (lf 3195219) (lf 86321394720901) (lf 86321394720901)) (lf 129205167055019) (lf 114912724066449) (lf 140203773452463)) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (lf 3557072917) (lf 1810587) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3326217) (lf 11074183301) (lf 11074183301)) (lf 1279072873654468628) (lf 126457663250566) (lf 15705358564)) (node (node (lf 1812045835) (lf 3359023) (lf 1812045835) (lf 1812045835)) (lf 1026919682631049348) (lf 936861435992506508) (lf 1126030764498567338)) (node (node (lf 1171471) (lf 3293535) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 6241853525) (lf 132507191877809)) (node (node (lf 15944596496389) (lf 3416479) (lf 15944596496389) (lf 15944596496389)) (lf 335897) (lf 51132995575837) (lf 2072701))) (node (node (node (lf 10134560903) (lf 3178773) (lf 10134560903) (lf 10134560903)) (lf 2080595983) (lf 114912455614601) (lf 1892455)) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (lf 2751782949) (lf 12322920480632667160590) (lf 68726792233005)) (node (node (lf 81605370723245044522893318) (lf 3359079) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 131403384971407) (lf 6376054807) (lf 139104933028021)) (node (node (lf 1252047977422454807) (lf 1638472) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 12550774941) (lf 53332690001999) (lf 8523735135))) (node (node (node (lf 22541129293829) (lf 3244315) (lf 22541129293829) (lf 22541129293829)) (lf 88521357631633) (lf 129206509478091) (lf 1108016365720617126)) (node (node (lf 42333143965709) (lf 3244363) (lf 42333143965709) (lf 42333143965709)) (lf 1400875) (lf 8781587041621250719886) (lf 61029808201775)) (node (node (lf 113811198828687) (lf 3342703) (lf 113811198828687) (lf 113811198828687)) (lf 132503030833297) (lf 66526963769369) (lf 140204310323383)) (node (lf 10330573011789929414664) (lf 1040431) (lf 140202833862815) (lf 141304358904033)))) (node (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (lf 10671595675) (lf 56630151028807) (lf 9445746397716005191888)) (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (lf 55528357404677) (lf 12249124496039062568972) (lf 8255299691)) (node (node (lf 112710479126669) (lf 3342675) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 132506252353737) (lf 9372026984762366017710)) (node (node (lf 97316510998665) (lf 3424633) (lf 97316510998665) (lf 97316510998665)) (lf 1482901) (lf 2056395) (lf 1702428837122228282))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (lf 10805813403) (lf 57730333745221) (lf 7047258181)) (node (node (lf 2885804043) (lf 3227955) (lf 2885804043) (lf 2885804043)) (lf 1324114368627269638) (lf 1695823) (lf 68726792478797)) (node (node (lf 17043571204103) (lf 3408225) (lf 17043571204103) (lf 17043571204103)) (lf 792728653582860428) (lf 6241820741) (lf 132507124760752)) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1405189057927249944) (lf 15101305037) (lf 1711436586065756252))) (node (node (node (lf 11208351879) (lf 3293461) (lf 11208351879) (lf 11208351879)) (lf 6375596047) (lf 7969930299079227113608) (lf 7047274535)) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046766629) (lf 114912858300559) (lf 69826572574827)) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (lf 8781442908838841073806) (lf 1777753) (lf 136355885383860)) (node (node (lf 100615582834823) (lf 1966192) (lf 100615582834823) (lf 100615582834823)) (lf 16980025517) (lf 53332689936415) (lf 140204310388959))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 22541666230281) (lf 22541666230281)) (lf 123705863954577) (lf 129206375243915) (lf 66527500755017)) (node (node (lf 42334217674757) (lf 3375437) (lf 42334217674757) (lf 42334217674757)) (lf 32438613270539) (lf 114912858317001) (lf 132507192090831)) (node (node (lf 7600842271574514024582) (lf 3457393) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1080961229026328720) (lf 103972048106303450790821912) (lf 66528306077785)) (node (lf 119307817394325) (lf 1432213954629058590) (lf 140202699514015) (lf 141303956250849))))) (node (node (node (node (node (lf 141837671120900) (lf 3162371) (lf 141837671120900) (lf 141837671120900)) (lf 972861642219094152) (lf 11953940565910847266820) (lf 1585320401457348696)) (node (node (lf 79791760605869319544422404) (lf 3408159) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 725166411895472272) (lf 1679437) (lf 66528037642313)) (node (node (lf 81000834017453136398098436) (lf 3539277) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 10994736881380318601226) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 149534722342924) (lf 3195253) (lf 149534722342924) (lf 149534722342924)) (lf 1532085) (lf 136354476007624) (lf 136905775554777))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (lf 12550660251) (lf 12027736550504451858438) (lf 9445746396616225063072)) (node (node (lf 110512261243017) (lf 3309867) (lf 110512261243017) (lf 110512261243017)) (lf 125905692598437) (lf 121509793849541) (lf 7181262891)) (node (node (lf 112711552966797) (lf 3293529) (lf 112711552966797) (lf 112711552966797)) (lf 11068532857727317475340) (lf 8265082710607389065360) (lf 1657386792662171752)) (node (node (lf 6493974569610265067656) (lf 3195259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282290327) (lf 53332555767885) (lf 16980599019))) (node (node (node (lf 1543626759) (lf 3326223) (lf 1543626759) (lf 1543626759)) (lf 10805813389) (lf 12101460469257547055112) (lf 7852564549)) (node (node (lf 80396297311661228071944203) (lf 3211577) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 127005875314855) (lf 61028197556239) (lf 62129722662957)) (node (node (lf 43433863553039) (lf 3539297) (lf 43433863553039) (lf 43433863553039)) (lf 3154436111) (lf 7852433429) (lf 68727597867109)) (node (node (lf 99516071190661) (lf 1179664) (lf 99516071190661) (lf 99516071190661)) (lf 3959775259) (lf 16980353181) (lf 17249050845))) (node (node (node (lf 1122313) (lf 3326231) (lf 1122313) (lf 1122313)) (lf 720663361889681550) (lf 1663051) (lf 108203214782563847118569510)) (node (node (lf 24740957888523) (lf 3342663) (lf 24740957888523) (lf 24740957888523)) (lf 92919941079177) (lf 113813078204559) (lf 62129856897071)) (node (node (lf 113811198713999) (lf 3391851) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 48934106505241) (lf 66528440279127)) (node (lf 1677910037) (lf 138550948823196) (lf 12913288357932668993566) (lf 1153061708850118878)))) (node (node (node (node (lf 9262121092) (lf 3227907) (lf 9262121092) (lf 9262121092)) (lf 17044376608779) (lf 125907571875973) (lf 123710025179345)) (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (lf 1008894837687255184) (lf 59929625469003) (lf 108807751488355205487820840)) (node (node (lf 95118293049483) (lf 3490127) (lf 95118293049483) (lf 95118293049483)) (lf 102815948431499) (lf 132505178595473) (lf 140203773485231)) (node (node (lf 97316511015053) (lf 3342709) (lf 97316511015053) (lf 97316511015053)) (lf 434213) (lf 1827037) (lf 136905708437720))) (node (node (node (lf 10000375941) (lf 3522823) (lf 10000375941) (lf 10000375941)) (lf 51129237020685) (lf 127007083520135) (lf 194620672491620)) (node (node (lf 7379454317793297612932) (lf 3457325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 125905692565637) (lf 121509793800333) (lf 16040943787)) (node (node (lf 7527046286980976582794) (lf 3211615) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 97318390292621) (lf 8855446076609772716176) (lf 202317723697256)) (node (node (lf 7674638256168252850312) (lf 3309947) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 434217) (lf 53332555702301) (lf 140204578791611))) (node (node (node (lf 4765048839) (lf 3457297) (lf 4765048839) (lf 4765048839)) (lf 1302559) (lf 114912455614661) (lf 16443547813)) (node (node (lf 13624254603) (lf 3277119) (lf 13624254603) (lf 13624254603)) (lf 1035927981128999046) (lf 61029271330831) (lf 68726792429645)) (node (node (lf 43433863536647) (lf 3260771) (lf 43433863536647) (lf 43433863536647)) (lf 97318524477583) (lf 5973401623) (lf 13724918087123332661300)) (node (node (lf 1237015) (lf 1376296) (lf 1237015) (lf 1237015)) (lf 1532059) (lf 139103053652125) (lf 69827243663455))) (node (node (node (lf 40133852209159) (lf 3522841) (lf 40133852209159) (lf 40133852209159)) (lf 999887088878010510) (lf 1486246156249423882) (lf 16577781959)) (node (node (lf 24740152582149) (lf 3490121) (lf 24740152582149) (lf 24740152582149)) (lf 92919873962120) (lf 131405532684431) (lf 69826438324303)) (node (node (lf 96217938911367) (lf 3244399) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 66526426865737) (lf 140204444672231)) (node (lf 48929945329673) (lf 483359) (lf 15101321375) (lf 141304359002337)))) (node (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (lf 1270046982769172490) (lf 125358017388676) (lf 141302345474257)) (node (node (lf 92918464454789) (lf 3162407) (lf 92918464454789) (lf 92918464454789)) (lf 55528357437477) (lf 59928551661581) (lf 8255283307)) (node (node (lf 95117487743109) (lf 3227987) (lf 95117487743109) (lf 95117487743109)) (lf 129204361715851) (lf 132506252353741) (lf 131407143362735)) (node (node (lf 97317584773263) (lf 3277175) (lf 97317584773263) (lf 97317584773263)) (lf 7852171301) (lf 1827019) (lf 69827377979499))) (node (node (node (lf 13221666949) (lf 3391755) (lf 13221666949) (lf 13221666949)) (lf 1279072873654468620) (lf 1646665) (lf 1876069)) (node (node (lf 2885787659) (lf 3522863) (lf 2885787659) (lf 2885787659)) (lf 1368103) (lf 990906280989769868) (lf 68727060930667)) (node (node (lf 17043571204107) (lf 3318163) (lf 17043571204107) (lf 17043571204107)) (lf 11879686309) (lf 5973385285) (lf 141303419117745)) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (lf 991273) (lf 68725718556701) (lf 68727732019293))) (node (node (node (lf 11208302727) (lf 3195157) (lf 11208302727) (lf 11208302727)) (lf 52228882915343) (lf 119311039013061) (lf 7449944167)) (node (node (lf 11476885643) (lf 3178821) (lf 11476885643) (lf 11476885643)) (lf 2751782921) (lf 12322920488879339945998) (lf 110016382146554406048989228)) (node (node (lf 87420906365067) (lf 3408231) (lf 87420906365067) (lf 87420906365067)) (lf 131403384938639) (lf 7986667591) (lf 136905641205941)) (node (node (lf 1252047977422446598) (lf 1671244) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 16980074669) (lf 69825498701911) (lf 14093884496544902529118))) (node (node (node (lf 40133315338245) (lf 3277083) (lf 40133315338245) (lf 40133315338245)) (lf 123705863954589) (lf 113813212455051) (lf 66528037642343)) (node (node (lf 42334217707533) (lf 3260747) (lf 42334217707533) (lf 42334217707533)) (lf 32438747504683) (lf 8781650092566125297806) (lf 69826438094895)) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030800529) (lf 66526426767385) (lf 136356019617974)) (node (lf 84122774184073) (lf 1040415) (lf 17114587343) (lf 141304224751857)))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (lf 102814874558603) (lf 43435608825863) (lf 8302034753247350751392)) (node (node (lf 110512261111941) (lf 3424553) (lf 110512261111941) (lf 110512261111941)) (lf 10773348927599102173188) (lf 12249124504285601153036) (lf 7449960523)) (node (node (lf 112711552868493) (lf 3359063) (lf 112711552868493) (lf 112711552868493)) (lf 1351104630041640972) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 97317584773261) (lf 3449251) (lf 97317584773261) (lf 97317584773261)) (lf 2007221) (lf 1663131) (lf 1702429936633856058))) (node (node (node (lf 1006706695) (lf 3326221) (lf 1006706695) (lf 1006706695)) (lf 86322065875085) (lf 48933166948361) (lf 7047258149)) (node (node (lf 5033287691) (lf 3277107) (lf 5033287691) (lf 5033287691)) (lf 100617059377319) (lf 52232104534087) (lf 68726792478765)) (node (node (lf 25839664226311) (lf 3440993) (lf 25839664226311) (lf 25839664226311)) (lf 1433647) (lf 7852499029) (lf 1153054011731607728)) (node (node (lf 10182981059645284720644) (lf 3383707) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1531963) (lf 16980386013) (lf 1711436586065690716))) (node (node (node (lf 13355835527) (lf 3326229) (lf 13355835527) (lf 13355835527)) (lf 10551960965571011592206) (lf 936859236700815496) (lf 7986864231)) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (lf 57727112224777) (lf 131405666967751) (lf 62129856929871)) (node (node (lf 96216999387271) (lf 3211625) (lf 96216999387271) (lf 96216999387271)) (lf 1071953480082866318) (lf 53332287348809) (lf 138554908639412)) (node (node (lf 100615985488007) (lf 2031736) (lf 100615985488007) (lf 100615985488007)) (lf 16980025501) (lf 69825498701855) (lf 9445881521099734106334))) (node (node (node (lf 40133852274697) (lf 3473693) (lf 40133852274697) (lf 40133852274697)) (lf 88521223381137) (lf 15772278987) (lf 66528037642341)) (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 123709085573325) (lf 132507192090799)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 1080961228892078224) (lf 136904298930377) (lf 8121131113)) (node (lf 119307280490633) (lf 1613893) (lf 1843297) (lf 1157564759124410608))))))
set_option maxRecDepth 524288 in
private def p700516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfac135826d03b2058c0ab89d306f6003c1fa89e30ede1f9437d84b5082218d25bcc51b16f21a2c4ee4a8b8fc6278c1fa8a8a96f3146c30689dd12821b2c5bbc82312fa1cba5bac51b0a0627744ec8b518dd21cb21f5cb51011206c21f4c3eb070e0fa25b9c279040a082c0ec8095001e055c1364b71836627244e382790722276c00d855d0a76082c0df80a310aa2754404855f14712dbe18689d296db24f440f89b30f86151c5b3c1c116c7215440488b916b92ad64d289489533276c54c8b6303e20ee44ef83b5139e07944e589c70b4a006c2c785c50b8e164c4eb89e107ee278c5b38589014a2ad44e583911566274436a8b6d077e0e0c30688b9127a202440f8855136607042a387c296db0e2c1cd82f316d70dac5b4c3f313a52d9e4f085a50f221dc455989d10daa1e4c3a28af296cb13cc4ec4b638722006c0de8855101222e454c8b5d87de0e0a55ac7710fc52a5e0448a969533271c4e68a9915692d6e0ae800e958b022c5624a998722006c54c83b916b52a664e5824504ea037c4ef8b5d03ca0ed44e7858f0b8e2ac41c2838915320f942c48371014a2d860d382f302ae05745afc2a5001d2d761c8801b16b706f442a880911720e445abc3f107052ad64f189cb139a2d5c1dc89df156a1dc42c785930fc52ad60f2824504ea2ad25abc9cb139a0e4400d81bd10aa202445c8275048a0e442c78b5696b3207c5aa4b5784da0e0c0b18a1096ab22ac4d987bf0f86151c3a7862b0c921e7c5a9c3c9064128163f187e50cd228125a8c1ad0362055c54b4b4f8d121c9a5a6c47313b12d2e55989d09693199415d4b4787a21f82503ca0713b12d161b689d296872b1c4244b4187ee278a59fc73913b92b0648c8532845708ac05a8ac0967b26bc59dc93710f12ce640e898e966f05140c4451d8a3a275259ac81f13661efa599c9bf11092cc64158848965f273c15f89d2965b18ec3a74b2b8db61c1c26b89d896531c1c39d4b278f22081c1d581e2964b2c245334b238fce2c861d581e0901f203c0034b1f8e121cea560c3c307222b0258ec7bd16371a5c3cf4b05960a203a58cc6fd0e0618d258bc74313b92b6656c860a90f7207443d4b15925616ea589c995122d2c46384835a961f0cc41764b0d93ae2764585c473096d2c263b887e695cf2b9c0e04b078e120d82564c70115912c164ca887496071c1c3a04b0187720ed44ef89cf0fee294257fc83902012bf629089d495f722e41c14af993aa14843a14af78772277a57ac56d0a8e2bce3068a210f852bc61e587bc95df216c576ca27000d2bae2998ae990aa26944894ae787062b9642a8ae3934a22e2570c7050dfe18d256fc0a7139d24be4d4892e95bb151c3de4adb8c1a2b660c48ad792822b564bf884e95a7037c12680f713a2163c55981db04d52b463c889de95772aec3064acf901228e648985329287250c51c87be95332a643c84acd8d9a1cac565caa10c112b2637d8634958f26fc45a4ac5812e003a561ca210c192b0610a8383157f21d44ca88bc957b182455dcaa10e5d2ae64bf897c956f276438389dc956b163c5584ab387b60f541c54ab184d609b40ae81e0955f0e643e14aad840a082c02a81e28fe31fc44ef4aab928a250a435c99f10d5228641388a0937b26fc4de4aa990461b6c4be872a954f15742b8820b01462752552c979154726d44d9409981322752550c97d12fe250254fc7e313c5288651089b295330eac54c4a9d927a180a54dc5d30bb609b40b289d89533163c1354a97812a003a54ac157001d2a4e1db8201152302844e74a8f8f7a1efc320874e951b107c2234a8b93a6058c136487190e2269442a4a898d161cba543c3f7139a058c1374a85881a1192541c5ef150316fc3114a7f8b2a188a53ec00b054a0aa418c838b0ee2298253dc2a505d60f7453cc2bf071529de2f8871902ce143427c4a75850a0822539c9ed12f2242c39684d90e56196c35b862e94d31e8c5344a718a3e15fc2314a6f8be229b638c87e494d71d4c5278a698bda1f92533c3df07b20e2a532c2011391298e3a9878c94c31c3c3d087e094bf183c3d187e294bb275404089ce94b706d40dc8a2894b310142008a29800e28a42994a578bda188a52ac15f02b2003a529c3730e8529461bb8742949f1c3c38a8634949b000c00b8329063e1aec1834a4b8e121d02524c325148f21fc457c97f115d291623284630816103431a842f001d290e4c0872c948324f451fc9b511fd28f60b381aa9477220451cc945137128de39f89dc946b0bd41924a338d7628c64a8862e945f19043248328945b001c40c881694570bdc18f4a139426001c514c919144f25c440947df8fbe278a512c235144728743064a21936a24f250fc6ff13a5287649e887d936a21f250dc60b110a26fc49d4a198e12278a50bc7930f221d543b9838a942b11e425b4a138b5614ca13ec27d138d28461f689d2941f16c43064a0d8c1a182c2d589f68a7f14fc3a84a0b82160c2c19e4a098cee19fc3174a0788ea12da502c3ab0eed280e1dc89f5014e2722500c6870ae21e124ffc9cf0586274a4fec6c50d7218ba4fdc72f0e5619fc4f649f988ee003a4fbc5d50a6527d61db89f385de273a4f8c6870ae211124f7c515081612ea4f6c6df0dca18ba4f5c4bb09ba12e24f4c6cd0e5d279e3b6878493cb113422280450851) (q (ReplayFast.packedGroup 6 0x204440a88551356253c0df85470f861ef434b879f14121f443964bc793c216941c883c50f7a1efc320877f178e1cb25e5c9db17930e445ce4bc78db627842d283ef078a0fc44e687bd13c6151c0df8855101225244f689d90bfa164c3f24bc38722006c5e14bc5889a112c2a2841f15dd2f0e4e889dd06e61d0c289850113aa27642b8860d127e2d14410838311d622e445f8809102a215440981bf000e15140368a8c9783276c4f082d30b4a261a5dfc60d0c1214ec51cc1bf10aa20242a48a38930f0e441de88c5118e202440688b910ae261c1c181bf153214ec3064b9b8e0a1bfc31a82a717360bb2571c3bd07062b8c4624a0d939617145064b4587da2d145db4bbb80da112c0258188941b0e4400d81bd10aa202445c89cb139206cc4eb80f713a228345dd8bbd96ba27325ddc2731776161c0538bb9977208025ddc273040a2ee60ed8ab2976f0fb41f889d3163e278a5dac3a703c528361c881bd10ae203446382d30ef60ef236bc1970036273c50680f301ea03844eb85c30dad2ece31486f89763062456ecad70c111b5e4e783b713b616941c889e115ba1b5c306893d1282207c41189b312fa2ebc0df85470f861ef434b86c3078a0e0c45e88bf102220544d5894f0f3e18bc3e8867b0e592ebe42a885d1012206445c898d17491b5e4ed89e1076e16941c88baf0a8e183449e893f103e20844d9889f0f861ef434b83c5070622e445e88bf1012204440a89691356204c36b879f000e18e432287d300d60b8c0248ad8975f06fc42a885d1012206445c898d15a60e0a5d6c44d089606242a2804b15df2bbc0df4ba595320e0a56ec9db13c2273c1db85a5072214ec0df885510ba202440c88b9122626341c18a9915b92dc62a4853295bb14cc2a48608941b272c2e38391003606f442a880911720e0c42e8819131a0edc4ed85a513c22834569c60d153324f440f89b3078a2b745474a0d9396171429d83910036272c4e481b313ae2e3c4e682730b2a2b4a0cbc3910036037c4e38a99045228340f283b9076a07c40f681b913be273c0cb89cd05122dc42e183f713c6275c07f89d10b1e164c1b883f3174a1f944e98589149e02945d5c2a705e52dc61fb89e3045227842e88b5913ba163c2c98b7113a20dc41f987e513a6293c15382f314162b125b8cb71014a14545b581b096fb177412f4197832e170c5be4ba388961cb439786610d8e18bc2048949134a235a5bec9d701fe27441b8858f0b2616545d28589014a0bcc17882a31746274c1fa8b7d13c52e8e0b182bf05822e8a5bec7e30ee22df25d4c2bf16f92e963e48792832f08a42d289db01be27842e88b5913ba163c2c885930b2a065c4e88371174227542c487930c1a1d1449e893f103e20844d988eb0f861ef434b86c3174a19e431783c512a62e9e1c1881d11852e96243844d08960ffc20484b511ae140c40489d91226106c299419793ba037c0738b7117420dac4e983ed07ea0e0c4f188bf0fc620543b888131562001c0cb803d174707841384ba18a2a029417881ab02ae05940ae800f081a117c339843496e31b2c2d289db0c1a24f440f89b314e71f0c3a285890f25283654c8b71138e272453989cf0142273406f8a0d0b1e164c2e189d701fe27441b883f707e6278c4e987e5149e0a9c1758b9b86a60cf2506c9c714e6273c4e68229173617442c7859313b6121c1c88a0c973f14542c34b9d8a7615845754b9b93c227342d2839113b6006c07f89d70b1e164c5ac89dd0d962e3c29d85470f8626cc4da893d0c0e0fdc1f985dd14db278c4e98a6d13b12d661bb8b5897330efc1c54a73939a16941c889db0036163c2c98a730b86275c5c7853b07de0fdc1f9860d0706278c4e98941117e1f9441188150db61c244be894f13ba1cb4395867b13f92e5e29d855f15d72bac0df4a738b26163c1db82290b4a0e444ed89e10ba2121c5398a0d80360fbc1fb83f30706278c4e988b911821f9440488190db61c6441c88551236276408181bf0bba02e4059853b141a135c5cac93b172726fc4844b598a361d0a539c01b01ce0fbc1fb83f30706278c4e988b9117a22fc3f288091022205452787190e1226144d58813129e18dc4ec89dd000e17740a686cb16b229ca5c8c007107226944034b8f96c606fa5c6c41f083629625c5c7e316812df61eb838a96e327244e38279153208a44ed81b301be2dc44ef83b715262a9c4e7858f0b2a0764050820b0b0e2df42e189d7171303fc4e88371034e055c5af82f296fb09e42d289db13c2174428a83eb16fa0dc41bb836b02ca27444ee89d313b21b2c5c3c6ed170b18345bccaa10e552dc64e383910ef62dc4169858f0b2a2de25c1c2a505e52de64e4827904da0ef40b188c513a62dce40483ed15f52dc64e489c7153216941c889db003606cc4e78b7116f2163c2ca85c313ae03a45b9858513aa2dee306893f104223ac4e4827904da058c0b289d313b20fb41c188b9117e202440a8855102606fc003854500e22a325bccb71139e06cc4e489c704f22a6411485a513b6037c4f0858f0b22164c2ca85d116e616144ea8b7916f60fac5be836706ea05944e989dd13b21bb45c0c68b0e5a2dfe550860c96f7146c30689dd12821a2c411897d16ea1cb44f186db0fc92de62c289d5139e09e44e88b7916f62a2a5bec27904d207ec0d44b7b84f2) (ReplayFast.packedGroup 6 0x2efc4a083f707e6208c4f189d312fa2c9c36d8a4f0e5a27bc34589d4964f2c9c3d18bf2964f1e443c98207164e0eac3b787550ea6016c030863507160c541b14b7593ae0edc4ef89c90722006c0d980df17ce082c100855d17e227345ba822f177e0fdc4a089e310461e8c4be872d0db62fce3f087870f952dd60d989cb049a2dd45334bf18366037c58e89cb045e18344a0882312fa1cb436d8bef13b21ba44f187a30bf61f925f7c503152927f61db89df13920e4400d81b317de09e413f89cd139603a45ae8b8f117e14ec40a8813000e00f4593858513aa1a2c4fe4bef876e277c4e481b301be2f9c10582010aba16144ea89fd1396093458e8a67139a2dd61d58b7493fb006c11780e90c1a24fc4a08821104623ac4be872d1512125c226844500e2198400389fd17db205c49b8950951727244e38391003606cc06f806701462a5c4ea80b10d162a2c4eb8bed139a2c740ab89cb045e11ec5cb860d127e2504410882311d625f45e2844b0e5a276420c86db0a0613d2545c9c90146275434580670722006c54589cd17d22d8a545c9c90146275434580670722006c0d980df163a272c1178a8a97db27244e3801b00ce028c54b89d501622fa40de810117d721644ca883a97d3006c1178bbf171e24fc29d854517172084475844c95172e5c306893f1282208441188eb12fa113424b8a88940f281c4eb426593ba1b5c4e3819704ca275c28d8a8b14a329444e74a8b8a3627241db89df1516273450c8738968f2d1c4f14a8b81be146c25b81b304f211ec2cf85970b3a2a5c3e5820b0f0e2a2a132c9dd138e09944e68b8b01fe27441ba8bc18e7628661fb83f314312e2e1328b83939a2dee1c8801b16c72d8c0de4b758b3616845c5490d92fe2432546c545088d09964e489db003606cc06f8b1d139608bc07480ff13a20dd44e4827903662a341058201034e07640ab826304ca003c5ba8b83139d2dd62ae89c906ea0fac29089d507222dea546c39100ce27241ba83eb0a1e276429089d516c224fc41088eb17820e0c45c88bf1012205442a8813037e001c29d854515192d865cb860c963b09e4553c21d04991b5e0cb89db13c21b5c58e4a9584f2261e0b281a88daf1b5c4c389c6947309e44f6c163034d261e00d89db045e27240d980df17c6273413c8b6113ae28e436589d113da273c4c380a106e22a4c17981a703b22a524f6ca390d96274436186b713922f8c4e682790e420e440d983b717ce2a9c28189d916ea22e44898949070627b41e2872d12f225f440f8823136625043de86090a8e27da553c9c907d612dc1b389d307ea0fb44f18383117e20544a7862f0caa11cc2fd859d08f21c7c3f24a3993922f8c4e68279072206cc51c8be7130e2a9c579c77f15e52d864e4801b045e2f8c4e68279072206cc06f80ff0d92274451c8be7139e02841b88b6097cf0edc34589df13aa028c2c2820a96eb202442a8985037e14ec2a3860d127a250454c881f10460e0c4d9897d117a1ef45ba89ab902226ac3cf4a398e5e25e44be881f104626cc4a087c30c1218342a38a38963b27844e38b1d0dad2f965ac89ce87d709e41f54a95854a2a525aac391172d2c764ee822f13920e4400d80df17c6273413c8be513ae146c1f5837706ea0dbc4e789d113a60edc1fa83ed070622e445e8809102221544c289ab037e14ec2a3860d127a207c4d98b1d16a92f964e48279045e006c06f80e901fe27441ba83eb0a42143c4ea89d917820e0c45c88bf1012205442a8813037e001c29d85470a8a107c306893b127a24fc415881f104224244d988eb0f86111c249803f0e761b6c26a4bc186ea2f1c1f68bc113a52f8e1c88b5d07ee0fbc45c88bd1012204442a89ab037e14ec2a3860d127a207c4d98b1b8f7a2c6c3e14be1933e23aa5e0c27902c6069c1af830b152d1b5e4e489c70722006c0d980df139606f413f8855049a202445c821d1779065e0cb8bc10dad29b61b2836106be0afc184838a941b05044ec46d793b6065c36b81ed141a07c42d2860d1282208c4278189026a0ee40f2817f072227845d78ba517be08a4147858f0b26165413689cd07ee0fcc0a28a6c97bf02cc00d81c117b62f740824ba5907220ec4048811117226245d24bdd8d962bd25edc6c915e928365e08a0c97b30a9c31a4a0d876a273c4ee81f113b616941c8801b141a08a407980e10ba227441b98bd78e761d0c28985010c1a27544ec89411046213c5e74a0d941a27725eac70b0e7528364e583b9076a273c0f681f1072217145064bd3803618344a08b4510460e0c42788bf031220540598813000e050409f89d913a61c2c1b6873a941b276c4f085a50036275c072858f0b22183449f8941175e2d14410882303820e0c475884f0a8a22fc0c48815026a204c003804b028204fc22389d913a62754385850709ed1b5e0cb86d7178228325e8c6870ae2183449f89411042208c475899d109e25f4396872f0d2a2eec00388071016204c404880d102a21544b48993117e06fc36c83830a8e18a41f8876d14012f3e5e38383117e20544098007179b01b45e5c14103112f1e1f683f1143328644e94bc38a0227625e0c5c701ea170c4eb45c78b8e272a506c9db0b4a0e4400d89e1141a08a407980e10ba22f045e18bcb0c1a24f44a0881f104626cc4be8bc7070622e445e88bf1012))) (q (ReplayFast.packedGroup 6 0x2d025bec5dd0c1624ec415888504be2d740a68a269683271c562815b16811c4e38989e296830fcc4e98b7d0e322d025bec9cb06c22b4e15f8a668daf0ed44e780a513aa2b1404583b913be07c40f283910366037c4fe8157139608bc07f860d13a225041b8882312fa2e844ec8ad303461b5c4e9830b16fa0d7a36bcb6d0db61bac4f185fd0dae1f9a5d0c941104625f41b88ac502ae02944ea8ba113a60c2c5d28a0a978319b431a4ba585ce0d625d0c6ed16d92b4e1b88ac502ae02944ea808b15a61b6c5b689d316fb1c4438b8635054e282a5b6c72d0e560fb434086790d722d9e1c18b398c5e22fc58ec971129d2b4e5698be695eb0f741c54ad387ea278c2fe84f90fce19bc2194741876a273c1bb8741178227323a0c3b5139e0ee41bb8ac5014a022c0f281570e86068c3a0498786ee282c37f870517b11d064ef85890f2208945908266892f24fc41088eb127620ac48488bf1182205440c88131236001c4fb841f09a21234223410784ea261a080c49713ae1d044ee89db01420ed44e781f103ce0ee40f289c7032e08ac06f8101020e08a411781b90c1a24ec415888515a627341448b6b0362069c281813516fa2762569c9e1045e18344a0882312fa24f440f89b313ae271c1c880df15a61b2c4e8837105e20bcc15282b7138e27441b8893b105622d44eb801b01be2e9408180b1016602dc007815d058206ac4e9850306961bb44ec4ad38f861efc3ca8ad306d61cac4e987d10db61bb44f187e50bfa2762569cba113aa1cbc1e2868115a60e0a083c9e10722006c53989cd020e16a45b3410783e20ee400d860d020e1b2c58e41078722006c5d2810694e7272c4e381b301be23fe13a8aa68203125c3a089dd13b6278405083b5139e0ee40f881e5138e0e4456280b1020208bc3068a7311fd2b4e4618b390e9d29ce00d86cb174a040a47fc9c713b6183449e881f1366029453989de8203006c08088391076202440888b910b226241c181c10a822b4a476c82311d9125e3a089dd13b6278405083b5139e07c41dc89c7003616b4364860d127a207c4d9849711fe277c1c880ff0f861efc4e8874506e21e3417882f3075219c415182a70ef20e2c31a87cd077e1a4c4d5c383135622f247fc9e103e218341dc839115ea2ebc0e0449793b6278405081f10e8227742d6860d1282208c4be893f104223ac49e881f13661b241da89cf077207b44e381970722006c0528ac513aa02c447f89cd16da06e407f849713a227641b8815b0e560fcc36d8be793a62ed6185835e96db006c58ec1f10c1a0e445b648ff958a02c405289d50116276c0f889dd0b5a183449f882111d624f440f89b311fe1b244ef81ed03ca0e4400d81b301be055c4fe89cb037203fc3e187bf13a21d143c68b21092e0dc45da81a317cd125e36487bf0f86125c1c18b1d0f361a0433c8ab58e9e18bc55a8984976b02c44ef89d9176a278c3b785fd086613cc06c827097cf277436489db0b5a121c0d68525097a2ed45c689e2976b1e643cb8383117222f44048811130a23d43a784710c8e12625c6c5fd04dd27f613a82648e8302841da89cf138e2d644eb80a1076a273c4e3837713b627840f881e7072208ac00d85ad0c1a24ec415888513fa27343a0850f13b2177412f814d16ba02cc513c007144e22fa3a0ca190e812d7e1af89d293fb276c4f080a103e216b4306893f104223ac49e881f13660ed44e789c706ee0ee44ef81ed032e0e4400d81b301be27f417882f30e86148428789d513b22d7c4e581b901d203fc24b89d107060a8c15383bf07160ea43af878c96bf09d412681a704ca086c1cd815d16be0f924fec3b5139e0ddc4fe81a30e8527f61da89cf158a055c05880a513aa022c4ed81f10b5a183449f882111d624f440f89b306ee0ee44ef81ed03ca0e4400d81b301be06b428789d904ca272c0dc8497070616244fe4b898c6a0a9c19e4b7b8ede1dc4168838b05460bb258ec44d171a112a4fec7910f261d143de87990e76278c3ee86d78ee207841374497917222fc4048815130a204c003841f088e100c24b874f0f85099610c824c8143065c36b8265138e27244ed89fd139e02841c8801b01be2dec4eb8b1d139a2e2413f89cb045e2efc49f894116ba0fdc1f98821104622e445d88bf13a626744be8809101a20541b58855118a264c4a782f1037e0ef416185310a76151c5cf8a090d0e1a4c4ea89ef0c692e7e5f3872c9713271c4ed89fd139e2dec4eb8b1d139a0e4406f8b5d173e22e43bd8b75901223141de4b1d9392273c05089db072206cc06f8279163a2fbc5458b750416272c4ec89d30aba08bc376860d1282208c4be872b07da0e0c45c88bf10122054462894f077a1dec50485870d762e841b889d096f7272405081b3171227345bd827f139603fc4e8837105e60a8c15282a717692ea65d489d2976b0fdc1f989e313a6293c52a8a6c96f706cc4e48b89139a028406f820116f603fc4e88371034e0bc402d8bb49713028406f8279163a08044e581d917112f9e3c2865f13cd2e7e4e481b30142082c1f989d306d62e7c0d84b75814206cc06f8279163a2fbc10589cb13b21574117860d1282208c4be8a8b13a62c9e376872c951702841b58a388fc31f844f149fd876e277c4e489c70722006c0d980df151627f44eb8b7504f209fc4e689cb045e) (q (ReplayFast.packedGroup 6 0x1c145c4473985a60e4429d8571037e215c40688c70779125e4e480670722006c0d980df139e125c4e88101139608bc070873913ba2acc164c60d127e2504410882311d6213c59489d5076e277c2c280671282208c4278189127e2084475839115d227640a08007100e204c4048815130a22fc1c183bf15320fc41644ab380ce14ec0df88551012201c4898007007a2acc0a089f717612ba627e8ae896531a2c5d64b09902a216a574c067097627e41ff809113aa1a2c2264ab393b227e427e8ab293f312ec25b802d13f11ce60338ae906d2274c58487078c1a2504411884f0312051c1fa89d913c61c1c39c4b09872214ec0df8b7310a90b264f082c913c51ce6280873895d3019c1c88a7295cf050420f8189088e2b965f0884c95672e5c4ea4a7394e62f5a553c9d5179e2762539c53b037e215440488071172244c003838316e218244a08823109e06240a08bc713b227b6280873e892f27240d980df01e604044e541e793b602841c8801b01ea03dc4e589d103ce125c1dc83b503e2277c4e783e113da277251ec7e713c50f861b982f105e60a8c1538ab307521e341f0875e892f27444e58391036627240de8855101222e45de82731771079e05080f713a203d44e581970722276c00d80df03ce277424b83b903e227b636b85ad0c1a2ebc5ed81c0902f04044e641e7814203dc4e880f5139603940cb839113b6006c06f8497076a07c44e78373102e27340f383f713b22ca44f1481787c227841b98067090e276c0bf85ad0c1a205c4e9874313da149c04f8093001e0c2c0b48ba5067927b61b98bd4902f2504411884f03122d1409f8791944e0e0a36bc3e113c109961398264892f0e440de8855101222e44e489cb036604045de42c98f221e4c3b88755071504061398aa681431b5c08080a1076a273c4e3819713b6037c24b89dd0592275c40b89cd03ce27642818b6911b30dac51e481793ae0ed44e783b903da07c44e383910036037c539822f0372183449d893f1056208448488eb102e27441b8895d13b227b44e98163035614544ea88d9017202cc1ee8ad309ae176c4f18a6d1756293a569c6db14d92366081883910762024408880711b2001c20f844b088e1a0420449ed8dda0fb41c188b91182202440c88391236040c4fb80b90166135a4aec50302ca06aa40bc60d1282208c4be893f104223ac49e881f115624ec415890913ae273c06f80e712ba274c1b5816305e606ac14885030a2a27644ea88170db61b7c1af82f506421c8c5d1844c92bb0fb41c188b9117e2304404881510322574409891b000e27b44ec86ed167227dc0a7872b0e5a136431c865b0d2127b62818b0a91ff0dac4f641078a06041a164c9db032e271c05081010dae125c1da89cf0772277c0f881e501be0b244e681e713b223fc4e8837115a608a414481a707e6059c4e94ad393a20f844e548ff939a2dac4e683f313a603fc4e58ad305e10b264ed89dd0722006c16489d911fe0dc41b589d113a603fc36686ed0e5625f441189410c1a182c4a8c54113ee2ba40e048ff93b6277416489d90722006c0d980df11fe272c11780e901fe18344e8893b128220ac41188b512fa0bc417982b705462ea4376872b07da1ae41c188bd117e204440a88a310260c14003814f0695206e0ab8b5a85930e4400d80df02ca206c11780ff0c1a27444a08371104606ac4be850913aa0bc417982a3054e0b2436d866d16da18d43d4c71113a50b2653689d316da254437582c50592278c1c586350bfa1ea43f24951867e2db437589e30bfa1f9c3f287a516f5206e0b289cb04ea069c1b8836b14ce27444e986cd10361b6c395897d1046250430683ed0a822b9a445cae50381206e1fa89e30bfa2c2224bc3b5139e276c1bb87430a1e276424b89cd03cf17740f881e7072208ac00d8b7d0c1602cc4a3825f0a43209c4454497876a273c1bb87430a1e276429089d505e60bc45ac89d703da07c41c889db0036037c40d8951139608bc0dc80e901fe18344e882a505461cec00786db058a125c1c583bf070525461bb8275034e058c0ae8a6713a6003c16382ad0c6a1cec37d83f513c5206e1da89cf0772277c5ac89d706ee07940d980df001a27f44e580ff13a21cec4c3866d05a20ea42c487908e83001c40e881a8daf271c05083b5139e2b1405881f103ce065c1c889db0456006c06f874113ba1b5c4eb8951139a2df45a089d892a3275c4e383b5139e2b1405880a513aa022c0f681f103ca0e4400d81b301be27f40ab89cb045e06e4306893f1282208441188eb12fa2e844ec8bb5034a068c4a88103107220ec4048811100e2364003841f17cf111c225863d081125460588b3913a62fcc36d88178e561cb431c86bb0cf218bc4a489511012206446b881708122f9a5f9c36106be0afc06b8bf183c2099a5dac9d7138e2b1405880a513aa037c5da8103107212ec40483ff100e2f9e223841f000d2ed656280b1014a275459c89d306d62ed436d872b0e5a18e435d8679097618bc1ff8951088e2f6640c841f102e001a5dac35f01b612da59cc6ed07da1cac39683830c721aec33c8b3897432b145a0c50308ee12da36bc9db032e271c05081010e8227741da89cf158a02c40f881e7072208ac00d86d7139a2df44ec815b168203fc1fb89d113c60dc41f989d30e322ed25a0c9c716d6) (ReplayFast.packedGroup 6 0x215c461893b127a24fc4a0882b103e208441188b5121226cc4ce884f12fa062446289d3118e14c429d854706be0e0c45d88bf101a2054466881307fa001c036804513aa2ba44ec86e90bb613621afc3b7139e27441b28391077e0fc41e289e30f7a278453d87e713b21c8c404883106be003c01e8bd1010d0d7e1b2830b02d20cf41af82a7149d1c8e40389491322001c4fd8b9f008a2824391869909a91f9e0ba87e6918f0edc4e781b313b6275c1c881bf10aa202440388f31226001c022830d13b227dc26984d90d3e11ba186c175061923161fa83ed070622e445d88bf1012203440a88551326204c4a781bf000e14c429d854700862e7c50486e10e561a6c1a548c387222e74306485793920e440d989df118624f44a0881f104626cc4278189118a0e0c1df83f1078a0fb44f189d310ae06fc2a387bd13c20f741c581db0ee2081c1d68585057e297242bc85510ae20244068807118e29e2462c8b9117e202440a88c5102629e61de806b000d1cfe05080df0366065c05389c90202272c07989d101c208bc0de89dd13b6079c4eb801b0302230c49f882111d624f440f89b307221ce44e9873f13be0edc4e78365153227640a080071026205445f8383077e0bcc17882a314f12a661db89cf13a604d40d9824f0722276c25e8bc9061a202442a81bf0a8e15143f383831176203442081550096111c546cae913a91f9e1f883c513c61ef438c89e107ba29b2186c365100e22e40038383007a0fc44f185fd0e321f9c536835f06c20a8c185830d0ce2003c31a841100751cfe4a08823109e24fc41088eb13920e440d9877b0e7e2a344ea858515d2081c4ec81db0282001c4038813101220544c288bf07060efc54c838b07ba2782546c39116522a341de4ae989fa2c2a39fc77b13920e440d9855d0a76081c0df81db10aa2ebc40489e111720e0c1df8af4837b276c0cb80a103ce275c39f89cd0722006c57489d1037a2e0c11780e1167106f60a1814503792ba657489cc96ab02040c44b458f461f9258fc14713a60da458f473f81be06cc4e48101139603cc4e880e1045e0e4400d873f1673230c4a08823109e062459c80071026205445f8383178e0fb44e983690e752ce6035806d139e27541b985130e85230e1c88bbe8e7f0e4400d873913a60da44a889d90282001c4098815117e2edc1c141bd93b2274c280870b06d21cfa053c1e713b602840cb839100ce029c0f881bd139a2c8c0c48ad9109e176441189410c1a2d742a0881d918614cc40e891c96470e4400d80b3027a2c260038813102a27b645f8b5c92a31c2c4f641bd93b6065c05081e7014e0ed44e781f10772079403389d702fe0e4400d80df037a08a4079822f01c206e414789d10c1a24fc4a08821104623ac4278189026a1ce44e98951070622e445f88c11012205440c88d71026246c0038497007a012c4ec8be713aa13f44fc495186ca18344ef8391077e0fc44f189511012261454c89e107ba2ce41c54951900e244c0038497007a27642fe8b8d0e322c8a0dec9db037a27741da89cf03e20e4458489d11396019c00d89510166062456c884f1046250430685410382215440488b912260e0c4fb853313b2175c4f183ed13a605d438c83db14d92546033801b01be041441c883b101220444038859000e07042a0860d127e2504410882311d6213c0c4814112a227625a0c8bf07052c26071831d13b60ed44e781f103ca019c4eb817f0722006c06f8b090a82070442a8809100e22e44898007070600f424b83bf13b227e427e80ab001600b44f584b909b611d418c83ed13a60d7c17483629613038c4ed8067037a27740f8860d1282208c4278189127e208447589cb049e0ee44ef83910036037c39c89d31612050400388071026202440a883910aa22fc5ef838313c20fc44f18a670ee2298c52785fb0fcd2ce63b882bf14c6293c1b04b0993b22544553c00702aa202c4d4884092a3019c4eb803d009627e427e89d508961a0422385450812070458488da8e7304fc1f68790837b0ed44e781f100ce275c1c8801b037a038407180b313a20dcc3a1850113b22f4c4a88ad8837b0ed44e781f100ce275c1c8801b0e7208bc0de4a7386e62e6a508c36d163d1ce60f8806713ae0e4400d80df059215040e088551012201c4898007007a125c39c470786da284224bc9f702822b62164c3b5139e07c44eb8391003606f630689411046213c38389d306da1d0c39d85130a022a9a053c06713ae0e444e48497139a29cc4ee82c9139e023c053809b13aa003c05881bd16ba2fa445c868716e906f61c88ae903790b261c8801b1682019c59c8a7313ba27244eb83910036037c57481bd045e0b22539c06715d20e4400d8a73168303845b14a739672275c4e88391003606f41178a730e0e0da44e941bd803604145f581bc96730e4400d853b171d2ba61c8801b01e62d8a39ccb3913b1125e4e4801b0366037c24b808f0136003c13289cb01e608bc4e8873913ba2724047809b001e02c405389d505a6019c1c88ae90c1a24fc4a08821104623ac4278189151a0ef43438bc5089a27641ff847709712a3646288c7101220344038857000e06fc0258a8c95d327240538b5513a91ce64e4808f0136003c05389d500ce1ce45744b398a0227e2574c3730e761bfc559c70713a51bfe1b9830b0dfe)))) (q (q (ReplayFast.packedGroup 6 0x27444e78371138d0d964e989d106ca273a092c9d1024a275a08bc9c7022e27421b3c9d1138e0d9c4e9417d867e12f4127817c86fb0cfc390817f063a0df21bcc33f05a605fc18e8378835b06b44e341ab8356271a0d8c1b1138d048e4eb81231395140e4eb89c70a06276227fc9d713b613fc4ec411393ae044c4e8410d93ae04344e3411993ae04644e3451593aa271c28a89d68a33275c4ed8519138d144e4ee89d50a26275a28bc9d713ba145c4ed451b93ba271c28d89d68947128c4eb45cf8b9e272a257c4af13ad17364e589e10b9a276a2dfc9e10b7e276a30ac61513b5170e4eb85c313c116f64eb85bd13b5185e30b89da895b12b44eb45c993ae276c2e489e08b8f171c4f045c593ae17144e542498492272a2e5c9d71396172c4ed47c78f8e27822f6c9e30bda276a307c60f13b517e64e685f913b117f64ec89e30bfa27322fdc9e30bf627322fac9db13c617d44e6420193b608044e645ef939a17bc4ed46278c4e276a30fc61f13b5187630e89da8c4b18944ed4a0b93a6271c50589d08e7b1cf44ee473b8e7627721f2c7b5063a0f92401c7b50bfe1c843e688028fff1ed43bd87cd0e421ffa400c7b50f9a17fc3bd8800950727344f08a8313b51c4638887170c69099e137859b04cd046e4e3811b13a11e4e3f587550f2526764cf899c96731b2c36685cf93c2173c4eb426b8be21c6459240d184d6082413780d1014116062c089c8966301fc0c547e58f421c343f244738bee11cc27b4b2d872a06fa594c57f0b06275403f89c8964705140c347438e86136215fc1db057e0eb2540c1c5041522de3fd8a8089e711dc2794827904e22da58ec47509e5080e10189c896171cb4583c187160b260457bc94510a12bd63df87c30f322b7e3a4874b10391cfe064873e957f2fc40308266956b06c408c881b035d207640e8382956715d43054a998b5a1822546c2bf070a29b41ad8a7d80a6034c0074a7b85e20bb401582b494f301f42ba8ad894bb12c422984f4941b2b740c54a0987e627ee13389cc8ba30f541eb85d09367009c09549a182d2088c136499393a62c1c4f148099012274a437c82710dd26463fe879292fb0844107879084d309a44e6494f84d62732497c217037620ea495cadf139120e6367883887d70fac4e648ef916a062a474c00b11d1209641288ee92330e0c55f82169133142c529482b8a6620ac44c49138a66179c49789149213107433e844a91e71b3c475c403094123a600680aa918f107420d880d0a02242c51f849e901b135c40684d8903f207c4d987c2918b014c0bc44bb8976275a461c0cf001d0d861b089d2900f201c00348b98016003405648b5904e214a445c09f0126003a218c05908610d761ae89d2910b0ee442cc79313bd215e3fe8af686c70d8c4e9483b960a001a41cc7470f852056356873c8fc717d43fa87e285872054161482b93522452411c62f17da001a410c5d30bca187c13b89cc90330e8c15947638eca1d8c24b481183062124415890909b2135c20e880d88361402404c30906b11f9e47689a08e870614598890886d30da44ee4205840a082c02a873f804e003a39cc3b70772273c4e4820b0e47023c04d800e8e0f08144e445f384f617cc30f450188d2125e299862f163a24621f0c5f50fc90d7e3f289e2861b199432e844a85df1b5419442c9894228fc42542c3929e18ba117c94d0c5d08062f989d883cf106c26c41bd88d629620cbc1ad0362055c56241018e561cbc3e187bf0cae1a7431d8ab48143024404e800e8097276c0508391003604040f881ed009627345918189109e208c4a0860d16ba1504117888a814f206442e404b82020ed44e781ed03e2029c0f389d713b602840cb83910036037c0de89dd009603cc11780e113a218344a08823109e062409a873913a60d9417982f1054a0a8c15382c3057e29b41608353001e18d41c5847d04460372025c1ed03e2275c1c8801b01be012c0c48ad9109a213c410882311d6250430685410382215442d8809102a244c46d89f70a6627642a8820080970ee40f681f10722006c06f80b3009615040e0885510b221744048811103222e441d892b131a0e0c08282c911d223ac40f8821136625ec1e285bb0d961eec596872e809702cc1da89cf13ae0e4400d81b301be1ce44e9804b13a2041441c8809100e0c34506800680970e4439c89d303e2183449f882111d604d44e583b5139e0ee44ef81ed13ae0c7416485310a8a2f744f0804b13b205040038813102a22fc1c183bf07e2299c4f183850ee20afc53182ef149e0ad453e8362809712f457489d5089a111c33c804b0852001c47089a910150b264eb81c110aa216c4048815100e244c46d8007092e012c4ec820197ce2a320dec101076a273c0f681f103ce275c05089db01be06f4079822f13a20dcc39d8a73156506f608083b913be0ed44e780a703ce276c05089cb07c2274407183b5139e07b40f889d70722006c16485410382215440488071172244c0038383092e276428087070e85040605389db014205fc1c8822b003606cc4e48101139a2e0c114822f01c20a2c5df820b040224ec5f183f707e615740e7882b13c2278c4e98b7d164622144ec825f0e32174c5a24101814206f44e480a703ce065c00d81b301be04044e580f3045e038439f89d1049e27744ed89d70722) (q (ReplayFast.packedGroup 6 0xda44e9436d93a627741b689ce86ef27744e78377138d1cce39989dc86df274c4ee836f138d0dce4e889dd06e6273a2e0c9db0b82272a50aca1513ad295e5a689d68bef278c2fb89d88bd727642f589da896f12dc4eb44b18962275a259c4b313ad27be4ea89c713de275a52ac9e314ae276a310c62113b5201653f89da8c47188c4ed41ff83fe27222c0c9d50b02276a0fcc1f9139107f60fe89c888af115c4ea445988b227522c1c9df13b6160c4e4445188a227522bfc9d513b615fc4ef45898bfe079421b85888b1707942ff877b0b15161e2ff84370ef6161a3c4c78913bd049e4e589d7024e274208ec9cb13ae04744e3433386662742125c24b13950cee19d89d08487090c4e5410f93a2043c4e5410b93a2042c4e3423f847e272a08ac9cb022a271a0c7c18f138d067e0cf89c68213272c08489c68223275c08889ca89c313844ec47358e6a2772284c9d5138e14244ec450593b6276428289d488ab11544ea44e389c6276227ec9d713aa13f44ec451193ae276c28889d48a3f276c4ea851f138d14764ed851d13b9141e4ee89d50a0e27623fec9dd1786275a285c9dd13b6142c4ec452393ba276c29189c68a1b276c4ec850d138d1cde4ee8afd138d143e4ee89c70a1e2762390c73713b914ae2ff817f090e12f4390852a84f727344e4827b13b509e64e689c704f2272213bc9cd139609dc4ed42759396273413a89c684e7272c4e68273139109f64ed827d1399186e30d89da8337066c4e3418d831a271a11ec23d1395091e12389ca8503272c4e4828113b509fe4e589c904fe271a142c9db13920a144e3428393b6272c14189c68347068c4e346118c22276a309c61313b5186630c89da8e631cc44ee47d98fb2278a3f8c9dd0fe2278a3f9c9df13b61fcc4f147f993be27843fc89da8fdf278c4ed87ef13c11fee4ee89df0ffa276a3fbc9dd13be1fdc4f047eb93c6277c3f589e08fdb27744f187ed13c11fd64ee89e30fea276a3e6c9dd13b61fec4f0458d8ef610dc0f2858c8f6b1dec3da87210bfe2012158c2d3063a0ac215ac31d056904ce18e822902fe121c099412b8452121c0bf812a8ef3274c52a89c686ff0c74169817f0e420dfa097c229063a121c0bf812e851708a42ff824f02fe0a2a146c1e50bfe05fc127828c851f08a42ff817f03ca0a3a38dc4bd0e421f3438d471f8f9a1de2219c437086510d625e8434867f0cfc39084bd0e3d1c7619f87210f9a1c72527c9e3149e274a3afc7b50ebd1d763bd875c89eb13d44ec4a6993c2278c53489da86b70d6c4e94a4593aa29144eb47b38f6a1f343d947e98fd2278a537c9e313a6276453789da87cf1ed411483e6851317fc11481e5049e0a22530c9d313c229844f14a5f93c2278c52f89da849b09344e54315862a274a18cc31d06312d165b789d086ab0d544e9432b86562742188c31113a10c2e4e8830b13a50c4e18989d2862f0c5c4e9430f861e274218dc33f06351f2e3e589e086af0d5c4e9435186a2274a1a9c35313a50b9e17389ce869b0d344e942c193a60b044e742cf85a60b3a172c2e5139d0d3e1a789d285a30cfc16842c7858e273a162c2c5139d0b2e16589d2859b0cfc16982cc85d30ba44e747778ef61dda0f1c24f03c507860f281e08393079411481c887d31ed4114831d07d11d6e3da877b0eb50f5e4f083d713a10c264e9830913a11ec63d889e28f571eac4f042218442272a113c22713990a1e11481e502fe093c14344f189e2276227cc4f913b113ee27d89d894ef276c4f189c713a629dc4ec44118822275a205c9d708162752227c44f13a912ae25589d6881b275c20689d4881f103c4ea4413890e10dc20942f385e6273a105c20b1391081e10389c8841308244e44a759392276c53a89c68f1f1e3c4ef478d8f1a277a3c5c78b13bd118623089d4942f277c50b89e088bf117c4ea446588ca2752231c46313a929c64ef89d5138e29c44ed445b88b62752501c9d51406273a057c1e5086e0b4c0574529897a1c8421b848702fe14a2292c5ff097a121c39084370a4914b62ff817f097a1c8421b852c8a4f17fc0bf8487086e12f4293452f8bfe1c8421b848702fe14ba19ec33d13a1114e22989d48127275404989ce814b27544e380a5139d06560ca89c6813b275404e89c883f707ec4e440a393aa271c05189c8813302644e34095938e02544e4409f93aa027c4e7409b939e026c4e4419d833a271a0c8c191138d24ae49589d4812f273c04b89c68117271c04589ce834306844e341a5834a271a054c2d303ca05fc05440ab82fe079421b80aa86f70b4c19f831d0e420dea159c2d30565129e25389d6895312a44eb44a5894a275a26ec4dd13b1120e24189d888fb11f44eb4485897a121c242447b88f6275a23cc47913ad120624089d888ef275c23b89d8815b05fc21b82d3015904c618e8229090e04c2094c229063a05fc094412d863a121c0bf812c82f312f40bf824f02f105de19f824f02fe05da0bdc33f097a05fc0bd41a7834e271a136c26d139909c613889cc84df09bc4e641a98352271a0d7c1af138d13de27b89d8882f121c20b41cd845207320e5c1e50395105621b8414865f0cbc4e84339867227421edc9cb07b6274236bc9cb0dae2742196c32d13a104864e881211395046e08d89ca823f275c4e3811f13a10cd619a89d086e3) (ReplayFast.packedGroup 6 0xbb25b8c3a305d92dbe13e826e96db0ee43fb4b6b87ea0fdc0b1836095932b2452887f716ba0ee45484b698aba15c42314b63821204540074ac995922d761cd82f2967319b439d4b29838a299258eca8d0e752c6610c826c95932a441dc852315221cdc3aa87f715912b863ed87ca9593162442c4abf87420bb255ac4c309312a0608b877894bb09e40d749e3897a0bca4b5c42d09f12536317896b132a25324f0c87f120725fc48149df822e2b1400789dd85820baa4edc0df01fe09d40d349d98162003a45dc9a911760e0a4ebc2a905e52756160800e93a7183450e823a939f222c4e6c2ab05e5272e3f68a1093932a341af49b384522cfa1d2c3a503951c464ec871113a5099e13389cc8f27277c4f0879313c5264659c89ca84d7278c4ef89e11396276c4e9826b13b103464ea89c901a227323f2c9d913c21f944f1447393ae278c23989d891d3277c59489da857f27244e789d3057e273245bc9cb1502272240cc9dd13b622dc4f044f393ae13cc4ec42d385a6206242bc9dd10ae276a445c9dd15c2274a410c9dd13be26444ed44bd93aa222c4e74487939620844ed443793aa275c52e89d88453276458c89dc82ff08a40bf8487136510c625e8437086107960f2817f086e23a2546c9e315922772102c20513911f8e4f189db13ba1f8c4e64a7b83ca2fc44e649d183ca2afc4e6480990122742529c9cf13a62a344e849c793ba273c52989d0913327744e889cf13b222644ed43e1939a276c1f089e29343274c4d089cc8143275405089c8863b0c7453d89ce918b27344eb8ab5138d1c8e4e48723139d17ce4ed89cd139217cc4ec45ff93ae2c744ec45d18bfe121c2e889d091730b4c21b817f1171093e0bf824f097a231240ac81513b91bfe4e889d313ba1bfc4e74987938e273c4ee89d1130e274a539c9d113a6277453989ce94db27444e98a6d139d2c7e4ee89e3163e274250cca1913b92d6e4ec89e3171a27324fcc9d913f2275a562c9c7158a273a54bc9c7152e272240bc9cb102e2722574c9d713aa2ba44ec42659396272413289cc93fb27344e589fd138d065e4e389cf032e27325acc9c716d6273a502cbc713b9012e2ff804a8ef7278c3bd8a04820f271c4eb89cd1396041c4ec495d93b227344eb895d138d25464ee89d313b225444eb43eb93920fac4e34b2183ca2c8246cc9d9139e271c46c89d2951727244e989cf138e2a2c4e64a1193ba274c4f18a11139d2be64ee8af9138d2a564e389c9139a2a544ec48ff939e274c4e388ff139928e64e489c713a628e44e64b4d93ae27244ec89c717de2732569c9d1139e2b4c4e94b4b93ba275c5f289c69657273c5d289d29037271c40d89cc955b27241278aac960327744e38b0113c12c3e4e88b0f139d2a164eb8a8513a92c964e589e113c62c944ef4b1193c62cac4ee4a4b93c6274c52589dc960727744f18b0313b12bf65a589ca9563271c0f28ab113992a1e4e98a87138d2a6e4e38a9b13992ade4ee89d31622278a4c9c99313b92a4e4e48a93138d1c4e38989d88e2f276438b89d28e2b278c38a89d28e03277438089e28e0b277438289d28f531ea44ec470d93b21c344f1470f93a61c3c4f14a1f943e277237ec9d90dfa277237dc9e30df627723d7c7af13c51eb63d689e28f4f1e9c4f047a193c21e844f142418482272a3edc7db13c51f763ee89e28eeb1dd44f147738ee6277a3b7c9e30ede277a10dc9cb0436273210ec9cb043a27323c3c78713bd1d5e3ab89de8eb31d644f0475393be1d4c4f047c58f8a2782131c26313990d661ac89d28ee3277c3b889e283bf077c4e643df93960f7c4f0475593be1d544f041c39392070c4e541c5939607144e441c7838e27220ecc9c903b227320fbc1f71391076e4e481db139913be27789d889d713ac4ec44df89be2762215c9d508562762535c9e313c2277c4ed8a6b13a51e8e4f187a313c11c664ec89d30e32278a3d2c9e30f4a27821eec9e107ba2742533c9cb14ce27823e4c7c913c1091612289ca87ab272c1ea89d087b327841ec89ca8b0b27544ef858513910abe15789d0854f274415389ce855b0ab44e742ab8556273a198c33113a10cde19b89d088bb11744ea4a6393c2298c4ef42ed85da273a175c2eb139d0a8e4e782a313a10a964e882a5139d0bc617889ce85530aa44e74a9193922a444e34a5193ba29444e344b5896a275a25cc4b913ad07760ee89c8885f10bc4ea408d93aa02344e3409193aa02444e4408f9392023c4e74089939202244e3421f843e272a111c2231399089611289cc8433272c10c89cc89cf139c4ec44ed89da27620acc9d302b2271a4f5c9d913d6275a0afc9d302be271a0b0c9d902c2271a0adc9d902b6271a0b9c9d902e6274a0b6c9d302da27620abc9c702ae27320b4c9d302d227320b7c9d302de27320aec9c702ba27320b8c9d902e227320b5c9cd02d62762130c2611399058e4e689d302c6271a1f1c229063a0f8a2f8c9db13c617c44ec447f88fe276223ac9d908ea275a272c4e513b113a627489d889b7136c4ec442d93aa10b44ec416793b2274c0b389c68e07276438189dc94ff2adc4f1470b93b2277438589d282eb27644e98175139905964ec89c702ca2732384c9e313a61c244ee41998332271a0c9c193138d0dae4e989cf06d6271a1bac9d1138e0dd44ee436993a2))) (q (ReplayFast.packedGroup 6 0x2eba654c0f30b623232653c1c3049932960b5800e9947273c1924ca188ee13d264fc5dd15b1327614a832299370d8406983189933083411b4c97836a08ea64ac41f089506f624f81bd0941324e6488119021a1de454b81ae992306c40d68159152d323e148803a991b15c4645cc39031532264ff82ed05e20c741548a7c990f05142ee8c78990b27fc1784c83879a0c62640c5710c1931fe0b6800e98fb023c63dc2c105e131e62d68c778c1231d656b818698e7103422f489d884e0aec4728937113931c62d6860c91b725c446d4c6f94ae13c261ec145027a30f42384c6d80fa062a635c7950f7d318e0d78c63036131a604680991036003c08581ac98cf065c62e8c63822e206a630cc63152e06bc63081b098cb045c0074c638216056c0d6491b923614ca630c11702c2003a62fc49f08d611a44114c5d835e06b40858ac497a72b7c3e1485d97a6217262dc2a305e52df64ff8b7c98b31c7c3c64c5790fa212a43cc217060e21e449b88a698ab142c3858a3698a7241c459c8d5116531461928c4f9156212a626c5c1189717bc3114c498b82311e2f58622988b15fc2324c438a8a008c0e04c4185ee0c92177c29305dd23064608382987f116c2328059086930f63a088fa987722d44dd4c3995ae183261bcadd186130d610e894e986707143834c3181ee062a617c1b703721d3a463c8c709b130b6013813095f7269457d4807934a201a615c5dd0bb211c4589c533162623d2614c8ef128d309e0a18186984b1c1c0e68c23841200a43834c0b8b0a302c3378ad0984305ac27b4c1f839a081a60ec5830c4d30662c48ad09817116c231802d082d27de1498328913f144c58b42c593ee0b1436b431b933e227a162c9f7058a16942d783f50fda302c18d864d182b1e8c3e54c0f88c6119433586510c690c6e1e68335063612e25b4c57315b10c6e35980db063527de60285ad058a16944fb87fd140e2da425b49f7981e16a42d889f70c6630624fbcc0f180a16a42d885ad058a169460e8b69097219343288afd07ea305417683a913ee1fc43c64c15876e305260ecc0f0b5216c460ccc1915f9306e3288414981f30142d682c50b4a144c25b86b316d3036c40ac3cd063519a626b8467096d11661538b68858b11641eb83dd07161b5c2d78c0f07ea302c153833d024a044c00782c505d9116660785a50b5a16c42d48c0507b62bf419e82a71836306428984b709762c5c39e8815151a18d43af88010cda19a417884590f1d306e3fe82290e7930661fa89f71639305e120894e93ef15c40a383b907660fcc1f681db04e60e0c4608937123627dc56c80671827161c1044b1d8fe22c72607c5a5181e16c46028afd067a304c16983b707ea30563f887710f19304e01a83b507e6205a607c3d707ba303c1c54c11876e1fda607c3b70fee0fd4605877114c5303623a86b498171fb458e4c098fee1cea603c06705e130162d685b1024d300e1d1864f0569300627c859709e92ffe25e82ea97fb16bc2d686d697f7043c090800e97f30d6c1ac888b054e0cf4175873f80a61cfa5fbc31d0c9e0bb25fac1cd14c90b4e32782d297e7017c33a4bf185e20bb45f7c02b14fb0d6c53e836097db19a41788beb80aa0eb25f4c14509ad2f9627f8be38d921caa5efc58508c52f7615189f297b7005429d8aee97af19b41674bd583162c143964bab84f20ed45d54bd3926e224a5e8c42d179f295c2fc8b649793200458b4bc78d9e191c3e14bc38e161cf25dfc7f1162d2ef63f68b169773105c22f4bb794fe13e25dac4a908bd2eae1cd819f03360bca5d2c88b0e792b262fe84f6944f157430649cf927a22ae4da88aa939b1fdc51b48bf8aba15c423248538b062162427c853109e019c5d5484f939e213c3f689cd176d214e4e7884f0fda2edc15582f3139e1f34564884f0fda1fdc39888bf176e2ed45d2870b0bb6182c4a388d510a6019c0c580df144e29ca5dbc3f511152ed63ac82ab16d3102c32948bf870a15742b88ba116d21194178866b08160194168888a909f273c3e687f7109e22fc2b8897f8a261cf245fc97f117d2ebe091800e96730ffc25848bf909e2b244e787cd0fda0e341ee873d0ffa176c3058ad9128e050409d88d510a6062c0778813800e22fc409484f8e7a213c4bfc06716b9213e4e78ac90f9a1fb43fb838d17560f7407b8b39031615742b88575109e141c4bf85db07ee0bcc4a08609074216bc5d6c27304152eae4e787ed0f9a1fdc564838d17422ce41ee4ba9819a003a5d2c9cf17470fd43f64b9791aa214c0c34b7d85460bb259ccb7d01ee2e5a4e7c385139e1d543c68b390e3e19a439d485190a20ca44a288b0974315c42ba892a971b0fcc2fe8a3c939f273c59ccb3907360e145c68a1096732ce45b949cf87ea273a5cec147030d273e4e7839b073e2c5c28e85170e760bcc4458653082700b42094b5793fe2dca45fc971117e2d5a5cdc0f700ce2e5e4bf884f0315273e4e783850e761c0c114870b05562e365b98b8985e62e0e02b82d096fb2504305860d0bae169c299891b126e2dee4608b5696eb141c58b49cf8bb62dd44e7884f12fe2504559892b16b9273e5648b170e76144c1ee80f7030e062c0a38067139d2dd61ee85db0ae2182c4a388d51592214c513c38d070a299c07983f1030e062c1c18141027601dc5134b738736) (q (ReplayFast.packedGroup 6 0x6ac0338d311a8232cc2b98d331696181c56280970b6224f44a080b110fa23b41d88cb507e2230446e8d7f145a107c5f381b9123208d26bfc0f9192d32d66ae81630a361c2c23b8953196935f617982a5103535ee1fa8d3092bb09d40d646079a822d2c28d8d311aba32cc2b9819704ea16c430385d30bb605944ae8ac5011611dc61084f30e0610ca1e9c3d30631350628d8d5d1a8132ce13c8cb3118924960dc85ab047515f6492857c9af32a143bc4d778e7a287c5224d75836206b46b9c0990ef135c628d89ef17491d763e5839f0eb935be4ca82289adb0a1464849df94ae277a6b5c59f049934362e48d0c9ad31fec58b4d67850a02240d74d6585f2039c1924d638e9216dc3e14d618ea210246afc8dd131934363e58d0d096135761fb8d309ab710742684d59965e0baa6abc2a505e5355654b827f0361354e57685a91581354617c80b5064925ae53f85fd12d5353e1f987789a9b0a541944d4b91ca26626a4c40d1a71351e152833c9a8b0a24051476d87de2e9c4cd876c902b205419e4d4382ca2b22698c51b177e34c46a0c3b9076e09e454888c49a7f15d405188be9a7b2a3469dc40b1a73164425a4d378d3a1efa69ac1b1035a05645624d338116057c0d54d318a361cf41f987089a5f236c5a04d2d8d961caa695c5ed0c3934a60408bd49a4f23e44534d258e82348e47d846e9a431dc45684d1f8b2e188a68ec05d00b60eb25f5c05717d5346e23c8a449a3327fc1754d178d0e113268ac07f08c5344e0298cd69a230d645af866d0e35343e2ce859706bd34363a984149a171b9c3708a309a1316ac2994d0789fa102c25844378142033c21b4d0582e613f44ad4ceb80ce24ac675818a9a07002400681289a030464086800e99ff05cc67ec2c106c133ee531870d0fc21f143c6470d8e261c3431a4cf9923626643b54cf782c2056c0074cf58c1233ce550872c845f1be4117896e99e3177c3044cef8a861022676c4ff161933ae3438571109a2b5457b8be112822604226844b1902182c396872f0c86198429e85d90d76125a637c4fd18dd33a62e18ae899cf1a0433c82c299cb1aec671c6e10e5533860c5818901c603bc09e8aec99bf2dc442c4cdd8bd6295c5b24cdb8b7a189a66ccacf084222f266bc02d001d33562c78b6499a706b40d8816102b6334604c800e96ff15cc5bf8724999f06b40d8815b158933363968ccb960a0622664cbc109751aae27284b10066102c335842d0c6a003c35580cb0b45331e2728bb497830bcc1788651178133162f58cc514ae16f425b84b1019200cc0074cc580be31ba60dca570bd613da58fc7470f71277e2de84b6937f103425d49b594ae12d2092c113024a003a4d4cbb509e9269e01c8c1a934b0174178499f94ae12d425b840d0816163c2c984f100be10ac007863501a630324cac40b08bd262625b89718b1e13da4b6c5b10ae6183449e894110fa2a8c55c823b0f8606dc4b3c5470201256e2168a5709e925664ad895892c305cc1b0806509f1256e2d886cb01e6062c4258ad515ee2a8c4a089810f8618343be872e92b316c436580f30316212c56a8af710fa2a8c4a0898104761f0c306853b073204024abc47712ab171425b495393fe29f4178494b8fe22c7a49bc4fd17a1234e08589de9197234c465484791a6211a41fc8d3107d20d6469883490bf234c42f489591a62252454c8d31151219e4698866923724dc48d4935926e24d2493c937124d23e649b88f891cb24dc47248dd926e2372422c937108920f649b883c90cb24dc432494992e225b247bc97111ed238e4b888e2912325c4448483392e220ca452c9711149226e4b8889a845f2654117482f932a20ba1c1c9950705203e4ca880e928b26544c44921932a2582447c995111d24564d48914905b26a441640079352001a46ac9a9134d21ce4d48872917b269445e4897934a225a028c8d500a1220e46a8882920b2514482490f928a243a440c9451101247e4cf891e8ab7267c2ad4829933e20a2354c9b50d51031e4da80c6923b26fc48e4837937e20da405c9bf10151aa64b386a88ccf256c333491f92b2199a48ec9550ccd245e4ab86668c5f254c3174915929618ba45ec9490c5d156e490855a906f247c2ad4533923a14ca417c9170a6520b648a8532870722f41c140c7906e031a028c82f00a120a64168050901720a402840079016001a661c3eb021609e454b8c62981718c46054a4d80262932644c631191133063f587ca886f13f421b4bd182e22f425fcc36d17f12b9e0368ae6997f0d945954c9f828a327a135c7f304d531a63f58b2497db0b1c5f64be597ca142a196c32d161d29ae3f58a6a94bf1fac52f49df86d6277a529c36514a52b4e3768ad2987b02fc61e4c0798d2318a5bec36516f92fde0408c06971b0fd45c64b038fe22c0a4edc0f713b52a6e2ef8a9a94070edc5014b018e6e2c025b8cb7117ed2a1e1fa8a86890f176c2434a9387722a4a633c505189131761b88c66989b0dc462e4bdb84ee31320f7c1ef17b532f63fc8a82820f04740834b5b82ea2d6a65dc7f314a929a63f78a6899730da458b4b5786da2d5a65bc36d162d29463f68a5096971fdc5a549fd821227f2505c36714152cb60108b2c996b10cc27a4cb387d6043454b4cb1843a0932657c0a1148932b60b7800e995705c40074baf8222) (ReplayFast.packedGroup 6 0x181c4c9829900fe27746fc884f17ef0f5c5fb838a93bb019c092833b13b90cce19982ea8533181c14c87fd0ae2327c6ff4df99c060f9c1518b73067a0d446fc4e0386120f4419e8bf9054e0a9416089ff111618d40078df901aa1ad2700c33d06161c8a6ffcc1313260ee46fa4dfd85462d5c1cf833d05e62d140558635005a194a6facdf51bf205bc0b487231bf7003c152833d06a20bc26fcca731bef29b45af82a306161c8c1794df58226049419d872313b937ce404838a9be30ccc1ac4def876e304c4c98ded95fa2cbc1968bf898270a643fe8607028e264c1628c81128e22d40c385711aa601dc0368ded07e6304a6f6c0e11aed304e303857105321ff44c98d5300fe019c1398c1315f9378e15182ea9bc3083c11b4dd986760bca5c8cb910209371644a88de9b83003c3918d569b43190c2264d53858a051c56d499385321ff42b886071326372c64f80e301de33be0368aed13af0ecc4f649938772181c14c87fd1b42275c6548d5300ce020403680771326061c07980e304e637245768cef14ce05a40ed800f1b67070c5324993909e181c09a813b15da366c1d9899316822cbc5cc4d538c0e0a643fe8da113ae32a40c5818901e6038c077813502822bb41db8cef94ce366c5978992995315c456a89410c16176c3f683b71b81275e6d086071b8a0a643fe85711952019c040806d00ee275c07181810e822bb446f8d530c1a24f44a08aa311da0ecc5a083c50f7a1efc3a3877f0d7e33bc317841d0889354e3a08d531b5617543058941121a37624ebc5711b66182c4eb8c809b6724f44a388ab116a061c1d9813b15da28b45a0889307820c9418f86d1053d275e2d88dc904e616942ea8dab0e8202c400781c3049a086c4eb83e4995315c46548de101c603bc6f1860b15b224f44a08141154623b43a08a2d1212237c1d988c1078a37ac3de87bf0e8e36ca6f5c5a91aa62f9a6f1c2730ba6378c56d8de9826a379e10e826c9bc717542d48d531b562b043a088db02822b965f38ae5031137862b88c8d031616a4425884d15aa22ac5f089411212182c1d985d51b56246c5d383c1064a1b446d94da18c0e0a643fe85711bca367c6f1808100da01dc6f38de5028e061c56a89410c16174c6ef8219043637826cfc5711b3e01b403b8da10c1a251c6f38cc89b4336846f3c0e31aed368666489471b41367e0a38ad91b3e2b6a6f2c0f31ba1378e0a3857115b62b642ea8ddd0ba6377c10c821b076e3786139884f0e460e2c0ed826f134a05ea6efc27314ce076c4a74ddd8b52376e48d8d709bb31364269869f1a49375e0f18a649bab1c2439d4d538836107c6a94dc5876e181c2b882990ffa037c6e28dd11baa01b403b8dd3127a251c45588b5030e0ecc09d8aed145a2d0444983c1063e0c94322829e9ba7182c30685db0b62374a6eac6070ae20a643fe80df1b8a37440c58ca915aa250430585db1ba71fb46e04dd1828e061c56a89410c1618341d98dcf87da17546e6cba71a113716303857105321ff406f8dcb175e0ee46e24dcb8bba051463a860a9b8b37146e4c16f03b2371e13982669b8b15c41db8147011e061c56a89410c16174c6ce4dc3928e22d45984dc18bb628426dfc03105e536f604081471b1d36ee208800e9b7307640074db7854e0bb2609c1db182536d63a587990f2e2d9a6d9c6bf146136c61e182169b5f273c3064dad91560ca26d5c5a90a6536a62d485d70a652fde5978bf69b4f23b42254299876e0a626d2c60d191a251c03b8cc885330a6439e4d9d83b209cc4d2826e999322d46b88187027228b214cccc90c0e0a6406f85711b3a2ef453f8147030e2b544a08da3990236863058d9f87da0ecc2d485d5103936761fa8cc98532332439e4d95858205bc1b04cc98c0e037c2b887090e16222c2ed860b128e22d4664818a8533181c6ca873d0ae20a64384870b1116176c3058947116a332456c818b016605040778aed1b370fc46ccc3b316813326033807f00da01dc6644d9784360e2a664c3f107662d0463e82f315da0ab44ec429987ea181c39e8d950ae22ef453f8a8d0df6051c31b8cc91b1e2b6456d867d0baa16a414c8ac10d7e0b0a664c1470ae2019c0368077199216943068947116a35c40c380e31459365639e85710c0e29cc6c9c2c50c1a251c45a83f514fe2a340a382a70312364603382f29b1f062456d884d0b4a2f8425d83ff089936365a08891053d0a666c58d8d01de062c42583ed11560c9419482fb05320a745b34d8d9b1631442b88d77027e062456d884d0b522f846b888dd1236108c5f34d8b98a235ee03680771aed314609c8c509aef28b46b84c5181c60be462881869ae30fb46aec3b31181350669c84ba9a77106c24b4d31826a061a44fc47709ed181e6ae851b0c0e36246988d411a760464086811f1a02066c5d5889f0e7a0fd46bb888b0f12102c329845f056201941784d3b8c0e146c6bd873d1ae234ec4454d89918a023404c8d01103606b26c3c297063d35be2168d6e9b0b169425d46079aba146c303827d1a821fec6c1c5bd189534ce2de86228c0f146c6ae8cb31af6058c303811f03560ed46994d8191b62f9a699cac5130e1cf2303c51b1aba32cc1da8606996b176c30546078c0e34040868d7b05822b141784b4b81761362303c51b1aba32cc1da8d5d0a3635ec0b181ad04ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8842898e5d0e79348e0c488491726176c5d88ad91c4e152c26c84d31c421bbc6914c778bb603cc2d88c771c3a050409d8e3500ea39865168b7a9cbb08841fa8bc91c2e176c30385130db6222c2058e5d1cc235045d78111076a12f463d4e6181e616c43048e5f927a251c43e88b5047607b40c54e5d8bb6161422d84650832016403380a1125602c471a8baf097612d42d284670c122e542684e358bb638d40a08c769cb721dc10b4e599256395e21a845e9cab174c2ef817509ed394e1fa8e169ca3163c25b4e4f91ce109a726cba71b55392e57d8855037d39262b58ac09c8f0a5414987908da31d1c36887c29c8b04d40a18e438bf213e2720c5c515d138fe27285c31a0d38f6684860c979308842898bc89c7708744fd4e398b2e12da6f6c39f0736194a663c6090c1615846d54c7781e616c463b49518aea322a4a5c4bd09ca117a14cc40b1a0e12ec6638477097908864a882990fe237544a882990fe21cec3038221058a254414c8bbf0ffa252c6f6808117622b6c717c5d51c0715a41d78dfd923637d61f688c09bdb181c14c822112a22efc3fe894b058a2a341538d910fe22b6c2ae89dd05d9254614c8ded18120fd411082991bda1fdc4a885db0c0e222c3a98e3b07ba0f5c1c588590f1a170c2ae83ab0f96327c56c85990b4204d41384ded87ea088471c8ded0c0e019c03f80811c5e049417882f3165e0a8c701838a9bdb08841fa8e170bb6181c6fa8bb115b216c42d4855f0a6638846f64df58c0e08841fa8e170bb611f46fa83b51c6d37d6303822107ea385c0a281351bea29b46ca8dfc9beb181c0a283f5044237d271cc22107ea385c3038e391c77181c0408e2f024a29ca71cc5db08fa29cc1da8e3717622b64711c5a90abe388a71bc5db026a05140a0813b1c6238d62d88609128e22d45bd818b1c6703b45164e3184e62bf40ed82669c5f01fc0408c7c88fb037c6028a0c856f174c27b422185320adc23e87f71baa0adc23e8299044215747174b7b875e2dea717c7f70e76222c716c75310b1088615b847d05321fdc4a885db0c0e0884040860b128e24ec45a89bd031603cc2e787f70e761b6c44587530f961e543eb87610f1938ae6d583ef1c2111f615b847d053238963f88dd488fb389430382b70442020423e8e298abe15a47114e279c4236aa712c2b71c2d388e2998e2187e238461d78ba69c0f08546d4c87b11f50ade303822101020a646d4814707ea0adc70380f31c2a0fb41d785ab174e14cc2af85d515b1381e2e78e06856f02040a383af07da2e9c15b8ad91762157c6d542b78baa36ac299856915b5088614c8607056e019c03f82f1044203cc7088b2f13fe385c6f585db1c3a16c43fb8c0911161c7c5314e1d8c1224f443e823b0722388a708c2210c0e03cc14c83f5177e38443fe8147030e212c56a887d128208dc1e18e0e84430a641108deb0c0e0adc03f822100ce0bc45978c7d05e638741fb8baf07363882711c3f115c5388613982b50716070c10d85c5049938765d78b2f05560ab41c5800f043e0c4c70e83f71c3f05a45af4e1d86ae11ec06e422185320fd43f882b700ce0bcc1788b1d0e7618c4155864f0f1a1dc43ee82d1071608846fcc06100ba0fcc1384dd38ad214ca15bc607053237e415b80f30316212c56a887d128237ac14c83f11c1216c43fb8c0912a2222c6e98e1b8ea638662ae88589c131824306823b0a9215a41c8881c856f37e414c82b71bd71fc450842b79bf2385c30385db056e15cc3058ad9128e050409d88b50316356e0778cdf945a219e1f88e0888fb181c6ad88670c6e222a15bcdf9056e0a643fb8c0911161c14531871f165e0fdc66f42b787ee37e463e8baf1c2e181c13982b71116219c2ae88cb1bd605a423e86349bd727fc5ab831c91971c8c00781c3041511f618b847d04320372433c5db0c162b646ad893d128e04d40a0813b0da222ac45a818b07e203bc5af8a2d05ea23041c78320856f09cc6fc829918fa2ebc70b86070c6e18c46ad855d0abe15a415b8b7105e21e3c3918169043227ec0ed871e856f09cc63e85db056e2cbc70c8189176221242d28dab10ce232c0ea83bd071a0e2c10d824d0386003c05881691bd6107c4054e198bb604d40a0813b1bd618244a388b5031603bc5144deb8c6209cc2d28dab0e820044007821904ca27ec0fb82f30e3e193c3c74d5b8bb6182c56c893d128e25040a0813b154622d448688ed03160fc40778807145a1d0446b88c11bd60e4c3e187bd0d7e1f443178d251ab5385e3fe8bc29bf3181c14c8da907ea37e40798e111c2b051c0c48ad51282212c43e8e1387da383a708c5a50b62381a707c23b0c12183429d83911c1b152440e4df99bf215cc30382991b520fd40a38ad915b617542d28e0b1c0f1fc458e8e070e75382e2d4891b07da38261d888c09bf30fcc6fc4e078ea62b865708a629c0b1dc45334df98c0e36a40a3818915aa0a641fa87f119be0adc139894110922b1c58e873b0c6e277436d855d0696182c17c82fb0ba630d46fc8dff83b6299a66fc2f119be1c8c0ff85c5022209924eec63115a2277442c4df983122b544a088491726182c56d85d50b5220bc48d88f5146211bc6f7c41d09a936a614c87fd18270fd45df4b898ad22b02589c60b1b5218324eec64f0ee22e224c9cb1308dd0a661db8def1826) (q (ReplayFast.packedGroup 6 0x3a7c18c865306c62fcc31a4e09938a35bc3848221095a2ebc1b680a901be382459f80810ffa0ed41d78ea1028a17746e583ef176237262af8e4c9adf271411084ad175e0db41da83f71b9132a6110836d0ffa144c0408ca9031512b64e28eaf1ade3ac4384822106d202a459f84ad094a1e8c5a34eb1938a35bc384822106da02a406f8eab1c13144c59f4d6f9d5e35bc11089c506da02a406f85db076a30fc040818b1c4230a41f8884b15aa157c43e89411a12382261fc5130b0a2cfc382888b081630fa757c221138a25c2756c709167d3aae040818b15aa2504425887d0b62183411b83c31d530ebc2af8569103938560c583f110962b5443e89411c1135be4e2870b1add27161fa89c507e63852753c1d914c93a8e3d8859907161dc451e4ea184e63a3270acbaf048e3a326b7c7fd1d4127164e280df044238546b7837307ea384c6f280a91cae2cfc25584ad094a3a8a5a3cb470f953a8e11083731d4e1f2c3c687a10ede3a8c31a4ea78f462d1e3a9875507c62d1c1e6876f1d4b1ad431a4ea38ea637b466087a507c5395e0548ae1951a1d4c2e18ae09bcb15c46f24e13828e061c56a8941109621f42d88e129c2b02a43fe83f51d3535be11083790671271605480df0442144c4e28127175e0de40498b3f0db635bc0a3818710922e4c1fa8a8d0816117c20c84d50b8a119c25849c5844227141b98d0301be3a8c1fa85130152395c59f8067097a2a34067840b0962169470a49c5876a3a8c11080a9138a0de4681892b07ea395a751c3f514fe144c750c0a9167d352e2138d4b0ed5395e2898e57167d3a7e3e28753151a1f8274ecacf0846201a74dca7f167d3a6606481769d2b17e410e82689d2702445ef4e8d8bf6087461a805b04d9395e54687010816395a70ec34b018a11ba6e9c5fb186930462fd826e92b703240bd419d8b963962054c221033a02a470e836c815302a4110819d06de0db406f895b1822371e040818b15aa25041db87f10bb630a4711860892b708840ce836d182208840ce836f01520da41b68721076a0edc3f88c77175e02445ef805f00c60fdc6e340a99d1a08840ce80a912e21fda054c221033a0dbc1b680df1d261fc405480810316388456a8941162610de2af8dd281533a4c3f8819d01520fdc0ba40a984421c8439980a912b62eba054c221033a0dbc1b4836d0e421ccc6818e95004e02a421b80a09d2f0ea41674e9594ae13d427b842b1d2a11442c784b09d2b1194542840b025218d4066859918193a4e110819d12e30edc1b6443788ee25c421b4e918bee13da0cec19d138b0ce4110419d833a385a487c90f138939de73b88c09d1f16f42c0827b0c3d3a3611087210e6633120cec221033a0ddc6eec3b71d1106765d18e89033a051c06f818715aa25041f683b3174e331c2ea8ddd12fd06760ce8ba29d1701dc576419d833a3a261fa87f09d0f303431a4e8594ae3a0e2fc84f69cff223414f419d84421c843998801033a39fc740c3b706ed39fe2b880df07e617f473f84f9026a05c40c38baf15aa25045074e7f8bfa15c406f8e7f030e2b544a08a0f07722ebc139817100c609ba73fc0df026a04fc6d285b1175e018c1dc827304dd36962b88da4833b20041108733033a39f62fb8c6e833b200411087330e420674216842b14ae0fcc5d785fd184204a420680310962164c50187e907520b4273dca57179126a63cf87bc8d7f0bec35f8324833b063c0ce8d01085a26a2614cc290c1539e614b83289cef0be45164d338bea09ec6994e758b0224ac2314e73882a12c2713c72305820a9c1754ca794e61cf2308c5cb0c2208740b4816f001e2ebc65346118b96184410e826903f207646cecbaf0499364e52b84f6844308846ce87f51b2536767138d9c9cdf269c1754e278442145c39e8e270442145c1fa8a1f1116215c50c8c7d0b7a39c40b48e6e9ce3003c39182ad05e539be23d827b096e12c40658bc113f607ec72c4e6d8e7a39ae1fa870a9cd30e141f24e678f2e1efa732c5811cb1398e0ec84349cbb2ebc1324e5984f6394e2f7861e9c6f0e241f24e278442145c58b8e1d876e1fea662ccc51835385e1fa87f49ba316043134d9d8442364e28b8b169aa736ac4bfc7d90a651166303845900d601d43a0460781c604ec0c344598316062407180ef02821d02110c4590c0e1c24110897e9a8305d45644bc9826a050c56446078442144c303873c8fb315ac30647898bd220bc49846fb8bee13c2303c60708b208842898b17177e29fc54687010fb2102c3c486fb0aea354c03e8d928df7181c110851308b22efc58b8a7f0df61c043ec8a8d08161e246a080df024e044c6e880a10aba29123c4c3b91a820edc1f98e591256340c6ce447d9a0a049222cc2210a260fd458b84590fee181c729873d0bb6222c205847d1566251c45a8e270f12019c3e3c0df031511f611083f508b2144c39e888b08161b6c58b87f71ca6176c23e83b712551e263e384ba88fb22fc22f860b083225042e1890d0962119c26844598442144c1fa8b170c0e38745e48e170e7a176c445840b1c6e11646a0806708f9116620584650f120ed422c4e3784420fd470e851317921cf4445840b1c2e176c303858508b6119402c80671256049471b84bb0b4a2ec202ecb5f00ba0d6a71ac3c3046d389e2c5846498ff10340b98c7e9c3b) (ReplayFast.packedGroup 6 0x1cd459f87210a2637940798ca893df17ec3fec7a306bd1cd62898c3f0cd21fb439080a904421cd43848a8d14f20dcc6f285cf0976193453047218ffa3a6a334cc3f0cd21c8428d8b3f1d021fc2390c6690a2630fc054822113de346c1b983690e420ed41f98d9f0b8a367c0a3808119622b642af8e0299630edc2e98cb08e43144c61f80a904421c8453c87f09b3f02040a3818915aa25042d88bb11c5e18326c7c5d51c51346e28982211a3615cc03f83b506da347e0a38adb1b7a2b6268dc513187e02a41108d8f06da346c6cf87f10b8a0fcc68f4da58b52157c5604d8f8a2630fc0548081076e395c3f885c51a3e05142ee8c9f1762157c7154d1f8bf632c61af8a3d0ee20f441c58273038a32c2586c5fb04d927be3348c3f0ffa2cfc3f889ef0a2615c43fe8c3f015208841b9836901021a3473d8d8e93df30fc33487fd167e1fc40548221076e0db45868c3f0a261fc42d28c8107da251c45a8eab076636945a080ef01c62bb2334c2210cd20ddc1da82210cd230fc3848735015227bc2e284b709760fcc13f8d1e93df0884334837506ee30fc53f8a8d0e121cd405485b113de12dc25d8467082237e4304893d128222ac4868b1107da0ebc0a5814f068623047238a2d01f20c7a6fcc5dd04f2206c0d4847b152d27be2c783f304f216542c8826d096a104440d46698a2630fc53f870904421cd436d80a9028e27bc2b9807f15b619a46dec5d51c1527be61f870914fe051c2898a8d04421cd436d80a913de0dcc04086690ba617742ea8df9096e12ec2088ec90102051c2d88dbc9c5315a448d4df98102051c2d28dbd9c062b6a6b5c3af1be929e62b8868d1b7927be1bc8d1b0b8a12dc25d89a7082211ec2cb859f0e46003c6fc89f28a2708844f78c3f0e120db42898e2893df30fc6b587ed14f2144c0548b3f151a170c4f74d3d8b2e34f2760c0a30b0a11926b5c22114f20ddc2898c3f1ad638a659f83b70fe1384e37a82c29ad735ac53c8c3f01522a342e289ee9ad7088453c83e906e9352640d80a304f206a24bfc0e10e8234244bf4a79987e29e43f68e289a7b16743ef4d1b81e6384a53ccd49028e144c61f80a9044234f425b84bb081a102c5468b3f0fe235ac7608d1b06e629e41f985971d91346e1bc859707e6346a760c2211a9230fc3f88d6b0a263b0474f4ec988f6167c007827303b2253a760c5dd0ba60de468dc47b097a003c68d858b04e6076461a4d3d8a2630fc69e8b3f0fe2352411085c51ad7384c0798e9e9a7b144c61f80a91a7935260548ae9187e17dc0548513187e29fc6b58c3f14fe144c6a4859109e138a628980a9167e2a3420585c3097530fe11083f506da0da41b78ec1187e02047144d23828228a261fc22107ea3b041b68d231ade0ed461f4ec58e162cfa714ce291d893b1e0778a2c9d8b176c56c8c29028204ec761c0ef1cc13b061fa870b0ffa348c59f4ebf836e207275ec5a50b9e18240798c748cd306245d888490b4a2e4c3344eb78ebe2162759c27f03513aae036813f03113a1e05487fd1619391610c826899a302346684dc791f228c2691c0a904421ccc3908d6f0fee0fd41b6836906de391474384bb096e3aac6e3808101c603bc69181411cc13aae206840b08f6003c75584790c693aae21783b51d253a1e1da8c770b89391663f8b0d010216447224e5781e63aaa101c273040539162d28e55176204d41fb8e8298ff2ba42c884b518fe26226d3cda7128136ee0e1881a8407070c1014c2384e6308a6a4c0a9085a35240074d6b88ee12d4205858f1312164c27880d308563a1a650c16d1941347e23d8a970352206c01b8d6a9a1b36ec31a4c599036076413c82688fbb2a1440d4339828e39120cfc7991039048e20d8567089502a6091851701522cfc7598221033e0ce472b80a90246145c7598eb7033e1f742e483f50e0a222c3a987cb048e0f441f1838518b130562f7861c8fbb172468f8623096200cc2cc8d0c833f3acc09185170152088475e8c15033e0dcc3ee830d876a160a0cfcebd04423ae475b819f01be1b6c60a8709028e061c4268be110922e4c563884b11562a3431b8eb30246145c05486bf061a1f7270ec5bd0c391f762de87dc861b051c2ae858311d20fb41d888c1168223e4161841d061a387426a47dd8c3a1f745684c158442048c1fb827b076a305275eceb30246145c0548d8307ee3aee2de8cba9d731c2c1fa8a7e9d6f048c28b80a9167e3ae405481230a2e3acc2bf85ed1d6e187275cc1231d6615fc28b80a91d6e18741fa888b0816165c2584eb7824616f275ac07714593a0674082209d6735bc091851701522cfc091851701521c241f98d33877234ca758ca2d135e28c4757c79f0e8f1d1c3dd4e9f876e0dca3aec5c90c4616642cb87cb0eba19342584e4d9cd62cfa704c3b90b0135be2558220982b0fd41b644ab87ea25c2165c3b904f50ac609f813915d9048e25582b10246146c0548b3f05962b825f9c75314c3170c60a49c5870a0f8a255c123023a0884680819f06ee063c28d836f0152037c16584ab167d12b62ae8dae895729fc2d883b50956182449e887d046e0fcc10681d9141112ae2e985dd03b209ba165c12304420fd41b742b184423a04091c9c5095a3abc7048d6f0e1204445d7812304420da41b680a9167e12ac1ec8a6707be1dc416582b114c2))) (q (ReplayFast.packedGroup 6 0x36ce2d2872d0e5e3be47788db3049a070c77e495594ae140c4aa4db38e5e3be4396820d0b3e12dc25c850307fe17743058947128214844768445099a097c77e81cf1b653bc62d689e90dad11b6033808300f601c41db83af144a0204170855905ae0b6c2368ef103863bec4a08ab90e5a1cbc77c8efd8d2a0fcc1f78779168206a40d383670d9a3b2428186e505853bd677a838a96c3157c5b04efb9dda2d843064ef58e5e0f543658a669de3082c532855d0c1a250455c872d0e5e1b6c77b8ef11df2299c1d58ef49df304744f4811a9de31b24365811f049a2bf42d0859b07563bc277bc5c50d92171a77ac24d0b42166c778c3f70fd12d862ae85690412082c29981c503861d045d380b1077e003c0ee838a8ec30f1c060879088db1564033846d07ee09643b049178c1a290424d47618152182449e8941147e24341f983ef04aa0dbc4608a2d016a030c24d8bbf0872134c287446d88da29940e183f306de1de412581a688db3bcc1fb846d0ec2375c004806107e6286477147618ee207745b186f58dea164c2c78a9e8deb09342d0859b153d11b61fb8ef303f234840fc81c507ee3bcc054853d0716016c1df88c116822e9c51689b114ce2b443b088590e8a1d7c31b86f50c5a1af423689170d4a1a745b080df0236127c62fcc5306452d8605481a9034e143c1ba85dd0292135c07580c71215245e0548b610f7206a40d389b70a1e0dd448180eb18bd1bd6054879f05862d840d481a70a1e0dbc1ba81490dea11ac20e82f901d6031c48b4b6181be046c36a83290f7e26a645789b68ab3156405485af1de224f45b089a89de302a42d7897d10fa08d443e80a90b5e3bc2512c3af076e0b84040807100f6020c13f8279050a156405485af144a2d8449e887d1de33bc40258ef387ee1fc2778c97d046d3bbe1df88c0944b0a1413f82791353156405485af144a16bc4d44eed8bb2157c30249a992fa3bb22acc97d0ab226a45128eed87de230411a887d127a18343048549123528964be856914493bae43e8234935315644be8b61127a250443e8aa315721cb4397869507de0fdc4608ba7046e029c4d8804b037e1fac2a389a88ab316ac5c785ab0b6216bc4be83ef11822d04516891b129217642af860b127a251c4a0887d0a422ae447682310e5a1cbc07380b30d2a1b6412f86430ab21112772c661088914f60e281c30716003c1df80b10f210af633082e3009e10a437682bc894b2a5c0ab811d043227ec0fb85c504c9091e29e8532840b1a9c2388d27060d009e06f8a6704961b5c1238ee5004e082c383820500ce1cfc0ed83a7019a04440c58af71302129450c83f306c5129636683f30e561b6c1b1402794ce090c12586d7048e171c77280df004e076c1d583f709493ba6285881897d71a1c4f444a58aba12946e58bea9dcf22d40c5818713ae01b403b8ceb826e2bb25f5c7a30bee1fa41f9871889b71b3439544a58fde17b4242c7a3153d009e532873f004e02b41fb87ef0bda1e8c52a85a306be136c25280cf0d5a1212056c5ef04d1009e013873f01be27ec1fb80670aba02b41f98c9f076e1c645978ceb06da0d82056c7710b0a0eb45f580ad14122cba772ca67048e092c0848b63152e07745324ee38ef20dbc1b04ee192f222ac1924d4787160f5c57e8cff024a351a76fc13501ea3b76583872e9bdb0e6c092833d06162d140078635082237b26a3ccff14da0f9c0b683cd1a8e003a76dc6eb0dd205d276cc3a704cd3b5e22b84b69dab16fc3104ed382d2003a768c0bb14593b3e1058aab144d3b3644189829d97032c017800e9d931b1c758c6830e5d3ab636e86bb0e553a7e2b1856d12353a6e2e9826c9d0f14a410086209d0317bc3104e7b830e062c01f815500e6210e4078842946719dc5194e57885a003a14cc4fd053139160348073145938be435884c87a7035c1e944e38e36138a714c06705d5382e2eb891a987f0d4c1754b1180ea1e42498c169195924860b58e44825b03244ad80090259145e46088dd080d11e6049846285970ffc23242218afe34aa054c4790a2e0b2c3fd80a90bce0884390c3f306dd179e13e8d82815302a423c85170596382c38487fb167d02a61f98e0b08f20b2c3fd85171d5a0b2c23c87fb0a2e1c8470585f50c3a23a461f857f028e06244268be110922e4c2ae80a9096e12ec23383ff088e113459f841b083a2a3458886370bce0c3449889210d1d382e1fb822107ea0db423c851705961fec3908c4b076a09ea64bc0ed192d380e1428a549bc30a146234dd1850a37426b7c0e71bc10b2e23c85171ade1c8411083b706da0fd452a83f3059537e635f8c41064a0be47584de5850237426efc277189536f602d800e9adf11e46b787f49b3f0a046234d3d8ce627ca68dc6db167d32a65b28ca582e2329261fce870e4311e42de46698352070c67b451b8a8e0e64575451380462bba23ccc3f044219a43f684790a360ddc59f8a8d076e2fca23ccc3f0cd21fb411085130e420da4384847914ce1dc4570c7a30fc129867028c1892e3026c4f944798b861e8c5308b470ea634f423c87358ede18d2390c3f30e4230fc33487ed13dd1c8661f86690fda2b84289c2211d3e19a461f87ed0a261c84110873512e232a4658c3b914f132a62b88dcb193e03bc071806d1aed29e62fd821d1bbd1cd63348c3f0fda) (q (ReplayFast.packedGroup 6 0x18ba54ec87d1539289611b8a25047536b60a1818888732bec5a0885515da11ac074849b080210e40df84d3017608e266cc50f18c131662ef85db0a1e05940d74b0987261f0a512c39112f9288e2f7826e93b322ac19047658b6628a23b0c7610e51074e2f7826c8293159420d8765106d041e17083b7075e289408381d30106019c2c1820b0102273c1ce8148939f160c29187fb0c4e22262c786248293020c03385830416073401781b3010229d4038807b139e27642868c59029216e43648a231d9a1cba0a4c97d0b062c240e7846b029230742e9825f111217b448686e909ad31662c185ef03b60e2c1df88c1145a03a42358b99183b1fe476a4b998b721b24397849f16c324144c049d9939e160c0d489d90b721b243978ab910fe288c2f786250a7a1fca511c97d046927663fc85bf1839273e28c81a90a7a3aea456c5bd1cb114f61fb83f502c5074e0418081020e019c1db858314ea289410581c5038601ec03883af0b82189c29e82e105b6074c06f811d02363be436687619b5a25e2313c5230ff6189a0e9c58303a6170428c8e390c3d074e0e981dd8d9a1b2436b41d38b061cbc4bc88ab03a62bf40ee800f01622c22236c5ed0c41074e366832901d628b446083bf07160f941d587f915a1041e51283af05c20b6c040807100f6020c033846d139e074c10e8107115a29940ed81d916c609345338afd0b4a3bdc4f4897911562a8c19483210f7e03ac3b048ad810601ec038821d0102070c29e82d7903627ea083c067010601ec03883af144a074c5b0846d043a273c17080810b8a0474083824d038a070c16b476187921e4229ec1db03b214f216bc21d0ec218344318cb505ae16a453c476192822ae43968ef50dd20c0e0ed8dd285af2b042998aed0162003c62c8e210bf5074e4e7846d075e0edc17082d705b60204038807b0106019c4ec85af0b561d840e9811f1e1a2d34376872d130626044138aab10c634243a08ba70606052c1a548638abe175430541d383a636cc43183c1118222ec053891b119a06fc2af823110fe21f455c893d0e5a182c3ea83fc90c7039c51683c11181074e5cc8999118222b406f80e7169a2bb40038863158221040e9855f0baa106c30589411276243441b83ed07e2054c26c865f0ed122b618f8a23115a22ac1188be112f22bac0df872d0e5e3b242af885510b61a5466c88db081211125ccc0a7145a06fc0738a2304611d862d585af045a1d845cc831f115a22ac5f089790e5a1cbc76483c30d2a23045a088dd12360b0c204855f1dc92e6608f8f0d169a1bb43968983104e0d2c1e18a2781762462511c87f115e0c7c08f8e0f1e1927662368a25075e01c403d808300ce288c43e893d0c1a15742af8569173208241058ac1038e07644ec8aec944701ec03883af1446273c2368a2505c20b6c040808300ce289c77f4f0d86ce28e277fc20d1e1a08ec0d9820b14ca15740ec860d127a0f0c4608919014e02c4061800f1e12045c5a68eff06ce3c1a786c0b51d9d289e3b08a2701ce3b3e51683c31181289e11d831f03663b3c4584a23939e0ebc1db82e100e201ec5118a27046e08d4073804b145a07bc306894115722dec39786cb0fd5289e43f887d157224f4396872f0c121b6c3ea86cb0ba61fac3fe4a23939e11b451283af076e0b8416b808100e201ec04180671446289c1b34eff8dda33cc6c74a27944e383c11b8235009606cc105855d0c1a250455c872d0e5e0fd437687eb0d922d32707c87f15721cb439786950dda1b9c1f68b4d16821b141614a2781be042c08b8237001e21f40ec893d144e0822511ce0f02ba07640d3820901be157451182369c1f383c51688c11dfe31960858c649dff0fb451c4e0f8162003c08b8a39034e04d40b286ed0e5a25e44c1887d104e08dc05b834a9b5f0764131800f022e069a4e7c46d144a0ebc1db82d705b60204038807b0106019c77f8daf1c1e273a785c3dd0399383e10680a9075e3c2c306855d0412082c0ec82631d96069c1b7837501fe383a785c0a9076e24f443e8237046a03a40258a2d16f61fc24e7c067010601ec038808105b60b5c1db83af144a11b46d78eff0152273c1ba8cc30a1e3c1c1f688c1014e28b42358d8f01d23c2449e4d8f8c12363c3064f0990fa28fc11d849b080206fa783c163147227ec08581171b71273e05480ff139e2a6c304893d10fa22ac11b8761063d273e05480ff1c1e273a780c16504d9273e1b781630e1209b45af85d305ea18244e7831e9c1f36cc1f6831f116222045558e0e973315742af85690412246c0ed8b99118136ee15788149b5f3bfc10e8b611e0236bc2c9858f1b753c160ed8afc9b7708741fa83ed1ba609b43f8860d1182076c09a835f128e28b436d882706960be457e4daf843a3c040548f031b761b546d98daf064136ee1ba811b049a36ec0d34f0387ea29e2780c36f02c628e45b181d913f53bfe05485af0b5a087401385a5049a070c533881b1de3076c4fd4e7796c6045462c4db385ee39da2acc7530f9511b62368067010601ec03883af144a020417083b70ab22d847788db3015216b42d3802701522d8477f85dd0c16250448683f307de0dbc46081a7145a246c09a846b0836134a77fc50f0e4206c2778c5a513022aac30585d90bba3bc42d38efd92363bee1f788c09de3047452b8503096d) (ReplayFast.packedGroup 6 0x2c0508177047a0dcc179423d847a002c05085070066359211ec2cd0a0e1bf41b48373047a103c1148ddd167d08f611e80a9059a141c37e837501ea1d640bb800b014216bc4e9417782ee10ac166850700620abc37e82290c6a0da4195847f07ea1eb435a423d82ee0b3400580090a0e2fec37e8373047a02840e1824904522cfc77984ad066e00ea256c2730386002c05084510415092620782af007508f6166850700122fec37e8369095a0fcc2c582490dae08f41ea87b2895b0b34283800917f612b437ec00b0e7a1c2c11486fd1b7512b639984ac8f6705dc2838b3f1d9a1bf427284eb0f66168a2c5c177059a141c79e84ef095b1cf41da8372859b002c7a5802b0a0e0b3463684ad02ee10ac7ae858b16da11922c5c50702ee0b340158c6d0eb212b47ab827308a2162a7abc02b0a0e0b3463684ad02ee3d5c7aec4ef02ea2e8c59f4f5780560b3479ec5f91bcd162e1da8f3d167e08a415686530b161d4a79ec58b0fed35561fa8ecc98db002404c827516c605940d444ad895a1d6405486d50b5a004407b8d551e7a31b42b68563109622ac51f84a1093e2b0446d88f7080e18ac14b8f4988e203141914f3d9aaa157405480f70eb21b542d682cd02ee10ac005850701423cf26aac4ad015203dc3ac86d50b5a0b340bb842b0016141c61c80a11aaa3cf623285f91ebd355605485ad01ee30e46aa4d6588ca35561db8584987b2b0446d8406987330e463644ad8eb2002c28384bd095a11942ae8d5504520ab41798c3d06ed355600584bd0a0e12b4232855d0eb200ac0048d5516c630f439e4d55801612f428384ad08ca15743ac82cd005612ac71c8c3d815203dc36a85ad06da183449e8947115622d4390c3250686061a256c0a90daa1d642d682cd005605dc2158507006617e425580f71ebd12ae13a8377032d0b361fb875902ee10ac008800b0a0e02a416680a1095603dc76687f10fda16b436a84ad117e183449e8947115628fc55188b5064a127c3df81870d4a30f2256c5f71ebd12ae01582cd001600242838b631aaa3cf41bb42cd9d9a0ee43f8402b8eb205dc283802b01320b3425682890e4212aa4f1c91b135d12b628389e314fe12b459f49e38056278c1664b979aca310410b49e382ca0264005850707ea0dbc0d58031076a278a5b6c507081e08a431a8a5d8bf211fc27b44ad8eb20b34015809902ee10ac2838a7f0fe2350c2c58b9708c90b36015809902ee10ac0048507095a0dbc1bb82cd14ba2a54019803113ea3b0252ec02b0e4212b6283802b013205dc00581c9095a06ac01889e31de628dc1f9870a895b13bc39e44ab835e06c427780311ead07260b28a5c80571d640e480a90daa002c01580a1025e03fc2d781770856141c2568451006e3d7c2fc828b041507262838eb9167e1cf43fb84ab0fd900ae7a4800b015204bc3ac80ff0b5e141c5b682290dfa103c01584bd055a0722015c40f00fa31b44a88ad50ea62504329860d005615746074b6d96da2cfa7a4c5071eba17e40bb842b01521d642d780ff0daa3d7c005812f0a0e3d24256c4ad13a53d7e28380a907fe103c25082290c6a241c23f88b51a6213da4e9c465007615740d989d2895b0a4401c8329095a11927aec3b9076a0fcc1b683f716053d6e2e0861c9eb309dc7aac5c10c3d3826050858108c91d6675c8e088393194c01d875903913d362df861c9c133d34283800b1c12028423280371eaa09ec1054da99b5211c27aacb3f07ee1fd27a9c5c1043a3d127a6c5811c13141c42b8b3e82ef141c00581770452103c70445598fee15620bbc507001605dc704cf4b08bd05de2838f5509e205dc5cbc40f08fe18d248bc0f70dad0a361b6873c82ef141c7a187031e9a117c1ff8037006638247a98c0102ee16141468f5509e10a3609a870308ce16442cf8917049a2cfc3f8828d07ea05d248bc0a90b5e03d424d8b97120d05de7a985071e9a117c0548f430e063824019803707fe15742c581770bf213c423385910b3e245c7a7c2730499245e2d780f5122d05de28387031e9a117c6008f530072002c0048177076e3d3a7abca371de60bca7a9cf531eab17e41fb85f69ea7141c38184f91ea3059c1f981649c13141c7a18e090afd3d3e1b68d189e9b002c7a5c09d1e930ed425e4f478f9a2cfa7a2c27704993d0e231802d08b53d063f68ecc9e7f141c65c4f3d9de63b3279dc00916c6070c13f824c9e73061c0c480e500d62bb2759cb631d652be61b78af8815f06ac0d680af04fd35160d58d4503593cde0388c949e6b10b46004669814610b41058b630cd13cce48d89af0f3d3cc61778a2f0e9d3cbe06f80ff1d653cb64608e47145a03f41944cd986ea3362779c3b71de53cae0728a2c9e5301d4078818a9e4f2cbc1784f258a7608ea675c13d19d515f6416857c9e4704f4790c06b17613c7e560831f1e3b22941834f1b880a113278cc06d03053c5e1d081cc9e2702a4789846508c2141c78ac67300ca10d2789c0390ca2105a788c3a90e3d3c3e5c984d8840b03141024eff8bba182277cca7f0e753bd639d8ee585e60a9c5464ed5842208da766ca7f0a0e2cfa72cc70b1c73141c39e4e0f968a2d7a6dec20b041203240178dbc899b13342254db5835e06b40468b6299a7334c5b1808d02c206ba4f0c8390f7e36d43e146cf93c208ea35ec6cf0d7a)))) (q (q (ReplayFast.packedGroup 6 0x27e433c868b0d0201b43a0862f0d260cdc31a82a705e60fcc1b2433799da0bc419b89f299db0fcc4ff49f9809a0af407a83f7044314443f985bd044125a633b867f0d32371c23742bd81be03d4079804d01c203b415e4949900e20c404342bd857a275c576803d0a2217962de85e48f5f1ebc35a489b854e18d22f2c4bb096e103423d800e884717945f442bd877202a43438d910b9233bc7ba88f113061cb439786db19da1a544b4803d027a0624426831b13ae226c47189490db2190c32284490832107c21184ff194227e415e800f054a3dba4b4c6950152201c57689690db2190c68b856f0aca2b027bac8b503123dce67589d69ee3269c25d4ced8b9202a45938cec9edf0d947b6c3dd07ae35641c54d9187e60fdc7b683b706ca3644054868707e60edc1b283f71eda275c6758aed031200f457b89810e5e1b0c35b833d05860f341858b450caa0f9c391800f0c6a0e74208803a9edb0edc7b5c2a705460a943ba800f0b7a269c68ec47b09711dd65278a6d06ca01745a283090c6a0e2c3ba8d1c9ed31cb439786c31a153d9e2db891a9ecb22044dc87bc9ec70a9c3af4f61936e2ae43954f21914a2d02733c6b70e5538a620684b296d32ddc4db4b338b7a2ba24f3c40d013a11724cfcbe11313112422585370811153e2c183f98b7a188212bc189045b2c1439741eb8dda1caa026c3f3045a01341fb8b9e809b0fdc116804d01e60fe41b280df07ae0f741c58b2f04ae293c153833d0616153c71481ea845b03cc1fc83dd01e601341fc836507ae095c536838b026a2cbc1ad830b0a9e0bc20f5c28b04ae06245d88ad9109208b42ae8b3304be073c0f582088a9f019c3918b6909790fe607a80a907f21b0c12b85b10c12250455c893d15461cbc31d87c287f303d405482570b6218244a08ab9127a2a8c2a783f913121cac37586e10dce0b0c4d6879f0f7d262606f80f501c203cc07680a904ae153c0a185b10c12251c45a81891cce279c3768d0b145a3aac27e899f14ae26224f3c0a90d6e399c2d88609128224344a38cf513ce2fc431784d90cf2295c7a58ea587f617da733c0a90b6218244a08ab9121a251c36d8cf50e561adc5f884d913ce18bc33c8a5709fa0fec6d6c4b51a8f102c38649e791521d0402189e697e3196c02288228a9f03d412b85b10c1225044868947116a013407980df06ca153c1fb8bf1149e1c641538d91166d2fc61b28bf106ca0b044ff8d471bda0f9a6a3c36513fe2cbc1c3830907a229b46a3833d026a135c15384671d49368635b8e6698ff0d94176454f81ea095c07680e101be0fdc2d88609127a2a8c1f7854f0b62182449e8aa31a6e1b6c4a0890d128e22d46758aed05860624330806d18fd34de34a8d3698ff23dc23784d318fd153e4d68b4107262c243de86950f3d013612b80ed01c2153c0264c7f89fa31fa150c2e3071e0a825d9c6830d861cba2a7c5b107de0ebc4608b41145a33ac790404d809a03b4070854f145a26661f7896f875e23022a7c14504ae01ac59b8c9f176221241168b3304be0fbc2a783af1b9901361fb80f501be33a407a80a904ae03b407980e10d1602044cc896f027a06245d88ad91092213457b85ab045a157c5998be11302097c560872f009a252434a8f610db125be05480810d162664403880f0e8225a44b78429128e250445a8ab91b5a1cbc34a8bb30db110a630586090abe3422212c4250abe182c4a08ab911da368439744259a1210a43048941157223b42124f618c8611224cbc9970e213d7e3b88eeb87ae0e2a5f9c7eb17e52e7e0a281430e312b963a9878a93cf209c1fc834b0d360c12314c629084d26663968cf3130615a42af88b5158233ac0c442578c8e095a4cbc4fd081626d24a5c40b096a11dc4a5464787e631b212bc0f501c203b406f8f5d04ae18047af44258892190c397425781be03d47ae85d901da038412b806d0e8234247af425781be03d47ae80a901da038412b84250c8e177c2e980f30b621fac1ee8a3d06be1dc43d2838a8c8f17642ee860d15b6250409e8ab9000e238421486610cf21cb2212c5df0bb202a434384250b563d846408adb1a2e250449f8ceb0a862ae44ce8997173d10960548ac119d606244268be1133a345c05486871582246c46d8aed13321024212864713cd095e06f80f501da3d742ec8ae50b563d8422385450c1a2b6c49e82571dd53d865f0893f0c192b9656088db19d62b927afc5d91ebe18342b48ac1123633ac576806d0312212c1f7825910fa23041c882349ebf24f44a3887d116a0fbc12e8259031208d403683910f213d762ee85d314ae3d2a7abc45309693d2e27e8f3d933e13da73cc6e90bca136272bc54500462baa6eec6c71cf136ee13d8d658bea18825a3c7eb168d27161c489c49a77107469d4cf399e6182a4dfc1190a2a26fa636c5df0bba1c625b6c2731bcd2cf627b84f90906395a4e9c5950b421562256c58b095925ae3cf8b3d172d12b60bb8ef3194a141c3858e4302ee10b4007870b1de6141c2568ef30bf11ece139840e8f5b16b436a84a08393028c0e4475996c62572399c00f01421bf621684628b170edc1fa823c895b1204610423d8a0e29fc11e447f82e225aa207c16b16310cae63886d6859b0a042f58f548493080413d8624847b1fc459f4177859a05dc1da800b097a0dcc6ab4177859a) (q (ReplayFast.packedGroup 6 0x13a6542885915a2118c60187710ede27cc03282d089bb1374274864d040201fc13d806d00ee019c70b821d0f6216fc7e882270b420e2c0ed8209160e3f2c30c86eb06bd1ec603f864d09ba385c10687b109fe1b2407a85b9046e21fc4818ab90942110439747b180fe193427484dd1c2e080413d87b10b7a295c31185f309ee13c42c1817108661ffc2d0866f0fd11ec6106807f0d9203d42dc87b1046e160c43f868716ed385e100827b0a16385c40247b184f6165430f44dd8f6201fc13d806709ba082a3d8c64d1f9a13a4100807f04f602040338583129e076c1c5826d194a0fd43d887e91f5e19c417889f306fa0a927e6c4e90402142c03f827b0c9a0fd43fa86231dd3164c1f04cc980ce082a26ec20100fe09ec03384dd1956070c0ec8fd3001d137603f864d040209ec036807709ba3ba42df8fd10d0e2c1c27f80f51f9a18843f786eb19913f3603f827b04021852583c6230fde1bac7e544dd80fe080413d84dd0c2b07e44a744dd80ce01fc274864d040209ec040820903b607641c581cd006a137430f859109e234f421944dd840213fc28580f504da04d426e86150b26185c1af86eb160e2f9230ac3d10b4513a6033807f1f9e3f3436d864d040209ec036807709d2083411385950b3e0e2c0ed8a65041206cc0e68583001200dc0178fd50c2a16e407a8fd70a161a1c664c72d1992260a7ebcb65026a08d462b81868c2b13fc25944e980fe080413d894f00ce01fc7e7827b09d2082c30a81cc8ec313fc4564615810201fc13d8067041600d40ec81db0c9a185416889f28c2b19b44f944e980ce01fc0ec8fd503b602047e78fcd0c9a08042c184e90b7a164430a80f516ca32947eb82d10ec208a47ecc2ad13e51d8636d808100ce1d827ebc0f50db60204033866d0e061d864f986870d920a443b082a49fab19ac21944e980fe076c1c5807f04f608042744fd382d609b27e7c20104f6170410e8cab03b613a41c54cab94ca248413481c3195513a61e885a309d209b27e6c07f040209ec2df8fcd03b63f447e78a669fa323a43fc86209f9f01fc13d82011dd216fc36d864d00da01dc7e54fcd80fe09ec10080671dd216fc36d864d00da01dc53282090b063f346528fcb03853f3603f806704f608242c182011dd216fc36d864d00da01dc134821d1f971a1c39689831f9613fc07a8cc89f97188c1fa87ee8c9b080403f827b02ea19347e4c26f04da076c7e3c2270715193603f827b00ce19341ce8a648c9b01fc0408175040209ec03381d91f923f342c18fcb001e0aa47e384fb0db61c2c343864d12f21cb2326c20102ea01fc033808104f607647e48fcd1f96003c1548b6d1f8e2d9427f84fb0e1609b42d086190c2a1c440fc8a3f1b7203d409786cd00760ffc32684a10b721f2a7e5c07f04f608040ba8fca9f9b05d40e38fcb844a09b27e4c07f02ea080413d859f04d936e61b282f2838f082c10481c71b713f1e21989ff13e5365e137826d03b6365a7e2ce8b01de2bb2745c187031600fc7454d9b8ae2366c3ea860a9b371b8c36e89411572366c7de82c29f8717e45b64fc18dc63e7a7dfc6e30e593ef6363867f0e5d3eee63784f7085a2ebc7144fb9827a01a40c14fb7830e062c0398cea9c5313f40b684e71c52003a7dac68700fe08b27d9c6a106493ec611b8a47948e0ca27ccc6cb10962bdc55189811f321cba7d7c5f713f13e862d58fa09f5b0c1c7d5c8a90c5d3926724860a9f5300c4259431d94c60c72095c009001a04aa7d3c5b10c113e963b88a9e9f4717c4312485d853e21740df4fa199ca2b0448d8f9d0d8e342c1618f9f8cee1cb27cec72f0e5619fc6854f9b8ac217643054f998b62283c3be87c287430e1463e83a09f2f019c5d08c289f2b019c495868704590e8617983a11bad3e4e49582f2845b08b40c54f918dba28c27c7c0f100ea06127c6cb050e550b362c0850505993e2e2a184069f1314ec1194f878a163dfa7c2c5b5037208ca7c1c4030da612727c0c29105d93dfe1408c488d1f24544af868e94b7296c7bec01512913dee2dc86d50f7d3de62dc823a9eef150c29b87849bcb17046f24f6b8d0628c275fc1b91d7d3876375872c9bdb24544af869096c31cac5b084a09b8f26043954a43904e24424fcc7770fd11eae02686d68f4f2284171443188621e9c31a44318f56285a19bcd2107150af634d8822809b0af407a804d01e6037c19b89f907ee02a46f6843114860fcc1ee836507ae0e2c5978f6b05d9290e1ee814516aa2bdc4c0872d0db63d7c6e344319bda051405483f308622d5470e8af70dbe290a218c4311eeb293c38a8675854e345a218c3651ed6345c3b789ff0cea10c41754f6f867a0c241f34ea385462df468b4e1d828a2d5457b89811c031cb43728b329bdb13fc3f985f11d760a1c2c18e1c9b8f1fcc1ee8ea30fc12cce5d9895387de0b0c1d78b40884717c470e4337857a03d402680df066e254c5998b3710922e4c2de857f0a2202a425b8467084633b63f98d2a88471ba4211495387e603d4079895319da02a4340868b0cf2037c68b82a70c6a1a4c6c8c2c307de0ec45a04d1786ca0cf418482ed165e0b046f6838a92a703d4054868b01e60fcc1b289ff05da0a941fb871512a533b607a80a90d16013407980df07ee0fcc7b583651c020bca19bc0f5015203b407980e100ce) (ReplayFast.packedGroup 6 0x19bc219500f99ee020c2818d930a06295c7284cd582b602a404c868b12822ae439785030d960ed454b8cd51529369e6d3860a93bf17c46c949578a06255c4ef50058dc21adc3934ccf8dc61b7424b44ed8be231b20adc50309da403c562810d02b6333c1b583f32009403e27680830a063fbc1f981651d0940161fa85fc9fff225414f83209fe70a7c1944fef82ce0dac0d74e7393623aba737c79f0f7531b63f785c90c45255e2818083023233dc60d44ed92ae09f41fb84ec913f1a0480244ed92ae13b40c6850313bd19ce219867305d513b64ab85f1010613b20adc0830a06056c44f49579cde31b4041850312ae0a240b2847292c31b2c7f7495792ae0fcc13a49579cde31b428189610512047446c8957158925861b580830a06350c2fe847712c22b1468088d89cdf020c2818a9104f20fcc46c836b19fe340267ecce50b562b0448d8ce70e5a1cbc3638d0a99ab0fcc4b64c6d9756020c2818c6d19aa13dc27c8477158a0fd446c836b06c201946804cd587ea059a636c53d013215cc041850318da0fd446c836b19fa3402636c0990ba6182c4a088ed0106140c033819b158a11dc27a8419088e0ffc2c784b297570fdc13c4b819c16182a5bfc11f1ffd1c4e1fb87128107020c38b83f50e252dbe1fb871892db059c1b381aa8c8f2fcc38644158ea61c3202cc05300b22d92041c4150106295c36d80990a0602a4323808b00a601643458cdd16ca15cc2e98cf28c8f10540418a570db6026428180a91a023f5425b85a50b7a163c2b98b650c1a33dc4a080971572314a20ac08314ae02642818095152e022467b810d1faa335425b40838c8e020c20a896d134f0fdc2fc496d8c8e140c52b81191a0233dc041841516ca018c1fb8279150d1c76673872c882b046467b8d0114ae140c38c85f716ca018c1f9827904dd020e323811919ee3404281808319ba17ac03184150e320fcc5b744158c8e020c281809914ae04642de8d0119ee337403280a90962269c20a86330e3a0ed45ac40838c8e046467b811f1a02295c36d80990a0602a42b9900b010617e45b2841900ca25b45c084b107fe269c412868b16b30dac17548258e5a2094222496d9a02046467b8a570a0617e45b280630db6047c04c80a90ae6047480580df16b216c4365896c96b3047408f87a30b4609bc1138bab07c5020e36d8647023e02642b98d01023233dc8058a570a062d645c085f716ca1064032808292db2dfc343896c810712c41ff89a70ae602a44f9808318a6111c412c82513012e0605486db0e3a402c3198e7296b302640548a570db6140c6368cf320161a2c258836b058239ba323cf510c8d2d361b88d568c8f140c0d580990152295c25b85bd0b4a1b6c5c08b4d16b21b6c3238ff2970302640548573170202642b985030356295c1b884b7201702a42d285c30c1a139e3658b788133140c2738a57013210b421584ef1a0212dc35784b4a0130b441d382708d5f1654206840b001e18d435780dc8cd71a943cf40998a06026467b866a81330264639466b94ae139c2818b650bf217dc33580a508be102c1fd87108cd7295c2818b650bf217ac273866b01524024680811f023a023422f840b20161c42273ca57201e139c28184f5085a340425b500f8b1e139c276c5031b25139e2818cf701320464206845f09da139c7a5500b85120dec0d7466b8cd62ba452b900b0146140c680842d18022d942fc845f081640361f9871088bb12d4272845c8cd7402c2818a570b1e165427b8b65085a340425a840d0816003c388866b01b9402e051850319ee103422f8cf7081a046428184e7096940262818a5719aa2ba2335c4b5081602a47a58b650e1a1abc335871c9def29946eb83a705d534762ee8095152e33dc1f98367061631b45af44a38ba6177438687de815f02bc54b81091522025425186d70d920fcc50583db0566194468e44a387ee1b2c36687eb1c0a3f2c3a983f3048b1f140eeca4f0fc102be04480951dee028c54b8109152202bc1f989910212077418584a3048a037277bccf70bba04d46a78ef7143702540e1827f1e760834532820b039e157450d825e92ab04744aa500798fa3402802c67914613a4e544842d1d25400e1b590019522069a7ffc37103553ade45b820915a20eac38f86311d6d3ff634986349ff71cac3968bb30d6e19ec3174ff99b5614cc2b486029fef2de454c4ff58a2a3fce3458cf49fe32a140e64fef8b622aea7f6c3a705e136361d6836106b21dcc357871a95431cac5508fa698a71a2c39647938652314c25043378f260cda5b3c2dd071e36322a2c0ff0a8a08ec43f8903115e2ae4250849f06520c94395872f0c961a9c1c783c116cd151607f8545120e28fc44188b312f23b5419483250e561cbc1ca86a10c7e2d9e32b8b668a8b03fc250849f0a8a008c1f78391174e392c1da8feb065222ac4bc872b0e5e1a7c31e86570c5d3fae01183950c9636327f4c7091fcf0db46044fe592761822378c4690de2135a7f1c3450686135a565cacb15113f8621a805f00c609c27efc93d1c3218327eec3dd1dd530ae3538c2a9fb722f417f8afa9faf339c5a04fd18616044c19e4c9b99360d6a7e7c2830a323aea7e6c5730fd13f2e2e187a319813ebe41288b09c2f1bb420d85d509b12c1e07183228fd31cbc550860a8f631bb4326cb790c15))) (q (q (ReplayFast.packedGroup 6 0x1f0c3aa83f30e8a1e2c5af83590ee22f5a556c7f30b062ab456842d385a60cf2556c5830ee23c2c5564c538b062bf41fb87f31a411d561f9830a81b3045c54b810b01b209fc749875507e602b2565c5c1049902b613f8a97012a206c10c8f0501591d5606c827f022e2a5c04a8755103608645658f05175717e41344acb81b2045c54b87550432025440d827f1d36045c0518b4d01b209fc54b810b1d261bb462989811556036408b8a970eaa086404a881b04fe042c74986090b4a09940fb8a088eab036413f901a8343028c36485ad1a3a2b2a06cc11701462d343458a9701b20a1413c8191175606843aa830b1f46408c4ab8981155634747d34fa38fd617443a98a4f16bd3a1681190208eab3a1406c41938b5e361206cc11701462d3454b810b01123a4c7d190110326406c81280d90ea935ae6848d8e8eab0fd43f585d10eaa0e2c0ed8225141103662d883f51ad617f413680d915923f545b25025822e2a5c0858e932036160c1fa901d8fe617d431243378fd60cda80dc117152e042c1f98e92a023042c74983f319853e8e08b8a97077e042c74980a3169a0ebc5d38fa307ae10de21b80989f47045c54b810b1d2602541f9881b07e6088c1fa8fa2a00b1a2c8028bb318a61b9c1614fa38bea09b2749c367192120264048bd716bd38063f98fa299c71b245444a8186ce0a146b68a81035d2cce2848a94902b1ae467147cf89462ecc397872b0f7e19ec3e7879f0deb0b0c4d644a38d6e34dc3954117969a1bd408b881520220fdc25187eb0b623a4c80e895713022aac3068fa707de0ebc29c8e0092af2ccc81089570e5d2cce33d8b329d271bd408b9011102a2d341fb84a30fd61adc811868b20361cac36f86e10a123a4c632896ca0371adc2d8897913022a8c55587c30f7e406c30650238d6e16c455d872f12f226045518aab0f861efc80dcfa70a721e6c1d78e018bb22072251c81520221bd408b8b4d07ee128c700902315a221643b7901aa047335480e50218b6217747d38cf512821b9455c8b32a03b16c480e86c9010617747d3894115722ccc80fc67b203140763e189b715722ccc33d872ea0371d142d886930d6e18d43e1864f0eae26ec4dc888315560fcc1b38f6f01be08dc12c8fa69c0316c42ae85851c021a2c35b8aba9c0316c42ae85850d16183455d89410d922ae47008082a0331b9439644a3822e404440a8b4d07ee17443a987a3202e15742c287870d16128c67986db0fc1405e1eb83368ba33f2c3c687710f4617443e55011822e3e961ba8b4d1de6286650c873a939f1c24382871e902b0a144e782850b06045c40a83f70fe62fd62f6862492af1b2404141e3870a078a40ac11707ee20523b5c41b0ed520565a686f5022e0a142c1820b14ea147c345851903661fcc40a85b90d921cbc4bc887d154608ec11a87c301f61d141d7878b12fa1dc401e81e2902b0a142c185ed1839045e08b858314ea07646328f0d07ea045c2c18279169a1fcc2fa86210c4a16942df85bd0a46147c3648a8912f22a8c3e1874510a5045e13c86f5022e206c40a8bf503b2076c007838b04462c3437a8279022e20545fa81d9001e042c1fa8f0c902b09e440a839d0415205608b881b04f21bd45a6855d0b0a0e7453281d9001e042c78681a706ea02641ee411784f21bd45a6800b022e3c3440a8fa502ca255c80883f5202b17f47e450119e1a09e40e383dd0aba0262807c38b079e09b27d2c6f5201e045c40a8f0d001609e45a683f51f4a35ac2c2820b0412071c01b81db0716089c58681991d81403e13c8117034e059440a8f0d00161bd45a683f51f4a35ac2c2820b0412071c01a81db07160f3419e4d6b8dda314c4c08aab1b1e35aa7d2c5b10b5e3bf61eb83dd0fd63f2c1c587c51de317ec7d24815822e3c341ba83f500163bc440a863316393bc61578b1c92af14244ab4d93847608d405a821681331a2c2d8860d157625043648ab90132286e3768c528deb09fc37a83671436070c53283f31e09286e37a836714362bf41f9827f1a9f08747784a1b8dea364c1b346f584fe046c0d38d4f04fe046c0d881a7026a2d340e1820b14ca15742c185850dae2bf40ed83ab0dea1a2c50d80830b5a1b2455d4a1b8a4a17742e28a1a8deb070c13f811b1de60fdc37a4d4f9a9e206a6ecc7fb0a462c5a5a6ca9106e237645a64cd58e8a21625a6c371152233545a681a71d0b0fcc13c4b4d969a33546c9c3f310352d365488b4c99ab2a441b88d5706e22a4466a8bab18f61de4007810b06162d7c52782a706793356548837119aa069c67bcd570ef133561b8810b022e31f400748eb8d8a23aa2e8c3dd0ba20e2a623c5bf188d140e2fb87eb090a1e8c04185f70fca1dc43f586cd06be299c38c85af01fe056c7ef81650a0622ac51f8cd504760ca462084a1076a3faa3f2c7530e6b1c343f58a3d0fca1cd266ac0ff0b5e140c11b820d02b609e4136450390fa3f7a0adc6cd0b5e151208cc1b70475020e0ad83f70bee02642818083023233dc6c9415b8132046467b80830a063a1204cc15b0a06403c04c83b512af025454a49558b52246a04cd01112ae056c807800b01320ebc4aa85b119aa405477685691df940568088957201e002c2d88cd50c1940460ad83b701320fdc80780090106140c3f59010a0271d547e550118bee295c3d184f10fbe) (ReplayFast.packedGroup 6 0x5a411281d2a05b23bc4c141c78412071c816503794ae17e427e84f69083001c3a08a2d108218bc68586e502a93c662d88a0f157632344a389410d861adc07080ed116a2ae44768bbb0e5a3c6422550358aa22b02819ceaf053d3e961c281db129e09bc1128ebf02f63e945324f198cc2208a719c0e11c6538ee3a487c2982f17bc61a405380a640ba383cc170e0d014e0298e3a8a2704fc78c439990fa28fc551823b0942358c3e183990a2540c65328241195540be1058209038a40b60ed838aa057160c7405029842e08e2813c5510f1140965d38ff8a0472a4417980af14c94086351879ca0371d443c250118e0e08240d98067201708ec62b818a9fef17ec54f4ff58b4216644a74e198dd61cac4bc8983130228fc45a8aab0942062c0c3860d0c12006429b85d71c312e162d786cd17093fc60a381849f7716fc3114fa5801207327d1c3cf03a53e662d285b91f313e762de8f998a32187a7c7c81b001e088c1364f3985f61e7a647c3250642037c64747cf8f9e3e9a550c5db0dd22a82797c1c312613c7e7f8820a9e2f15741054f0b85622d024d4c9a90f853c1e56a8af7128226043068f9d1dbb158476cc56b12352cfe56a89411f3113ae2758b3e85b303d43648edc857b16c47d38cf51762251c4a0867b0d0601ac03a82d9116a209c55c818706961cac07082bc8dab1b247fb44e188ca138423046cb8daa1b2c0544ebf80a605ea6d4c49f1b522e5a75ec29f111e23d2491c579159e248a74aced51d7e08ea742c5050c3939963608469093d39564258b9c901b20342f1891a86570cac0544e2b86ea1cdc6034e2981ca28a2713cb750bc317841b940ad875e02b270cc2b1158137662e08dba9707142c1244a198b823a024eec2ed05e60ea45c140ad815a0fd44d0c373013202a45df873b163a29fc15382ed1f2627742938582815b0da450c83af071a365c44582a7015a0da41d885ef1a6a09ec1768e7113422876597838a855f0abc1aac2771bcd0abe1aa816f02d22fec00782af067902b61d78369015a02a465c8d9711161c2438582a70bb6149c7c982ed071a2cbc1a9838b067a0f5c6028dd9143a2a626f0c36917f20bac18584bc9bb30d4c160833d01be04645fd40ad86d202b439d836911160a9c4c38ac505e504ce1158f1e825f04bc00581328d5f1abc27b4dd19d7a17226dec4fd1f7536be80585bc9b3f09cc60844e384e6138a565c2811595365e1b4873a9b133e3c79c4d4184f236ba67dc2791e0d269602989a48d571fac67d44df89be1aaa69fc05f1c510cbe19783329a6b0034713475d8a221d72308c2810c2134761398e948ba309cc2e84d1586ee376266ec2731b2d336e07b8f2e922f03d448b45e18b160da20a4c5e10291129613a84a499ab13fc6cf4cd38bb639525e4c147179133162888e6498a7019c68a476d87ee1db2612c5711a7d306e27f8cc49647013459144ed89fe13b25b3c63f16cd2f5e0ba8fc2969b13fc60d4aad8e7e36f250bc50919a5072628481c88bcf14642f349998a3e3742404c50d1bc11d5e38c8d4088ff13fc66d430f8a0e11fa0fdc4ff19b906861b58d34822f14546c440af806a3c5a056c3b5013302647d2811701320dd454b810b012a2d3413c881b015a3a2405781db03f63474187831107162b4442c87570c6a0fd43b740af844a27ea056c09906ea045c04a881b04f22a5c0448b4d06162d7c1ac8ed917ad026605682b3022e03640d280a3169a1a2c04c81a11d0a177405787e90abe1d562b481a3923626620d0c0d9022e028c05680990a4a0acc0d18b4d094a16c40ca81a5152e1d541d781a08eab1b6c376843786162d7a0d0c0a30a4a06540d181a50d162a5c044872d1fea26042e98aab04da363c06b88c107da335204cc099056602b408b80d9032a068c0518a97169a020c0d086c9151226045558979154621f42d688030bfa09b410682190c1a08d411b87bf075e0f142b480fb1c95068605682b3022e06845a64099822e2a5c21b875501311d4e397872d0d921bb40414099822e2a5c06c8437061e0c2c05682b3032a068c0518b4d0216138c1f38099073e3862271c5d115f910de5a6811701b202b4159819503460694051868b152e042c169843715fa138c05781a10e5e020c4c085dd155618244318e2a89c7076c10c84e28ba3076c10c89fa886f02b4159811701b206540d280a3152e042c0448b4d07ce0e241df8809075e2e9c21b42d387360cf2159c2b30ea602b408b80d9034a2d340ca81a3152e042c04a82d31a3a17440fd83f7044a138e06e859704d10ace3a9811701b206945a6819503462a5c0858089012a1fac1fb83dd067a0acc319863107ea2d7c2718cd48ea7045c54b830b0ea60fd43f54753822e2a5c06b830f01b206540d183dd07162ab43a9878b0ee20eac1fb89fa8ea72ab408b8a97061e0c443a98a170c692ab608b8a9701ae0c2c06c8195034607ec50440ad822e03640d181a5152e042c04a8b4d0b062ab40568c530ff2347418783dd0716076c6124d1d85a62162629c117155a03640ca81a3034a2d340448a9718a61fcc30983f5061633561378b5f06b2076c5eb4c5381b2146436481170b062ab405685b9169a028c5448979154633543e14aad81b214642c18117032a068c0d280a3169a2a5c044809518a60fdc3f98aad0b721b2454489791546)) (q (ReplayFast.packedGroup 6 0x1642b685630d9217fc51f8903136e25e437e872b0e5e1b9c31d8dec8dfb18043e146478aba15cc2ba83b5085a024c23083ff011a00f408080590ada158c19c8609127a28fc27a83f50a061b242ffc4a101e238a2281c3d7066d13d61b28c7a89e71dc457e42c98cf61b9c396408d8aba15cc284808d059112b62568e2689df0f747af445b8d8a3ac2164c57302020ed4164433982022ff402c42c998ca14241b880a51ea206aa080c55d0ae601642b685630202037c16486cd0672142422d8b630b5e056c0b284ef127a25e41da86090e5612042e986db0066230c27b44ef90fa22ac51f8d7f065212843258c3c88b715cc19c85090aba023604686fc867307cc02c82c90d9a040406f856d0ac630c481d845b067112a6114865105e5129e3fb824e820307cc02c85730aba0b2408083ff08b614241da8481814a119222dc6cd0ae615b42b18575186203dc81d884b15ee18f445589810e563a7c5678ac10cae258c46b82c30d22101c3508c9c8203016416486cd03e615b42b18101186203dc81d833990962bdc4558a3f130212743958e9f105e195c34f8a3111ea18fc7a4410185920ed402c85730ada158c2ba8509014a23641d8810113022aac19c83f50a050ce62d683f507e61e2430441018d9a1cac36d86eb0a0616b408089b712060fcc24c84671a850b260f980590ae615d42ae8339076a141c231845b07fe0b240528c3101ee212c51f87ad049d0b263fb84ad0d9616b40528c3101ee0b2219cc5730aea05dc216800f06721fc43fb84811cd601642d686cb0ae6141c2b68563094e1efc1d8819e894f26e455583f519a61822241c745186211ce61d87c2867315d42b985071c9a08f2127ce2d136503f607e8d4c82d702fc51440598ae6020c02c816b1c8203cc0f9833882d7093c2b9816b085610b404184fd0aba037c5d7833900ce2a142328ca5081612bc31a85f909be297219cc56303160ec40f8884b10fa08ec1188d0907862e9a127c55d0aea15cc054805902d6295c215842d010613f41278baf0672019c39f895907ee191c239433989fa2a14232800f08160334064900d0c6a30342cc84f6849f15cc02c8e4103e6020c054895919d105ae2b984fd0aba0ce422d816b09fa116c205900d09e213f4231808309ea093c7528ca0867315cc2ae831189fa116c7a18ca50bf22d940b5c4a709522ba202cc5730aba26d40b5840b09fa0494254842d08c61cfc02c84f5201a17e20b5c573136a102c04184fd0aba2ba42d283110c6a10ac2318c53076a12f40b587131eba328419c8bb082d705ac2794311936a15cc57484a7081a120c216800f0622164c2ca8c0d09de0372241c9b50b4a15cc205808309fa15742318067076a12f424185d30bf22ec40a187111941120e206840b09fa31bc2ff84830e1a0fec65249b58ae613f42ae845b085a04944da44e789ce3e9a83cc00d02ae29ea566c5af159940ee07b903aa0ef134426c80bf08dd41d637485db19e941ce05c846e941b16bc07a8a0ca0e31b9436f8a309ed719ec7b5506f81da062a0c8c5150ef2064454248238bbe16b454c8f230daa2ec44a389410dc61b744114d138d861adc24b424f849e344c27e845a904704dc45a8ab91e522ecc4114e9780ae3a5a78ac2f11e2a1182836c113096913ce2fc84f28c9f0ea43c74633930622d40c5818901de348a241c6330e2205b424184fa87470e8c327875ea0d73ad407180ef20cb0ac4815caed00d2062240fc72b103e25e275ac18b030e01cc1584e898bb62a624d9c50713652afe0a0818490a701b475a42c787663a2c5a041cb8ff640aa096c2c70d9602a407b8147030e212c43e88ab147e0ca4620832b058e02a442985ad0ff609dc1fa8dd90bea0d540968e8d1ea605ec1ce800b0395214e05482c70d9603dc0a38187109628fc2508401080a23cc4268ad511560ca4620832512822f844248b9315460fd41a287f1118e214c6c78b091181214e6ec891300fe2d9c091432b8b7208ec7f584a0858f051c054832b1d1203d42dc8187109621f411b83f5041a26840548373162e149c2fa8acb05da0bcc02b81e507523afc56890090c360b1c0f082688657419455f827310a62fec0ec808f041215742c1832b20c72b5c5ce4abf828e01fc0c48ad512822afc1fa83731596418c17682f300ae2fea832c0df10a6051c03f818915aa250455f9064a0d309dc2fa90678b821882832c3f520c70dcc56582ed05e6015c0558f6380523d4a565c373054e2c7255fc5730655214e1b980a910a6149c609485384e60dcc3fd858310a62b446ec8eb70e46023c10c83a915960bb455f8f629bb3160c6ec506191ba229a82fc6890e5d417607e80eb14593ce61c082930f7e3ce419046718bfa103a1d4c3a90ce20b4282dc0a520b30a9c17950578cf61a0c317505587820d2a829c5c1197541465518a3f11561b2c2dc80ff064a127c7328f7b018a0f24827c79f115322a4183504d91f226ba0f3c5e303cd412e4a0890d09b12a066488a8102162a5a824c0c50609411e33f8724915322a44d850458a2a324a55ec5af0d9a2af2821c5af0d9a2aea122cbf31f961dc41225041830e062c03a8cea827b04f409b8a2c9f7f19ec7df44f389fa13ca4c8c5a513222aea81fc5710d0e2aea58ac82f162940f61b080d306b540ee366822c915b14444565039838e) (ReplayFast.packedGroup 6 0x2f44094629826a061c0b3457580f23c6a2b6c13b000a135c26c80b9105a061c4708af7084e26043144563828e332c593401d803a15b42b185750aba230c65483369a27222c7f34ca9877e33a429944e9814a14542744c138fc201741ad876f0ee20b3a57cc7eb0f463bc47754aa58a2a23d6052836b035631ec6804601823a09d40d4411784ea045a2b9cf270715136e3fb8af889071ba426d41f385e201661ee83d7143900762b98575003a0ed40f9837300b21cdc609860080b3016400e80a909063a244a388b512c6219c5fe87dd81e23caa241c3b5003a07cc1b985750aba1fc46f58ad115961dbc4ee41f3876a007405485ad00b215cc2ba855d0fba23d42ed87f10d9602a42ae81f30906221247ac55d0aea15cc02c801d076a1f7405485ad03e630da3eec0a9014a1cdc1bb846507fe1f745df482f8fe220761b48dd48fbb3a2449e8a3f0f5a037c29e81aa8f730b0404982f08c0315cc39b87dc803b158c00e8dab0c0233a23cdc6df1ccd18062b6801d1d3e26342d885ad00b215d43cd83b50c021b2c602886707da32a2314c65b0e5918062b9857500b2007474f856d131a1e6c1da882f1a26158c56085ad0c021b9437682c30f721cbc31f863b0c5226ec62987ba8c53157445a88b30c511ee62b1856d003a2b042ba80591d3e26343cd86010dca0b0c1da882f1a2616b42b9855d12f2260c40e88ab154622d43dd86490c5307cc1e0818906421ee2300c5750ada016400e8e9f131a1e6c41785ad0c02158c395862912ee00145c9899309ad1e6e1c0862b0dbe1e6a417c3811d3e26342b685751a9a20bc315879b8d6e1e6c3a7872b154a1eea417cd4d1a2600742d680590ae615741da882f028e053c3dc86cb0c5120be2b98059003a3a7c1da8d4d026a344c2d885ad1a32050431486cb180a219c6544629870215b42b1801d105e23d441688e11d3e26342d6860100b215cc2ba872b12f225dc40e8aa317261eec83b86290e9d353609a8d130ac615b400e8ac10b6236ac2d680590ae61b6c37286ed0dbe0b0c1da86c31a3204ec0a0874100e635345368c051d453536077829d10a321440c54d198a2a04741b5895c9a270fbc00e856319ef36ac674c3b1174d32a61b286c31462195468b82a7149e18d45a2835b19432cbc57e401d803a20762b6856307620f1440e4c9d854a3462629c3b1078a067c61ec8bb119a0ff261dc2a5054e003c31a86ad01b91f762b980a50fba06ac606cc6511a60b046f847dd8ae6029467b428f814a14546bc8b7e803b01642b9856d0ac60a3c00e86c308e6182429985dd12e61f743df89bb136e22cc55c872f076218fc5d383c106411f76361855d0fba07cc0c487bf099e3d823eec3b50f73145405287dd16fd11ce36187b8803b15b42b184730d6e007424b4bfd92c6062c0c380730cb304ec51641038a2a0d9c13a8c06803b15d42b1856d00b211cc00e86cb051e15cc372810319ea177474f8533131a0ed432c410380b21b942ba85630ada11cc00e86b70d960a3c2b9867b0cb6040c2ee8e9f0a66263432cc3b103e607c45d38a8f078626ec45a8883031608e428a827518b9040e02c856d0ac618244a0890d09b2134405f8992803b11cc35b86cb051e01642b68563003a250449d890d157226f41da81030dd2176c689872d0cb21f5a59ac62f0dca3fea081c57300b215b42b1849701be19543728b350e5a196c26a80b91325007606f80590ae615b42b186091d3e14cc41785db0bba28c447a86550dca41cc5fe872d130625dc45a88a1104e2e4c00e83b51669007632a80590ae613543328c0d0206004c00e82e31795303606f80b1016e0d2c1da8ab497fb1b9432a80df1ed6197432d8b3509aa244445a88271796040c05880b706962ad668b8ab5054a32b25e5c0110026062428a80a510362dfa59ac135156a051c28a80a516fd2ad67518d1714da29761538a4e820720fc08189630e8111ce02c856d0ac62b043df89b715720236397872b0cae0232147c6c900b215b42b18ac1051e11cc3df4a29854a3b4a4b1c069179511ce36489b71372240c55c8aab17c61cbc304863d15690a3e36487bf136e2ae45f181018dca023636f82c280b315b42b18059011a040414786c90b5a230c74f8ac1145211cc4b18973966a212a4b1c5750ae601640468101051e1b24514872b0e5e195c4618e9f0ac615b4560897312c61bf437c862b076a1a42514c5630ada2b044618059051e16b40468983130222d455586090f123edc07880e519d640aa239c9730d921cbc39586570d3a1be451886fd0c7611ca461c56d0ac6246c43347b9927a25045518ab90f7218ec39743399c16219a147ce9f10ce15742ba8e9f11860164046855d0aea158c2b68ac11452381407a85af051e0ce459087eb16b63edc56a89410c12174c716873494531fac56846ab8ee21aaa4dac3b506ca12f46ab48c387ea0ec477783368e270d9462d8a6c8dfb3ad407880e520c9191e2d28608856f2fec06782b7141912a623284a90e7904062b985750202178628385e11cda2efa23cc5d30bbe32a219cc1010ae6157421683390a0e12b423c43398ae610b401e808d0202157402c856d0ac60ed4049846107fe13d432386b9102a25e451f83390bfd191e323855d0ae615d41da842d012611841ff803d02021bf41fa85028dfb180404685750ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f45d183f517412e8e07b818b030e04e46bd4ba18bfa1f943c68e051b6208da4fac733015203dc5ce8d548e672aa45d144eb95522e8c55480a901ee062c5ce8c27003a15740338187026a27d4283873309d6118a4fac0a901ee061c09c818b007e157c5d047338a0e05dc23184650e6610ac127842d13661944112900913e92e862b48fc515812aa605480f70d9616b40568a3b174231446e08187031600fc554860d1bb226a43e1801705b626dc4a48903087e12826ecc55d0e8a1e0442c4dc18d96212c56a88ab1546250462087c30c1a182429c8e0c9743110436585ad1742212c56a8aa312821f0c1fa860d0f021fc25d0c4410d96314451d80f70b5a30c40c388c3027e1fc41db8aa90c1a32043c08949002e26a2554c93d11560d0c1924441888228ee00e85ad015a18344a388b507da23045a08eb501e21f74158806915b5110651d83b706e60fd422080ad155231c44a388b507da23043d9892b1de92aa61db83730aba15c45d082f31e260bc251dc3f5088216b40568aa9128e1834304855d0a920fb45d38a3b109621f469080f51ef214ec2994d219a422bf2642c273205d2cf66528b6c955302b445a83ed14772d045718f290562362244dc37315960bca3d9ceab0fba1ad60c3818b0272214a220c5ad015a0fcc22083f50c1a18242a487f107da19c65d38d52888302b449e894712822a8c45a890d07da0fd44608b410fe20edc41c8373088206240c3806701e2039407a8a2d04e600f402282f3054a003c33886b50ba61bc470984d88d6b086413985459e0a253a220c373026a051c09c82b10bfa29fc00880f11d1624ac2838e43167a0bcc215889a815b103c1f98393071e11042a289a9081e16b41d783b307620e441b28c7d18ae0c2c3d98a3b015a1fc439885df0c1224f443e8aa31d621ef419e8795054e2d7c0b680d50a4e1ad44958c850c6928ee3d983b1075e0e4c1c784410a8a26a462b8aa90a5605b23d9c3b1075e0e4c1c784410a8a26a462b836518fa103c2d683b307221ecc5548a3a98af0d9463e8dc09607355c0074aa987260e3c2208545135216b41d7838d0d922c244db8aa914d928ee1b28bbf0bbe182449e887d1d6228ea3d9c36518fa16b409a87b300ce1c8c0b685dd176128ee37f873c8f670d942d682f105e60d5c152800f02da1774304893d15461f0c364873c8a8b103c22085ad075e0ecc1d8838f01321b2c58489bb136e26e44598ab915560fcc1b585450c1217742ef850f160515161f986cb0b5a1cac30483210db6177417a8f5116bd110620783b30762160c2208a3b01320a141fb87f30f661b242dc854496d31de48014a3b88820ecc1d8840f072229d451d8b6907ee1fca5b4c2810b060fdc2f8906694771b241c885b901ea3de451d8b0894eb0fdc3f9891501ea3de462b8b22922b0a04410c5830f6717042364441881e0ebc1d983b1071e1fec68a84411f0e051473680ac88830ecc1d78d15081e0e3c1c880f51ef221fc56a88af1d0e0ecc1d78d150ff62c8c44c440f875e0ecc1d8838f0722103c22087fb104202b436587b3148e3de2410cd150b061fec5c18bdb1bb2147409688208f67037c07b80ff0a4612aa220c40f0bde0e341d884410766103c2c183af152229d40ed838b013209ec10586c91cd60e3c3d98329115622bc4bc89b712291ece13d80ff03863e3a220c6c907620ebc1d9840f0b0609ec735838d088203d407b88cb1d4a257c3d9872b12f22a8c58485a50c3e0f5457e902f03b624ac29489208f671bb43d944418d92103c1d783b307620e3c1c9838d16d20ca445888ab15ee25e439584410bea120c1004b698d92103c1d983b1071a3a945b4884b15ee2a8c4c08915961224543954ea5881e17ba5b4c6c907620ebc1d9840f0b0609ec7358393071a1104395897915462c242dc8b6912bd39ae0478c5983b208225b4c8cb07aa2bf481781db00ce3fc4490495f99ba05bc76944418d9224543e1844116d1245613d85830b4a16e431087f30dd21bac73544418cae1b243e189b71206128424f863d0d3e24544af86910882062a207c3af07660ec41c78393071a16b462c86c90f8626ec4db89b9116a22cc4818ab915563a944d4872b0e5e183430485d3081e061c0c584a1093e02fc221803f1ddf00644a4440f8aba1b6c07280f501e209cc20783651b2a29b4769c1691195103e139855d0dda0d2420781891196110c01e89489d4b0264194872b01be03fc54586ed0bf205945b64c598b5a0ebc1d983b1071e0e4c752809906ee1b2c3e189bb137222cc5558ed306520ddc04c8a9104f203fc4ed81571ce2232c58e855d18b2180a769ca9102ba276c1944ea587660ec41c78393135202b43f883f507660ec41c9838f135202b43f883af06e616b41c8838d18fa3a7c744893d10fa3ac45398ea49d63037c11d8bfa9d4b3a7c1b9873d14da149c0b48f93054a003a74fc1750e1629b24d4c5ad0d9603dc4d483289d0f1b2c1944e6d8d9603dc627c329189e061a735c17504023372625ce87189520862c1836d0ff620840568ad116e227fc7884e4d8b0622b2714c3f11be30ecc5d34dd5883615242254d4d85f2031a313c5830c4d332e43e8217046d32a628381770e65230e2d686cb01ee061c01f8813120e251c3d6849f153231c429b80190a9205aa409c03f11660ca4192838f002e) (q (ReplayFast.packedGroup 6 0x76c45c8c2300a6003a0ffc08101521a2c1158563178a07fc365872f045a260c07788b5075e06241f68f0a83ff09cc09383f50bfa0e042e2821d049a07fc0fc8caa978b0fe41154381824e0e046528c23038618ce13185c51e9d0e0613983db202908ae04080a90d1608ac1c086cb0c621cbc116855f0ad2038c31943818456364c04080a90d160e0418d81d70b62283c1d78adb0e0e250409d88b511da41bc5e2431b84e6049c18d8ecf8b8a388e10e8dd303f23d3a1c0c22b1b260204054855d0abe15a418d85b10e0e22d40c48bcd116a062c07683af070202ec7674707928e260c6c7901f0f362ecc518431b8bf609cc57e81db0e0d08ae04080a90d1608ac5eb85b1141e2b6c55d894712821adc36188b5157223b45dd818b0e5a0384076884084572f5c2b4855f1b2602041d7822b128e1e247d3422b8b6222d44418381031608ac05a42a186362f8415082e3004a11221c0c5b1116a220c0c583810469364e054868b1b26176c3748cf31c4633d26c9c0a9100602046c98bd703ae283c4a388b50096062a6c9c0a917ae157c2d88ef10d86364a778c55f10061a2c2d88d930d6e3bc43968d2912f2012c1284ef18dc6357e710862e8ea3357c3a84edb883a0b0a769c5ab1235108e27f84229d6b038c09d81849d6304d4752c5ef06a93a1657b89811765396e7358bae9c871a1c77389830e5d38be36d86e91db613da6c9c68b01021cbc116897901da21f455187bf0f860ed45bd87990a362cec6c941c786ca3dbc7e883870e46071a706c3b506ca3a8c7b74dd98d9621f445582370e660c926e0ccd1081a1de40d5445d89fa12d423b86db01521cb44c08aab0c1a157400e80a108b92c1e27e84b688eb2ba42c284fd160e11d423b8cae960f13f42c78f3c90df3ab47e08fbd0c5d150600e862b1d5a1aec4bc89831302193445588b510de2aac2ef8e0b0bb641ac3068541076a36e40348073145a0a7c1808b069b7300740c5818903ea038c02381549a8f1cb45ea898312f6038c45a8be117763f1254ec6dd0dc60b0a547c76f086524e649c87230e3229161b2843693731fc439d49398e321c4a49ac2a31b7122ee3628681157521863d283368f1f08ec1c881ee8ebf09e478045e9910226e4460887d127a1834304878f003a152449a875f0bd11e3e70587d30a721ef23afc8bb119a2e9c43e893d10fe2ae42ed8d5307fa0b2457140b5847608d405a82328a9f16c443e854f078608d22a7c5b110fa08ec11a80b512310fe61f983f50a9e16c43af839307220fe455182510f861b2c04c43f98b6202a449e89790c1a15a42af891b07f23da23afc0a907da0fd41f9854f0b6223045a08ae3126a40144c08aab0c1a18246c7855f0bd1153e2fa827b0fe6153a1fcc0a907da23041c983b107e60fd46b889af0aba081c340889f1a161adc3958305042f17d413d87f307f1081e2ae83ed11820ebc1c883b1071a0fcc1fa8d711256393410b8bdf1e3e2a142328279081621cc12881cd0ebe212c103878f030e07643b780f3086a21ea10bc0a907da23041d88d71075e0fcc7268861125615741c8839307ea145427e88730dda1cac3658251109606240c380e1042d094643e8aa304a121ee27e8a57126e17f45428465024a32943578ae890e7051c27e8a5708ca351c5e44861935e0c141f6839311810c162d8897915461f0c3de83ed07ea1adc3cf4217935e16c410b87bd09460fb41fa879e842f229c2d889bb137222d444188271556061c1f683f507e61824076854911820e441d782351292010c10b887b127217a4376879b060a0d2a0ebc5b103ae2b6a41dcea314d90f9e4958a44870303b4575425b8176061a128c5b1047603d40548235041a038407980df04660e341c083af07622c241c98e5b0d6e1b0c3de88f7058641cc6c9887b13621e7c37183f50fa60d943048cf507ce0f347b789410cb60a944868c5709a2329452b80dc84670f0c48c41d78b6208cc0eb860d127a250443e8aa3157208ec11a80ed009a03841e18e5b056209441d9891884a308d411d804d01c20f0c12888cd01ea02a425183fd04b62b8c5d38bb31f7e18ba12dc23b01c203cc07a804d01da04d41c683af14da015c38881411076364a128c873042d08ce435893f141d075e2d881f503ae096c54e823283af07d402385b104a203b407a80e1145a203c0548007131a21d45078861127a25040eb887d15462ae429882351b26128c1c083cb0f7a2a3c239877f10821cb2128c5b1201508ce0268251046536c671781f48e6b17dc5f987349aab17c45d04cc18aa2112a164cbb3059218bc3708ffa92672c444c18e1d12652c461d78b10926716c44a389831376283c7d384a3164e0b245d98549058624cc1f985e8962322d40c3818b07da04e409f8b1097471e8c1db87eb0bee0d7a5d0c5bf1d0918c6365822d0e5e2aec3f480e3130625ec2d488b517c22eec2258fc52069015e3188365054e0bcc1768d1700ae049220ac5bf0be21e8c20a8787198110563f5878d082a1f7a5cbc5f10a1a1fac7a64a838bc6135a438c6cb01fe16e443e88ab154608ec11b83290f86151c5cb8871165928ae3e68a8293eb09ec2c185ef183921de4608919014e11ac7844733878e030448c429580060a54515891889d71ccc27580a901ee061c09c818b007e309c5ce8aa913ea3f1443b860d127a) (ReplayFast.packedGroup 6 0x7403f8631129a19e434086cb10d2011c435860d0c1616a43c4855107620704077802110a1070600081c110aa216c7ed889111b60a7c5f38faf064121ae00e807f0d9602a449e8947128222ac55188b5157223b40c4818b1b2603bc1d881f50b52070442a885b1d3a36020fac9670f85011e00e86cb03ea011c306860b0b5215543c44047803a07d449e8947115622d40c4818b1b72011c6c980ef108521a6054801d00fe18c44a686790d021b2c000886910da21ac4558ad511da24fc0c5860d0c1603bc1d885a90f1215445f388d711be3f6c7ff494d8cf21a0400e87170db31b64317476180fe00741fa83ed0ec22b6456d894d1413175467b476187da02a409f81390692282400e807f076233a44608b41145a007c67386b70c9a1cac4c18981116a2aac0c587610c19007e3968bd512f6007c5c54a0990da2ae4396872b0d0219e435b89e599d218ba4a6c01d00fe062456c8adb109a16a44358be10f1215542a883b103ea111c57d88551885228600e85db0dd20acc32686810cf21adc423c62f0e2f0fc4674467582ea29b438887170ce9035e0d3826d01ae2b123f3c27920011f261b28c7c8f4f09ec2c18620899b2b5455c88ed0312133439646e78b0639aa370c16f13f5190e5e686071f89190637381550ae21a1c32186410dc232043058d090aa615443c287e713e11b862b88687128224fc476899d13e227942ab878482ab1b84373862e81671cb45ea8cf3130625ec4c085d7116a2f845558bbb0312113430680b3048e211c0aa47619b56006c2aa81f48db31adc58986dd16f119164018eb680030edc00045e78bea31b223fc1631e1a138c54b4429828a1b7c37281891d0a18ba029c5cb0152295c1008cd500a61ffc10e85a31fea3a340fc8d9c8567176c3748cf28543253436c400180020fcc21482a1000202a41fb87eb17e63f2c52787c50f921f841af83b51c0a0acc2cb8b4688530a840418001015210a428c83f71d760ed414244298d160ed42ee80990d961cbc3f489810abe2aac1d783ef20490e065278a6885430004150898307e60e02150c2a1000222d45aa8145084b0fdc39a43818542000404080a90d161cb41fb8fcb0e6a05140c48ad507de25041d78ba707021e8c53543818fd61b6c2ee87a3085238143f042a180020204054868b070201341fb818b17aa08b41da8af70d961adc36183ef075e26041508ba70b061fcc59a842287030ed400083810b060a042128983116a2d540a283f70fe611fa212c3810b9602a4000868b0e5e2ecc35b83f707de1fcc66a8e1116690e0605480010d1610941c0872c884b260c4c088b515562d541d7825d07de182c6e48608870302a4345872f17661b2c35b83ef075e0a86040868b16822e9c44882c30cc61984150884d127e2d5412e8ff90abe369a000c3b500010b8e3f98d6480a713fc100861e800302a4000805301061094171838101ce286c4c08aab094b218c1d783ed174e35ac46042e38002014c13c8dff0b9e0b8c10e8f3b10362822212c7f90bcd0e0634586e90bb633d4679855f1c423422171c16304f208aa029c0a900a60204000868b042f158c1fa873480a70004029814b8ff2160c13d85c91d01014e00080530296000405482d505c61fac5f9821685c71a2c374872d1a52260c07780e307010b5613981750457353c53342178bf6293c592414b800202a436b80e700a61d84115405381ce0204054868b0ec2014c397822d130625ec4c080e1116a2f8455582170295039e3f58bf31f9617ec52787c506bd014e05480810d161cd4029814b01c22f541f880e680a702a434580530e5a260c4bd8981116a2f845558217977638845bd85691c1610a2029c0a9075e0fc45a08ba71182014c54e414b8d16052c69480ed1cc1052e1f880810d16039e3ea83af0dc62d045d388e3084a2a72029c0810d16190c3228053089a23c445a88a116aa012417140538102157c2b48d091c1610a45d8894700921e9a000c053013200041fc80a901061bb434586cb0e5e260c41389791156039c17c814b06420b541a540e7815209e4365811d06f61a2c397808312f62f844bc88ab094a069c40d83ed0022070c0738f171e6d039e723880715fe0ca2000c0a90d16014c04c86cb0e5e25ec5f08977172625e4455887d04f2020c10b85190b063aec37481071dea0004226844b1e6e106c6ea80e71d860c944fb85d30182395c7cc82389bab1b2c5bd83f11e010006054868b01321b2c39789790a323aec04186e90b0625dc5c988ab10fa00040738cab1b263b0c1928ddd09aa174c06083011f323e2469d400181521a2c365872f12f21ba44bd8be112ee2e4c4558e2116f60fc446f88fb12523c04000841f089214dc204862b0af6375483b4f01945a391c07c83289deb14640ce421781521a2c02980990d961cbc4c08aab12f22a8c04182171dea16c43df8d8f078a23441fe4ef582c63bc62fd8b6c842f020c054868b0d961cbc4c08aab042d3b0e65584d71b2702f40598324995702e40628324842f176c4318e211ff107fe2c18d9280a707fc2c182170b96014c5e28cab1b271fcc6dd4cab81521b2c040868b0e5e260c45a8eb5045a2f347614bc589fe17ca10bc1ff0b0602a411582170ec31a2c374872d1a52260c07080ed070322d45e68e608457160c3b040538b0609ec1ea8afd205e))) (q (ReplayFast.packedGroup 6 0x25e44bd88ab17c226744f8878507660e565178d60817b008405480010d0e15c403680770c2232042d580f300963ef439786bb0ea222d40c38841017a02ec1ca47518ae202a434388f1134627c43c2840907661d421cac883116608c418f839510b91846079893d128e250443e88ab116a2ae40c38fbd0e5e0ecc35d884104b602f405d85ab063e2174118452d82ea1c642fe836113fe2cbc1c587a513f113366cd8610899303042b880a90d0e012c01080010ee61e3c266818b17aa213456a8be11282112c30584c907ba205a266c04b0182008405487730f1e00042b8868701be03b41ee85c3102e14b426684bb12820ffc4318ae712fd205e38c817514d91e3e000836507ba2fda3b9c0010ae202a434382b302ea18443b0c6db0c430f7453646118ae21a1c3968cf31302175c5558c8107e20ecc6e640c18096008407380c10c4203cc3084621803a2cc44258ad507620fc443e8941118224945c046118002012c1ee80c1003a01fc073802101be038407686750bb62b640a08cde8183012c07380a9004200040f980f30562062c4258af707e221f4455898115c63ab41c78391063e08c40608878856303cc03680770c220ac4310889f1d5a1aec36c462180ee03cc429825b0b56382c305893d128e22ac45a8187017a0fc45b3831e856303cc15886210e5e1b66014898285631cb467985d70561188635d86c701e61b8c54e862f146223243a0825b0b56382c305893d128e21f445588b5030e02ec05e8231063e0e541de425b8c1a24f44a3887d116a096c11b461180ee01b42af856908860ac4396872f0d8e333a158c0f312f2260c43e88ab116a061c1f88ae3071e0e4418f823b017a284a0f9c00106ca02cc3918169061632fc7e840b386ca07ca025c0a9004216c402580b307da0fe41d8807f003a17a45a08adb192e0ac2025c5b10d0e15c450787b515763c6449e894712821b0c35b806d00ee21f445a8ab90e5a0ecc2a7804b030e08dc05d8840816702cc01080a90002075c2a2c36500ae293c6ca8541824a3a8c1d6c36514da28a47b741d78b62256407986cb00da075c2218a0f127a250443e8aa3157209a611d8aaf03e9075e36580f312b216c44b0872f12f2260c43e88b5046e061c05d878e816700840548803016609a41fc81d6860715a470542698b621a1c2b88a0f157625043618ab91c523f0436c41d781520084134880301660fa40eb42698b62176c3748aa11f4e33d435b83f1127a339c5a0824d872209420ebc00100ae0d940ba87111bed02ce03f801d141e075c4a388b500962cc2014c8b51026061a010c0210166172c13b8029049a299c1fa85f50fde179c31083b904c31dc452f424d805202cc13b802101520fd412684ff07723aea126c07f028e158c0c486810cf20fb457b8ce9130209063cd862e805302cc010802914ce0fd41324053a0e61352014c0210166090413b800100a60984054826515fa0df42fa82770b9600a47e383e5201e0f444d2824d02f509962fa827703b630d2130c3f50041090613b85cb0002160c3738baf11960864132839d0bde1e9c3fc824107ca0f44136824d81aa168a120c2190a8902ce01080b30772090453383f50ee21fac7e585fb0f8a2a7a120c0b30ec20082059c0211e0602a401080b3028e1bb41fa81c515fa1b2c3958979130625dc55188b51726190c1f68e1710a22d020e2c273060502ce2e2802107ea17f45b68171194a2ebc40b4029838a21145ae40218002008405983b900020084059807f015209a401486d701ce1ba40ef8eb10311077e57b89810e2e1cac756872d0d8e19e43174029805200841348001016602a40938baf10d205bc2fa83548053000401080b300fe09dc2e580290bea0b8c1aa855d026a374c7a98189039e06cc6d84029804209a400080b304ee172c054886906ca2bf459780291e8a086463f8331054a32b41ac402995fa2cbc120802903be1b82014c24b005202aa125c36505e102ce13b85cb0166184473588cb175e09941ce85ef12bd07062fa8b6c816709dc2e58047175e092c0478ea6808f09dc10e8f450bde185450c40218ee60ee40108773003a01fc05480b3008e15040734047929a1a0402388630c1a16a448d8ac1113e070432140b3800202a409386d706ca2bf41ed88a1165e1dc47ba83ad14da36541ad903d04c6098400783310b8a093401482ea80431dcc1dc87730002285401080b301cd285609383db0ce91dce05482730ee61a1c2b88bd7056624fc4a689678606299a4a6c6cb15761cbc3f485a91306175445a8643158124fe139830315f921b62e98b6c8ee709cc054800117ae14b42e2893f045609cc05487730d9624fc436808f0e462ebc10c826503ee27ea436c27310da3bc249fc16f02d22ebc00788178386205a436c8030bb61ba475b855d0c991dce093805715fa0afc3b98a150c6921160478e5d0e4515062ed86e910da1932059c0a9127e007403f886707e20ec44228b4111222534059854119cd253636e87d519ce3f3249fc0a910db1aec363801d00fe1c5c1f883b10c5e2d0437186791a8d21ae33c884690d301fc36586e90e56260c45a8bcd03163ad46ad426984ee05d4100821d169a07ec13480631fa9214656085a91611070657b89810f35011e3658947128222d455c8bcd0312062c75a879b0e5603bc42040218152) (q (ReplayFast.packedGroup 6 0x1ffc2fa84cd1ac625ec1fc83b317c2020c37683ed1ae22e9c46e891b1362106c2258825003210243158eae899b14642e586011036087479d43f9803e09f42ae8f9c84c7012c1dc8262873b01bc64a4263809615c40548687003e020c000826315161d4c4c08aab0739021601f801901090e762b88da284c702a408f89610239012e00f804b04c6146413e83f51d75098e00f80830152012c376839d0d961cac4c08aab04c6007430683ed10c633da131c04b003e0fe41fa85fb023a09e46e98b6d04c6206c2e281c31e9d0e76054804b003e020c0008099003a22841ce86810cf213342d88a0f127a25045518ab909460fb44f244cd823e09d462e84c1032a2b1410c8b0c89830dc46be81a6873b0074376875319e626042ea8aab07da0e2667b860c8097007c000836b0096052e28c827d118a065c0458d00809702a400f80010096052c3658309003a0e741c485b1141e24f44a08aa315721efc2518ce707620f145a04389823a09d447f8ac5043241e41c48e68873b0074365801f02c600040548fcd12c2174c08e827504da23fc10c8ac48613000400f818186d6401c545414b82c6047c7ba883a809702a400f80830002228404c8a8b0d962a8408e4021961e0d6200fc01f004202a4025868703020fd40a587ef048e260c59384ff1a65091e45a80bd817a35c20a5c68707da35c41d980bd174e2bdc4c0814a8303012c1dc801f030202a402586870042000413d8247042e17d43f78a690f461c543bd8a9f04de1ddc0b489c518ad085e3438216848f09ec2e480a9040213fc0ba84ed178a295c2ae8b651c5e106459c88248303012c1dc80a900961a1c00f8247061206041ce86cb0e5e25e44c188ab116a0c9432183c1119e0ff21cec181003e091c18480a900961a1c010800106ca1f24092839d17aa062c11686db0dbe1b9442583b30d8622f4317887d174e0eb4169885507860c2c11b8231001e16dc00881be873b000400f824706121f240c085f504f6012c0108077073a25e44c1887d116a061c09a813b076609b4745820d10b608dc11885b7037d0e76033812500020d94054804b0d0e008439683950db6214c1d682d301620e7417882a3168a003c4ff84118076104431a4181803e091c18480a900961a1c01080e101da06042668979130625ec55188b517c22f340c48e33100e234446b83fd078a0f042649071131210742608a310d6e1aa2266c0ed01521cbc1ca86c311ba38cc5e6841f0997267c4264181804203b4070801f048e0c2413d80a900961a1c033806d10a60604403874111a2235c1ca897912ee25ec5518b9317c20ff41df83c52072157426484cb0d6e358c299840908361112265c0a920e234946f78a3089931b0c3a343958e5a1cbc3cd86e50d8628c2184c4ff0497295c3ab42478152012c3438021003e1ffc0ef84ff042f2d444c188b5179a0fc41d98b41118238cc0c3813b1d15077e13d8d828097012c01080a9003e077c2e4824700fe085c12580f303160ec457b83ed168226046728ce68497008402581df07ba0fd457c4217842e02a2123c7f903e5077e05483ed07f20ec46748b41118202f457b898102961a0467381551ccd052e396872f0d86055205eceab1c661ad2025c0210152007c05e804b01e6062c4258af7115626040e386cb0d8e039c1f8814b03be0ec4120ca9d168107ce2f787a6838f1cac397832506521a841e0838f1fad012e000804b07ba071c05480e703e60d941eb838b165e31fc1528573015601540b78d8c8097071c05e80210152000402585450dd2090407080ed048e260c3cd872b0e5a1b0c43542418dd22cc45ea8af707620fc4340867913022e9c1204247916a2f3466f41c780020d940ba80c7024a0b041b080570e21031e7518674809700041b28021003e31f4092858306ca315c0b4830b06b2012c4ff82e71a2d02f6010801f015201fc47485bd03fe2f1437480bd01e6030436589f481831b6439540bd800201fc033801f11d200840f9804b84f61b9c092820903b640e41258387061227fc7e381c70a820d5c61d401f804202a405e804b0d0e15c41fa80c10ac6031c09f81391aee0d2400f40c783122b6c56c884d0b561e245f08cc0818315c4343806d00ee03046bd80e10272061c1f68af7130235c4396872f11ca0ecc5d38640809702f40258021018e01fc00e83f50e6a051c1d88adb1b9e2b62063c0bd009602a40108001018e03cc12383f503161cd4425884915ee0fb40a3887d172626045718e17072233f411d42478042031c07980bd009602a400082b10e6a051c3768b9d1616212456a8af708862e4c4a089810c1a385c67e40c7817a012c1fa8efc81831bb45938cf3130626042ea88b515562e7430680e1142502f606083b9018215c405486870042132407984cd017a32340c5822d0b56213456a86c70d762f844a0844b0c1634ec81340bd804203cc2b880a90d0e00040368077017a031c3968cf3161626042ea84cb02762aac4128741048e3202063c687076603cc2b886111902182c43185ab0986133c5608533030e2bb45d3884b07860f0406340bd80ee02a401084cd01e615c4343804b017a1cb4679897912f62604455899d155632041d985ab0f12154c2a88785072a209205ec07700da02a401084cd01e615c4343804b00021844640860b0b561e242a98551017a) (ReplayFast.packedGroup 6 0x1de41988358856b002c08f8001056a3dd47518a6d0ef2025c1528b5913fe345a15ac0a90016020c04c811f00020dc418485191d4606842de82831ee23dba029c5dd003a182a005c01f07e60ad4005801f00a6260c45a8ee713ae03bc071843a80a70ad4054800b0d0e007c7de872d0e5e1a5402986e509970b0c4eb40538152002c343872d056a3ef43978695003e0fdc117865f0cc21b6c02989d707de0ecc5d388c1131e132c7738947134613fc53444cb91b6007c07780e310a6132c67044ff990214fc50042b580160ee415a40538152002c343801f0772014c3658e430e5e03bc0718983116a275c21dcaed00da3382029c0a90016007c27f8053009a1b647214053803e0514054800b0d0e1c54721872f130625dc4bd88b5172626745e6818900ee0fbc1d98b910172014c31686df03ce13543b6843b15be1e12029c01f0152002c343872f07de0ecc5d389b112f22a8c1fb80530f3e132238ac0a90db31b0c35b8053803e0514054800b0d0e275c47b82c30dca1074396898312ee3b9c5c980528d6b1a1c2ee857119e61fa44eb86df0dca1b0c16144ff80020d94054800b0d0e007c0a587190d6a13fc67f81250b7a05b40268ee71c86260c36186b70e5a281c25d84b7045e11dc32a8d0c8d6b052c000800b003e15c40b6804d141e1aa6773894682db1c641b283db15fa29b4597816d06b61c8c318c33105d5108e23784d48017007c1f9801f0c620514211800b02962fcc52783810bba3744328c7eb0f460d7c3f08597168e3812318c00b02961cd22f3c13d0311110e00e8dca8847007c00583dd07ae0e2c1fb87eb0489002e054801f08861b2c211807f001605140c483ef15ee26043cd872f07623f5a005c00b003e0fdc3f984ff0be21c644ef8a5702e613c45478a3c8847002c054801f08861b2c1fb87f30b06108c2f3884b15ee22ac4c081c7009a24522f3c01f0b061fcc59185cb050211b2211c00b003e0fdc3f98422888702a400f82b500fe110c0a2818915ee26043cd85e70e5e1a0433c8d908c230fbc67445e78152007c15a807f088605140c48af713021e6c36183ef076233a45a0862f19ce4062221c2b50016007c1fb84ff003e000438c8ebb050e1aa44ef42b5803e0fdc2f3800100ae0d9400f8a4f056a023c3918125061610dc1698410856b007c2f3800100ae0d9415a841105463f4417582c102f1104652783650eea05e418580d5207a27fc59786350f5e0e2a15ac00100ae293c389400b8152007c00086110d960fdc005807f003a327c3188681056a104435086d901de0ec41f78afb16822234670829f13b2212a208c64d0e56260c45a825d03110ba656184a285cb0bc417989ff055618d215ac6790d02339c117864d0e5617644c08ac1155616a4306400b8152007c30883f70d960004336872f0e561a04005879b20e2339c15a844310a6038c6e542b58bba051464f8da51761002e3088001003e0fdc38c800b011e1c8c0b68477056a0ba4172838d06270fbc57142e586c60c4c1f242b582da1c642fb84fb191210ca10fcb5f06c20c4c50e400b8c2202a400f86cb00020fdc336872f0e561a0433c822f0d421b6407180ef01be1a4c0eb86b5056a002c0b6834f001e27cc1488039064222bc4f589b70b4a128a005c0010d6a1c6400585f705ca13ec23b821e85cb10cc1cd8d3c80171ad438c800b043f087c00742b58d961cac34e86a1007a0b0451689f3131a0a4419088af136e128c3dd85a907261d3a10fc1c3043e320c1b1421f93fe0b94208400b801611dc10f89f3056a19442e284b88db30c944588af71556062c0c3844304ba182a1a6c01f001e070c71b8dd6843f2cbc1a6838b043e037235ac71918fa0bc417989ff0c6a0aac738816d05e227fc63e857316be19d618983151ce218d2336c6cb12f222ac55183ef15c60e3c1c9832106521eec33580e30c831a944544611803e184400e8641009a370c5074641803e184403f801d193e00040a5871907b61aa453646118152007c3368611028a190433680010b6f049c1b285b68c23000402b8365003e403430880010cea1aa60b9816d001e2bf41528b2f18fd19d60008057003e4034389466d803e00041fb81cd0bba2c8c56b8fa68c83019c64f81890abe15a457b891b158226043cd8ce707291846391860182da10da2f3c001029607322dbcea3099b0f542b941cd927205b462b414b87ee007a025ce3b0a65007e00f80010096073428c827d0296179c1fa836a839b07341dc84cc8aa72cbc01044cd839a012c00f808301520c240738fcb0fd617ec26684090aa61f1454f8787202d154e376801d07620fb45a08ce919ce339435d89810c9a2aac2ea8e3c89db1dbc3368a3c881317ec3f584091f9513362fd86ed0fd600743968cf313021754555860d07da33a468484098f8a0fe67028a9e861300742ed86e9056632d432686810cf2250449d890d137a1c5c4cd862f0d2e1a643eb876b09a10736054804b003e020c0e6868706121bb4396898115560fe46b88c8110c63b4a1fcc001003e2a441ec858719090736025801f00020c241fa8fcb0fd607342fd82638f0e12120e6c279152208242e18dff03b639ac680820b202617ec0e680af006e0bcc80781990975012e02583b90002007c131851904fa317436580a90096052c343836b0ea625e45518a9103be)))) (q (q (ReplayFast.packedGroup 6 0x18e63198a2d0e8236ac2ea864d0fd2182c838893d0c762a8c3dd4633928618322ddc01d196a251c45a86070a9f258c4338ec717f9080e07c82030037153c237801a8a9f11bc0738001018e153c2d886cb0152000407989590a82155c4258af710fa2a8c4c082688aaf181c0c381411291150600a8017148e08ea237c0010b0a031c2a0846f0a2a058c051827903523164680446f81521ba42ed84e708de03cc2ab8af713023ab435a45578dd211640c590570d7603022a0c0010a82153e0b18aa48a83031c2ed80a90dd2000407985411096212456a8af710fa2e4c4a08981196a182475683f10b562b8c2be8391071e152c1188b4b0789150607980a9018e1ba42ed84e70002181c0c3818b028225240608015002e1aec1e2890b127a270465a860907e216ac2be854d0a961f5c83b904d0f390f1643e88ab04620c7c1e38878840700042c280f9018e02a4239831b01ce14ec1bf829705ea01745af8baf02d2028400781c30c66080a14bc6cb052e11644258af7115626042a042978d96263c2a3897911562a8c19083af052e30f41e287bf0f7616a43a745479d921e6c59a4545927a25044558ab90a830c8416e872e8a7709cc2c2892b0a7322dc2fd895e863711cc05480c70bb6092c18d8539196a18247108535125a16ea29cc947128222d455c84591d923ab480f862e88e709cc0008515014604740b181a8863702a437486cb0e5626045558977137a2e4c4c188b50bb632d422c860911f636ac2a6854b0fae1e5c83b424b84e600042c280a91256321432283d881f303e4125816f02d2049400781bf076a00041b28ab5097a32720dfc1bf0635092e07c824b037e0ed41b28a6d1b2a049475141bf81ce151400dc0a901ce16c406383af187a0f0c1e28539127a2504239887d1546153c55c823709461ef400d8b350a8e217c0df4539941e16c40008fa70baa15f429d85391eca02d2125c0f906360ed428c40f98002092c07c816f02d226d400740f9849603e41da862081f3092c00080f90a2a047c1b3810383560ed405240f98206031c125801d196a251c45a80f910ce037c5fe41038dae092c00e80a9018e176c3748001020633cc3268639196a250455c890d128e22d43cd886717fa150428c813515b2135c26c8bcb01722fc22a0c01d0152176c37486b519e514661ed8a6c8497031c2ed80a90dd200042c282b5049605bc0b480a1001e14642d88aa119ea1adc35a85408a333c1410142b5818e000436b82b509cb24ac05942b5813211bc05485db0dd20004341867b056a1934395897713022e4c4de8aab0c1216ac2be854d0a961f5c26883c520421a8c37a42b5813211bc054867b0d06176c374800105421a6434b82b50b56139465a857d0a9a152c3eb890f09a113964a0893b121a26f426887d70aae33e215ac0a90bb61ba40008609056a250449d890d137a135c3eb81410aae352a237c0a90bb61ba40008cf50e5a33cc2d58977172626f42be854d0a961f5c26c84d107e2408409d89af11f21a8c23742b58bb602a4374860919ea2504341867b121a2ae4268872b0d320a82125c0a90132031c2ed86e90002092c06f8127024a30145508fa7007a33d435b893d128e21f445a82370476062c0c386b501763df2125ce3101f302a406385db0dd216c45508cf50d6e1ad441d40c7800205d4063857f169a1c442de831109ca341a063c0a902ea000427e824b01f2031c15a85190d4a1c4471f8bce8a330074365872b13022aac38b8b1288eb000427e8d3915d1031e00080c7126e0492063c0f9076a031a07cc24b0152020c0ba800101f211d415a851903162bdc4c0872b0d96170c52b86a50db3341c38846b59c42415a352c001206d0ad615a824b800213f412546958002049c720451988ea03e404180a902ea000427e8a5708fa170c68387111d0511f636580c088eb03e4041800101be03cc72042b58152000427e8a570bf238ba07cc0010b0a13f400f87a90e22102c1888caf09ca41b200fc00108fa11d2005c15f035d000600f80a90016020c07c82b5000214fc28c85c90a7e0fdc3f783b91c0514fe34385dd0ae21fa467986c7061304044eb4001803e0fcc0058001056a03e41b883dd07ae0e2c59783b915220bc215ac0a901f2002c041801f00021ad428c830906d60ee41428c9282970dc41dc8a9104fe2da400482a503863bda07cc309056a03e40a5834d8b86066e5f98a4f0ca103e6000800b06d6052c1a685191d7603e4680819b18f503e600f80a90002002c04182b50d96052c1a685191f9e3aec14283ef06d618441d888fb13362d0446088910a7e1cac4bc897712f621f44558aa317262f8434a80f9035604d43bc81e700223d9c3528d6f17b11a9626a8cab08dd03e60338ac5016203e234ac62d0ed21a547b381d10bc6106c2b388368d2b18ac3658d7f0f7e0a7c352832081f3224445286cb19ce0c1c091832506423d9c07c87c30c920a7a29fc00b02960d3428c85bd0fe61b6c68784b6869b0ad436580a90016020c00f85dd069a3f3400e84ff8d0219e432686df1b210d360058083003e177415a86cb000213fc08e834c89ff3e9c2d88313927a2a8c3e1839306250d36000800b15220dac15a801f04fe069c0af815907420d3221dcb2b14150ad615a830987e6007a15ac00b00020dc415a83dd07ae0e2c5978c7f054a) (q (ReplayFast.packedGroup 6 0xd2c52184d481db007468f40e1803a2e440828069107e2b6456d85d51b55000e06c811d1dfa03842d880a90036038c0a386ed057a17540768b9d1096067443e83af000608cc11b40ed81c6006c0a380a90dda0af42ea80ed033b16c41f683af0bd22e9c05a89b10592146c18240e18152006c07181470dda00041f68ae307220944425890b127a25e45ce81891796283c593879b0e56038410386c311f22fc4211411d81b224fa071c0e307e6006a071c00109fa036407181118afe16f412540e381b21cd40008111023a038c2e2831b0b09038e06c8735023a1b2c08880e30152006c00085c501e62564499806705be21cc627411d81c60ed400084fd044204942c280d9062210ac43d82970141044606c8735023a1b2c07180a9000213f400d8221048a037c5d78b1107da16c44a3898313761f3a071c0d90e6a000427e801b0152038c08885c506260df40ce831b81e6066a189c0d90bfa038c00084fd024a295c6d68f4a8223036400080e30152006c088837d06260a6614c870c8627000427e80d90bfa295c5648c21194a103425e8fa905e50ad60528a70852f11dc7ab428999660dec00080a50a2a161413c8a851cd634046a4424d89ee137c5b2424580022ba2110c00117a10676000801b0b0a24ac7c98a8505e2300c327411d81c60446000812515d1038e000893681b30fd400d40538002088200dc01b00020444110401f91460c1a00dc01b0002007c28a805301b20a241da836b03421ee468040d981520364029801f0106006c1fb80e3069a17747d384e712821b7c55c895681c7000405185850a2a35e455240d980a6000400f8515003602a408f80d906ce0a246a28d730361014e00d801f010617740718053128224341da811d0002145404180a506d606ac09a81591b82117c2e284190966119c26940e3823a000428a8585014609fc6bc81a8803f006c00f801d01c601346e58425033700742d88e5f141d038e00f80a90036038c0298947116a06741fb86390335067600f801b003a038c64f807d00ce0d94081c3db0999038e00f801b07ee1cd41da86950036000436583f70e32038c2e985c514ae36f2071c0a90036007c00e83f7000219343f486570c2225944ba86910c561be200fc01b003e17741fb80e316462b544a08fa70c121fac5f990130b4a293c32882451dd5038e00d83f70206038c0cdc5cf0335038e081801b003e05142ee80a900021b2c0718459033a182c304872b018e3c3c4bb40e38152006c00f810307ee19b43cd86cb028a0fbc5718393071e313c071824d052e242a126c0a90206006c1f78ae3071e0e4c00f85dd049a0fdc336879b028a000407780e3052e212c443893d0312182c4a480c70082134c12f8e0720e50a5e36588ab15460c8482787ba849b1b2c18986088207006c00f81030dae05142ee80a9000209340ce872b0c9a25dc4c08b93155613640638608833b02a436f80010bba051412683af02260fbc5d38101118210a482b8bb300ea01ac3f48a2d130625dc4c088b517262aac0c3860901720672126c1450bba02a436186b7049a254c0548001203e19ec4bb8cf519e62e4c06384d8849b02a436181e38202044a0cec0c709a5044e1d789ec8207000449585b6818f152c29a857c803f02a400d801f018e0a2c088873512b2019c00084fd0b0a040a088c3f70035040e5ef82091e3e10b40f140c7800213f42c280c70f521c44657840b022211d2063c00100ae34145d740578002390200fc00109fa161400f80570f52044c65740578002265c00f401b8002006c2bf805704fa16f400085111ca5015e0638001003615fc28880a900ae067407985bd049606fc081424b8bea1fcc30e41bf8d961ba423e902d0e5506760ce80a9000215fc2888bdb0b961fe43f984870d961ba43958979130625dc45588b517263b0c2a7419d815200042bf851104f632f480e86cb0dd21cac4c188b501f203cc060818a81f30004288819c80af015c1da80f882071fe460a40f98036000428883650f7204942f240578036015a073c0011159015e0008e4c803703e436d80a90002015c00d85150206039c52786cb08161cac7608981003a1bd45558a0e8207006c0b1805701f21b6c0638103003a176c00085150152193415986bb0d6a23d2081c01b00ae11bc239401b8152015c06380010b76006c18d80e70a760a5c1d783c11879015e00080570a2a047c0b183670206026202bc0f9049606fc52783b500ad092e1258867018e092c00e8cb5128e22d44b1800117fa38cc1da836507b60f5457e8573165e008625e81690041092e06385db015203e436d82b504963e9c49e871507e20934571424b818e176c05480f90db600041258715196a18242d4857d0a9a152c2a387d70f2e1edc39589771726388447d90768a8f151c4e147159282151e55c8e211ff511664a38941116a2ae422c854684071ba42ed864c81f303e410185bb02c6000428a83b5014a0dac6ca8d0103551bd62dd816300020ed468c45bb803a02a406385bb01ce1b2c31c884b15aa2bdc55189411302182c306879b0e561cbc2ea85a90dca246c6298a310c761eea31cc6cb003a181c4b1864515da28b43a08639135a1a5c6d585d50c9a1fa430586df20e224f43cf863f11562d4a34bcabb0c1a24f44a08aa315721f0c395863b20e1191603980ef0315) (ReplayFast.packedGroup 6 0x21e48d907080c708cc03480a90006018c376804f802619dc33f80b7010e251c4c1872b009e034e0348003097e1a643058edd1461013e054800300d21bb405b808713061cac4a38911002619fc33b81470002135c2ea804f158215ac30685ab0b521b5a027c8e30586109c34d8045009e06245a1834a816f000c05480130cfe19dc03486ed020a02dc2ea820701a6260c39586990542255451840d3800602a4009867f0cee01a40a386ed000222d44138b9d03122f2c05c894900860d2c82a86a71f56412205bc0a90dda05cc4888b93116a25dc5ce80b90339021e05486ed0002051c45a8827173a021c0c4401380d2051c05486ed0002158c5938983116a209c5ce8013010e041405c894900860d2c82a86a72092349c8394087802601144a48087016e20c41a588971691018e1b28001125624d4536816902de37ea002c003076e001202fc0010b2226fa002c23300c6119c20c8069000224ac002851506e22dfc66181b1026a017c06a85dd04fe134c0be8dc103262e4c7f24005800a10640318467020a01a412583d707ba0e2c53682bf00be034a125c0630832119c034800301521ed468780a90006176c37484d1172624ec7148cc6800b018c233841900d2000c0008f5d028a134c4888b93116a24ec5918189030e3e6c00987ab1aa620d441f8087000a014a082c0a900d2000c00086ed028e13544888b93116a209c4bb8b9d03122c9c39580130cee19fc07182a10d360d2c02180870576225c41840e3800602a435b80d987da37c431740638122018a069c66f086902461db800280c7041406c841900d2000425a84b7081a102c22884530122003c217806500c6017c2e285c316fe163c2ca80d3003a283c4a388b516463f82069cbdd183d02462d280690152024437680d316fe04d40ab85dd20961822069c2330b4a01a406985dd0baa038a048c06900020d94147830b0122316c2088e1e84430c2c1104105820a08ce1dc800284430d941ad41058002113c28a80d9083201a425c85a501a617742ea80e30b4a02a4034800318ae04140a38221040f051c0548003040e001405c80c5030e212456a8af7158e25044c0834b0c1a1cb432e82bb0ad620aa071c5a5015201a400180b101c604d40b486ed0465038e05885a5015201a400180e30122051c119c207044313545c9897712761cb43c1860c840f051c0018001033a260c4c088b5104e2aac5ce81890c1a004c2b589491326010c353834a833b02a4001872d12d21caa069c0a900d218244a0890d01a6315c0b9c6ed028e1362082c6ed18ad034e0548105026a034c26c86ed06ca05a47e882d3054e1042082c0a901c613640a38a4481c71bb4569836506160b4a06cc41900d202a400180010bb61ba407180d9020a02945bf813509b22e54559410581b201a405486e90bb610640018ab31282243426c8135028e29b4151838507ba383457e40d981c6000449580d90a7a2dfa06cc0e300d2176c20c80a901b204145c984b71276191a06cc0e3083201a405486e90bb6036425b40e380d202a437485db0832000c000851508aa038c5598941121a136409a81470e25038e0008515089e01a405485db0832038c0828b93127618242d284b8820b1ba426c814718ad038e0008515089e106403480a90dd2176c25c80d98b4a18244a0890d09b204d40a3809186ca29b41518fd080d302a40018001010613f4034868901b2037c092842d02e6024452b80e30db6118c396855d130633cc45a85d3030e04d45b240e3800210b4071810482e7000c1dd8068820b000427e86fa81c7000421684fd023a300206cc003015201a4344800109fa0364071870d0816361422e4069800213f40828069024a024c2168173132a1c320b9c001085a39f2034c105000213f4034894b0e1901a60828a5700d1041600084fd020a0494049842d023a05cc4d38b6482e7000427e8bb4823b05cc1fd8170820b0364071ca5701c3000427e8b07096a1034205871107f617e46528b65085610b435740d994ae000427e8e511e9501a600085f71e95014e00981048037000476b84b88007000c06c80528007006c1f98069003a02a400d800301061bb406c80e101c604442fd83b5000203647e581170fd613a400d41178fd6098a088c6cb16f2283a071c0690006038a076c6350ede1212071c0010a2a0ed405283711afa2dfa070c069003a02a400d800301061bb406c8001022e038420486cb07da1cac32689810baa2aac1c440e1800601a41da837080d3006c1f980030132000428a801b051202a2001c01b07e6006c07180690006044400e80ed01e60fb45ce884b15aa21f44a089250c1633a407040ed81b203b4204411181b203b42fd8bf30fd600042c2833715a210c43b785c306be18d411386ad0b4503b603480030152006c07181470dda036400086cb0e56260c45a8b9d0c720624079858500ce09cc64282090bf6086c0ec8b6d0b8a05ec1e8847b0b4501a606c80010a220442001c00301c6036400d80691dfa007450780ed127a07b412840698dae000c1da8003003a006c0718069173a2b541f689410c1a282430540e18baa14ca034c0a90036038c076806900e6051c376800101c202dc05c83ed023a260c4bb882717260d2c26a84d719d215443328e4e823b006c0a380a90dda0004593879b0e561b0c6f6865d0cb6))) (q (q (ReplayFast.packedGroup 6 0x3ef40808d2c80d3001400d800301aa013414583f700d20384064862902522b541f7802f12823e6c1d98739174e157471e40e18e32295c00084fd1d2101a652b8719000213f400280a9000617dc27b8c6f0c5201a469f40d594ae000406a87190bee17146de40d587ee006a043c00109fa0932029c0a9000a00740018ab3128e250445a8ab90c8a181c4b18fbd145a41c43268a3319e5006e00183b90035013e16089ff0869006e00d8001009e145413c8cb300a634040c781d907ea3042029c01b0152013c04186ed000214540028d4900a636bc00089be80a700042068515184a000a027c01b015200140018053009e037c07080e300a6013c070801b000a0004495800309fa295c07984af010e1b6c06a40f394ae001402780530152006c1be800112560a6400084fd159236fc65240e184e63a345d7404f803602a40028003009e038407980e381c62e7456a8af712822604305860d0baa3e82070c01b0152014c002837d01c2000449582730036000c0548c851cd60bc41e883d907521ed47fb40e38006015e2b585611bb5013e029801b000a0004495800309fa295c02b804f010e1b6c386840b01ab22fc6d74087800a03cc00084fd0152000c5e4818700d32cfc2e1405387ea006a027c001160d006e0c080050152000c00d80d5009e037c02980870766038c305860d0baa16ac6848ac1174e01a433b867f0586040435d82ff1dc21caa034c5d500d1038e0018783000615ac2b0818101aa013c02980df003601a456040b7802a155a034c0a9000600041d98c3d07860f0403481010e5a2f5458589790276050443e80b680d3001405480031f7a1b1c7704053975e07640b78d9e809f060400d80050152000c000805300d219dc33f804f01e6021c305860d0baa16ac560810105861aec3958979130622ac45a83290316005c2ab4087800a060407980d50036000c000893d128e21f445a818b0aae00541d980871879013e0c080d5009e03861398ece81ab001405480030036038407180d50565038e0018783000615842ae80a920ea38a468482731cb5038600d80050152000c029806901ab19dc33f82030d76034e714862e81270fc45d3406980061e0c029c01b01520014001800100a61cb44bc898310fa22d43038069056633cc2e985d5012603cc0c3818b076630f40a083c3016f296c118406980360014054800300a61cb44c188b50c0e25e443e855d00d2013c079818703160ecc61e814103de021e1e1823080d3000c2b080a9000a014c39689811556260c45a89791156006c00085db00d203cc724818b07e22294526855680d3000c2b0855d13022aac000892b04e640bc1d983f10ce20f62029c01b0152001400186e900a601a42e985d5099e024c079818715aa2bdc4a089810c1a3ef42d58086812702a40028001125609cc4c88e2300bd01a6029801b01521ba436f80050002182c49e8947116a181c03480f30316155c00a8017078901a600280a90fd21b2c53c405f84e622dc4af4053800615ac2b0855d003602a437486e50dbe0014000804f01e6125c7de86c712f2260c11688ab116a155c00b8328809f000449582730a71006e0548005000224ac00184fd14ae05d400d804f0d4a1c44205845f117e10b471f8111175d013e36d86a48037000427e875702ea03847414013973a2c14593400580060edc002811f024e037c0348003002617746e58b230ac22b544a08609020a3422009c0a9000a047c092803d01be01a4001800100361bb40a38b9d0466212456a8af7016e004c5638b931282260433b867f0e56038c06982a109ae1a6c2ea889d0695006e092800101260b040b7836506660d62002c003076e014c002801b07e6013a029c01b00bd013e0008515014a2dfc1ab8779054a2d6200dc003076e02a400286db00d2000c000801b0bba03542b0856b00a624444c18be90ada07f4395401b800a01a4054801b0db6000c119804e803700140be8a4f04660fdc00d41fd8d32264a0bec36500020a9c7e8833d097a30fa00dc3650152001436d8003000224ac0fe824b040e19dc33f826302fa09442e2801b09761ab45e0426386ca02a40018fa70b6224f44a08aa31572128c3178e2914ba0bca128c00104e605f422b85c5043a12e47a785970c29092e034800503fa000449583650ba6176c52782a718b60bac7b7835719b9081e054872d13022aac6798fa70aba05f20fec00109c905f60008063925600ee1ea8c84800b000c1dc8003076e018c0be800507e6000428a80a306e206c45bf81590ef237044f382a503fa00ea0bec003077205f202fc0010a2a02945bf881b081a017c25a417d8002018c28a8005014631cc6a4406380060edc00080631eba05f400e80d482fb01a4031814500023d74054800301aa158410380530dda004c4888947130613645f4872b0cee19fc06940d5815201a40a280031b96182c3d589471282014c4868ab9020a1e6c47d907315061b940be80d4840f00044958063000a01a42ae8461081624d41fb819d882229b2029c0a900d2051400188b5164606240c387ab020a239c6638dab12822ae4029879b032719dc0bec67f0c5d014e03480a9000233d402986e5008a109a082c3b3017103560548003198e18bc4a086c316ed02e61f78ba680a701a4054890d1572134c1ca80b9107a014a031c09100c5) (ReplayFast.packedGroup 6 0x21f44558aa306520a440b7804700021b3407b85b905b23de46b1903b007e364c00a8aaf15dd011e13d836d0b82011c3ff85f51bcd05be498834f12e104a613d8de9030d049600086cd01ee04a2088c09101560db406ec0e715ee260408840ab8002024409286cd01ee037405540e185e60a4419440ab812202ac070812502de06340c781910fd627ba0c8c0010d9a0ac45068c3115ee1f546e3418f87be299c1ec8573165e026c53e418d8002024436680f70d0e15c47ca904303030bc45978a6682df038409280ab02fa0604000827b012205bc3f787190a5216fc52a41818002024436680f702fa2fac34389791156060476f8a3516bd06065338325165e0bd41ad417d800209ec2c187f90b7e312a0b7c0010d9a03dc5f58687130604a6014903a824b0004055884f01c2024407b8125024e1c2438585270bb632dc3fb85711f2e182c1788947165e22d41c58643077e3662093c00118fa322439e852702ea2d7c1b08b2f0cea0e2a092cc7d109e1f3413d873b111639c40b4811f1f460f8a08fc5d114cd04761488c4e81c302440738af713020384088c84b1156043600086cd01ee071a070c001015602440738ad512820384384888b0e161c141dc87f7196e38b453185270c36183c38f89d30756253a070c0010e7630243e687ed0aee183430588670b4e382a055c0e10155004600086cb01ee039c42588ab064a28fc20783c107060044451862b1f0603ce655830681c3000404886cb01ee038406ec6db0e5625e44c188ab116a0ca414880dc81c3024407180e101e60bcc5af80f980020a4409a8e6c81e7387c39140e380021b2c07b80e710962bdc4558981038d038600080910d9603dc17a832511622bdc0738c7d01c2038c59789ff05ce19d41c582a901e60b92071cbef05e1038600080dd81c20bca055c00101221b2c07b80e301f22cbc16080ab05220ca44588af7120a039c086888b06ae0aac738838b04460374233849f0b2e16e45b6410d9a622d7a055c09101c603e41608b2f021a222c1ab863705e6019c055838b071a044439180b10002222c31b870b0d9603dc618884b140a2d044558a3f114a22441928329060e0a7c234840509390446502801081570efc0088723044603742cb83e916d9004600086cb01ee02ac07380111096103c4558afb1cfe0ca2086c0e30e761cf40008e1f16be05d429382f310ae1c8a07cc2ed06b6222c15680ef92620d62071c00101221b2c07b82f5064a22c457b80e3165e0b044ff80e70cea0e2c07782f305560aa431a80f3862e003a077c0e10001039e000807f1861038e00080910d9603dc17a832511622bdc17880e180ce30c2054c36505460a9405489311be50246016809101ab0d941ee83d707162cbc17680a9965e0d9415382a5126229b41ac8a4f0e220c2c5a280d50e350246000802d0d92024436d872b130622d40708365015200041b2807f0316062407a81350aa62bf2070c36505a60d4c5b940d597da003a054cc5718fa05a41858359067a2cbc4ff8c3b079e0e2a048c36501220a8c1698c5b06162d145be82ed073e18d41608cd7015102461b28a6d12620a9419e835105d900b6000802d06ca0f7474f80910a4e329a048c02d06ca1f34539873a805b00b41b28ca680d31fec65c402d8002006c0168e9f0a4e17bc1b280690ff61cec44582a71ede0aba034c01b005a02441b2875b0152222c034873a81530a9c3294069803600b41b2873100d236541d6409188260002034c001003600b474f85270e6229b47b18930805b0d9415182d306162d145ab839f0c6a194c196802d13a9006e49a8003000b0d9444582a7187e0cf2001c36514da355c49840018002001400183b90b02039c1f98003076e006a026cb2d0461006e00d836b000600040028511009a34040af83b91acd013600d836b000202940028511035616f44df8778803701a40488005009a006c591884b15462bdc4c080a90fde1724000851100061d7414385811a5502a600180a9009a04143cd89d713620fbc3cf84c902023e7c31740c1938a1dda048c0030772001403485f500021444747406987ee000c1dc8069000a17240008cc4810f1cac041c0c12059002e668800a80d30fdc1198001000a144400180a90ffe077a026c0870106006c04880050bd616f4122804d1a0601a2043c001000a14442de85eb048a295c0438ca5081a12c2048c00514ae16f4048404d94ae00142de80010a22049421681fb09e20474026409180021b640028c1a80d33a6400280010b7a091452b85110499006e119806907ee006a034c001000a16042e58511050217b430f40539cea010602782f080370004002858101f10016048801b07e608cc020801b0106177400280a90006014c30589411572275c7de81010e5a193433b86bb0585014e020836b0002006c052855d07ee014c1b58001208a14540868d01031a0b041b0870f07cd014e00090450a2a06440d5404180360fcc020404d9a0e1c32020c01b008201a42ee80528083006c0018069008201346e583ef0ac215ac48d8d5c8083006c03480d50bba000c0208f9b0c1618242b58b148083006c0a285dd015200140018001128e250445a8521121a2ae4303818703123ef40778949008a010426c825f07de41c459d821481ab000c06a8f9b020a354a06ac0050152000c4a08ab913ae)) (q (ReplayFast.packedGroup 6 0x2078c0f100010b26202800081ff03fc00042c78b5a0002162c5af00010afe3628000857b1b0400042bb8d720002158c6cd00010abe24c8000855b126c00042ab893a0002154c4a100010a862dc8000853b127c000429994b2000214bc9e900010a2e20b8000831b1b2400040918002011c048812b025e0dcc0c687cd109e226414585f5052e256c1dc827b1f910a5e3e68a10851700040238091025e0dcc0c6884f07ea0cd41eb838b165e2fe20fec27b165e076c145873f144506360008047012204bc09580df0b7206341dc827b07ea1fd42fa889912b62e74425887d193209b20c6c1fd031a0a3e3fa8a1083fb00040488047025e0dcc09581750e163a7c100850b09f20a8c27b80cf02fe19ca0c6c0010122011c06f83f1031a0a3c43f8ad5030e04ec20781fc851f000403b804701be0fc41dc85b9046e0a3c0c3884b081e21da147c3f102760a3c0fe418d8002011c06f8091077216e4097818b109621f411b820d03190a3e0008047027605041f885b901be3de4497823685170dcc178428991160d6a132c3731bed06362f7827b04da032462b4091808e02441dc8026812309dc023809104ca1fd42fa8289031a01fc125895b1bcd0a261dc8f86831b011c0c68bfb04ee3a32125c1d9049509961fa8090849709dc60b420784023d62048c36d008e3a94498873f1b7d011e00080470122092c0fd887f1282081c07a85af1902183400e823384760fb41c88ae2840f000402380910496081c12383f507da1b5c53386cd038a0ec411941fb80022b5455c81fb0f6620543628d0b113e1cb2103c0010d0e15c4103826107ea23c44a389830b4e182c593872f0f1212542a889f084970004048824b0b5e03d4023826504c213ac4258ad510fa250411d82370c1a0e441e1801d15c505ae555816b030d099600083730122092c2d7804704c2098c3fb8b171812149c114c70304520a9c4ee8a6284c711040004261840e251c640424b808e0fd40488213049609440e2825f9552299a128c0010fe228ec530424b8002110436b421380020fb42b8820711e2251c640860b0b4e030407b824b1b161b04369848f04a2212c6b88b3b10a6084c09c8d4c84a300044a38c810b4e15c430583f50f662e740c38a310f120d1c1a4867d08421d9c333424d872e0ca2125c00101ee062c42583b3115623045a0891b1122154422584470d0a101424a8ff282d70004306855f0ad210fc0b5849a844700045a0889106520c9417d8223089a15d4201829e8447000431f8b670d1e101432d844681830dcc1624091808e03040488223048b0fb41fa824b03fe09142df424b80020fb407a8b3115ee2604000807f102a0ec4674823316821b140aa8ce717a9088e048804707ea092c3f98bdb04ee088a125c0c10122011c123c3ed048b0004364840f15c608ce1198b4083f707ec000423380021bf457b89810e5e205467342238b9a0b8c10ac26114cd07ee56a8ab90f661cbc40a889e8123030402383ed01220004343824713061cbc39686c5030b37c40aa40918002011c1fa80c10d0e02440fd807f20761b5a048c00101821b2400080c1008e1a1c3978983116a25e445583f501220ee40bd80f7064a144c1a1818500ee13741c68db2840f000445a87b31ae1024600080c10d0e011c294820307ea17d4048807f0ac5024613b8091182d080e00080f5002507f642988c082f7099457e40c1818205ec02383f50b7e1e8c53485591519077e2c18c1c818305ec02380c107ea29fc53441d784f628aa060c17b008e077c0eb83f50f4629a43f187010181075e0bd81d7077207ee1328a6683f309dc74041df82f6011c1ee86d707ea17d41eb838b077209ec7d2417b8002011c0bd812d0ff6142c44c8bdb01ee1b2c2dc8c5103be30c4425887d115628fc11b86bf1b5107be3fd85831705077e3fd807f11d22e0a0bdc001008e05ec07b83b904f6075c3fa81df0a163e1c53f8a5510e216444258bc9030d077e00083b901ee011c0ef88711ca9063600083ed028e1b2c07b8ff1109621344558aa317c20c941a2834103de06342b2841b1212111c2028df8831b000436580f711560ca451f8147037a06342d9829d122620420f7c001083e20a43a1855517a616cc48941df877209ec10e85c11e9e36ec0fc8c16812302447ac418d80021b2c4558a3f064a06f417c876482f7000402383b904f6063408e85b903ae1fd42fa8899173a212c1f6887d046e35c41068b3b129e09b40ec817b0162332a0ebc3f5008d0646100827b12421c8c818418d800203d408ec3b904f6063457e411180021cec3858527196d02ae5af8361062a2872048c1f91ea5011e00080ab06da0444048804703ae063c08e81910fd617ec3d1835f0db6293c70d8b84823b0474139822a823b00041b686cd01ee04d408e816e83af011c055836d022202440be818f80021b3407b8beb12f2260c45588b5030e0c946c983c1058d06360ed8c16808f0004055836d0222024436680470b5a40fc0eb818f031a3bc20c7c001026a05bc1488e6c831b000407b81bf17ad011e000811104f60244055836d01ee011c2c186e7031a16e40c781d30a5206fc80e41d3840205d4136418f800203dc13d901103b608347e38237070e21fc5cd9038831b09ec46581690432074a023c001012202ac1b681110d9a03dc5f5868712f2) (ReplayFast.packedGroup 6 0x55436b418586d239620aac1850032055400b87090fda0edc278c36d0e75005e1d980f707e22d0446088a509d224f44a388ab116a0f140c38607007e28b400b8813063e0af4183415580320edc0aa418580320edc1384019803206144c188b512f222ac01084f10dad13f62748d7089e303dc158872089cb3e6c76c84e50c19061600c80210dae0fb41588fbd030a1caa275c5fd03862cf2274cedd09cf182c30685d509cb0c5448d44cf82ea337200cc02100321b5a101c72f0e5619dc33f86df0c5d006607b801900420ee42678187031604d477882b10406204c4c144cf8562212c57b88ab13023ef43958203095e040446783fd07820c92257c5fd02ea2db2191c60d14820a7200cc021099e13940c3818b00421b5c1f789d7026e33ac00c8017056222942738979115628fc19184af0555139e1588fbd052e1cac33b82c30d3e1a8462f82aa89cb008436b8af71302212c45582b11f7a0a5c39586771f66132a25ecaf7130212f226fc7ef1ac9135e1ec8c84899f03dc36b44cd9c8a179a25dcfc1097512f623a86d6897312e439544bb89721cbc395867f1f2112e615f82bb14610be617c8324885728fc154424980120a2a010c3b7004102de282824880af0a5c0928982804303d401080b708560b1425c8f41173a2b544a080570c1912e61fa80b68857008428e80b707e60ee40eb43638a3a3d1a05bc02104e20b141b6884f01ea0d8c3f681550bb6182449e887d097208ec05b842a89730fdc3f6442b885629b44988059054a37821b1c021142200841b680d904e20b1407a85db0c1224f443e873b111608ec1b180b78c12251c45a839f077202da215c88b06c701641538de0869318244a38029073d09c628e87cd196d05561b68e58827f03d4162887d046e050409d880f10ea0f0c66540d98e16141c51b40218042036409f82bb057e0fcc07a82c507660fb45a08ba70586055433b872d12f2260c43e88b5046e289c0c3413f81ea0b14783818b030e04e409f8d71145a0d2400c849a81b3008416280f501b210ac1388363096f0d9402c80a905d50d8e07a82b1010612ca138c0d900420b1407a827105620d8c259c3b3187a0f0c1e08a49046d09c607a8021058a10ac1b282710e220a9c7b6442b80ce2544495427181b209c21b1c2b106c621f44558a3f046e0c9414e83c704090d8e4bc82039c5221ba06cc021058a03642ee8add16450366010815b07ee1c641b28cff00b240f400782a503f90086259802101b20fd43f783b9010d036607a8203096219dc33f82bb01b109262c085f2810f14142c08248804312cc043836500b202a401082ea810f021c07a82b106c61b6c3958979130622ac45a83290316061c303801702820ee44a4436381ea021c5348083856211d43748082810f12cc04382710e220a9c02c8a0284e305d43104087810e036e38c8a68810f0ac407a80db0db6021a06dc4b30b7e1414100817509f210b421584f704e20d8c06d86b3097a003c7ec863484e308040ba8505165e09c41dc85f284e316040f0859f04e112ce1f984b2832711645d38193096b1cb439782bf02a912ce2598b2315ee260425a83f7096e1b6c527872d0e5618dc33b82bb099512de1b283dd07ae0e2c1dc8b2f125618c41ad44b5856202367de808d13ad12ce5b783f714d112c63768f8d173912be353830683fb40f45ff401181221fec0238011025e2264096837303ca05fc6cb9059111507963fd827b0b062b4455681fd139e09920bfc1e502fd004604887fb008e037c5ed850b025a0db425086cb0396039c42588ab06520a4417682f3058200420e5c2770b82072a250c36d17f60b046cb8db7111500064d48000893f39b4000449d90e2000224dcb610001126645d8000815b02b4000440f881e000224bca0d0001125651d800089273de4000445b88b60002248c5ff0001123e4618000891b1f74000448ba0ba0002195c32b00010ade15b8000891321dc00044878f5a0002242c7b30001120e53a800088fb2b34000447b9896000223bce89000111d6241800088e74144000446f8aea0002235d03b000103f607e800088d3208c0004461970a000222fd04300011176475800088b320540004457901a00021ccc3990001115670c800088a739940004451957a0002095c12b000104be0978000889f338c000444d97c6000216cc2d90001056e0ad8000888f1b5400044419f0a000221fcf83000110e6378800088632ee4000442f8f260002214cf7b00011096798800088473cb400044219e52000220bcc710001104e66d80008823245c000440d91e60002205cd89000110264f08000880b2a6400044038d7a0002200c43900010f9e5cc800087bf3b7c00043d197d600021e7cc2d00010bbe1778000878b30c400041bd837a00021ddcc0b00010eb64638000873f30dc0004395990e00021c8cc7900010e264ed8000826304c40004387978e00020bfc17f00010e16297800086af14a400043538a4a00021a8c52700010d3e2958000869b1404000434b907200021a3c48d000103d607a800081ef03dc0004343892a00021a0c48900010cd62488000866716d4000431b8b66000218bc40100010c562d380008627123c000431189160002182c493000103ae075800081d303a400042ff88d60002072c0e500010b7e201800085a711a400040fb81f6))))) (q (q (q (ReplayFast.packedGroup 6 0xcd46f682a90c761442061c18d054225e443e8a3f1546124c11b829d0f7e2abc06183cb12310d364838883046d0cd631e8dec859b1414622420f936e240c14e420387462162039c27718cd001e31686df028a0b4c14e890711fa22d44418b931f72060c26a8a8300e6109c4708007105a083c220417b870e101a0b9c6e9089a260c025c8b5008b006443340038772000a00cc963091a2ff2001c0030032012c2d282c70542160414080450a0a14bc63340458032012c1db831b02f6000c0a2834d040606240c380e501e20cd44a4804509a6178c165404b82f60fdc0bd801900060edc0258173059a0fcc07a85050b0224ac0c685f10e3211c41f383df08ce13da238c18d0cee19fc23283ff09360aa41178903136e34da025c17b00060edc00c818d028a0d341018187031203940788949008a1354294872f12f22a8c0828535009505ee00183b7003211c42d282c70542160413d80b70a2e11344bc88ab0a4a05ea238c003076e24ac00c847102e616042828087016e1ffc103846501ea06341ff82a90936241c36d8591116a34c4564447180060edc00c818d098e1cbc4bc8a3f08e203d416c822d055204ec28ac1411ddd11c60018019031a131c3978979115605cc13d8581076e11c40bdc92b031a14540bd80f706fa038228bc6ed0dd21452263c003003206343bf84c7103d14562c08516898f05cc2c083b700061bb4374851700061ba4376801901ea1454263852a82e705cc0018019031a2bcc55d4399927a2a8c3bf87c282e7000c00c855d02e60e642d282c7054214141408f7f0a5f187c3ff85f08733000c00c818d0f061cbc4bc8aa30f021f0a165c1050a6505ce0b98003076e00640a282cb06620d340c3818901ca03c44a48045040614bc18d8335073114be10182cb06620634297872f12f22a8c08289290a6a38ec2bc45359362135473c818d0bc6136437283ef0c5e1e7c58f452f84061354294c6770cfe132a26ac6df05a613521ccc4d30bc6248a101c18d172625dc101434d831a2bdc4c0820286630b1c77f42cb831a250455c8203820a080a0b9c55d076e24ac0b980f701ea00ea0b9c55d00060edc4958019031a0d340b98505016e1694198872f12f228fc16543318a0a15743be846507fe14441544173869a157400183b7003206343c1872f12f225dc51f8b9302e60f9c14e82ab06360cc4491854b0a92145c37484d082e7000c00c818d0f061cbc4bb8b93069a09ec2ae83b70732169418d82a102e6145c292c7ff1d010e6617f8003003206343c1872f12ee2e4c4bc8a3f069a15741db82a90662149416c81410731149613d84710a2f24ac2fa805e8a2b063414e8511920626dc3e144718ffe28621a6c55d000600640c682c70ac215ac1a687830e5e26045558470869b00641638003076e24ac0c6834f069a1cbc4bc8983130228fc45a8aab053a14940c3434d8cee19fc232834d07fe0a7424d8a3f20e224f427444a9831a123e1638aba88e318242b085331c521e221fec06b157d0cc629b8173924615242a58172839f1e5c2384155839e099a02dc2c7092e014e0f6823a8007016c28e8003076e05541b68bc28007016c28e8003076e0fd41b683b91256014a165c2cb0551007e36588ab003e0ca417780fd0c96145a00fc6cb115628fc177832505560e0c65582d3003d0a261b984a883770dcc57e8b2f05d60a9c198828880c71604031415587ea000a02dc0030032016c3658221027f123c1e2405b8006006440081551e7e016c1fe83f10a2204ec00c82c708ee24f407a887d046e08ec48c81bb027d144607a801918ea11da1fec3f70005016e001801902aa0edc40083690e76222c1538ca11bc1005602d8b20800700543fa851d00060fcc38483b70a510cf636582a110fa22ac5518d6f1daa0c9421486410cd5000e00c833d0d96000c15080f50966005419e87f5000600641db8ecd065703d41f686cb173a051c425849f10fa28fc195433d802a0edc0cec51d0fea271a00ac00300320a8407a80150d962aa41108187031615047b984b2802b000c00c82a107fa0fcc3848369076e38e407a83f3028a1774304893d128e21f445a823b046e060c033801501923ee40db897c81930da438485151bee0da438481790616032449a833d054e06721fec0190006098c15080f50a22007420b893d10fa2a8c11b83c307f9144600c82630e120edc28843fd87fa30f4466874b11aa2c6a295c0f5030e212c43e823707660f0c61e400380061fd428e83b91bc914a61b68a368007006400180f70d962aa43848221030e14a40a28507076e0a32294c00301ee00643658221030e04d41e2806715521c2416385270a0e17f427b84670646157400e8273116e3372293c0f70d9608840c38135058e0edc1b68b5f05ea0c94458890515560a74292c4c50c110886163884b15aa2a8c4a087c30f02105a001c155030a055400183b70e12088404f852194a62bf2110c70906d224d45368221058201741988de0844305e457e8b2f0441146e49581028a2b0b0469a8de30ee9000e0aa8709076e0f6c57e8003013e294a288c92b126a000a271c09d014224c4271415584c60062010c3731dc9006601086d702aa0fcc07b851502aa006401085111e822e7456a894109f914561fa81548a270c543ec45118b9a1f3428e8dde8a03141c65b41558042) (q (ReplayFast.packedGroup 6 0xaec6f6865507ea000c2bf87f906ca38b431a8b45096e027c02c80ee80c7000c2bf80010ff20fdc0c3818b00ce00e40a3805f810612da01cc2011741000600180010072018c3f8805f00e6066c554826280bf000c01c80630fe2017c000807303360b1c1c884af103a1b2c06c828910962b5455189410f86183430485430baa15f206cc6cb058e0aa4217890705b623ba039c0030072018c0398395047901ce02f803900c6000c3f880010a3a0ed46f2406380e60364031906308ed066e28e8bda81b301cc02f80390b1501ce02f807300c611dc0f1894680e701cc02f80010072000c283870b01560b1c256813f0d96212c1a48a3f19a6119c14e40ab8ff62f6a039c073072a018a039c05f00723bcc2838ec480bf00e4001805f00e60b1c05587f101b22aa45ce8ad51282183400e89a081b302ac00180391bd502ae039805f08ee251c45a8b9d00e6017c23b8947116a00e400080ab0d96062c03381ba815701cc02f8477128e22d449e8a3f058e0aa414e82ff030e062c0cd851480e7000c01c80010a3a1fec5ed806307e60db4525406380720004001851d0ff60fdc5ed405f800600e4000806300be1fc47138aa90a01017e1fa8073000200e403182c700060614365834901b2174c2c2892b00bd01ce000803900c60b1c1fd85df030a01ae365834880c7000c283857f0ff6140403983fb015500e6000806b00720b1c1ca8063059a0e440ce8289830e04d4778419d858e06344258ad515ee28fc4a08981053a1824261844c80c701ac01c8395031a12c40008003033a0a2400e853a807301ac00080030afe00e40314143841617bc7978b6c8073050c13b8039059b0634374872b1306078e45a81bf87fa061c210813b1cc1050e1668983089a2ecc0f140638002050c13b80030afe00e40358001028605cc0df80628287000c2bf806b031a00040a2818710962bdc4558981089a1e6c39786e90dca37b43f9863f06523482035c18d0002000c0a1806b058e0e442c283a3088213ac1ef884b15aa28fc4a082a90c1a182429b85490f1111061638391031a11545eb442b90962b5457b8a3f12822604154829d0c1a1824395872f0d3e14dc7058f6a87bf09cc664818a8747050c03582c70722063400182cd120e251c154860d0c1214dc2ec857c85c30b1c0c6846919e225041708b768723007461c42e38a0a081a0a1c00100d60674144855d003a24ac171814309d62eb20a1c01d058e06340018c270286212c1c88a3f0bb20aa4195c5370af90b8e0358289003a24ac2ae819d058e000c0c680010a760b8c1ff84e1127219b414b83a30e550b8e0c682a9093628fc4bc83de85130b1c0c680030c1a12a4191893d128228fc55c82a90e5618f434f81f58cae37b20cec2c7031a00040018803033616144958eb704e6177c6788447127a250437186dd147e2ae415483350e5d066e163801d0c1a0c8c4a388b5030e062c43380bf1c8901ae00080030afe141403587f3015717c47ad406b8a0a000c2bf800107ee081a01cc5c105c5001e4a288a2800300e4003800301560ed42c2806b00020fcc5ce884b093a098c28e80748003000c003806b0fe200e405582a1033620bc239884b1fbe062c3a282db0001066e035800300720ed42c280070a3a109c0cd807584f64072035c00300720ed42c280ab000e0fdc035851d0ff609ec2f7862480d70fdc15084770bb60fc449e8947092e103c43e88b500ea01ac46082371da2061a055c039000e162c0018007015608f20cdc33d1096066a055c003000e00e41da84ad0d961c2c28382a107ee07bc1a4813f19a6212c233805b947e0a7201cc003000e016c49580390d960dcc7c982f1054e2c741fb83f513fe02aa01cc05b1256000c2c28007054206740fa87f111362164195836d1f263c5401c8c0283eb000c150800700b6067449583f707ea0db47c982f1052227fc0558c77085e14741ff8c4481570db462b82a7054605a4055419d92561614283828908ca0ffc154842f120e0a444418f9304660db202dc003000e07d4365842b00b61fc40ce8a108857000c2f041f5800e07d402d842b0656067624a819c8857000c00381f51bd6016e001800707ea0db402d851d1ad1016e23b85db127a21f402d44278a3a01a20fac003000e08f400382a107ea0366283800306da1c2c06c81850ff60d2400e8cd308ce0c8a055c88b015618d2003c2a10006063421380070856030c395872f1766083c33d82c3135a110411781f5030e10841fe813b108107d60c682a1109621f45518493075e07d2220c2a1162226ec3df83ed0f3d10ae003818d0542000c061872b07bf0e8c3974007831a0a8400382cd130626ec395872f1766128c32b8952859b22d40cdd0410225001e0c682a10006001c0a28b2305b22bdc1d18dc6800f001c1f98427031a0a8400182cd07461cbc1ef819b12f10e8e10786570745083e34f820f1a6d0b364958585031a0a8424d872b07fe25e4270819b867a24e2003c427031a0a84003807d045a062c33d868310962bdc43e8a3f13023b5414e872b0d3e0b0c4d6879f12e5001e0c682a100060b340cd8145000e2c8c37282d9066a10ac425419b884e000c143819b0afe141470042cd80060634150849b0e560ffc4c188b503162c8c033819b0599109e0c682a100060fdc061872b0e5e1b8c36e86b50747) (ReplayFast.packedGroup 6 0x2ee0c680010d0e15c4247409f81ea0634061872e809706347da8000802b09b400a894e808b28fc66582ff055900ee11d8feb055100e6830840680070c94102829c8003000407b80f500061b5a00cc0f50dad000e00080f70032000c131803a8007000c01c800101ee20bc00cc0190072000407a80f7008a0fcc24a893e808b000c00c8039000203d42bf87f307e641a200cc039000203d407b80030032011404f804b076a161413984e304163cbc778404b828a0cc40258946813f006401c800101ea000c3f983b51229012e45a809e808b006401c800101ea01141da84ae808b000c0008039003203d402282c7031a03c41da805f013e212c56a8af7147e25044c0804a813f102c089405f99d6044a025cbb30e561cbc30686090cae1524117857d0d3e14dc15740458afe1fcc2f885051eb500660c68039000203d407b800300760b1c022804b0a7600743068947116a006434b404b800203dc07a8039008a00ec1638365028a17745d88067020501161b287190f72017a01dc00101ee03d401c80030afe1fcc6904039800203d407b8003007200ec1fd82630ff6066a01dc039000203d407b8003084e012c2568477128e22d40228585013e138c01d409f8bb60b1c791807d891a2dea025c039000203dc1b480f50a36000c01c800101ee109c0c284770096251a01cc3f500fa00e404f84770dd21c5204fc07d00720b8400080f5076a2f5a01cc07d1006000407b800306ca027c0b98038813f16141018f928073000407b807d031a03d400e8417128e250401c8ab902ea1cac36d851880fb000407a80f7000601f40b983f7050215fc2718142806f00dc145407d800615fc00080f507ee0b8a02fc3650c02003c1528ca103f900e607880e5116a133443340018006000401c87eb00be01f42c28337013e045c09c8b9d10962b5443e894107b202ec16286090c1a175407741399c4e0de45ba4117813e000c000803900fa017c2c280bb0fd608f45ce8ad1109621f470280c7858a08ca04fc003000200e403e805f0b0a0cdc1df81bb01761fac384835f0fc23fa42e9823d1c0a0b143048947116a027c4b7407d8006000401c805f0176007403e823d173a110c56a89410c1a0b1405040bb8fd615fc1b18a8d15ca1f6c2df855880fb000402f800300720ed47f4405f80720004001813900fa161402f84b10562140a02fc001007201f408b8a7900fa04e405d805f000605142ee8dcb030e212456a8af7172625044c0860908b6407c06384d512a5045e0018001007201f40dd81390176017c3f582c5022e0dfc09d86db033906ee2c28860833b0ac41af8c130ba60bd42a2860882770ac4162846108fa126c2ea832a827302ec01c800100060ed42c287eb174638b4386411f8e3217dc63441178b0a140a05dc05f0002000c01c87eb00fa16144958e2d10b22b443b780bb069e2f7c2328249086902ee2fb87e480fb017c01c8001000601f405d8443014102fe15886d681430f6419b80a10bf6045a05dc07d0006000401c809c81431fac702878c813b1aac533407d80be00741628e5f0c19018e5d38b410c5e040403140738bea307202fc0010072000c2bf83370f4a00fc02f84b105620f5a02fc7eb14d616fc3e5403f8afe1fac6aa4039807e000401c800300be01cc56a83b5128201f42ed8609058a0fdc1fa80bb013a0284498811e8177161426b408782760bfc269407d80061fdc2838e2716ea0de47624073807e000401c8003031601f42c281bf094d017e00080390a3a017c1fb81d680bf0ed401fc03f15aa25044248b93000200e4001805f00e6021c0a385db0dee182c30484d9003a031a043c7f703c6161412740738fee14042ed860b0aba38b4689405f800200e41fa8270807f000401c80030fee00fc2c28e2d1a262e744d9403f8316061c01f81391c8a219a01fc0010072000c3fb80450a0100e6001803900be00fc2ed86e900e6212456a8af7076a2e4c4a08981196a182439580c706261342039c03f0dd200e42ed805f0002000c0c5809f00fa26bc039897713022e4c4de8aab196a182418a80c70afa13442a682d30fae0fc43ce403f80be00e41fb803f076a021c1fa8bd6810f2bdc4c08fbf08b60b1421582bb1abd00fe02f803907ee061c0c58421007e01f404381391cc1021e01f8aa717ae021c15d82bf058a02ec11b8e2110fe18bc55c8fbe810f0b1405f80bb069a0a7202fc001010e067425e819d07ee00045ce818b00ce017a0cec08700720fdc001819d15aa25040f18585125606ea0f1c01d0c1a182c18a8338833b021c1fb80030316019c0ce8585037709cc6428e6b1196086c2fc8fd2833b0fd401c801d0316019c0c3800307ee39ec05880bf033a0ac41918867062a382c30587e90c9a24f436e86e3147e0cd4155419d89ea0d94581408780720fdc00082c5010e176c0418609092e251c03388b5173a12da043c039058a000c043884b15aa21f44a0860d0c1200742eb80ef9e4a15f2043c001030e062c033808701de0fd405940ef807e00e416282b10a8200a44a48907017e0a72043c03907ee0fd400e82c504b639ea01cc0390002000c3fc83f7076a021c3748b7b013e2bdc4c0872b0e5a0aec35a409f830e10841fe865880e73efc25c406385761caa01cc0030afe00043fc83f700c62bdc4c080390dd2020c395872d057e))) (q (ReplayFast.packedGroup 6 0x1e6c22682570dca02f63408d9081730fcc04380f507ee004c38c85f10fe613cc51e409181ea0f6a043c001010e0204345818b15aa2504048805d1a5202e46e5886302022e2205cc08707ee0004040868b1a521b6c0c58af7130202c45d1409187e602441fb8087000202040c58af7130202c406d800106ae02c400985bf0b0633b2058c44f000102461da808787e60fdc05c8091016207340a285dd030e2b544a080870c1102e604880b107ee00040c682c7072a073461381fb10962bdc4a08a3f13021834154843d0e5d0246058800100fe0074048818b15aa2504043860c81630fdc00980b10172160c28140bb8b061fcc71683808173004c05883f70fe624540c6801301620fdc00082a107e607340a28b2309060b6442583ef0d0219e451f8aa3155e02ea058c0910dae000403f805d07ee02440c5884d17c202c41168bd505760a1c000807f00260fdc6c886e50cc217c4225855d183902c6000807f00ba19e405882bb1b2102c6000807f03162bdc4c0872b0db629a4048c00100fe062c57b8981031a1cbc395805d0cf23644000807f0316212c5518a3f00261a7c34e829d06360ec405c898f0e9e1eea043c2c50dad00b6058802c80bb000415f8681045900b61b2800100ce214c17982f1113e0a9c4ff8ffc804f28f410e8014802f1a2c2354013876e009c00b809100ba004c1098000804f0244013800101ea04da013c08700ba000403f8081008e00b40978026810f02440008017058e0982016c05d0002020402380df002e01fc04880670ae2004c060860d128e22d45ce8187017a04d45fd802983b209cc532823f1755005e1db8029005a03dc04880010ae20174009804706da04bc427813d002e062c56a894103c6021c3054017827a004c0168001012201fc09380170e15049e016809100020174009836d0052213c093413d80260db4014884f012201740008bbd06a214b2043c5d30bb6133a014c02d01ee0244000857100ba004c16384170d96323449e8947044200a4191806d00ee22ac0c387091956149c553402d80020174009808701be0edc0164087876e004c1b48091000215c402e8087109e3a7c1a88bbd0bb6182c4a388b50316017400983690002011c0338fdd06763562043c05d0002011c04882c7010e2fec646801300ba0b04000804700ce0cbc5fc4087812200042b88417128e22d40098087030604d41dc813d10021c24132413d80260da400081110121021e04882c7000215c420b893d10fa08ec11b8941121a2a8c02e801300fe01b403b840f027a021c575874915e21222043c0010a62106c2ea808715dd04f6385817504c902461db809082730b2422441258bde2db2090c36918a903263848a68812301740098091000101761f983b70026017407b836901ea0fdc57e8b2f065a2ada02ec3b7002601741fb89ca80bb000402e85710d52105a058c0b118ad02fe16482a880bb00041dc8013017e0fdc3fa8f87028a04840c188491726212c51f88ab0e120db41f780c90d96275c19283b3114a0bd4460805d16be05e405883070c5a18ac22986a10636115a064c7090192026c29041218772004c05f83f70fea3e1c0a2800100ce01dc06486cb093e3b9c0c389bb109622ac192812506020f0408289b107661b2c4eb88912065034e1b68d35111502fe00080bf058a1aa464040bf876e004c1fb828e81772d045d382c30806012e169829c8027012c20883b70176034c00080bf008e1a1c009813917aa11ac37581210bfa0ee459e413980021a1c05d801301a602fc023807f02722bdc4c082970e5a048437585fd167904e605d8001090a35c2069c0010d0e0ecc05e8af7130212d41f68ba6817b02f400040bf87e602ee05d80bf0002012c343846b0dad02ee05f80010176011c025807f004d02fe02580010d0e02fc0c5822d17aa2bdc15f82bb0db626040698a69026f0b1464640d39f82034a05fc001031e012c34380bf058a32044a38941116a2ae40c3872d026a1d8205fc00100fe02ec025827b017e17d43f7812902ea0d5c7dd41298fde17d413d811784de1e8c3bd40bf800202ec0c7804b042e00041ee84dc8177012c0008687022e15c405d80bf15761fa439783150bb2260c56088b501dd02ee05d8128822f012c0008687022e11ac36b812980021a1c11682bb057e132c000818b109a2f84425887d0d0e08b44248bd50cc2198c22482c9068608dc512825304aa202a08bc04b00021a1c05d8117030e2bdc4c082970dad045e0258145022e1fbc5cf85f10ff9045e0008077027a12ec77389828177000403b806d077202ec2b78117109621f41d9897d171e08c208bc001017615942b780ef158102ee000811713060fdc343872d134623c405d82bb057e04a4425887d0996000403680770cc211141a18a2482531b6c05d82bb057e00040c7804b0d0e03bc5918629131608bc53686610cbe0e342228f772035045e77380008177390c000404b8002045c02580df076e011a04fc21b1909012e0008687031a1cbc4c188b50096045c061809f017617d40944117831a0004343811701ca03c40928f7304ad04966778000822f00040c68e4282271d2c5a0409f8ffe0edc04f41038b8211ea04fc00101760fdc343809f17b60d5c1dc83f70002011c343809f017606343978983032207640928bfa81df00040c381371d15) (q (ReplayFast.packedGroup 6 0x43c05c8067092d015e0108001002e011c02b817500fe2fec047802880ff0044000838500ae005c0ba8047004204ac06180b300ce1c8c04d8497019e0adc7ea847880af00840008017008e015c3e48bfa80af00442ed8021058a125c0169074804f000400b80470042315c067816906ca31f43858e9f16fa005c00084330bf213ea010c027000201fc02b80110026094400080dd004102ae20b801080ff0ed4000802101ce2bdc4c08ad51282212c455805700220074009860d058e04347f44073858e1b5a02bc021002200040738ad51282078a010c0210dae009e008801d000201fc07a82c519150086008801d000201fc20b8947116a0ed400b80010f8e011a008c01300ae005c3fd801103e6170400980110b06005c13d80730bea30740108001004e02041e280ab01ee212c43e8013002e004403981ff0b4a08dc45586cb05de31046a881428157008407b8001004e02041e2884b10fa004c00b801100e607fc2d28237154628fc455805703de1fec38480c907c21b2c3ca832505521f041e38317084a001c077407380ae004400b8027002607bc0b685bf00ae004400b80130ff607ca02bc0130022005c02b81ff0b82009c008813280af0004013868b00ae0082013c0130022005c0108001008e04bc01385c103fd009e0008017008e004413d80130b0600840978aad0396009c039861316d901ce01080170022004c2c18001008e04bc0e580f70106081a013c0130022160c00b827b02060002008c3b5002201cc00b80130002009c3f98bdb0156142c0968126815701cc00b8013004e1fcc5ed82770042000407183570b9a105426f402787ea00461da80730042005c009800100221fcc0138bdb01c60d5c1354011802e01cc13b802101ee004c06c87fb01560db4008884f043a03cc3078c35002a299c1d3831c81e7005c01080f701b2004403980130b9a1fec0fc4011802e004400040738042000400b812f076a011a010c017002603cc2c1827b004201cc3fd8a18804303cc00b801313ea00840908001010203d40c5884b10fa005c039801301e607bc2c1827b05420fd424982370bea06cc106820b11723afc1364143802e2462090c013002e03cc13d858302423c1461985ef02863372090c01301e6005c4fa8021002603cc00b80730ff604840b687091dd207fa0b6c001010203d40c5884b10fa124c150801707e202b45bd8b3b028b011409ec2c9062e392a013c01704ee004c3fd85f50e12009a09bc31b0a6501ce0108017002603cc13d8583027a01cc7828c3307ea0512039c0130b06005c13d80010d16020407a818b10962bdc43e8aa3130204dc70e8072828b07141ea838a827b004c0798583002e00840998f05027a050e6118930827b005c09241338002020400b801301ea062c4258af710fa2a8c4c0813702f903ce1da8021802e004c000802101e607bc099812d13e904ce00b8021002603cc00081e5008d03ce0008017008e0084009827b0dce2fec2c18aad048a030c3fc85bf08f5030e0008017008e037c009818d0542030c395820f0e5e1b6c6738a6d11920e341de4021802e004c00080f30ff622640108133025a1b5a010c01301e61fec44c83730002005c023817f027a04b460483f5004104f600987fb06e6005c0008d9711160a9c175801100b103ce000807f002e011c06f801303162bdc4c080d901e61fcc5fd8bdb06ae1b5c5f282470db60d946ca40f38002005c02380df01b201fc0c58af71302212c551887d002605fc09b824501e50366000807f03162bdc4c0805d07e20ec406c41378026063415082688267000400b804700261fec25040f386ca41641c040d980022d0454e80918e561cb415d8ce680330ac4544401787e6004c00b80f31de60fdc06c80191c0a044200cc01901ee03cc00080810316212c43e8091026e0b1411b8ad512823bb411d8d6f1daa22ac12c86050ad22b3c2998855174e2cb44fb82bd026504de1da80f282231c2457040d9803203dc00080810316212c51f88ab01221b2c16380d9064a0e7c14e8317195630aa079c091003203dc07986cb058e0e5408888ab147e2a8c192829d0f7e0f2410241118122006407b884b127a061c12e860881e7004c00b836d012200043fb8110802f006400080f30102005a079c0910032056c00983f701e61fac53387710f46298c0ee40f381e60fdc0488019056203dc0098001058e0e5433682970e561a0433c820f045d049e3fc8e050f46298c2f689c881230fcc009812701220fdc05d4127876a024400980f307ee3fa2079c00101ba0062048c3f3012103be192829d08a603ca048c0ad0122006407b801307ee1fcc48a833d109603bc4f6409187e60ed400c80130002038c1fb8dea8033024400c80c19de60fdc1f9881c81730dcc17982a717490246048801906e6004c00080b906a20fdc5df40b980320fdc1f980130ff62072048c01300320fdc53f83731371021e3f88ef880bf1fdc6cb4019810e03d407880190dae00043458081031a017c12b4019810e006405c8091018217740a2818d058e0cc41f98bb1128200b45bb40c1800201fc00e8c9e8123021c07a83f701220fcc0b64091810e006405c801d000201fc04383f7092a0b1c38c8adb026a024453640b9810e03d41fb80130fe6245405c808701ea1b5c000807f166e2bdc4c08145031a) (ReplayFast.packedGroup 6 0x262101c001204507f60008e2a83f7000416b41f98002400a0f7c00112d907a600084aa83cb000479d41dd80021d620ebc0011b6907360008a168397000466841c9800225720dfc0011d6506ee00081c88363000470141af800226620d6c0011a8106ae0008ec08353000478641a7800214f20d2c00119f506860008e76833b000466c419b800220220ccc0011dc5065e00081a0832b00046a1418f8002359a0c5c0011ad906260008c60830f000464841858002330a0c1c001189905fe0008c5c82c300040b0415f8002057a0bec001152905e6000828482cb00040b2415d800205720bac001103505ce0008a9a82e3000413e416f80020a0a044c00101110456000811482db000454b411b8002046a0b5c00106e105a6000836682cf0004580408b8002022a051c0010145029600080a482c700045b1415980022ac20abc0010a19054e000851e828f000428441438002148a0a0c0010e6d04fe000850e826700040ca412f80020692096c00114ed04ae0008278824f00040cb412180022a2a087c00107d504360008b6a8217000446c410980022a42081c001158903e6000836a81ef00041bb40f5800206a2079c001035903c6000877881cf000413f40e5800209d2071c00106dd0376000837481b3000452840d38002059a064c00102c5030e0008a38817300044c340b1800227f2055c001152502a60008158813700040ab40978002066204ac001021502460008108811f00040a9408380020252040c001012d01fe00081a680f300040d74077800206aa037c001036101b60008a0a80af00040138099076a00041fb827d02c6015c02ec001158a0c2c1b3843a80af000447f8c65058202a446940558002046c1b381a70ef20a946508b58808f01e40378a2c80870004632810b158a13d2016c00101462cca013c3f500020fdc0b1802707720edc1328a8b01a63192013c027058e06341fa802d0ae232043438633127a25043cc8aa315720d2c39283b3048100b600083f702c60d9c1dc8279014628e467d810b1a82099a013c3f5004e000408d83f7077211fa013c3f507ee009c000816306ce09f42918c63035a31942f78055150d009e00083f106ce009c15083f7031a1a1c1dc8cc30a1a1ba4392897912ee25ec43e8a3f15462e4c5f08d63069636843e187bf08121d8c69d874b0f021f4c4848445123a010c1648400804f00041fb827d07ea002e0008367001500860a481e90245002e000851f0026042c0058c64802f00040b3850d0359004e000851f1ae90046000851f180d0006010801700ae01740e28a670002009c365802d01ee00442588aa88003009c3658011058e015c01680130002011c040806d078a0e7c3f887091096174c035c35f154631aa023c011058e01ac0008017008e008402e8273004e004403387230e7e0e7c0658e9a80d7005c010805d00ae009c77880f902de0bca02ec057005a009c07b8011002e000409782c5008e0ebc040808f078a212c61e887d1c69015e02b802d0022009c07b83f50106176c00083f100ba02047548c2880bb004c3fb8011000200b41a88cb680af00b400885db004e03dc163806a805b015c0168021002e01740e280110002009c03b8081078a2bdc4c0884b1156043412f40778042005c016805d002617f402b8001008e009c59e8009013600c4179837d0fe229fc4f983a9171901761fa8057802e00b4008817500ee017402b82c714cd017600b8175005a00842fe8b6c80af005c010802d02ea21b400b8175005a01dc01380110c12251c45a813f14cd00b60138001002e04bc02b8046804f009c016805d00fe1b5c047c011000202040a3818915aa2504252407f80ba009c000802d002202040a3818915ee260450d826280bb009c010801700ba24fc00080810022005c07a82c5092e062c56a89410c1a01f62af85690f1101761fa802d805a008400b805d127d01b6000868b010200441638707016212a40c688b512f2157c2b4822d179a28fc24880e505310176008800100da0d44013801300ba01f43fb8cb880fb00442ed800101020b1c23b8bb1128e050445a807d03150176000808100221a2c37482b31a5233342af856901ca03c4691402d802200040368351004e020400980f5005a01741b48bbe80db005c0ba806d15fa01de00b802103b63472036c02700af00040408011002e03d4162849703162b544a0860d0abe15a43c4802d80220004162808101ea3852013c0270002005c02380df00260084008802d173a2b544a0805704e62fec735808f03b2157459480ab0c16176c57c40578022009c0008017008e037c0168b9d109621f40108013018d00b60108001002e011c0168bfb011e05c4014402d804e004c008802d04c60dcc3fb8229181100b600882c5004e000400b804701be004c01081fb10fe08ca013c0210002005c0238027005a3a845fd402d804e0d9400980110002015c1a88bbf002e011c06f8021058a0174016806d00ee0634397405d80220b140008497031601742ea8ad515ee25044c0860d1b1e15a48388091158101de00882c5004e0d94009800100ae0d445df8017008e037c010802d00da1cbc39682bf00fe41c409a8c751b1d01b6000807700da00444bc8983130228fc45a816a80ff0f74569405780420732013c0210002005c023801100ae009c62b83510bb6)))) (q (q (ReplayFast.packedGroup 6 0x9e3e48207024100960bc822e8047001c1fb802302e2050c515402381f20fdc00b81d707e2069c01182b108ea25e44bd887d115628fc5f08025004e3a9407f833306520c9417a838f1a22024c5718b410e661a4c299823119ce07b40914027802e0ac475280ff065203bc154829d114e3fac17f8b3b2051009601183f7002e11d44bc8a3f115621f415883f107660ee45a088c10242020445280a701be03bc194832506661ccc026401782e203e400b815703a6085c0658102804703e40d383f702e2017411e8254800f0fd4003402181460edc2c2820b0412070c0ec817502c603d403f837b0281007e36580fd05de34bc1548a2f1f15003e1268329055219242a18025033d001e0038023003e009c00783f701920ed4010802f01be020c061841306a6038a041c12b02da020c10c81fb04da07dc2c780b0805f0fc4013800f000e0b1c011802f127a11da017c6cb115628fc1778f2101dd008600382c70046009c00783f70bb603fc1d784051bb224f2007c021021203e400382c7004e069c1fb8251025600bc03c80dd18fa0bc41798b2f13fe00c40078c03019a1c7c5af87310f19037601180070bb60b1c00f80270d9615c4301893d12762a8c57a8155029100861fb80270d96007c0118007058e007431987970bb6101449e8941121a28fc455887d0f3203e43e8802101ca02b476180dd1682040c452821904660c1c5978f810641008616386cb01fe249411d8237081a0eb40db8a26800f001c0a1812502f200843fd858311120882010c3b7004104961da8020800f00841db800707ee0ed40648124800f007c01386cb151225e45518a3f11561a2c01186e901fe0a844fb83e70852117424d832508a61f0c17f8799062e0c1c003874e8043009c010814307d202420c5cb2f06b102460b78038804300840bc802f05420fdc040c1210496058a017c0230dd2009c22689791546007c36587bf0f32010406f81a703f1008601186e9004e11344bc88ab003e0fdc064802f02e200842d282a10072037404581030102086405883a50121037606480f904aa0e240b18e8705820a44175402f8046007c1fb80c90dd2009c226897915461b2c3df87c30f321d141dc802f02de00e402080df04aa022c0818219012329ec4fd826d0756184c307878a80831b2c226897915461f0c51f88ab08ba126c74380ef05920e5c06e403981f2065c04881630206057c03c402f804e1b2c01186e9089a25e455187bf0f3222ac43e80ff093608ec7f58e86803f007c1da83f701460324095802f01c6050403c401f804603e4052802f028200e400f804117bd007e00f802f0282200465b4039803e03e40178141014a00e202bc6cb058e1f0c07f81b5070e121a01cc0270d960b1c01185db080a24f455187bf0f32069c1fb80790712015c072402f8046007c2ed86e9088d007e0a98201003e038c1da8179014616040c5807901e200bc105401f804e08040a980230dd211344bc82050146095c01c831b07e2007a01cc0230dd2009c2268979154628fc45586cb0f7e1f0c3cc803884af009c0d38412807303f46ee849b01de150c01c4205876a0802047c843011d08060e78022816f05bc05b41d781f205c4064817a839f029407c81c90772010412741c981f2054c0bc858103162ab40bd411581d60be2037c1d7013605d40e5811500dd06d607f8c2f0475067e14f8dc5080d00862bb8023004e1b2c37486870e4a25e44bb897b11562a8c5f0839d004211bc2078af5063604dc0cf88950e822e9c26480eb05fa0a7c193417b82a6029403c40b782a6004c0eb811501e1008e01180b707ee0ed40b28fc2818b0c9414e80c51f5902de1fa80b7004605ec1fb82a101c6073c49e83b516f618343048303037505ee05b80270d960fd40e78979036a1caa05bc027016e0fdc0b2817104020fd40ab80e30e16005c03c84f7019e0f3a05bc3f507ee0804011802702ae1b2c0bd81cf12f22a240e480b6839f0a8401380ff0d9622ac51f8aa3064a0a7421487990409072601386cb0e561644717417b876a008a06ec29f111e228a034c13f01ee0582011c3f500460fdc07280dd027e05940bd806900530484084802902c5037606e819680470fd401181738e1604fc1464023804605ec0138069024206d40958172836b009c3e887d5085228847d341738212118423e855d02e6082c7358eca804705ec01380ff058e1b2c2ef83f5080a24f443e88ab147e2a8c11d8d6f1daa121c14e8429155e008c1c38205039e3af4193417b82f60fd40a5416182ca058404581dc82f70fd41fb817102ae009c07c8017042e0f3c06581d282c301bc03c816102c5052e0b7815701f2005c06ec2170116058a02bcaa310fa0b1c492823b036a06dc5d388c111be2cec0bd8044804f009c04c83b500ad02e608d81c880af0fdc02b83f50037032406e823d0036040c18580b916bd015e013809900ae01a6163818d003a18cc20b894115721f44395405787ea009c02b814300d10006000814a810b00040424255800223fa129c0010981035e00080d684a300043f3424f80020ad2124c0010ebd091e0008b96848b000424042418002136a11fc00120b508f60008c0c8467000483c422f80022a02116c0010cd108a60008b6884430004313421780023fba109c0011d25083e0008d14840f000463240998002) (q (ReplayFast.packedGroup 6 0x17d40b880c9002609b403c80cb039500161f983b70006001405b80010fea02143f7400587e6000c00087ef05421fd40c680050d0e1c944bc897b147e2f8401283b7010617c40ab80d3025a1c6427b80590832119c2bb844b053a019c06f810a800b000c00087ef0fea0edc00540018006000400281710bea01340a18818809b000c000800519620edc02640d58006045a026c001000a05c402683b90d0e1cb44bc88ab0212035415880ff01c1035600080050772042406a81059aae05d206ac003025101362df804c8127000c064810304aa058c08d82c11b2a0d64387831880f7000c2df81b0809b000c0a98a54800b0edc00240498b7e06ba002c003000200140a180d8800b0fcc0008005077203ba002c049000a1a1c39683b312f62f844bb8b9312f228fc455887d00020ee402682b101fe275c1f7832910662e9c01d85a50666066c03d8532809b0354026803501e20a947b6404d820604cc0264035847a01fa002c3f3000201240e7810c80030edc00180010bea05c400281430c4a024c093858d021200d403c409382e2050c093817b014a00d66df8174800b00040c68093018a00141e8897912f621f44558aa317c2045407e810507da0474084824b02c6087412882f30b8205d401a8f4e823b1a1c2bb846f073a0ecc3c8410582e2055c0b040fd831a0a8407f849b0f8631041928e871fd61d2c3998238800b000c2fa817102a6189431180050b0103160018017089a25e423983b90101024e000811d000205c40088687031a1c944bc8aa305421efc3ca83b9000617d40b8877b0405009e1dc802680030edc000405f8f861efc3a48f3280030fcc0008143196d000602f818d0d0e1c944bc8001004a0216042814a811f0e841f24085831a1a1c392897b17c225dc5c9897915460ee408289d707de20cc03d813717a501ee34385650836079c0428824804b000c03d400180be00940ab808302360002041c18d0d0e1c944bb8b9312f22a8c51f887d0542358c3e187bf0e960ee40bc83ef13da2e9c4d8804b01be03ec07481f91c962bb409a8235083e096426c404b8006012c3cf40258772009202fc3b700bd01ee07f833c80e306345a7405f87e6054c02f800b801601261dc81788053000c0528153025a00a4085400b82a60244052800b0092085a02fc003149501260018d2d000f11cc4bc4005800616542c98015153d000e00180490bb60524002800707ea069c03886db0dde1ba437980e316be0bd402f83b500f60b1407f8609127a22ac6c38d5e80e30fc400180490bb60fdc002815f00e2049403d82c501fe182449e887d04762dec59d83af028901ee1fb812b034e001c115407182be0fd400180490bb60fdc0a48007048211d407e812b0146161423e8dff0411012602485d307ee05c40a48007024a077a024c005000e0fdc0a4808300061ba40b88cbd02a61a2c396897b17c225dc5c98979147e22ac1fa83f102be0ac41da804916f6020c0b88cbd02a61a2c493807b00e2107c79b8449062e15ea03dc083056205c465e81530ff2122c0de85a503e501265f0841b09b2134417f8049011e01ec09c404985a6106c5f080711e6e0124224854d05be0d041a3891f0189000e1fa8149000e06240498007029204941fb82d5013203fc16283f1000a060c158801912f222ac51f8002831304fc071870b1399060e1fa8149000e024c120800502be04941fb8bd70562034c0a380a308260ebc16283f111822d040c1845f08a21f5470585370935060e0a480050d0606ac54e817387fe126a0afc149024a0262049c149000e0fdc049415585f60af41924149876e0012092c3b50009012e15d804a8233034c0f78f35040d04360a98c468107050c04140f581ca03dc0f4807902ba058a037c0e5028201ba034c0e500d102ae0d980aa818f116438e40a981ca054c03740a7813203fc063409382e2055c65e400587ea0012042c085089501660bc8157031100a6216820680470afc8234005800e0fdc0648059025608ac01480f907ee032402c8109025601e40a080070046213c0028389014e176c1628609127a21f411b820d04da163c2cc80930fee156444584f081270b142ed8609127a21f411d81b30256161c1054059800e00a41fb805901f2213c064809306b2039401c8005021a287c39883d304da171c2cc8b710f95024e07280c9165e0e2c10d89d080b3008c00380f90052029c42783f7000a176c00e860b127a28fc16280ff08a621f411b80dd1282243400383f10126230459d80450772090416f862f0de6107426882ff1231001606480f914da02a402c810306b20cbc00240ef821203e40c040a981f20254054830b0dfe0f5c50e835c814f05cc014c02301f2001c05380ef07ee039401c802908ea0d4c07e80a5018637fc0b182430dc100a605383f701de039401180f9039a00a407e829701fa0ac439586790d021f5407a40fd93022aac0f140f5803a0ac432686dd108d00a6064802881df029c01180ef0dd2176c23e40ef80460b1405380ff056203e407780f50aba00740dd81090256082c0d9823b10fe240c55c82a9087a0a5a07ac2c501fe0ac4306893d07e221f44558a3f00760ca2077c02302b6029a06ec0ff023103560c1819702be081a053c00707ee0352041c1711979017620d856703a2156a026cfdd0616062a017c1c30451) (ReplayFast.packedGroup 6 0xfe001800500760054158800107a225e44558a3f004a1fbc03d89d702ae00fc080403b800600140bc87f30b0600ec0a98bf4807700ec00a80430006001405d4043804a25e400c403b800600142c1801502f204240e4820b036602ec07f82b10542009411d897910fe22bc0e34015800a02641db800502120052002c005000200ec37683b90083000c00086db02ae06540b88591197500ee00283b9000617d40b880c904da000436d87f30b420f82013c00307de26b44f6874b1cdd007e05280b2800b0ee41da80030fe60014000804d0dda01240a986e50dbe05bc36d803b003e1734021401f8006009c05e829712f618444cd81370ed2007a013c0030562009c55187bf0c2226c41f7879e807703e402a810302660f6c10f4005876a001401d800500021bb436f86e50052010400180010dda03e436d857f049e0cdc02783cd06b501061588027115628fc308803f0c5d009e4bc8058800b00141f980030fe6000436d81570be2034c27b859d14dd00161da80010dda0a840c68005004a25e43978041039d001600185ed0006000437680050dca1b7c3f986db031a009c02cc0bd0e5d009e00182a1031a01ac4bc4015802603e417940018006000400a805902e2009c0a18060804f000c02c8171002a0004013815700c30c3480e402780060164000802703fe170400180150002009c04c82b100b2160c03a81530d161ca44bc8a3f03fe16942fa817101fe0aa418b8c1d000622ac15880ff13ee2a8c23987c318822bec4c2842480b3000c000805902861fcc01381790b062fd2024c0030091016600180010fe6009c0bc858300b217c40ab862480b3009c02c85c10006000403040598002009c04c80590b7e000c000802700c31fcc2c1817908d9016600182b10e560fcc003404d8006055c3f9816f1891009e1da80158002083c00180270bea05c400087f3002a055c0b2880504d90056001802702e2000400a80990b0607fc084820b008e0ac42d285bf036603fc395897910fa22ac5518473047231040aa896b085100560008027002a000c0b885f50fe62f6c02e821d186a0d540ac80971fd900560018001004e05c40268059197a005409780970bea01c4137826d1642018404189f2802b000c0008027009a01640368171197a17d4038876f002a2774041c39b044e0f8a038c0030fe601c2036c0030bea05c406480f914d209bc136870f07a60d6459782c103c1016607f82b105421cac4bc887d01ba3762026c0270002013402c8003023605c40bf85f504a60176081813316310136001806d00ba01340b5817102fe1fcc17982ed01160ea4038ca5f15a101b600185f50fe61e842778a9e80bb000c2fa87f3054e03b202cc00300021fcc013804d02e205fc0a985f5031a0a8439583ed12f225ec43e8aa317c21f0c3df83930f2a2d041f08a9f0ede005419f820d0d2608dc11a8ce701f603a40f8839d15d90136001816b0bea05c4064826d006a0894081404b80061c3c707402780060004013814301ee2efa024c16f20a5011e001816f0fe62082013c3f3004d00ee0018415048d009e00180010fe6009c01d816f0b9a0244021c46d0006085201fc0ff064a0f04194862b053610fc4f68cab1e3900ee0018001004e00fc01d80ba807f000c00081cf007d00ee1d8803a80830ec407f82b10cf21a04020889519d2084476a8fb110fe0a7c48180be8083000c07f899b0c5e1da422989071202220c00f8e948077000c0008027005203fc158872b12f225dc4bd887d115628fc5c98329064a18441e089ed133600ec06d88a5066614cc00f85e30ed23b0c31683068053004c07c806d02060bca013c0030086052c07c80b7005200043f980ad122a000c226897b17c225dc5c989791156063430889b113360fbc4608027026e007c2f187691d8619e40238122804f000c2268977172625e4551818d0f7e0104013848a808700a40c6802512f21caa014c0f9005205bc0488055020604cc185818b15f900a60018001000a02640c687f305421cac4bc8977147e2a8c5c987bf0c221e5405683ef136227b4537804b01f603a45768027829a107c26a879e803f178c02e401380060a9415382a301e2293c536400f86160d64173806c8017000c07c80d30e321804021810300ed001600187f30afe093c00180290bda000c052815301f218742c9804f06be0bac3878c0e80030edc001800f0bea05c400080050fde0ee403d809701a9001600580130772000c00285f5043a17040d08f4e8017004c0058001076e03dc07c816b031a1a1c393897910fa22ac55180fc80270edc007400b8006002c3f783b90091002e1db800b0772000c2c0816f02a617b47aa400f80020fcc07c400b8002054c1dc858102d603fc05280f708ca0a840c6817280030edc0004005800607040e18174800300140b8800100160ee4084800f02ba05d40b181270c2e186404f81e4801f000c08485f502e2094403c81a10c32027a005c00300021fd4007800b0d0e1fbc0c6872512f22a8c455887d000a17d40b880fd07720424082810904a209bc1368011812a06b2007c00300021fd43f78005018a009a005c003000a05c400087ef0fea06340548011054203fc005800f00e225e44558a3f1546310400f87c2801f02a40b8801101fe0a840c6844d12f222ac51f8aa3001e1f0a005c00302a6))) (q (q (ReplayFast.packedGroup 6 0x25044558ab90e563b2480f86ed0dbe013400280030b0a0264021805987b20cda029c0050002010401f8099003226045558053062a015c43181a280af000402ac003000a0b1c53c40538002001404c804100322604555897b17c225e451f868b06a600fc158801d0abe013c029837b021e00f606f8163007a06f2029c003000a0264020801913022aac027803f0099013e77f8000803b000479b86030baa012400e81bc8083001401f80e7021201042c2820b00960fcc017c00501ce03e40178c7d02c501060018005000200fc073810901320ac41a980390dda013c2ae8041058e29e42ee864c809f0014073820b07e6012e0028003038617ec0ba8b6c8093111425f82ae808300040028099056200fc0738353170e00e201fc0050002026415882c501fe00fc020813b00920a5c22889790986016a024c0050002026407f803f008204ec36f82b120ae000407f83af058a0b745d383c31f610106000800501fe0b14158868b0032114422f89790baa15a443e88ab0a6608ec194885f165900fe00080050132056c0958109007e03e401d83530b0a082c0578f92807f0014000809905621bb4395897910fa029a01dc005021204ac06480f900f100ce00187a2803b03ac14c40178006003e0718e24800b0ed4002400b8002000c16387c306961efc3a58749123626bc449829f06420bdc335400789b210e476d40058772000c00380130016001400b81650bfa003c0728de68027000c07b8086801f000407f82c5003a0ac4230860d068a328a005c0070016000c0b5801702ca17f4072811b0172017403f400b80020014003816b0026005c0b2801d058a18341f68941157211641d88ce9168212d467380a5028e0bcc03b82a50076081a003c007000a005c00780f7001601bc019800301ee005c020806e80670004007801d058e183449e8aa30065002e0008005000e002c2ea800101fe0b1400e860d127a21f406e89251bf9003e000801d05621bb4395898115560ec42738df480170004001801d000a001c00580f7002e003c037860b127a2a8c0208033800600043f882c70d961f0c3a285891109003e000800701fe0b1400e8605127a21f411d80dd128223b448688ab000a002c00b805307da0e0c6ec887502ce011411183111fd63f8c18f400b80020ac43d840078016000400385d5000a005c0078032807702940b5823f05e2019421840338002039408d817f06a60294129400f8002005c00e82c50c1a0fb449e887d076233a401980b4800f001c005c00500061fc40b58b1702822b2c44d82ed01160ea401d40078002000c00e80050dda19340c687eb0c16250455c890d057e33cc49e816b002e0ec41f68b410706018c06388750caa196c11f84d10bf618d4189830505fe1e8466583f8800b000c0008017003a032407c800b0ba6006c16280050e32001c0098b5f01fe0ac417a8ca30c1900160008003002e002c2e9801b058a00742ea800501fe183449e887d147e2a8c492891b131a015c0078fe8803703e406480e504da086410d8092801f0004158801d058a03fc23084c30645002e001800101f2005c064801d007e17f438c8b5f05ea001c005800f0027000c043400f80020ac4651860a801703e406480df01fe039406b400780061c6407c80c90016012c40b800705c9001600080f9002e006c0098005002e032407c823d00ee003c081403f8006000407c801701920074014860b127a250451f8ab9009e0ac414b80490c9a00fc05280a10cae1b7c1c482c5066a0aa2027c0031bd50126000801d0c16250455c893d115603e400b80c905620d4c32686db038e365407f81dc802f0ee41f980168083381401dc00100061fc460c40178006005c3f88003002e1c24071873a806706e4299401787720ed400080030076005c158801d006600fc0ad809d0002177432686ed01f202940c0403f80020ac4163860d127a25045518ab90f86128c395863b03e900ee00080170562007455d87e9062a1764308853280670fcc0008017007600cc0ad8003023d00ee0008017056200742ee84ff0fd100ce000801705620074163860d157612644a0867915721844174862e802f0ed41f98028800f05ac0818133086d00161a980a505e500060018005028600043fa8d1a800b0004002803b000e1bb40ab8165002e00cc01f837b031e077201fc0330076000400386ed02ca055c0028109032207640df40338006005c00086db0076001c3768157032a119c002803f008203fc024803306f606ea019c003000a001c01d80010dda01040ab803f0db60654233801701fe0124084817d019e04c40198e0880931a1c1f340178076000400386ed008200140ab8179002b0edc0bf40078006000436d8a69000600540278005007617d40bc80c904da000436d8049002e001c0ab859f0329001e00182b1000e417a027c003000a00ec026c0c91de1005e0018049000a005401d808103ae005c00383d08093000c01d85f5000a05e4064826d0b2a07fa01dc3f3007500fe00187ef00f500ee002803b007e01241db80ee809300fc1db8048804f1b7c080802680930054002803f007605e4000814b01f202dc00183d112f22a8c36f82b10766011c1df8b41174e39cc0804047821203e4047404387de0b0c4f6829305de0c840758fac807f0014023803b800a00ec01f83b70391) (ReplayFast.packedGroup 6 0x39c0068038800f003c1db8006801b0edc0074007801a0fcc0028007077e002c07b81090012039c0258a6503b62d741c540078002003400480070b4a0b1c1f98014800f0034011801f0012001c36583f30069001e000801b0baa001a011c005001603dc084800901ce04d40a8825100963a9c0b1401b8002000c002800901ce001c2ee8967000a000400385dd001a002c07b8109001e006c01189b7120600dc0028001001603dc128809b0012012c00780e70b0e1ce2011c00300bd006e004804b003e003c56f87c3137626dc459890302aa016c0ba8388800f003400483f3006a0004007801f0ae2180c4a0890d127a2a8c36887c3000e044a006c00300020014004800b01ee1c2401f800f0ae2006c01886031282243449e8aa3004e039c00f802308360034020803d077e011a020c2d31a6e134201fc005024236540b1403d80061f0c3df874b1355008e0008005001e15c400d80310c0624f451f8027006e04841f78022806f002401e403180020014001800b0e1203dc004801f0b4a0b1c3f68a6707b22cbc55b819919361ac40f2859b06bd008e013801b0045009e001800b003e1b2c4e5401b800200242e985dd0035008e000800f0ae2180c49e8aa317a60032007c00f0012008c02b8027006a00c400280090046009c00f800f01ce008201ac005000629e2018c001003e1b2c01885d5006a22ac51f8115006e053c2628299055d00de000801f0062175401a88ab15461b2c3e1803f07da00da01fc0030d963ce43a689e2806f0004002801f0d9600d445581150062175408384231182107c15c88651b1e07540288946806b000449e83ed1b1e02b446040318002000c00f86cb0c1202b449e894111562a8c48681150f7e0fb42118ba7029e26c421c879e804f000c002800900960714007800b0fe2039c08480f714ca0bc42fd81d909da0b42004c009076e000c0028035003e00c40058027028203641f9849c806b00040188009127a13f2018c009076e0004001800b004e050400f80ff058a036401d86cb066224f443e8a3f154608ec76a845308522abc4d5402780020014004801f01fe0b14640893d10fa08ec1db802707e60ecc6b88b3b07da0512013c001003e03fc1628009190224f443e82371546009c1e584290019009e00483b300020b140048c81127a0004001801f01fe0b1451f845315462e9c4d8800d0f3e10a2006c0030016272a004c0050002003400f8009004604ac07f82c50016009c1d78031006e00d443e88ab046e0a541f68488806b0014005802302560034018803700120fb401a4037800600143f88585028238b4105803708c900d6000800b0046002401383af118224f41628d8e806300241f68001000a028c00580230012009c1d7801f01fe0b144608b3b006221f4022813d047500c60028001058a002c0118009004e0ebc46080a3127a363a013c003000a04ac3f8810901ee0bc410185fb09da07640ed82d0801b000c0008005003e0024011812b00161fc4162849d127a0fb43068609015a15742e988c11b1e028c0a080d108c60eec731400980060014011800b0fe2007c071870901920d84013803102221dc43b78e97059e030c004800d026100c60008003003e1b2c011800b0e12038c0648b5f05ea03fc16280ad064a22c44408e351879009e00180050e12038c0648b5f021204846ca82f300622ea2011c3f3001f000c005800e803f000400f8005004600d401383b70131009e08d8026806b008c0058001000a026409581fd19020edc49e887d004e037c103823b03b202aa013c005021204ac129402387e6008a003c4391c26001a011c005013200761db802880170014001800100160b1c1628a790002008c158800b062a00fc2ee802709ca246c4a08561157200743264027807e0ecc77d40238002002c00fc2c500e5002e000801f0dda002c158872b13022aac27e803e803f000c002801f01923bc4001801f00160ac401f80ff0965007e00582b1007e013c4a08ab9011900767de830880170004005803f003a007c0118981155613f2011c6ed007e008c396867707660fb4031401f800a000c05185fb0021007600e800b004e0fcc00f4027876e00fa00ec0050002002c051803f003a009c30484e90ba635c4008c005025603240d48169034a00441374027831a002c01f894115720edc0f5800502d604ac05180c9006900760c6804f12822ae4013801d0e49009e01f818d009e24f4551834b004d007601f818d0732013a005c0010082010c02a800a802b001402580b102da039c029400b8002001400a82b10082010c025803f0d0e0134376872d13022aac4bd8be112f22a8c51f88ab01ce15c4301801d0baa012408482c90016014e6ff8a64802b0014000803f00860d4c02080e70029013600180050086010402640438002001402080e7007e1a1c1a985710bba14fc305811b1282084c55c8b2680830004002803f0d0e0d4c2b882c50c1a250455c83d100820614593816880830fcc000803f0ae20b14306894115720f4402083b7000a04240594041800200fc2b882c50c1a250455c893d15461a1c0c6834b004e1c9201fc001007e014c02082c7000a000c2c28058808300140298041007e039c04c8043009e008402ec0050006013202dc2d305f60abc1ff8c8e808700140018053008200fc04c82b1127a)) (q (ReplayFast.packedGroup 5 0x12c20c80370d1a112c033805b0486020a005c93d008a02041db809d0015004e00383f300720184009801500e6006c02480510ba6013c0328089012201a200ac941157200741e88091052e012402880410d120252009c3f3000e004c006801500e6011c01c80e300a201dc00680610031003607180470072010403c800d00f5005649e8aa310fa004c1f980e3008e001c07f8ed500d600542144019805604c40668b5e802b1b2c49e8aa3147e0a74351803c80270fcc06080288017011c01f4007800e24f44a08ab90016003c003893d12822ae4005805d10fa024c07f8237041a026a005c8ab01260fcc009804100160124028805f012e01c2009c09301220094050400b80720104005804701c603cc03c800d80ae058a005c0390562006404780df038d001e006800b008a024c0098043000e003c00a82b101fe012402f824500a60ffc0d986cf0551004e02e80930026012402f8087000a0dec0318099019e01d2009c009005e008c045801a800f001c00940a1800e0622034c007023100b60038068800b0014003802c813f001c30040018a26000204ec0050939026e0038005049100ae003802a8133001c0028ca8812f0014003822c812b001c10b4093800a0262001c0031c0902460ad8000811f00140fc408d9f360002045c00700061e22044c005037d021e0028007037502160038176810700140d04081800a001c0ce407f800e000c187407d800e000c386407b800a061a03ac007184101ce640800080e300145ef406f8006001c2fb406d80061faa035c00317790196003842c80c7001c75c40618006001c38c405f800a161202ec0030bf5016e002800702f90166003816480af00140444055800a05b2029c0050415014600280a2809f001c27c404d80061f7a025c00700062eda024c007028d011e003813e808b00140954043800a0422020c00501cd00fe00180d88073001c06940378ae20002018c561000100be2b48000804f0c5400040238abe0002010c2c70001007e1628000803718240004017800e13da00ac0010006001c006800900fa1822007c0050006001c0b28ef0801b0fcc005c00700060004002809901a600242ae800b025617f41368017041a0ac4006805d01fe08dc304887f0a92240c55c82a900320caa006c007000600140958b5b03b2034c2fe826d02120484765820a8017000c0008007000a00242ae871901a6026430485d30bb2002c00b800d02b6051c073822d09f100363aa80008017001c000800501320424009815b01ce00bc10540098c1a0002003c0050016001c0a080a30012039c00f800d07e6008407a400d800a002c00381410012) (ReplayFast.packedGroup 3 0x1800b00de00240008a63000a002401940038012001c000800280170004004806c80030024003803507e600040058015011a0b2a005c00707e60032000c027000100260108000800f007c000c013001e004c0008009008a016402e826d041a001c07f823710fa24f41db8073009200ea004c06100ba05a4008809f00a9001603e804c8003001400980070016002400d80010062022a005c94115720ecc1f68192800b004c0038005076e00b2002c00b00260114040805d00b2018c0238017000e01cc00280cf010a04c2005c04700260164003894111da002c00c805100fe022200cc007002600b402e8059008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700516 : (runProg 6 (evenMask 217) (s700516,get4 s700516 0) p700516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  intro h16 h24 h32 h40 h64 h94 h109 h116 h118 h160
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u31 := (R (R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
  have u28 := (R (R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u27 := (R u31 (R u28 (R u25 Z1342 25) 28) 31)
  have u92 := (R u28 Z1394 28)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s700516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3313 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z612 u92 92),Z1723,Z2436⟩,⟨⟨Z160,Z3456,Z160,Z160⟩,Z816,(R u109 Z1912 109),Z2640⟩,⟨⟨Z269,Z3674,Z269,Z269⟩,Z1052,Z2059,Z2818⟩,⟨⟨Z354,Z3831,Z354,Z354⟩,(R u25 Z1257 25),Z2267,(R u28 Z3068 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u109 Z654 109),Z1773,Z2484⟩,⟨⟨Z184,Z3515,Z184,Z184⟩,(R Z908 u17 17),(R Z1950 u40 40),(R u49 Z2694 49)⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,(R (R Z1117 u24 24) u30 30),Z2075,Z2840⟩,⟨⟨Z396,Z3862,Z396,Z396⟩,(R u89 Z1322 89),(R u109 (R u105 Z2321 105) 109),Z3133⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3384,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u94 Z703 94),Z1834,(R u49 Z2527 49)⟩,⟨⟨(R u1 Z211 1),Z3560,(R u1 Z211 1),(R u1 Z211 1)⟩,Z968,Z1990,Z2744⟩,⟨⟨Z307,Z3761,Z307,Z307⟩,(R u31 Z1159 31),(R u41 Z2124 41),(R Z2891 u116 116)⟩,⟨⟨(R Z484 u9 9),Z3882,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u31 (R u25 Z1458 25) 31),(R u109 Z2359 109),(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3424,(R u65 Z128 65),(R u65 Z128 65)⟩,Z755,(R Z1868 u116 116),(R u49 Z2587 49)⟩,⟨⟨Z249,Z3644,Z249,Z249⟩,(R u28 Z1009 28),Z2010,Z2791⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,(R Z1199 u95 95),Z2229,Z2999⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3915,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,(R u94 Z1546 94),Z2399,(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z616 u92 92),(R Z1737 u33 33),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z172,Z3464,Z172,Z172⟩,(R Z826 u96 96),Z1929,Z2646⟩,⟨⟨Z275,Z3680,Z275,Z275⟩,Z1070,Z2063,Z2822⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3845,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R u89 Z1277 89),(R (R Z2271 u106 106) u107 107),Z3090⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3340,(R u65 Z63 65),(R u65 Z63 65)⟩,Z671,(R Z1791 u33 33),(R u49 Z2490 49)⟩,⟨⟨Z188,Z3525,Z188,Z188⟩,Z923,Z1957,Z2705⟩,⟨⟨Z294,Z3732,Z294,Z294⟩,(R (R Z1121 u24 24) u30 30),Z2079,(R (R Z2863 u24 24) u40 40)⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,(R u89 Z1382 89),Z2341,Z3140⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3392,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 Z713 94),(R Z1841 u40 40),(R u49 Z2531 49)⟩,⟨⟨(R u65 Z221 65),Z3585,(R u65 Z221 65),(R u65 Z221 65)⟩,Z972,Z1994,Z2748⟩,⟨⟨Z315,Z3765,Z315,Z315⟩,(R u31 Z1168 31),(R u41 Z2171 41),Z2958⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3896,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,(R u25 Z1465 25),Z2369,(R u94 Z3203 94)⟩⟩,⟨⟨⟨Z146,Z3433,Z146,Z146⟩,Z772,Z1874,(R u113 Z2612 113)⟩,⟨⟨Z256,Z3653,Z256,Z256⟩,Z1021,Z2019,Z2795⟩,⟨⟨Z340,Z3810,Z340,Z340⟩,Z1231,Z2234,(R (R Z3021 u27 27) u57 57)⟩,⟨(R u28 Z573 28),(R (R u94 Z1550 94) u96 96),(R Z2408 u45 45),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,Z621,Z1757,Z2467⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,Z883,Z1933,Z2652⟩,⟨⟨Z282,Z3688,Z282,Z282⟩,Z1078,Z2067,Z2829⟩,⟨⟨Z384,Z3850,Z384,Z384⟩,(R u28 (R u25 Z1291 25) 28),(R u109 (R u105 Z2307 105) 109),(R (R Z3103 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z692 u16 16) u30 30),(R (R Z1813 u97 97) u107 107),(R u113 Z2506 113)⟩,⟨⟨Z194,Z3533,Z194,Z194⟩,(R Z930 u81 81),(R Z1971 u118 118),(R u113 Z2725 113)⟩,⟨⟨Z298,Z3753,Z298,Z298⟩,(R u94 Z1126 94),(R u41 Z2085 41),Z2874⟩,⟨⟨Z405,Z3872,Z405,Z405⟩,(R u32 (R u28 Z1406 28) 32),Z2345,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z113,Z3397,Z113,Z113⟩,Z735,Z1846,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z231 65),Z3611,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z988 u81 81),(R Z1998 u40 40),Z2752⟩,⟨⟨Z320,Z3773,Z320,Z320⟩,Z1186,(R u41 Z2181 41),(R Z2971 u57 57)⟩,⟨⟨Z519,Z3902,Z519,Z519⟩,(R u94 (R u89 Z1480 89) 94),(R Z2381 u106 106),(R u31 Z3226 31)⟩⟩,⟨⟨⟨Z151,Z3441,Z151,Z151⟩,(R Z776 u95 95),(R (R Z1897 u33 33) u45 45),(R u113 Z2616 113)⟩,⟨⟨Z260,Z3660,Z260,Z260⟩,(R (R Z1040 u92 92) u116 116),Z2024,Z2803⟩,⟨⟨Z344,Z3823,Z344,Z344⟩,Z1239,Z2240,Z3032⟩,⟨(R u28 Z581 28),(R u32 (R u31 Z1557 31) 32),Z2416,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3326,(R u1 Z39 1),(R u1 Z39 1)⟩,Z646,Z1765,Z2478⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,Z900,(R Z1945 u40 40),(R u49 Z2687 49)⟩,⟨⟨Z286,Z3703,Z286,Z286⟩,(R Z1093 u81 81),Z2071,Z2833⟩,⟨⟨Z389,Z3856,Z389,Z389⟩,(R u25 Z1298 25),(R u109 (R u105 Z2314 105) 109),Z3109⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z696 u30 30),Z1822,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z201 1),Z3553,(R u1 Z201 1),(R u1 Z201 1)⟩,Z942,(R Z1975 u118 118),Z2737⟩,⟨⟨Z303,Z3757,Z303,Z303⟩,(R u94 Z1135 94),(R u41 Z2120 41),(R (R Z2887 u116 116) u118 118)⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,(R u32 (R u28 Z1413 28) 32),Z2349,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u31 Z740 31),Z1859,(R u49 Z2577 49)⟩,⟨⟨(R u65 Z238 65),Z3635,(R u65 Z238 65),(R u65 Z238 65)⟩,Z999,(R Z2002 u40 40),Z2759⟩,⟨⟨Z329,Z3787,Z329,Z329⟩,(R Z1195 u95 95),(R u41 Z2185 41),Z2990⟩,⟨⟨Z543,Z3909,Z543,Z543⟩,(R u94 Z1536 94),Z2389,Z3245⟩⟩,⟨⟨⟨Z156,Z3447,Z156,Z156⟩,Z808,(R u109 Z1905 109),Z2634⟩,⟨⟨Z264,Z3668,Z264,Z264⟩,Z1045,Z2028,Z2813⟩,⟨⟨Z348,Z3827,Z348,Z348⟩,(R Z1248 u96 96),Z2245,(R (R Z3051 u107 107) u121 121)⟩,⟨Z595,(R u31 Z1567 31),(R u109 Z2423 109),Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3314 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,Z613,Z1724,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z161,Z3458,Z161,Z161⟩,Z818,Z1913,Z2641⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,Z1056,Z2060,Z2819⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3832,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R (R u25 (R (R Z1271 u9 9) u17 17) 25) u27 27) u57 57),Z2268,(R u28 Z3072 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,Z658,Z1774,Z2485⟩,⟨⟨Z185,Z3521,Z185,Z185⟩,Z920,Z1952,(R u49 Z2698 49)⟩,⟨⟨Z291,Z3725,Z291,Z291⟩,(R Z1118 u24 24),Z2076,Z2841⟩,⟨⟨Z397,Z3864,Z397,Z397⟩,(R u89 Z1323 89),(R u109 Z2326 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 Z705 94),Z1838,(R u49 Z2528 49)⟩,⟨⟨(R u1 Z212 1),Z3561,(R u1 Z212 1),(R u1 Z212 1)⟩,Z969,Z1991,Z2745⟩,⟨⟨Z308,Z3762,Z308,Z308⟩,(R u31 Z1162 31),(R u41 Z2125 41),(R (R Z2892 u116 116) u118 118)⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,(R u31 (R u25 Z1459 25) 31),(R u109 Z2363 109),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3427,(R u65 Z129 65),(R u65 Z129 65)⟩,Z761,(R Z1869 u116 116),(R u49 Z2588 49)⟩,⟨⟨Z250,Z3647,Z250,Z250⟩,(R Z1012 u24 24),Z2011,Z2792⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,(R Z1200 u95 95),Z2230,Z3004⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3916,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,(R (R u94 Z1547 94) u96 96),Z2400,(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z617 u92 92),Z1750,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z173,Z3467,Z173,Z173⟩,(R Z827 u96 96),Z1930,Z2647⟩,⟨⟨Z276,Z3682,Z276,Z276⟩,Z1071,Z2064,Z2823⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3847,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R Z2272 u106 106) u107 107),(R Z3099 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,Z676,Z1797,(R u49 Z2491 49)⟩,⟨⟨Z189,Z3528,Z189,Z189⟩,Z924,Z1963,(R u113 Z2718 113)⟩,⟨⟨Z295,Z3745,Z295,Z295⟩,Z1122,Z2080,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z402,Z3869,Z402,Z402⟩,(R u89 Z1383 89),Z2342,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3393,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u94 Z714 94),(R Z1843 u40 40),(R u49 Z2532 49)⟩,⟨⟨(R u65 Z225 65),Z3587,(R u65 Z225 65),(R u65 Z225 65)⟩,Z979,Z1995,Z2749⟩,⟨⟨Z316,Z3767,Z316,Z316⟩,(R Z1171 u24 24),(R u41 Z2172 41),Z2959⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3897,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,(R u25 Z1466 25),Z2370,(R Z3205 u118 118)⟩⟩,⟨⟨⟨Z147,Z3434,Z147,Z147⟩,(R Z773 u95 95),Z1875,(R u113 Z2613 113)⟩,⟨⟨Z257,Z3654,Z257,Z257⟩,(R Z1036 u92 92),Z2020,Z2796⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,Z1233,Z2235,(R (R Z3023 u27 27) u57 57)⟩,⟨(R u28 Z575 28),(R (R u94 Z1552 94) u96 96),(R u109 Z2410 109),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z641 u9 9) u45 45),(R (R Z1760 u97 97) u106 106),Z2469⟩,⟨⟨Z177,Z3495,Z177,Z177⟩,Z894,Z1934,Z2681⟩,⟨⟨Z283,Z3697,Z283,Z283⟩,Z1082,Z2068,Z2830⟩,⟨⟨Z385,Z3852,Z385,Z385⟩,(R u28 (R u25 Z1292 25) 28),(R u109 (R u105 Z2308 105) 109),(R (R Z3104 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z693 u16 16),(R (R Z1815 u97 97) u107 107),(R u113 Z2507 113)⟩,⟨⟨(R u1 Z195 1),Z3534,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z933 u81 81),Z1972,(R u113 Z2726 113)⟩,⟨⟨Z299,Z3754,Z299,Z299⟩,Z1127,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57),Z2875⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,(R u32 (R u28 Z1407 28) 32),Z2346,(R Z3153 u121 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u31 Z736 31),Z1848,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨(R u65 Z232 65),Z3613,(R u65 Z232 65),(R u65 Z232 65)⟩,Z989,(R Z1999 u40 40),Z2753⟩,⟨⟨Z321,Z3774,Z321,Z321⟩,Z1187,(R u41 Z2182 41),Z2983⟩,⟨⟨(R (R Z533 u9 9) u27 27),Z3903,(R (R Z533 u9 9) u27 27),(R (R Z533 u9 9) u27 27)⟩,(R u89 Z1490 89),Z2382,(R u31 Z3227 31)⟩⟩,⟨⟨⟨Z152,Z3443,Z152,Z152⟩,Z804,(R u109 Z1899 109),(R u113 Z2617 113)⟩,⟨⟨Z261,Z3661,Z261,Z261⟩,(R (R Z1041 u92 92) u116 116),Z2025,Z2804⟩,⟨⟨Z345,Z3824,Z345,Z345⟩,Z1240,Z2241,Z3034⟩,⟨(R u28 Z585 28),(R u32 (R u31 Z1561 31) 32),Z2417,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3327,(R u1 Z40 1),(R u1 Z40 1)⟩,Z647,Z1770,Z2479⟩,⟨⟨Z181,Z3503,Z181,Z181⟩,Z901,(R Z1946 u40 40),(R u49 Z2688 49)⟩,⟨⟨Z287,Z3704,Z287,Z287⟩,(R Z1094 u81 81),Z2072,Z2834⟩,⟨⟨Z390,Z3857,Z390,Z390⟩,(R u94 (R u89 Z1319 89) 94),(R u109 (R u105 Z2315 105) 109),Z3114⟩⟩,⟨⟨⟨Z87,Z3375,Z87,Z87⟩,(R (R Z697 u16 16) u30 30),Z1827,(R u49 Z2524 49)⟩,⟨⟨(R u1 Z205 1),Z3555,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z960 u17 17) u27 27),(R Z1976 u118 118),Z2738⟩,⟨⟨Z304,Z3758,Z304,Z304⟩,(R u94 Z1138 94),(R u41 Z2121 41),(R (R Z2888 u116 116) u118 118)⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,(R u28 Z1414 28),(R Z2354 u45 45),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R u65 Z125 65),(R u65 Z125 65)⟩,Z742,(R Z1865 u116 116),(R u49 Z2578 49)⟩,⟨⟨(R u65 Z239 65),Z3637,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u28 Z1003 28),Z2006,Z2787⟩,⟨⟨Z330,Z3792,Z330,Z330⟩,(R Z1196 u95 95),Z2195,(R (R Z2995 u106 106) u121 121)⟩,⟨⟨Z544,Z3910,Z544,Z544⟩,(R u94 Z1543 94),Z2390,Z3248⟩⟩,⟨⟨⟨Z157,Z3449,Z157,Z157⟩,Z810,(R u109 Z1906 109),Z2635⟩,⟨⟨Z265,Z3670,Z265,Z265⟩,Z1046,Z2029,Z2815⟩,⟨⟨Z349,Z3828,Z349,Z349⟩,(R Z1249 u96 96),Z2246,Z3052⟩,⟨Z600,(R u31 Z1573 31),(R u109 Z2424 109),Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3316 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z614 u92 92),Z1725,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z162,Z3460,Z162,Z162⟩,Z821,(R Z1920 u97 97),Z2642⟩,⟨⟨Z272,Z3677,Z272,Z272⟩,(R Z1067 u17 17),Z2061,Z2820⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3842,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u89 Z1272 89),Z2269,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u109 Z659 109),Z1775,Z2486⟩,⟨⟨Z186,Z3522,Z186,Z186⟩,Z921,Z1954,(R u49 Z2699 49)⟩,⟨⟨Z292,Z3726,Z292,Z292⟩,(R (R Z1119 u24 24) u30 30),Z2077,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,(R u89 Z1324 89),Z2329,Z3135⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3388,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 Z707 94),(R Z1839 u40 40),(R u49 Z2529 49)⟩,⟨⟨(R u1 Z213 1),Z3581,(R u1 Z213 1),(R u1 Z213 1)⟩,Z970,Z1992,Z2746⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,(R u31 Z1163 31),(R u41 Z2126 41),Z2946⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,(R u31 (R u25 Z1460 25) 31),(R u109 Z2364 109),(R u94 Z3191 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3428,(R u65 Z130 65),(R u65 Z130 65)⟩,Z768,(R Z1870 u116 116),(R u49 Z2591 49)⟩,⟨⟨Z251,Z3649,Z251,Z251⟩,Z1016,Z2015,Z2793⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,Z1228,Z2231,Z3005⟩,⟨Z565,(R (R u94 Z1548 94) u96 96),Z2402,(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R u65 Z24 65),(R u65 Z24 65)⟩,Z618,Z1751,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z174,Z3488,Z174,Z174⟩,(R Z828 u96 96),Z1931,Z2648⟩,⟨⟨Z277,Z3684,Z277,Z277⟩,Z1072,Z2065,Z2827⟩,⟨⟨Z381,Z3848,Z381,Z381⟩,Z1288,(R (R Z2273 u106 106) u107 107),(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3343,(R u65 Z65 65),(R u65 Z65 65)⟩,Z680,Z1798,(R u49 Z2495 49)⟩,⟨⟨Z190,Z3530,Z190,Z190⟩,Z925,Z1965,(R u113 Z2719 113)⟩,⟨⟨Z296,Z3749,Z296,Z296⟩,(R u94 Z1123 94),Z2081,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z403,Z3870,Z403,Z403⟩,(R (R Z1392 u92 92) u95 95),Z2343,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3394,(R u1 Z103 1),(R u1 Z103 1)⟩,Z719,(R Z1844 u40 40),(R u113 Z2556 113)⟩,⟨⟨(R u65 Z226 65),Z3608,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z985 u81 81),Z1996,Z2750⟩,⟨⟨Z318,Z3769,Z318,Z318⟩,Z1175,(R u41 Z2173 41),Z2965⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3898,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,(R u94 (R u89 Z1478 89) 94),Z2371,Z3211⟩⟩,⟨⟨⟨Z148,Z3436,Z148,Z148⟩,(R Z774 u95 95),Z1881,(R u113 Z2614 113)⟩,⟨⟨Z258,Z3656,Z258,Z258⟩,(R (R Z1037 u92 92) u116 116),Z2021,Z2797⟩,⟨⟨Z342,Z3814,Z342,Z342⟩,Z1234,Z2236,(R (R Z3025 u27 27) u57 57)⟩,⟨(R u28 Z579 28),(R u32 (R u31 Z1555 31) 32),(R u109 Z2411 109),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3324,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z643 u9 9) u45 45),(R (R Z1762 u97 97) u106 106),Z2472⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,Z895,Z1941,(R u49 Z2682 49)⟩,⟨⟨Z284,Z3699,Z284,Z284⟩,Z1083,Z2069,Z2831⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,(R u25 Z1296 25),(R u109 (R u105 Z2309 105) 109),Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z694 u16 16) u30 30),(R (R Z1817 u97 97) u107 107),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R u1 Z199 1),Z3536,(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z934 u81 81),(R Z1973 u118 118),(R Z2731 u118 118)⟩,⟨⟨Z300,Z3755,Z300,Z300⟩,(R u94 Z1129 94),(R u41 Z2118 41),Z2876⟩,⟨⟨Z470,Z3875,Z470,Z470⟩,(R u32 (R u28 Z1411 28) 32),Z2347,Z3158⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u31 Z738 31),Z1851,Z2575⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u28 Z991 28),(R Z2000 u40 40),Z2754⟩,⟨⟨Z326,Z3784,Z326,Z326⟩,Z1190,(R u41 Z2183 41),Z2985⟩,⟨⟨(R (R Z535 u9 9) u27 27),Z3907,(R (R Z535 u9 9) u27 27),(R (R Z535 u9 9) u27 27)⟩,(R u94 Z1534 94),Z2387,(R u31 Z3231 31)⟩⟩,⟨⟨⟨Z153,Z3445,Z153,Z153⟩,Z805,Z1900,(R Z2626 u116 116)⟩,⟨⟨Z262,Z3665,Z262,Z262⟩,Z1042,Z2026,Z2806⟩,⟨⟨Z346,Z3825,Z346,Z346⟩,Z1243,Z2242,Z3043⟩,⟨(R Z587 u16 16),(R u32 (R u31 Z1562 31) 32),Z2418,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3328,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u109 Z648 109),Z1771,Z2482⟩,⟨⟨Z182,Z3505,Z182,Z182⟩,Z902,(R Z1947 u40 40),(R u49 Z2692 49)⟩,⟨⟨Z288,Z3706,Z288,Z288⟩,Z1095,Z2073,Z2835⟩,⟨⟨Z391,Z3860,Z391,Z391⟩,(R u94 (R u89 Z1320 89) 94),(R u109 (R u105 Z2319 105) 109),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,(R u94 Z700 94),Z1832,(R u49 Z2525 49)⟩,⟨⟨(R u1 Z206 1),Z3557,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z962 u17 17) u27 27),Z1977,Z2742⟩,⟨⟨Z305,Z3759,Z305,Z305⟩,(R Z1144 u118 118),(R u41 Z2122 41),(R (R Z2889 u116 116) u118 118)⟩,⟨⟨(R Z480 u9 9),Z3880,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u28 (R Z1418 u27 27) 28),(R u109 Z2357 109),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u31 Z744 31),Z1866,(R u49 Z2579 49)⟩,⟨⟨Z244,Z3639,Z244,Z244⟩,(R u28 Z1004 28),Z2007,Z2789⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,Z1197,Z2223,(R (R Z2996 u106 106) u121 121)⟩,⟨⟨Z546,Z3911,Z546,Z546⟩,(R u94 Z1544 94),Z2391,Z3254⟩⟩,⟨⟨⟨Z158,Z3452,Z158,Z158⟩,Z812,Z1907,Z2636⟩,⟨⟨Z266,Z3671,Z266,Z266⟩,Z1050,Z2057,Z2816⟩,⟨⟨Z352,Z3829,Z352,Z352⟩,(R Z1251 u96 96),Z2247,Z3066⟩,⟨Z604,(R u31 (R Z1579 u27 27) 31),Z2428,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3317,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z615 u92 92),(R Z1736 u33 33),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z165,Z3462,Z165,Z165⟩,(R Z824 u96 96),Z1924,Z2645⟩,⟨⟨Z273,Z3679,Z273,Z273⟩,(R Z1068 u17 17),Z2062,Z2821⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3843,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u89 Z1273 89),(R (R Z2270 u106 106) u107 107),Z3081⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u109 Z660 109),(R Z1789 u33 33),Z2487⟩,⟨⟨Z187,Z3524,Z187,Z187⟩,Z922,Z1955,(R u49 Z2700 49)⟩,⟨⟨Z293,Z3730,Z293,Z293⟩,(R Z1120 u30 30),Z2078,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z400,Z3867,Z400,Z400⟩,(R u89 Z1381 89),Z2340,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 Z711 94),(R Z1840 u40 40),(R u49 Z2530 49)⟩,⟨⟨Z218,Z3582,Z218,Z218⟩,Z971,Z1993,Z2747⟩,⟨⟨Z310,Z3764,Z310,Z310⟩,(R u31 Z1165 31),(R u41 Z2127 41),Z2957⟩,⟨⟨Z499,Z3893,Z499,Z499⟩,(R u25 Z1464 25),(R u109 Z2365 109),(R u94 Z3200 94)⟩⟩,⟨⟨⟨Z141,Z3430,Z141,Z141⟩,(R Z771 u95 95),Z1871,Z2600⟩,⟨⟨Z255,Z3651,Z255,Z255⟩,Z1018,Z2016,Z2794⟩,⟨⟨Z336,Z3803,Z336,Z336⟩,Z1230,Z2232,Z3007⟩,⟨(R u28 Z568 28),(R (R u94 Z1549 94) u96 96),(R Z2405 u45 45),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3321,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z620,Z1754,Z2466⟩,⟨⟨Z175,Z3491,Z175,Z175⟩,(R Z829 u96 96),Z1932,Z2650⟩,⟨⟨Z281,Z3686,Z281,Z281⟩,Z1076,Z2066,Z2828⟩,⟨⟨Z382,Z3849,Z382,Z382⟩,(R u28 (R u25 Z1290 25) 28),(R u109 (R u105 Z2303 105) 109),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3349,(R u65 Z66 65),(R u65 Z66 65)⟩,Z689,Z1801,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z191,Z3531,Z191,Z191⟩,Z928,Z1968,(R u113 Z2720 113)⟩,⟨⟨Z297,Z3752,Z297,Z297⟩,Z1124,Z2082,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨Z404,Z3871,Z404,Z404⟩,(R u32 (R u28 Z1405 28) 32),Z2344,Z3146⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R u1 Z104 1),(R u1 Z104 1)⟩,Z724,Z1845,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z227 65),Z3610,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z986 u81 81),Z1997,Z2751⟩,⟨⟨Z319,Z3771,Z319,Z319⟩,Z1180,(R u41 Z2174 41),(R Z2970 u57 57)⟩,⟨⟨Z512,Z3901,Z512,Z512⟩,(R u94 (R u89 Z1479 89) 94),Z2375,Z3225⟩⟩,⟨⟨⟨Z150,Z3439,Z150,Z150⟩,(R Z775 u95 95),(R (R Z1896 u33 33) u45 45),(R u113 Z2615 113)⟩,⟨⟨Z259,Z3658,Z259,Z259⟩,(R (R Z1039 u92 92) u116 116),Z2022,Z2801⟩,⟨⟨Z343,Z3821,Z343,Z343⟩,Z1237,Z2237,Z3030⟩,⟨Z580,(R u32 (R u31 Z1556 31) 32),(R u109 Z2412 109),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z644 u9 9) u45 45),(R (R Z1763 u97 97) u106 106),Z2475⟩,⟨⟨Z179,Z3498,Z179,Z179⟩,Z896,Z1943,(R u49 Z2686 49)⟩,⟨⟨Z285,Z3701,Z285,Z285⟩,Z1084,Z2070,Z2832⟩,⟨⟨Z387,Z3855,Z387,Z387⟩,(R u25 Z1297 25),(R u109 (R u105 Z2313 105) 109),Z3107⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3363,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z695 u16 16) u30 30),Z1818,Z2522⟩,⟨⟨(R u1 Z200 1),Z3543,(R u1 Z200 1),(R u1 Z200 1)⟩,Z936,(R Z1974 u118 118),Z2736⟩,⟨⟨Z302,Z3756,Z302,Z302⟩,(R u94 Z1132 94),(R u41 Z2119 41),Z2886⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,(R u32 (R u28 Z1412 28) 32),Z2348,Z3166⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,(R u65 Z117 65),(R u65 Z117 65)⟩,Z739,Z1855,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z237 65),Z3632,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u28 Z997 28),(R Z2001 u40 40),Z2757⟩,⟨⟨Z328,Z3786,Z328,Z328⟩,Z1193,(R u41 Z2184 41),Z2987⟩,⟨⟨(R (R Z538 u9 9) u27 27),Z3908,(R (R Z538 u9 9) u27 27),(R (R Z538 u9 9) u27 27)⟩,(R u94 Z1535 94),Z2388,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z154,Z3446,Z154,Z154⟩,Z807,Z1901,Z2633⟩,⟨⟨Z263,Z3666,Z263,Z263⟩,Z1044,Z2027,Z2807⟩,⟨⟨Z347,Z3826,Z347,Z347⟩,Z1246,Z2243,(R (R Z3049 u107 107) u121 121)⟩,⟨Z593,(R u32 (R u31 Z1563 31) 32),(R u109 Z2422 109),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3331,(R u1 Z42 1),(R u1 Z42 1)⟩,Z652,Z1772,Z2483⟩,⟨⟨Z183,Z3510,Z183,Z183⟩,(R Z907 u17 17),(R Z1948 u40 40),(R u49 Z2693 49)⟩,⟨⟨Z289,Z3716,Z289,Z289⟩,(R (R Z1116 u24 24) u30 30),Z2074,Z2836⟩,⟨⟨Z393,Z3861,Z393,Z393⟩,(R u94 (R u89 Z1321 89) 94),(R u109 (R u105 Z2320 105) 109),(R (R Z3131 u45 45) u57 57)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R u1 Z89 1),(R u1 Z89 1)⟩,Z702,Z1833,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z207 1),Z3559,(R u1 Z207 1),(R u1 Z207 1)⟩,Z967,Z1988,Z2743⟩,⟨⟨Z306,Z3760,Z306,Z306⟩,Z1148,(R u41 Z2123 41),(R Z2890 u118 118)⟩,⟨⟨(R Z483 u9 9),Z3881,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1447,(R u109 Z2358 109),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z746 u16 16),(R Z1867 u116 116),(R u49 Z2586 49)⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,Z1005,Z2009,Z2790⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,(R Z1198 u95 95),Z2228,(R (R Z2997 u106 106) u121 121)⟩,⟨⟨Z555,Z3914,Z555,Z555⟩,(R u94 Z1545 94),Z2392,Z3258⟩⟩,⟨⟨⟨Z159,Z3455,Z159,Z159⟩,Z814,(R u109 Z1911 109),Z2639⟩,⟨⟨Z267,Z3672,Z267,Z267⟩,Z1051,Z2058,Z2817⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,(R Z1253 u96 96),Z2266,(R u28 Z3067 28)⟩,⟨Z606,Z1712,Z2435,(R Z3312 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700516 ok700516)
