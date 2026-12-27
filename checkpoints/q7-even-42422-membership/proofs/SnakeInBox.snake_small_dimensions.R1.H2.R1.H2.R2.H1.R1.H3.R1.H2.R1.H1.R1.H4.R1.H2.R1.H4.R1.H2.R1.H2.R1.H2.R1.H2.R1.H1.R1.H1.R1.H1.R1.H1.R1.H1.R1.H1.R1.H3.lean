import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 57731139051561) (lf 90117) (lf 90117)) (node (lf 963870386017198214) (lf 3260711) (lf 963870386017198214) (lf 963870386017198214)) (lf 16443154597) (lf 131406606491847)) (node (node (lf 40134925950981) (lf 16040943791) (lf 40134925950981) (lf 40134925950981)) (node (lf 846763051944411276) (lf 3260747) (lf 846763051944411276) (lf 846763051944411276)) (lf 8254873627) (lf 5973401623)) (node (node (lf 42334217674757) (lf 13872496543863466033208) (lf 42334217674757) (lf 42334217674757)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 8255135771)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 61026049810471) (lf 972888033719779464) (lf 193520556818520))) (node (node (node (lf 4630683653) (lf 2056427) (lf 4630683653) (lf 4630683653)) (node (lf 10330573028832560971784) (lf 3506477) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1499287) (lf 114912858284177)) (node (node (lf 110511187370117) (lf 16174948529) (lf 110511187370117) (lf 110511187370117)) (node (lf 87421577519247) (lf 3195219) (lf 87421577519247) (lf 87421577519247)) (lf 139100906021021) (lf 14430036119)) (node (node (lf 112710479126669) (lf 68727732002875) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940896786378424328) (lf 3449251) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1026937276964839556) (lf 121510733389981)) (node (node (lf 114910844559497) (lf 3293453) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783085) (lf 120410282221707) (lf 876647))) (node (node (node (lf 1543577607) (lf 16980517037) (lf 1543577607) (lf 1543577607)) (node (lf 50031738724379) (lf 3424567) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 8855446076609906966672)) (node (node (lf 5033271307) (lf 136905641074869) (lf 5033271307) (lf 5033271307)) (node (lf 10773348927599370608644) (lf 3293535) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12953542831) (lf 66526963769417)) (node (node (lf 17043571204103) (lf 139105067245789) (lf 17043571204103) (lf 17043571204103)) (node (lf 25841543503883) (lf 3539325) (lf 25841543503883) (lf 25841543503883)) (lf 127007083520135) (lf 9298154428528259072156)) (node (node (lf 86321931657349) (lf 3277079) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 13758980293) (lf 1876133))) (node (node (node (lf 11208417415) (lf 62129856897071) (lf 11208417415) (lf 11208417415)) (node (lf 981886983818403978) (lf 3227973) (lf 981886983818403978) (lf 981886983818403978)) (lf 101716973658265) (lf 7852433429)) (node (node (lf 7453250302387237781643) (lf 16712130743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239321546759) (lf 3539301) (lf 30239321546759) (lf 30239321546759)) (lf 864793395251757214) (lf 119311307448473)) (node (node (lf 96216999387275) (lf 137455464202462) (lf 96216999387275) (lf 96216999387275)) (node (lf 24741897609229) (lf 2064508) (lf 24741897609229) (lf 24741897609229)) (lf 12101532535098123534404) (lf 15101321431)) (node (node (lf 47830836387863) (lf 3473693) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 61028197556239) (lf 16040911015)))) (node (node (node (node (lf 1138821) (lf 66527500509225) (lf 1138821) (lf 1138821)) (node (lf 48929945346069) (lf 3424553) (lf 48929945346069) (lf 48929945346069)) (lf 3825655847) (lf 8781650092566125297862)) (node (node (lf 40134926082057) (lf 131407143362735) (lf 40134926082057) (lf 40134926082057)) (node (lf 8117414155484147122316) (lf 3391821) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845873339) (lf 6376054807)) (node (node (lf 81000834017446539126980612) (lf 136905775554777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31338833174537) (lf 3195253) (lf 31338833174537) (lf 31338833174537)) (lf 11953940565911115702276) (lf 16846135515)) (node (node (lf 1224988445433233416) (lf 3383707) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1360147563759878182) (lf 50033081294923) (lf 123710025212121))) (node (node (node (lf 10000343173) (lf 16846250187) (lf 10000343173) (lf 10000343173)) (node (lf 828746454143238280) (lf 3440943) (lf 828746454143238280) (lf 828746454143238280)) (lf 16577388695) (lf 123709085556937)) (node (node (lf 110512261177481) (lf 68727597867093) (lf 110512261177481) (lf 110512261177481)) (node (lf 122606218043535) (lf 3342675) (lf 122606218043535) (lf 122606218043535)) (lf 106115557073053) (lf 53332287348809)) (node (node (lf 112711552835717) (lf 16980599003) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 43435608825863) (lf 123709890928797)) (node (node (lf 936845489248256140) (lf 3440913) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318524493969) (lf 1053955576194228362) (lf 1925351))) (node (node (node (lf 4764852231) (lf 15369609389) (lf 4764852231) (lf 4764852231)) (node (lf 10404224882845128286218) (lf 3211577) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 66524279021593) (lf 745559)) (node (node (lf 2885902347) (lf 2023543) (lf 2885902347) (lf 2885902347)) (node (lf 99517145063557) (lf 3440993) (lf 99517145063557) (lf 99517145063557)) (lf 12953510047) (lf 103971162662587912732344344)) (node (node (lf 43432789811215) (lf 16980549821) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827831894059) (lf 1277980) (lf 58827831894059) (lf 58827831894059)) (lf 963883583378350214) (lf 53332690034719)) (node (node (lf 117108257235077) (lf 3424537) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320616) (lf 13758980237) (lf 7449944167))) (node (node (node (lf 1122313) (lf 13503521126143666995246) (lf 1122313) (lf 1122313)) (node (lf 1279038238836817932) (lf 3162439) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 136902151184553) (lf 16443449557)) (node (node (lf 42332338626571) (lf 16577781975) (lf 42332338626571) (lf 42332338626571)) (node (lf 10847144912192706764806) (lf 3211625) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 21475369016) (lf 136904298930329)) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (lf 164929764409356) (lf 12101532535098123517960) (lf 15101321375)) (node (node (lf 47830836371463) (lf 3408159) (lf 47830836371463) (lf 47830836371463)) (lf 3557072917) (lf 12322848423038629232654) (lf 1108016365720617126)))) (node (node (node (node (lf 872488965) (lf 8255299691) (lf 872488965) (lf 872488965)) (node (lf 48929945329673) (lf 3244331) (lf 48929945329673) (lf 48929945329673)) (lf 7986405415) (lf 8781650092566125265038)) (node (node (lf 110510650499207) (lf 202317723713640) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915351) (lf 3539277) (lf 52228882915351) (lf 52228882915351)) (lf 12550758555) (lf 14967054551)) (node (node (lf 112709673787531) (lf 136905708437720) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999397) (lf 3162487) (lf 57728185999397) (lf 57728185999397)) (lf 125908377215173) (lf 16846119115)) (node (node (lf 79724190736521) (lf 3178761) (lf 79724190736521) (lf 79724190736521)) (lf 11142328842320922066958) (lf 58829040082955) (lf 1013431976714764496))) (node (node (node (lf 11074117765) (lf 16175161517) (lf 11074117765) (lf 11074117765)) (node (lf 972878684850667656) (lf 3162419) (lf 972878684850667656) (lf 972878684850667656)) (lf 66524816023607) (lf 123709085556881)) (node (node (lf 7379454313395251101828) (lf 68727329169461) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140078370853) (lf 3473751) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 48934106505241)) (node (node (lf 7527046280383705464964) (lf 2072701) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6789194545579406164104) (lf 3309947) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883271) (lf 139103053717709)) (node (node (lf 15944596496389) (lf 3178773) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849681) (lf 182524098199620) (lf 7047258181))) (node (node (node (lf 79187223900077411688054791) (lf 1080992568731861164) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 87421711769739) (lf 3375425) (lf 87421711769739) (lf 87421711769739)) (lf 106115288719513) (lf 1794263)) (node (node (lf 9597722763) (lf 65427854778423) (lf 9597722763) (lf 9597722763)) (node (lf 1026919682631073957) (lf 3539297) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1581215) (lf 123709622509721)) (node (node (lf 43433863536651) (lf 16846348527) (lf 43433863536651) (lf 43433863536651)) (node (lf 102816082665643) (lf 1425454) (lf 102816082665643) (lf 102816082665643)) (lf 48933166964805) (lf 52232909873183)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (lf 450613) (lf 13758931085) (lf 7986864231))) (node (node (node (lf 22541666164743) (lf 132507192090799) (lf 22541666164743) (lf 22541666164743)) (node (lf 1279038238836817932) (lf 3375433) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 9150449853405433594024) (lf 14832803989)) (node (node (lf 15944059559941) (lf 2039929) (lf 15944059559941) (lf 15944059559941)) (node (lf 127005338443943) (lf 3211631) (lf 127005338443943) (lf 127005338443943)) (lf 12953559225) (lf 9150593986187843240088)) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (lf 11611234469) (lf 114912455614601) (lf 14967038159)) (node (node (lf 10256777044239291965446) (lf 3522847) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12685090997) (lf 100949364644899552838074382) (lf 66527500755017)))) (node (node (node (node (lf 1409392645) (lf 8255266859) (lf 1409392645) (lf 1409392645)) (node (lf 10330573011789929414664) (lf 3375405) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12416639143) (lf 132505178595533)) (node (node (lf 84122371432581) (lf 202317723713640) (lf 84122371432581) (lf 84122371432581)) (node (lf 10551960965571011592206) (lf 3457359) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115557187741) (lf 14967038151)) (node (node (lf 86321394720901) (lf 136905708208312) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920940896786378440740) (lf 3309943) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 117111747289221) (lf 123709890977997)) (node (node (lf 114910844559503) (lf 3522827) (lf 114910844559503) (lf 114910844559503)) (lf 96218744414351) (lf 12175328519692063694858) (lf 123709958062288))) (node (node (node (lf 13221798021) (lf 16980517093) (lf 13221798021) (lf 13221798021)) (node (lf 32437673631771) (lf 3309875) (lf 32437673631771) (lf 32437673631771)) (lf 35737953542185) (lf 132505178546321)) (node (node (lf 1138699) (lf 139104933028053) (lf 1138699) (lf 1138699)) (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 53332287332377)) (node (node (lf 1171471) (lf 25502392442) (lf 1171471) (lf 1171471)) (node (lf 828759099802173576) (lf 3416479) (lf 828759099802173576) (lf 828759099802173576)) (lf 118211393167559) (lf 9298167940976811344076)) (node (node (lf 10182836931263069331460) (lf 3293461) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 106114751766673) (lf 1495237412451287052) (lf 6778560549))) (node (node (node (lf 13355786375) (lf 1957999) (lf 13355786375) (lf 13355786375)) (node (lf 120407060603019) (lf 3506497) (lf 120407060603019) (lf 120407060603019)) (lf 136901614297241) (lf 7852466261)) (node (node (lf 11476787339) (lf 13798705064517816729654) (lf 11476787339) (lf 11476787339)) (node (lf 1368103) (lf 3260771) (lf 1368103) (lf 1368103)) (lf 12282355871) (lf 123709622493385)) (node (node (lf 43433863667727) (lf 2056415) (lf 43433863667727) (lf 43433863667727)) (node (lf 129204361715851) (lf 1687630) (lf 129204361715851) (lf 129204361715851)) (lf 48933166964745) (lf 123710025195727)) (node (node (lf 954862087519248516) (lf 3326235) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499317) (lf 52232104534087) (lf 6912794663))) (node (node (node (lf 22541129293829) (lf 16175194319) (lf 22541129293829) (lf 22541129293829)) (node (lf 103914386186381) (lf 3490121) (lf 103914386186381) (lf 103914386186381)) (lf 9150449853405299277976) (lf 9003002018649834291348)) (node (node (lf 42333143965709) (lf 66528305946681) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005338427527) (lf 3375473) (lf 127005338427527) (lf 127005338427527)) (lf 1613893) (lf 8255168603)) (node (node (lf 113811198828687) (lf 3350935) (lf 113811198828687) (lf 113811198828687)) (lf 12684992677) (lf 119311039013001) (lf 8265145767599913156766)) (node (node (lf 100615582834823) (lf 3309861) (lf 100615582834823) (lf 100615582834823)) (lf 12685058213) (lf 113813078204559) (lf 62129454227529))))) (node (node (node (node (node (lf 90119) (lf 66528037642313) (lf 90119) (lf 90119)) (node (lf 963870386419851398) (lf 3309863) (lf 963870386419851398) (lf 963870386419851398)) (lf 16443154581) (lf 122609439662223)) (node (node (lf 22541666230281) (lf 131407411798191) (lf 22541666230281) (lf 22541666230281)) (node (lf 990878240020267148) (lf 3293515) (lf 990878240020267148) (lf 990878240020267148)) (lf 1414197357163397146) (lf 52232775720983)) (node (node (lf 42334217805837) (lf 113643491687329514818043960) (lf 42334217805837) (lf 42334217805837)) (node (lf 31338833174565) (lf 3506545) (lf 31338833174565) (lf 31338833174565)) (lf 46734412128261) (lf 12765696389844702937114)) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (lf 61026049810447) (lf 972891882211819656) (lf 23623114846))) (node (node (node (lf 4630814725) (lf 1925323) (lf 4630814725) (lf 4630814725)) (node (lf 84122774184073) (lf 3522861) (lf 84122774184073) (lf 84122774184073)) (lf 2023607) (lf 132506252353743)) (node (node (lf 110512261111941) (lf 132507124760752) (lf 110512261111941) (lf 110512261111941)) (node (lf 10671579287) (lf 3227987) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 16577650839)) (node (node (lf 112711552868493) (lf 68727731871803) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335525) (lf 3473785) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 139103053766813)) (node (node (lf 792713258540826760) (lf 3211535) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524526737) (lf 129207314800843) (lf 194620672491620))) (node (node (node (lf 2617319431) (lf 16174915757) (lf 2617319431) (lf 2617319431)) (node (lf 32437673615371) (lf 3473719) (lf 32437673615371) (lf 32437673615371)) (lf 35737953443865) (lf 8855446076609772716176)) (node (node (lf 1812062219) (lf 1135043461982748884) (lf 1812062219) (lf 1812062219)) (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (lf 12953542815) (lf 53332287234073)) (node (node (lf 25839664226311) (lf 16980599005) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827026571307) (lf 3383707) (lf 58827026571307) (lf 58827026571307)) (lf 127008023109831) (lf 9298167940976408625308)) (node (node (lf 99516339658901) (lf 3293463) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 112713566560397) (lf 16443547813))) (node (node (node (lf 13355901063) (lf 62129856700463) (lf 13355901063) (lf 13355901063)) (node (lf 981886983952621706) (lf 3260741) (lf 981886983952621706) (lf 981886983952621706)) (lf 136901614280873) (lf 12544308436063486509076)) (node (node (lf 1155085) (lf 136905775440087) (lf 1155085) (lf 1155085)) (node (lf 30239724199943) (lf 3359079) (lf 30239724199943) (lf 30239724199943)) (lf 1581121) (lf 136903762026649)) (node (node (lf 113809185431691) (lf 3162371) (lf 113809185431691) (lf 113809185431691)) (lf 1351104630041640972) (lf 12101460469257547055112) (lf 123710025162911)) (node (node (lf 30238247673863) (lf 3490077) (lf 30238247673863) (lf 30238247673863)) (lf 3825639461) (lf 61029271330887) (lf 16577781959)))) (node (node (node (node (lf 1138823) (lf 108807751488355205487820840) (lf 1138823) (lf 1138823)) (node (lf 31337759301641) (lf 3457321) (lf 31337759301641) (lf 31337759301641)) (lf 3825655831) (lf 8191291231262545068174)) (node (node (lf 79791760605869319544422404) (lf 16040714415) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 990895282651824268) (lf 3440973) (lf 990895282651824268) (lf 990895282651824268)) (lf 1532075) (lf 7986667591)) (node (node (lf 81000834017453136196747268) (lf 136905775554745) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 57728185999399) (lf 3277173) (lf 57728185999399) (lf 57728185999399)) (lf 117111747322053) (lf 14832853147)) (node (node (lf 149534722342924) (lf 3457287) (lf 149534722342924) (lf 149534722342924)) (lf 11142328842320922066958) (lf 58829174317131) (lf 123710025212113))) (node (node (node (lf 11074084997) (lf 16846250155) (lf 11074084997) (lf 11074084997)) (node (lf 972861642219094152) (lf 3457327) (lf 972861642219094152) (lf 972861642219094152)) (lf 1515577) (lf 132505178579145)) (node (node (lf 110512261243017) (lf 68727597867061) (lf 110512261243017) (lf 110512261243017)) (node (lf 14966579351) (lf 3391829) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 66526963769431)) (node (node (lf 112711552966797) (lf 16980598971) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222821) (lf 3219847) (lf 101716705222821) (lf 101716705222821)) (lf 56630687899719) (lf 139103322218701)) (node (node (lf 936845489248256136) (lf 3457297) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030849705) (lf 1053962173263995018) (lf 15705358564))) (node (node (node (lf 2617434119) (lf 16980222125) (lf 2617434119) (lf 2617434119)) (node (lf 10404368998033204142090) (lf 3309881) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 94300641436780481776877592) (lf 185823505596500)) (node (node (lf 5033385995) (lf 66528440279127) (lf 5033385995) (lf 5033385995)) (node (lf 125906229469349) (lf 3473761) (lf 125906229469349) (lf 125906229469349)) (lf 1581239) (lf 103972048106303450790821912)) (node (node (lf 43433863553039) (lf 139104664395965) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827026554891) (lf 1294366) (lf 58827026554891) (lf 58827026554891)) (lf 1035945575462789254) (lf 53332690001999)) (node (node (lf 117110136316053) (lf 3473689) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 14027432133) (lf 7986815079))) (node (node (node (lf 13745036271623) (lf 13503516619794991923246) (lf 13745036271623) (lf 13745036271623)) (node (lf 1279038238836817932) (lf 3211591) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 136902151184537) (lf 14564368533)) (node (node (lf 24740957888523) (lf 16577781943) (lf 24740957888523) (lf 24740957888523)) (node (lf 10847144912193109417990) (lf 3309929) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 2621505) (lf 136903761928345)) (node (node (lf 96217938927759) (lf 3227907) (lf 96217938927759) (lf 96217938927759)) (lf 164929764360204) (lf 119310502125765) (lf 14967070927)) (node (node (lf 47832447049751) (lf 3440927) (lf 47832447049751) (lf 47832447049751)) (lf 7852171301) (lf 12322920480632667160590) (lf 66528037642343)))) (node (node (node (node (lf 1409359877) (lf 7449960523) (lf 1409359877) (lf 1409359877)) (node (lf 48932092846101) (lf 3260715) (lf 48932092846101) (lf 48932092846101)) (lf 7986405399) (lf 8781650092016033906830)) (node (node (lf 92919001325703) (lf 202317723713640) (lf 92919001325703) (lf 92919001325703)) (node (lf 52228882915343) (lf 3359055) (lf 52228882915343) (lf 52228882915343)) (lf 16845856939) (lf 14564384967)) (node (node (lf 95118293049483) (lf 136905708437688) (lf 95118293049483) (lf 95118293049483)) (node (lf 57727112224777) (lf 3211639) (lf 57727112224777) (lf 57727112224777)) (lf 117111478853765) (lf 14698504347)) (node (node (lf 97316511015053) (lf 3293449) (lf 97316511015053) (lf 97316511015053)) (lf 11879702695) (lf 58829979639883) (lf 1013431976714764496))) (node (node (node (lf 13221601413) (lf 16980467917) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850651272) (lf 3195187) (lf 972878684850651272) (lf 972878684850651272)) (lf 31339772715033) (lf 132505178579089)) (node (node (lf 7379454317793297612932) (lf 13724918087123332661300) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 24741763391493) (lf 3211609) (lf 24741763391493) (lf 24741763391493)) (lf 139100905971869) (lf 66526426882073)) (node (node (lf 7527046286980976582794) (lf 208915598884980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828759099802173604) (lf 3342715) (lf 828759099802173604) (lf 828759099802173604)) (lf 12027736550504854519879) (lf 121510330736797)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 1495237412451287052) (lf 7047258149))) (node (node (node (lf 9597689991) (lf 1135039063197843628) (lf 9597689991) (lf 9597689991)) (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 14631485652)) (node (node (lf 10403029131) (lf 1684412239321022550) (lf 10403029131) (lf 10403029131)) (node (lf 1026915284316102788) (lf 3162467) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12550791327) (lf 136903762043081)) (node (node (lf 25840603750407) (lf 16846348511) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218878664843) (lf 1572928) (lf 96218878664843) (lf 96218878664843)) (lf 57729259987013) (lf 52232641437727)) (node (node (lf 954848893111279748) (lf 3244315) (lf 954848893111279748) (lf 954848893111279748)) (lf 483381) (lf 14832738445) (lf 7449927751))) (node (node (node (lf 40133852209159) (lf 16175194343) (lf 40133852209159) (lf 40133852209159)) (node (lf 156132597465100) (lf 3408201) (lf 156132597465100) (lf 156132597465100)) (lf 9150449853405433594008) (lf 16443416773)) (node (node (lf 24740152582149) (lf 66528440295513) (lf 24740152582149) (lf 24740152582149)) (node (lf 127005875314855) (lf 3244399) (lf 127005875314855) (lf 127005875314855)) (lf 12953559217) (lf 9150562459341049888920)) (node (node (lf 113811198697611) (lf 3293443) (lf 113811198697611) (lf 113811198697611)) (lf 11879686309) (lf 119310502125705) (lf 122609976598687)) (node (node (lf 87421443301511) (lf 3178789) (lf 87421443301511) (lf 87421443301511)) (lf 12416622757) (lf 114912858267791) (lf 66527500754985)))) (node (node (node (node (lf 2483134469) (lf 7181262891) (lf 2483134469) (lf 2483134469)) (node (lf 10330573028832560988180) (lf 3391789) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12416639127) (lf 114912858316945)) (node (node (lf 92918464454789) (lf 24696987752) (lf 92918464454789) (lf 92918464454789)) (node (lf 1288081172555055126) (lf 3490127) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 139101174472891) (lf 16577716439)) (node (node (lf 95117487743109) (lf 136905573990584) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940888539839889416) (lf 3342711) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907840311429) (lf 139103322218715)) (node (node (lf 97316510998665) (lf 3178765) (lf 97316510998665) (lf 97316510998665)) (lf 11745419407) (lf 120410416455883) (lf 123709823844560))) (node (node (node (lf 7231862348606289805445) (lf 16175112397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029859676187) (lf 3326259) (lf 50029859676187) (lf 50029859676187)) (lf 35737953542169) (lf 132506252353681)) (node (node (lf 1006739467) (lf 139104933028021) (lf 1006739467) (lf 1006739467)) (node (lf 55528357404677) (lf 3211615) (lf 55528357404677) (lf 55528357404677)) (lf 9298023808194401632412) (lf 66526426865737)) (node (node (lf 17043571204107) (lf 208915598884980) (lf 17043571204107) (lf 17043571204107)) (node (lf 828759099802157192) (lf 3441021) (lf 828759099802157192) (lf 828759099802157192)) (lf 127007486189767) (lf 8265136760400524181660)) (node (node (lf 10182981046451145187332) (lf 3326229) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 132504104607917) (lf 182524098150412) (lf 13134604255219358924836))) (node (node (node (lf 10134610055) (lf 62129856929871) (lf 10134610055) (lf 10134610055)) (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 5973385237)) (node (node (lf 13624270987) (lf 1684411688424226870) (lf 13624270987) (lf 13624270987)) (node (lf 30239724216359) (lf 3309923) (lf 30239724216359) (lf 30239724216359)) (lf 1499311) (lf 136904298930389)) (node (node (lf 81605370651179753903570950) (lf 2023663) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1053944579064430763) (lf 1835104) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57730333745221) (lf 15101321435)) (node (node (lf 1237015) (lf 3375389) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 61028197556295) (lf 108203214782563847118569510))) (node (node (node (lf 40133315338245) (lf 16175194287) (lf 40133315338245) (lf 40133315338245)) (node (lf 121508719730843) (lf 3539273) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 1761367)) (node (node (lf 42334217707533) (lf 66527500640313) (lf 42334217707533) (lf 42334217707533)) (node (lf 819750800968704134) (lf 3408241) (lf 819750800968704134) (lf 819750800968704134)) (lf 46734412161093) (lf 6376087579)) (node (node (lf 6420178585566483398790) (lf 3416479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11611185293) (lf 972891882211819716) (lf 1843297)) (node (node (lf 118207768879239) (lf 3326245) (lf 118207768879239) (lf 118207768879239)) (lf 12685058197) (lf 131406606491851) (lf 62129454227497))))) (node (node (node (node (node (lf 141837671120900) (lf 66528037642281) (lf 141837671120900) (lf 141837671120900)) (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (lf 9002857885867424645268) (lf 131405532684431)) (node (node (lf 40133852274697) (lf 16040911055) (lf 40133852274697) (lf 40133852274697)) (node (lf 990895282651873428) (lf 3342667) (lf 990895282651873428) (lf 990895282651873428)) (lf 1548475) (lf 6376054855)) (node (node (lf 80999653353768227677749252) (lf 13872496543862660726840) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 3539313) (lf 22542605918217) (lf 22542605918217)) (lf 55530505150469) (lf 14967087323)) (node (node (lf 1224988445433233416) (lf 3547567) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 61026049777679) (lf 972891882211803272) (lf 193520556818520))) (node (node (node (lf 78582687194285503361908741) (lf 1925291) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 119307280507029) (lf 3359023) (lf 119307280507029) (lf 119307280507029)) (lf 12282290327) (lf 123709085573265)) (node (node (lf 92919001391241) (lf 2007157) (lf 92919001391241) (lf 92919001391241)) (node (lf 10671579279) (lf 3277139) (lf 10671579279) (lf 10671579279)) (lf 106115557138589) (lf 9076798002144061472918)) (node (node (lf 95118293049477) (lf 1702428286225432634) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919941079177) (lf 3506553) (lf 92919941079177) (lf 92919941079177)) (lf 47834058006599) (lf 123709890928845)) (node (node (lf 936828446616682632) (lf 3375377) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849709) (lf 120410416439435) (lf 1892581))) (node (node (node (lf 4764803079) (lf 16980418765) (lf 4764803079) (lf 4764803079)) (node (lf 50029859659787) (lf 3522871) (lf 50029859659787) (lf 50029859659787)) (lf 66524816023593) (lf 712789)) (node (node (lf 2885804043) (lf 1135043461982748852) (lf 2885804043) (lf 2885804043)) (node (lf 95119098552453) (lf 3375457) (lf 95119098552453) (lf 95119098552453)) (lf 1581243) (lf 66526963769369)) (node (node (lf 43431850270727) (lf 16980598973) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438613270539) (lf 1179664) (lf 32438613270539) (lf 32438613270539)) (lf 118211393151111) (lf 1826911)) (node (node (lf 117108525703317) (lf 3375385) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 14832738507) (lf 15369543845))) (node (node (node (lf 13356032135) (lf 61030076637231) (lf 13356032135) (lf 13356032135)) (node (lf 1286173) (lf 3293509) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 14832836821)) (node (node (lf 15944059559947) (lf 136905775440055) (lf 15944059559947) (lf 15944059559947)) (node (lf 56628540203047) (lf 3408231) (lf 56628540203047) (lf 56628540203047)) (lf 21475369016) (lf 136904298930377)) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (lf 164929764409380) (lf 12101532526851584983048) (lf 15101321423)) (node (node (lf 47832447000599) (lf 3522845) (lf 47832447000599) (lf 47832447000599)) (lf 3825639445) (lf 61029271330831) (lf 16577781927)))) (node (node (node (node (lf 9262121092) (lf 108807751456828358694338600) (lf 9262121092) (lf 9262121092)) (node (lf 48932092846103) (lf 3506473) (lf 48932092846103) (lf 48932092846103)) (lf 7986421815) (lf 8781587041621250719886)) (node (node (lf 84122371432583) (lf 8855513644349823500462) (lf 84122371432583) (lf 84122371432583)) (node (lf 1302559) (lf 3457357) (lf 1302559) (lf 1302559)) (lf 1532059) (lf 5839052823)) (node (node (lf 86321394720907) (lf 136905775325369) (lf 86321394720907) (lf 86321394720907)) (node (lf 57727112241161) (lf 3309941) (lf 57727112241161) (lf 57727112241161)) (lf 125907840344261) (lf 14967070923)) (node (node (lf 149534722342920) (lf 3490055) (lf 149534722342920) (lf 149534722342920)) (lf 1360147563759878158) (lf 43435877294091) (lf 123710025179345))) (node (node (node (lf 13221568645) (lf 16980517099) (lf 13221568645) (lf 13221568645)) (node (lf 972878684850667668) (lf 3506479) (lf 972878684850667668) (lf 972878684850667668)) (lf 35737953558569) (lf 114912724066449)) (node (node (lf 6198790635083801870468) (lf 68727329300565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 999886538786652302) (lf 3473749) (lf 999886538786652302) (lf 999886538786652302)) (lf 139101174472861) (lf 53332287348761)) (node (node (lf 6346382602072256233604) (lf 16846119099) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716168319113) (lf 3244411) (lf 101716168319113) (lf 101716168319113)) (lf 56629748359175) (lf 123709890863261)) (node (node (lf 936845489248239752) (lf 3490065) (lf 936845489248239752) (lf 936845489248239752)) (lf 106114751783057) (lf 1053962173398212746) (lf 1876069))) (node (node (node (lf 4764917767) (lf 1135039063198040268) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426366930954) (lf 3391803) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 94300641405253634983526424) (lf 1761493)) (node (node (lf 5033517067) (lf 66528440279095) (lf 5033517067) (lf 5033517067)) (node (lf 125905424130181) (lf 3490145) (lf 125905424130181) (lf 125905424130181)) (lf 12953444511) (lf 123709622509769)) (node (node (lf 25840603750411) (lf 16980353213) (lf 25840603750411) (lf 25840603750411)) (node (lf 10994736881380184383498) (lf 1376296) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1035945575865442438) (lf 53332690001951)) (node (node (lf 99516339626117) (lf 3490073) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 14832771277) (lf 7047274567))) (node (node (node (lf 22541129293831) (lf 16175194347) (lf 22541129293831) (lf 22541129293831)) (node (lf 156132597514260) (lf 3293511) (lf 156132597514260) (lf 156132597514260)) (lf 136901614182553) (lf 14832804037)) (node (node (lf 42333143932939) (lf 135805189939383) (lf 42333143932939) (lf 42333143932939)) (node (lf 100617059377319) (lf 3391851) (lf 100617059377319) (lf 100617059377319)) (lf 21475369016) (lf 9150593986187843240136)) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (lf 103915728511147) (lf 110514274869385) (lf 122610245034143)) (node (node (lf 10256777044239291973655) (lf 3473695) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 7852171285) (lf 12322920488879339945998) (lf 62129454243913)))) (node (node (node (node (lf 2483101701) (lf 7449960491) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846089) (lf 3309867) (lf 48932092846089) (lf 48932092846089)) (lf 11437512781245968597014) (lf 114912858317001)) (node (node (lf 110511187370119) (lf 202317723713640) (lf 110511187370119) (lf 110511187370119)) (node (lf 52228882882575) (lf 3408207) (lf 52228882882575) (lf 52228882882575)) (lf 16845856923) (lf 16577667287)) (node (node (lf 112710479093899) (lf 1121531563521802424) (lf 112710479093899) (lf 112710479093899)) (node (lf 57728185999369) (lf 3252619) (lf 57728185999369) (lf 57728185999369)) (lf 125907571875973) (lf 16846119067)) (node (node (lf 114908697059469) (lf 3391755) (lf 114908697059469) (lf 114908697059469)) (lf 11879702671) (lf 12175328519692063703115) (lf 123709958095064))) (node (node (node (lf 11074183301) (lf 16980467885) (lf 11074183301) (lf 11074183301)) (node (lf 1269787) (lf 3227955) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 132506252353737)) (node (node (lf 7379454317793767399558) (lf 13724936101521842143284) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528357437477) (lf 3277145) (lf 55528357437477) (lf 55528357437477)) (lf 139100905906333) (lf 53332287332425)) (node (node (lf 7527046286980775231620) (lf 208915598884980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792726454291169416) (lf 3375485) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027736550504451858438) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 1495237412451287052) (lf 7852564549))) (node (node (node (lf 10134560903) (lf 1135035764260307116) (lf 10134560903) (lf 10134560903)) (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 1744981)) (node (node (lf 13624254603) (lf 1684412239321022518) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682362613892) (lf 3195235) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1532079) (lf 119311441666201)) (node (node (lf 43432789794823) (lf 2056439) (lf 43432789794823) (lf 43432789794823)) (node (lf 102815948431499) (lf 1638472) (lf 102815948431499) (lf 102815948431499)) (lf 40136939708425) (lf 12913153249393756520526)) (node (node (lf 954862087519273109) (lf 3277083) (lf 954862087519273109) (lf 954862087519273109)) (lf 483383) (lf 8117504253868195217548) (lf 7449927719))) (node (node (node (lf 40134925950983) (lf 132507192058063) (lf 40134925950983) (lf 40134925950983)) (node (lf 86322065875085) (lf 3424585) (lf 86322065875085) (lf 86322065875085)) (lf 9150418326558640242840) (lf 14295802005)) (node (node (lf 42332338626565) (lf 66528306077785) (lf 42332338626565) (lf 42332338626565)) (node (lf 127004935774343) (lf 3285391) (lf 127004935774343) (lf 127004935774343)) (lf 12953526449) (lf 1794139)) (node (node (lf 113810124955783) (lf 3318163) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 114912455598217) (lf 14967038111)) (node (node (lf 100615985504407) (lf 3227941) (lf 100615985504407) (lf 100615985504407)) (lf 12416622741) (lf 122609439695047) (lf 57731273269289)))) (node (node (node (node (lf 4630618117) (lf 13355992209000575352874) (lf 4630618117) (lf 4630618117)) (node (lf 84628054252196339615170568) (lf 3440941) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16577405111) (lf 123709085573321)) (node (node (lf 110510650499205) (lf 16175194321) (lf 110510650499205) (lf 110510650499205)) (node (lf 1288081172555055118) (lf 3539279) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 103916399599773) (lf 14967038103)) (node (node (lf 112709673787525) (lf 2056315) (lf 112709673787525) (lf 112709673787525)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026932878649892996) (lf 123709890977949)) (node (node (lf 114908697043081) (lf 3195149) (lf 114908697043081) (lf 114908697043081)) (lf 8781442908838841073806) (lf 129206509478091) (lf 843877))) (node (node (node (lf 1105927) (lf 16175112365) (lf 1105927) (lf 1105927)) (node (lf 32437539397643) (lf 3522869) (lf 32437539397643) (lf 32437539397643)) (lf 66524816023605) (lf 8855446076609906966728)) (node (node (lf 1812045835) (lf 136905641205973) (lf 1812045835) (lf 1812045835)) (node (lf 10773348923201055662084) (lf 3244383) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 9298010295745849426076) (lf 48933972287513)) (node (node (lf 25839664226315) (lf 25502392436) (lf 25839664226315) (lf 25839664226315)) (node (lf 1400875) (lf 3473789) (lf 1400875) (lf 1400875)) (lf 113812943986823) (lf 9298167940976811344028)) (node (node (lf 10182981059645284720644) (lf 3162391) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 132503030833297) (lf 14027432139) (lf 2007269))) (node (node (node (lf 11208351879) (lf 62129856929839) (lf 11208351879) (lf 11208351879)) (node (lf 120407194820747) (lf 3547567) (lf 120407194820747) (lf 120407194820747)) (lf 106115288703129) (lf 7852433477)) (node (node (lf 11476885643) (lf 16712130791) (lf 11476885643) (lf 11476885643)) (node (lf 25841275035655) (lf 3342691) (lf 25841275035655) (lf 25841275035655)) (lf 1499295) (lf 123709622493337)) (node (node (lf 81605370723245044522893318) (lf 2023647) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1053944579064422538) (lf 1966192) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 48933166948361) (lf 123710025195679)) (node (node (lf 17044108140551) (lf 3391773) (lf 17044108140551) (lf 17044108140551)) (lf 1532087) (lf 61029271330891) (lf 16577847527))) (node (node (node (lf 22541666164741) (lf 132507191861423) (lf 22541666164741) (lf 22541666164741)) (node (lf 103914386137229) (lf 3195211) (lf 103914386137229) (lf 103914386137229)) (lf 3959775259) (lf 6376071255)) (node (node (lf 24740957888517) (lf 13872496543863466164312) (lf 24740957888517) (lf 24740957888517)) (node (lf 1035927981128999046) (lf 3441009) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 55530505183301) (lf 8255135819)) (node (node (lf 7600842263877932630150) (lf 3424517) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 6936768500368374268044) (lf 7969930299079227113608) (lf 193520556818520)) (node (node (lf 118209782161559) (lf 3162407) (lf 118209782161559) (lf 118209782161559)) (lf 16443220149) (lf 122609439694991) (lf 66527500738633))))) (node (node (node (node (node (lf 1106053) (lf 62129453998121) (lf 1106053) (lf 1106053)) (node (lf 13745439023113) (lf 3408169) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 131406606491791)) (node (node (lf 40134926016521) (lf 16040911023) (lf 40134926016521) (lf 40134926016521)) (node (lf 990895282651873420) (lf 3375437) (lf 990895282651873420) (lf 990895282651873420)) (lf 12685107355) (lf 7986733143)) (node (node (lf 81000833945388945089052676) (lf 13872496542763149099064) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112241189) (lf 3178869) (lf 57727112241189) (lf 57727112241189)) (lf 11953940565910847266820) (lf 14832853195)) (node (node (lf 1224988445433233416) (lf 3358983) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1360112928808026126) (lf 1663051) (lf 23623114840))) (node (node (node (lf 9463472261) (lf 16040943819) (lf 9463472261) (lf 9463472261)) (node (lf 119307280507017) (lf 3408175) (lf 119307280507017) (lf 119307280507017)) (lf 16577388711) (lf 132505178595473)) (node (node (lf 110511187435657) (lf 68727597867109) (lf 110511187435657) (lf 110511187435657)) (node (lf 10671546511) (lf 3293523) (lf 10671546511) (lf 10671546511)) (lf 139101174472885) (lf 1777753)) (node (node (lf 112710479093893) (lf 16980599019) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716705222823) (lf 3162491) (lf 101716705222823) (lf 101716705222823)) (lf 56630151028807) (lf 139103322218709)) (node (node (lf 7674638247921714299016) (lf 3408145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 129206509461643) (lf 1925349))) (node (node (node (lf 1543626759) (lf 16980418733) (lf 1543626759) (lf 1543626759)) (node (lf 50031738740763) (lf 3178809) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023577) (lf 745557)) (node (node (lf 5033287691) (lf 1135041811574325428) (lf 5033287691) (lf 5033287691)) (node (lf 125905692598437) (lf 3408225) (lf 125905692598437) (lf 125905692598437)) (lf 12953510063) (lf 66526426767385)) (node (node (lf 25840603766799) (lf 16980549853) (lf 25840603766799) (lf 25840603766799)) (node (lf 32438747488267) (lf 1245208) (lf 32438747488267) (lf 32438747488267)) (lf 127007486173319) (lf 53332690034767)) (node (node (lf 99516071190661) (lf 3408153) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 121509793849485) (lf 1892455))) (node (node (node (lf 7305658333200028598407) (lf 61029808201775) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15944730714125) (lf 3342661) (lf 15944730714125) (lf 15944730714125)) (lf 106115288604825) (lf 14564368581)) (node (node (lf 24740152582155) (lf 136905775308983) (lf 24740152582155) (lf 24740152582155)) (node (lf 56628540137479) (lf 3424615) (lf 56628540137479) (lf 56628540137479)) (lf 21475369016) (lf 123709622395033)) (node (node (lf 96216999387271) (lf 3195139) (lf 96216999387271) (lf 96216999387271)) (lf 1351104630041640972) (lf 12101532535098123534344) (lf 123710025097375)) (node (node (lf 30238650327047) (lf 3359007) (lf 30238650327047) (lf 30238650327047)) (lf 7852204085) (lf 12322920488879339946054) (lf 15503777959)))) (node (node (node (node (lf 1089541) (lf 1925227) (lf 1089541) (lf 1089541)) (node (lf 31337759285257) (lf 3522857) (lf 31337759285257) (lf 31337759285257)) (lf 3691307031) (lf 8781650092566125297806)) (node (node (lf 92918464454791) (lf 1974385) (lf 92918464454791) (lf 92918464454791)) (node (lf 17044242358287) (lf 3490125) (lf 17044242358287) (lf 17044242358287)) (lf 2056379) (lf 103367511432038939215052822)) (node (node (lf 95117487743115) (lf 136905641107641) (lf 95117487743115) (lf 95117487743115)) (node (lf 31338833158153) (lf 3342709) (lf 31338833158153) (lf 31338833158153)) (lf 112713432342661) (lf 14967070875)) (node (node (lf 149534722326536) (lf 3522823) (lf 149534722326536) (lf 149534722326536)) (lf 1360147563759845390) (lf 50032947060747) (lf 123709890961617))) (node (node (node (lf 10000375941) (lf 16175161549) (lf 10000375941) (lf 10000375941)) (node (lf 7969822186296669536392) (lf 3522863) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 132506252353741)) (node (node (lf 7379382255801213173892) (lf 68727329300533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 66526426882121)) (node (node (lf 7526974222789667537028) (lf 1135045110511911098) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716705222793) (lf 3277179) (lf 101716705222793) (lf 101716705222793)) (lf 56630151012359) (lf 139103322218653)) (node (node (lf 1220629) (lf 3522833) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 1679437) (lf 7852597349))) (node (node (node (lf 4765048839) (lf 1135039063198040236) (lf 4765048839) (lf 4765048839)) (node (lf 10404369013426501148682) (lf 3350935) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 106115288719529) (lf 1794261)) (node (node (lf 80396297311661228071944203) (lf 66528440148023) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 99517413499013) (lf 3514795) (lf 99517413499013) (lf 99517413499013)) (lf 1581231) (lf 136904298930391)) (node (node (lf 43432789794827) (lf 1139548161054572732) (lf 43432789794827) (lf 43432789794827)) (node (lf 10994736881380318601226) (lf 1409068) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1646665) (lf 53332689936415)) (node (node (lf 117108525670533) (lf 3522841) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497287824) (lf 14832738501) (lf 7047274535))) (node (node (node (lf 40133315338247) (lf 132507192090831) (lf 40133315338247) (lf 40133315338247)) (node (lf 156132597514252) (lf 3342663) (lf 156132597514252) (lf 156132597514252)) (lf 7084382990303170461848) (lf 16443482325)) (node (node (lf 42334217674763) (lf 1117028512710705334) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218610196615) (lf 3457387) (lf 96218610196615) (lf 96218610196615)) (lf 21475369016) (lf 8265118743802991411352)) (node (node (lf 113811198713999) (lf 3260675) (lf 113811198713999) (lf 113811198713999)) (lf 11879686315) (lf 119311039013063) (lf 14967070879)) (node (node (lf 10256777044238889312262) (lf 3490079) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 11363716797751741415444) (lf 12322920488879339913230) (lf 62129454243881)))) (node (node (node (node (lf 4630585349) (lf 8255266891) (lf 4630585349) (lf 4630585349)) (node (lf 10330428896601853558792) (lf 3326251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1515703) (lf 123709085573325)) (node (node (lf 110512261111943) (lf 24696987758) (lf 110512261111943) (lf 110512261111943)) (node (lf 1288046537603203086) (lf 3440975) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 106115557187757) (lf 14564384919)) (node (node (lf 112711552835723) (lf 1121531563521802424) (lf 112711552835723) (lf 112711552835723)) (node (lf 10920724715757726105608) (lf 3277175) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377247941) (lf 9224371956933029609626)) (node (node (lf 114908697059465) (lf 3457291) (lf 114908697059465) (lf 114908697059465)) (lf 11745452199) (lf 12175328519691929477130) (lf 123709958095056))) (node (node (node (lf 13221666949) (lf 15772262573) (lf 13221666949) (lf 13221666949)) (node (lf 17044376608779) (lf 3277107) (lf 17044376608779) (lf 17044376608779)) (lf 66524279136281) (lf 123709085524113)) (node (node (lf 7379454317793767399556) (lf 139104933028069) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528088969221) (lf 3293529) (lf 55528088969221) (lf 55528088969221)) (lf 9298023808194401697964) (lf 66526963769429)) (node (node (lf 7527046286980976582788) (lf 208915598884980) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 828755251310133384) (lf 3391869) (lf 828755251310133384) (lf 828755251310133384)) (lf 12027736550504854511622) (lf 139103053652125)) (node (node (lf 29139004465157) (lf 3277077) (lf 29139004465157) (lf 29139004465157)) (lf 132503030833321) (lf 182524098199564) (lf 7852564517))) (node (node (node (lf 11208302727) (lf 1135039062795190444) (lf 11208302727) (lf 11208302727)) (node (lf 102814874558603) (lf 3473729) (lf 102814874558603) (lf 102814874558603)) (lf 136901614297257) (lf 5973385285)) (node (node (lf 10403045515) (lf 1684412239320891446) (lf 10403045515) (lf 10403045515)) (node (lf 1026919682631049348) (lf 3228003) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1532063) (lf 136903762043033)) (node (node (lf 43433863536647) (lf 16846282975) (lf 43433863536647) (lf 43433863536647)) (node (lf 102816082649227) (lf 1671244) (lf 102816082649227) (lf 102816082649227)) (lf 57730333745223) (lf 12913148743045081579550)) (node (node (lf 954862087250813060) (lf 3293467) (lf 954862087250813060) (lf 954862087250813060)) (lf 168229171806260) (lf 1695823) (lf 7986798663))) (node (node (node (lf 13745036271621) (lf 132507192058031) (lf 13745036271621) (lf 13745036271621)) (node (lf 121506572230805) (lf 3457353) (lf 121506572230805) (lf 121506572230805)) (lf 9150449853405433495704) (lf 16443416725)) (node (node (lf 24740957921293) (lf 66528306077753) (lf 24740957921293) (lf 24740957921293)) (node (lf 127005875364007) (lf 3309935) (lf 127005875364007) (lf 127005875364007)) (lf 106115490054320) (lf 6376087627)) (node (node (lf 113811198697607) (lf 3326211) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 119310502109321) (lf 14966972575)) (node (node (lf 118208171548823) (lf 3260709) (lf 118208171548823) (lf 118208171548823)) (lf 16443187381) (lf 131405532717255) (lf 66528037642341)))) (node (node (node (node (lf 2483200005) (lf 1958123) (lf 2483200005) (lf 2483200005)) (node (lf 10330573028832560988168) (lf 3457325) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1499303) (lf 132505178595529)) (node (node (lf 92919001325701) (lf 16175194289) (lf 92919001325701) (lf 92919001325701)) (node (lf 1288081172555022350) (lf 3162451) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 139100906021037) (lf 16577650887)) (node (node (lf 95118293082253) (lf 68727732002907) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940896786378440712) (lf 3424633) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1026937276696404100) (lf 139103053766861)) (node (node (lf 114910844559501) (lf 3244301) (lf 114910844559501) (lf 114910844559501)) (lf 97318524526761) (lf 113813212455051) (lf 876645))) (node (node (node (lf 1006706695) (lf 16980517069) (lf 1006706695) (lf 1006706695)) (node (lf 50029725442059) (lf 3359031) (lf 50029725442059) (lf 50029725442059)) (lf 31339638497305) (lf 8265082710607389065360)) (node (node (lf 2885787659) (lf 136905641205941) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599102173188) (lf 3277151) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9298023808193998979228) (lf 66526426865689)) (node (node (lf 43431850270731) (lf 16980599029) (lf 43431850270731) (lf 43431850270731)) (node (lf 32438747504683) (lf 3506557) (lf 32438747504683) (lf 32438747504683)) (lf 127008023060679) (lf 9298167940976811278492)) (node (node (lf 10182981059645553156100) (lf 3211543) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 106114751733905) (lf 121509793849541) (lf 1876165))) (node (node (node (lf 13355835527) (lf 62129856897103) (lf 13355835527) (lf 13355835527)) (node (lf 981886983952629915) (lf 3178821) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184565) (lf 5704818709)) (node (node (lf 13624369291) (lf 16712130775) (lf 13624369291) (lf 13624369291)) (node (lf 56628003282983) (lf 3391845) (lf 56628003282983) (lf 56628003282983)) (lf 1433759) (lf 136903762026697)) (node (node (lf 87420906365067) (lf 1958111) (lf 87420906365067) (lf 87420906365067)) (node (lf 1417261) (lf 2031736) (lf 1417261) (lf 1417261)) (lf 57730333745161) (lf 123710025162959)) (node (node (lf 30238650343447) (lf 3440925) (lf 30238650343447) (lf 30238650343447)) (lf 12483739828) (lf 52232104534031) (lf 16040911047))) (node (node (node (lf 40133852209157) (lf 16040943823) (lf 40133852209157) (lf 40133852209157)) (node (lf 121508719730837) (lf 3244363) (lf 121508719730837) (lf 121508719730837)) (lf 8254873643) (lf 7986683991)) (node (node (lf 42333143932933) (lf 13872496543863466164280) (lf 42333143932933) (lf 42333143932933)) (node (lf 1035927981531652230) (lf 3457393) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 42336097181701) (lf 6107521051)) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1433647) (lf 936859236700815496) (lf 193520556818520)) (node (node (lf 118208171532423) (lf 3211559) (lf 118208171532423) (lf 118208171532423)) (lf 12148056213) (lf 131405532717199) (lf 66527500738601))))))
set_option maxRecDepth 524288 in
private def p700048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c47381af01c62d2411a828104960fc465f810b06be31e265fc0fb169e32e620b8c6284972d6c4738cb9168e099c5a581af01c62d2411a828304962d5c390865303ee08b4114869100d20ab465ec139197713ac621818c84972d6c4738cb9168e2d2c0d780e304ce2d2411a8283050202f400c85af01f61ce45a786510dea318c12581f513a2274c116822912ca25b435386ed00d213644d8896b0f0e02ac5a881b9000a2b245a683e507d225fc16e8a09062d32e65a38b4b035e038c1338b49046a0a0414180bd00321954332873303762d5c4d880fb12ca2d3c4e88c63049607d437d822d196f1e0c2158cb595a232ce64c84e89963192c0df870107da24da657c9130d2a246a656c3d7037e1204330893699571e1c654c18d194f2b2c652cb011355328e0c68c9789de310e62189aa98f7006405e826718e62d2c5a988e7035e038c5a4823505020a0c5a38c9719422d5c085872106be194c0fb86d718f608b2650c0e305022d6c07d8b4f18c611640fa822d193f1a9c64ecc570f0d326e2758c99930a296a64bc6650e662d5c07d8b4f18c611640fa822c91cf099c0718c2d11cd325603882dd043e324e18f8c919396282e5808a0a991f24645af4c2d969206bc11a8c2d050132363628c8b900a32266378786990f259454f864a98bb13245a54bab927224f424088ab07ad2e2e5668bab1271252e470891891cf2d140d780e304ce2d2411a828105062d6c62e83d907ba101c5c58b610e6a1c8c4a588e70ca5303644b8c150f0521b643687aa91cf2d4c60688e7085610742748a5913062b343c386a70d8a32164888b5e91cf239c52c8983159a1e1c35386c51815239e274844716be239c4894c0d835e2d1c0fe8c0d16be303c2748a5913062b3420b8c210f0d320e4c18acd0f05320626e8b4a98372d0c5124b8b96a606bc0718267169208d414080bd003224c425b835f020a266c4cf8c1b18e625944b689d1146226d45c54c7f813600325c5cc7f07ae06fc24086b90cc224dc5c5878698ff0f4c1f2824d09d21d2463eca5b0f0626145684c7b87e231e624284b698ef274c58a8a3498eb1934328873898e7267c4b689b5133625944e8824904960f4c32381be98e31e0c637cc15113531b65808afe98d7120449c4c6996b221e45ae4c67966e25ec632ca5309dd318e257849d07bd31861f6893c980b13a4602893c98bf08b411980550405317600c80bd04ce06bc0718b49046a0a045a98be116c212141ef83e117f313ac529897b166e24e449e84810e022fe262dc6a718b31e0462bcacd130629642754c5589d2314e52c8983159a1e1a628c4e90f02313e52c8c4d959e2b32625cc391271312644d8c4789d6311657f8c439602295a620ca55187f2c844e44c3d8cc230ee49e8c39966e30de4bd8c3594a613aa619cb05063e30c64c28a0e985f239c48c4c2d9692129424c8c2b89960f7a614c6d10459309e57f8896984b260457f8bf49847201460b4c218d4e1b0411980a716a9307e57d8c1d96722cda60dc99b133e25944b689d1136a06e40dd83d30c8e093204ec09d16a930663a28c1791361df460acaff16022b2a5c5cb8b166d304e38286650d22194a608c0990019303e215844517fa08a2606c8e708b21b5c48a4c0b92362d7a604c97b180f2cdc49e4c05966e2ce45294c0392f62cdc49c4c01882e0f7a5ffc42b085a08cc5fec0a516992fee46f891897f3198412681bf17ef274459489b097eb201c44d4bf38a1e16125f8cbcd12312fbe1ed83dd08dd2fb627b84c30992117c1ef4beb8eca222c0b786250c212fa61be8b4e840f081c104856897cf253c45d8bd989aa2f625e8c76117a12f96393871b0ca52f8e31b86e50b05211e4238b4e97c312cc25083de97bf08a45a34bdd916e244a5e6c6cf17992f6e4b0892b17b3136c1ef4bd7929e246c4958b7a97ab06c40da8b9297a713fc27d8b93800a2e4c3254bd191be1a925e7c7970f361a443ad8bcd8db6194a5e5c16702c200321a3c347029a0e325e4c069010602145a68b55076e228c418883d10862eec3d587df0fc215fc19a8667007214825c4c3c317112f1e41c882d0f55220644088870f552f1645389069787278450fcb01143d2f062c285830a1a143c3d5854100192efe3148b770b0a160c3c8850b0d32194a5dec93d120e2cdc59c8b1c9777207c2c285830f7e2ee63ef87aa899f133c5a84bb78efe2ed62dd8bb3958e2ec659c8a88975f05bc0d34bad856a0d9a5d5cacf167d2ea6313877f0e9e2d625d3cb61107f20fc5ab4ba596ba21ec4514ba38e9e1dfa5d0cadb0f452e7e19f838c973b1c643294b9b971e228a5ccc7b706d52e5e002897512e52e5619f836297272a945c8caf512dd20ce5ab883316c12e3e40f833b06721f043f087aa88b7113c22d83de971b2e143c34b8b96722b1a5c4c82d10721eac5c3c87311452e165638b83967227725c0c9e716862b125bfc33f06c92df648d8919117623941ef4b7b88c6115c1ef4b799006241a5bbc6cd0db2194a5bac83b16ad2dce315861f16ae16345ac4b718c962a844b48b1311b52dbe37286e916aa2d1c044822096db1d24123829b053a011c0f742f1969a0bc45a84b6b8c2a143c304859f00192da63a3874b0c950cde19b8b4c96cf14e4288865296cb036c2d64b638c12184406d85aa91fb241c47e840d11b5) (q (ReplayFast.packedGroup 6 0x3086214891897f3040c6174227968e2d14082826508562d6c5a981af01c62fe45af84451a56303c6108b4d0c9e1944382870b03e6029411986ed044e1c7c5ab8d1982062d3c1da81a302be346419d422796b61d0c31684bf044e0f0c1d4816d16ba2d445ac8d3990c630563c38bff982a225a5fccbf917fe2d6a69bc8071a6b2264699cc150f0d089e15682270349346e4c08aff113512fe68d808d035912ee25f83db09752fe60d7842b168e2d1469183e516b60064353865b046606f405389b116aa25943548a9f0c961bd45fc86529a5b2ca45694d25914a24f2082cb5b020a084c5ff4c5b8cc224f25ffcc9d16a52c9e24682629297182c5ac4915890a0f7a26ec65f037d04161f28019037226c44b28a31168a2d245a384dd035e038c0828b5b16a60a342158b5f088a10c46078b4d07ae029423d82330cca1a5c32986ed0e461c2c1408c5b0e9e2d6431081ad034a0ed402d84b707b2080a082cb49168e1374146842b16b62d4c0d780e3020a0a04385891511c234b432986d703fa08b248ac3e5003206e44da896d133e26c44b28a31168a2d1c21581af1a521b5c46f822d04662ffc48a81fb01320f5c006847b01720f7c08388bb0b5e31d2082c3e5003206e44da896d133e2d145a48b47051a10ac0d7894b0dea1c8c5b08b2707b20f7425b835f0842041411480b9182302346084b2791e20f9400c81b9137225d458689b112ca2c9c5a48c63169e06ec6928ac692972fec3298d290cca252a5fdc6d717f534a66948c5e9a63348c5a344dd89ba2d12697c165001931fe0478c7e9a330b1400644dd96922d2c5a981af01c61374140870b1a5634645af4d2d8cca2462695c42b088e11145a38b4d181e02940fb82331a5319943294d19835e0a04385825108562d6c68c8b471a4f084c64e4d199a46194c332822d046607cc60844dd96a6137461bc213193a2d6a26ecb4916960f942158b5b16a600640d78b47037226c44dc896512ea2c9c58684dd1842327226ec1af08562d1c26e8c63169e2f845b083e516be348c61b84dd18c62d3c5f087331a322d5a692c97b1a4934665b083e50b5e31d468c8c378ca61bd461b8d2594362cdc49c893d0cc222cc3cf87b7124a11fc1b24d238dae34860fb822c9a3f0e3c44b8d1d944a2d0c57c4d1b835206b40af8c109a332d7c68bc42b185b19945fcc66f1235099e0718267185a2fe268ac8051125344e6318b4e9a231f64174483b905e20ea687c18d071a306c4d24d0d96a221c643888a29a17111c6514d09964a273656789cc9a0f07842748a5114aa26244bf89e713920a7c33e821e93af2b0c4eb4d05810a0632587c979161d340e0a4818c9a0318d45aa4cff8d4e1b1c3cc863716a930061f88485180133f65288cfb9686279a5fcc267169209240d780e3046a0a0c3978b6116a602f400c84eb14a625ec59b893d07da2fe267cc989134933de39b8b5701f630ba176cb4d05da2d4267ac77f158a26244f38ce299e70c7c3d788b299e3051c0a48b5116b20ebc43d861f1145337e5f084b319bd33be16e838699db25ac0024ceb930226ac0c64c2b898a30aa674c5690ac61f3429b4cdb800a093466d896a90df21bc43a87aa995332a43c24ce7893212941ef4ce592f22762671c1df053d338658a8aa2837706ec3a6878294e32a4c5a18a7099bf23845ed4ccf999e06fa31cc6c30d8a2d545af863901522dec5cd483b90761eaa66ec6990fd12f76044821e9283237c2158bdd1232244c348894112c221b6439886c99b72c544e9487990f2228a66ccb29164d32c665a8782995b18e45aa4c2f90822d3a473ca3107ad09265ad88e7185e092263cc3ed0cc206fc4d8896514622a7c1eb82470c9530be00c80bd04ce06bc0718b49046a0a0c1408c7909522d3c24c84a507be03ec5ab8cd916962d845a487330e42194c66e867b080e30bc5af86c50f0e2b1c5648acb12f625fc4c08b37139226ac656806b000a258c4b5896f12ca25b44b889b113a62a9465886470cc2336c1264cad831a05041478005043e258c4b783e512ca25c44d88a371959336e2408936985f2d2439987210ca633742298c2f0d4e1b4c3c38b551596021466d4cdd8cf606bc5a3845103fa08a403481bb1596336e4c089ab031a051c263c4c716a133661338b49035e038c11a82810932129466bc4c907bd33564db8c83972200124f7c98313dd21de3b888790c1109265ad88e716a6092443b8c9d042608442778cbb14b20a4c641487784922d6c5a98267169206bc07182350506006443b8b570e661c8432984eb0cf629644c18acd0375334e0f3829e83771e1c3c1865b0e9206ec665c64b13622ca454f487784922d6c5a98267169206bc07182350502239c07d8b4f1996318a438c87710e220f43d54ccb968e06bc2758a5913062b343c387830d4e0a4c6658cd18456106c1194ccf87ae26c4666cb291461332e0348cba99930bb4663c3790665331643b88710f5527460558b4c8497295c275424996b62d4c1338b49035e038c11a82830502239c63c8b610496006405e8c9d0d72084c2778a5312f62cdc4e883d307da092449b89d30e0225b45518cc293a306fc4d8896513a231ac1244cc38d5a1ae43254cc1988613aa65fc4ef18f7311444d424b98f6092a63cc4b50e6e2d3c07d8b5698e7111c3628c548497006405e826718e6) (ReplayFast.packedGroup 6 0x266c0834d2d9a5a0f5a69ccd41144934b651d8b0f961e22ca68cc98114ed02965ad8b531a4e0292650c8b30f4634b45834b91800a2e4451b4c258852080241fc8b312791cde1288282814b04145a98ca1107e2d145ad8c25169a1cdc5ab8d19168e2d340528b5b085606bc0718d631ac208cc5ac8b510d4e34e2613c981184d1cde0d7842b168e1cdc68ccb4b07ca359a39bc0a501c61cdc1148b4903e634626b3c0191ab5359643188989ac302941d48c5a984b11145af8b470856354c6128d609ac7186c6a24d61888a2d7c5a3842b035e08cc35386eb1a762d526a1c97315862b6a612cb45168e029c5aa8807182202e4034844516be10b41f28c251a862d2a612cb47014e2d541f2842b003206bc6918c250ca5350e13380191a7e350c564865b0cbe25fc53a8568984b1bd46a78d3a97f33094565483f96ba32840828b5317f220fa6adcc571a7d35566a38a509aa71b8c45c891a97f32d745a28bf91aa62d2c5a383e508562d6c00c81af01c62d240dc8283051626c45f084b512ca101c5a78963146203bc0028d55084208a26aacb4704ce006407180a7014a30445aa8b4d01ae356c5a883b11aaa06a26afc9ed1abb2c0454c4d5b87ae054c19f8cef1ab328944c48a5109d5355e32f85629aab189c5ac874f02aa14a414e89e713da26244c08ac515322ea42f485891a9d354e5a3842b035e038c39b8bf916911cde1418737051532866508b5a9a8b05b40d24d3f8f061e1c33e87490cb6352a62dc16b03452bfe44d8afb15fe25ec4c08b371596316a650cb6119422d4a69ecd3d07ad328600c8ca09a432b2467bcb2114e9333637c89388e6f121c1288255182208cc11484d983e607dc0fa800d0ca60f7c33383f9007509ee42c8896820b2d6c5a98d27020906ee692891a820b2d6c5a98105085606bc5a3827b199a33dc5ae84d916be06ec07c8b570e621c7c329873716aa1a0e40186828e6f02ac36a82328d071b0464441bb968e0f942158267003206bc0718b4903721cd439b872313622d5c329896501d203ec0dd8963169e2b1456580051312260401e89e715fe2fec5aa80ab0daa08bc34181db1696050414b4bfb9006226a26ccbfb168e10ac26c8b4899ef2fec67b4cfd828a063230cc61916b133de67b8b4897f703dc07c8bfa999b00646664cd58ad2159c32f85290e7933365ad8b6119430f942758a5314b225ec4c18b37159a316e3c387830cb606f44d889650cfa2a7c49c86f90c95291e32d8786889b11341eb8ccd148d06ee5a381af0f0e06ec3538d211695314e03785670092063261ec1f518c51a0e119822d013e07d40068c6304a20a0213dc10516a600645a6827b04ca03dc07c868317f72d5c5b6c84b169d2cd60c689b5994e1e0a341cb5b0d0632724cfc7ef113126765ab8d3f169d25b62b48567031a197c024873d99aa06f2341cb5b169a11145af83e50856196c0de89b112ca2a7c62b87830cfa192c37a8c2d0e7909ee2228b5f168e10ac5a4827b09b31cd43918d4484f72d6c64e83e5085a00640dc89b112ca28c41eb8b6116b62a7c4de8b49088a2d7c5a3842b035e196c13d87330e42194c33d864b124624e459a898913ce2db46918b4a84f7196c35383e5085a00640dc89b112ca28c41eb8b5b08f6258c5a4844516be2d1c2158267035e2d5c07480051a8600f45a58233045a32840fa82510e1609ec1ef800d0e7200ac3378404820b2d6c5a98d270209089e26c83de82130f5c4bc8a3a820b04145a98227168a314c08486830ca21c7c5ab8b4d02062d3c1da8b47014a2d6c5a68c9d168e10ac0d786a712da267c117468382122d145a38c53169610ac5ad899d0e62194c5fd8b5f08620f94341499d969a2d6c5a5899d169e0ed45a380a504ca0f942158019035e2d5c39d80ed0c9a195433281bd045e26c44b28963000a00f4101899f884a0ce24cecb4707ca10ac1338019020603ac5ab87310ca62fec5af84311a86196c64e4109968a2d1c6298b4d014a2d2c1328b5b04ce038c5b08c3d169e0ed439f8cfd0e7a194437a8109080e102c4b68787158a26244f3829b052e1d3c09c8b590c36069a4b6cb47085606bc353822f0406018419c410996b616bc1f28019133a11345248787158a2b1c4c4897b13ce2cdc62d8267003206f44d889b512ca25b454f899f0c9604243a680bb0539292632d86ab1a9526761338019148e29244b28969137a26744d98109037a000c05d864503de1d0a67ec5af168a2d345a380a516960f942158267003206bc32a8665037a08bc4da81db12da267c08480bb0e8733f414b473f8e86193c39f4c3d96c22d2c13283e516b6099c00c80eb1aa61cf437a8c3d07ca102c2758a5114a626244bd89e7166e0a6c49e874d0cc2352a6a9cb47014a2d2c1f2842b04ce00640d7864d0caa19940de822f136225944b18005007a080c2038d429aa311ec1ef4c5398a62d2a6a7c65b1a9b1aa46a5cccb0379314e21683e516b61a0e275868318a535262f68ac51a8f2d0c549468389d629444c489e704ce006432d81bd1a8626c400180bb12ca26f43414c3d987a350a6a2cbfb0ca5266e002899b1652258a6a1c1bd136225944b189bd14622a7c00283d71a7a33f667e84ea9a832d0c5284d3d9a7a2db43254d3f90862d72341c297053a1a0c0f74d3d8e9a07a414d4d3b900e3222695c22d18be))) (q (ReplayFast.packedGroup 6 0x18d410280b51b860edc28e8069187a0cb46318cb906fa0d4420b83df03a2137c131828898c7188c5ac8d3d168a37445a84c3d8c9e02dc6108d3d1b4218d410280b5168a370c1db862316b201a461e8c631ba233245a84dd18296328a61ecda10c6a2d5432780b7184234f410280b51b9a2d7c3638b451b86188c5ac851d1879373e64b8d02987b0edc034828b035e073c110800d1392015c4bf8333135222741b8839d187a2d426e6cbcd1235370e1db842b1b722d4c6e08447179a2d7a6dcc4a909ed36866108d3d168a01a46dc83b71b86372c6d08831107a10ac3d587e10f360ccc3358379051536865ac83b710e22d440a5879b0cd6328c5a984a91b4213da6e5c3b71145372605180970019371e02c85489b8b0e745a84dc1885637026e1cdbf1b7137062238c0a904f182c30888270b5536fe1db8dbd914620f44374dbb988213b26dccc211a7a36de3cd8db58c9e2ddc36e80b49a7b047c69e4c218a3a014c006802700523084152828298431474029800d0052193c013828305161274131451d82261474610863b050619ac3cd4c2182261474610800b001236b40574db3853e0a740ee8cda9b632c544b54daf914e24f26d6c6350c9e2ddc3cd4c21838a0a0a28ec11304ae147463183df03a20a2a28ec1131086035c69e864f0a3a30846cac00b001202bc22a80b08a3b210c08980d71a7a193c28e8c2196ee308228ec00b001202dc05780b10dba071411683b70cf2109428e82c7066534f631d83bd035130860058009016e308433c81c50f3618d431d80ae98431e6c0048635118b20f428e40b78cd219dc6ca80b70516318c4628459184208b2663c9711a7902de6ca86770cd236b41458c63093a1e6c31a863b016a0edc5bd8919084e331a05ac0b7000e02d26d6cd950cee0a2c462c3fd1189369e5958aa09a871e8c6a180049b3f1b1c3fe85689b2b36540138113001a016408f86690ce6369c6cf4dab88020b526d3cda7004e044c006805706f636a61db83329b4f009c089800d00b2015c1fb8669107a20c446287ab12161fa444e879a9b4b061c4d28989152617bc2f685271b4714946c44da18952116c24682849b3f02dc31a857a9b2b044c08f86770cd201a46c78d9f095236545a94d9f8cee0a141fb848d07be1164462c841107a23126cecd191645366e2f68cf9831233e45494d99874a2d726cbc3d713fe2cac5194d9581c62d146c9c42b1b23325c0c74d8f845a08cc02a8d8d804e00326c5c42b088a111c5a68b470466027e049809f00191e4e1168b468ecf1d9c3c94d898b12162c6b6c64b0f4635b45524d8789f2349433c4d858ca6345e68b8ca28f9f1f643e78566914322845ae4d8386820e326c0c97b151216da6bac1e305ba10cc20a4497892e128c1ef4d5b8b1216345e985ba9aaf16ec5d889a69a9f34fc253849b19ad34fe27b84c308b534f656c87a29a4f2b5c3d14d238ece2d6261bc5250bdd2e4622e83de92cb0b643f4484b845a072c66b4731835206b40af8c7e8e3f225c44d893d12721f2440887af194108a6398871f0ca5041604a80a1001902ae4ba89b8814b14dc0028a6b1656259a026cb53186e2d6c5a983e50032259405280e3035e10ac08280ab168e08a45a480f7169e2d4c5ad804d16ae006427583e514a629644bd8983166e2b343c387830cb619f46a586f91272212a26cc087031908a639b8283051608cc114825304aa136251dca3b12f3192c4bc8aa881572d4c5ad8105014a013461b80aa95ff35d44d54a4792e226ce51b83d692db14240df89b314c5120e19f848281572d5c5a983e5003202ac4b2cd5b1695212e4258b608377050465d41b9948e352a055cb4716a60f9400c81af01c606e404980ab013e2d540068737169203dc5a7884b16c213ac5298a5912f6260c59b8acd12721e1c3c186f91a9d06e65a3806916a60f942158019035e038c5a6844516be06e45a78d81169203944218b5d12ca1e1c5638ac9159625ec4bf8981166e29d44d5896d16aa1bac42581bb16c125964b28b4c92db201c4b649b392e226da4b2c65b037a26cc4b48ab310962d8462b8aff0f06201c33e86ca83732d1c1f2842b003206bc07180f701ce2d240dc87371a4626c4141828b12ca094c12a89630ca60014371803d045a00340fa802d07be0ff433c404d96b62d4c052810504ce006407180f901d203ec0268d27172130f60a5818c97232d3c5a483e5085606bc5a381b9136225944b18005187a2d2c0a08b9100821d0a61ec229187a0a2a5c8c3e5028206344d58981159634fa026c0a501f62d3c07c80e9020a2d6c5a982670032038c693804c937b2e441eb404d80d22d241f281af168e06e44d8896512c62a7c002803d137a2d34055809f16aa003439b8b4b028234fc5628ac9131225fc4f38a75053a0a5c3a68749009a192c6a78d56937b0f940dc89b112ca2a7c51889bd168e2d2421581af088a10b45af8d81169605040c689a5135626244c089e71596291c69e4d819a460a0c145825518c6194c0fa86e304592ebe1d48bae9ad335a42cf859d0da62f026bfc4eb1afb309c52b4d2f82be34ba6bdc98513e135e669c838e92ef00144bc89769aef216460a4d7593022b2c3c34d7392d229aa6b8c863112d35be1eb87a3146e35b657a8ad89ad705b43b6860e9ad3167c2ce859b1782359e36f86529a83) (q (ReplayFast.packedGroup 6 0x260452b8d391a2e2d7a113c42b194506466168b5e816b30f431a863b025e02d45a280b70e522d243928b5700d2089c5af8c2d085611ac0c88b52844f2d340348227045a37645a9422d8cca19c4116864f0c9a3754475422780d210ac0c8896916a504be61e862316b218ec5a280b70c6a1ca43928069076e089c04f84df1b0a10ac2338d9506520cb42308b5307be37441aa8b5106fa04bc44e839c9b0b02dc61e84df076e13dc5a987290c762d143928b57169203e4664c0691b952456161840489bf089c05b8729169230f431d8b450e4a2d5c07c862316b201a426f8b510296061c4d5898114ae245425184eb16a524563328671168a1ca45a4872516ae03e40a581871356260452b8cc9045a36140fa8914999310ac2338cc889bf089c05b864d0ce2199426f878b17b1361633886650c9e193411688eb884234a23c5c3d908c2317a156cb3d13022a342dd4227816e30f431d8b45076e188c5ac86650cde01a45a38deb09922d4c6e08dd116a2134c1138069016e30f41db8deb09922d4c31d8b450e522d243268be50c462d645a386650cde37043928d8516be37445a8863516aa2c9c3c5864f04c20ab425c88ea855b0f641618da900ae08041cd82ac844f01a405b8c3d076e37ac2648b530c762d143948b490c462d645a386650cde37043928d8516be37445a8863516aa089c1f888ea9b0b02dc3268c3d076e37ac2648b530c762d143118b590cde193c0348dcd08c6089c5a8814b1b0937ae05b8729187a18ec3928b4716922d145ab80f90c462d64332866f00d22d2c0a481871356260452b8deb16a637042744deb876e37a643484c508b512fe608810f097d37566ea84f688f33604538447788f20f6423b4de7930a273a6f2c453092d378e11c8237137937860f08da296232ca45884ddf954a192a61ecc3d1b4937761be883d07e60b526edc2ad169537662228190987b02dc3948b490e4a2d5c332806907760edc1de83a516a62d345a28b510f321d945ac814b01f2063c4d5898114ae13942158c3c93a327445a34dd783c21acc10f4dd3897e2d2a0c8c0f91b2104be01380d1032204ba6e5ccc1031d36fe631818e98ef08ec1374b2780122c9a610c0ff01da001253cca8d16022cf2438c98314f1210e47b88f90ad10aae1eb8c77049d02de155878d16b2210c05b44c98992375a3c6c6231b7d02de15580b71b962d1205bc64f016e2d24155887116aa1e346e986dd168e2f345af88eb8caa2d5c07c83b700d220c441e87ab0f8e36e45a58d3f16a6111c6e8884189be2d423c6cb571ba6193c05b8b49055621c45aa8dd918fe2d1461086230f1a2d6444e806901f20edc32a864f1062210441e83790f561f1c6dc8b4b11d6122449748eb92c21f9447584d706660fc41ef4dd99ba61b7432780b716920aac4388009001602bc6e5c63b184330846e54dd7892e34fa6eac4c9092d374e05b8b490f3618bc5ab883d10621eac3e387950c762d1407c864f055621c43118b5916aa19540348db90ed31da45a54dc396be23743f44db98292061c4d289a7131225ec4f38a890b6e16ec2c6858b09fa13fc3d18d8915b61d4c4ba8973000a36de0f4829e917b22f45af4db58a4e1fc42b34dad89fa16ea65cc4471b212c9e00580ae90e30edc0348b770c6a02a44518dbf168a21c45ac8843106220f45a88b570f56052c07c8b27030e13e46ab42ab8c9e32e415580b50c760ef46d2cc211145368e3258aa515ea07744b7800494e317bc53885669b03149c2928af11b12360454a4d87847608dc5e94d3d89fa367c2dd8cd7976229ca578c5ed1b4617ba4b4c86908ba30aa434c4f7094630aa155c6dd0f3618ec05b8b490c5e2d5c311879510d22d2c1558b4500d22d2407c8b53031e26ac4c08a57134e25ec59b8a8912d2335c1118af0929f253c5b04cd7968a03e469e4af1969a08b433b891b1a722d7a4b4cb53109710ac27742ab8dba0aac2618cd708ba212a434cb4501f22d643a28b55169a223c32a80690292061c4d289a7131225ec4c38a89106220f43d587c70b6e16ec2c6858b09fa13fc3d18da51b122b5456d85db12d225d4578897310d2001416e81e900a134f64208b611b0e16ea69cc44509dd30f6418883d0f56328c222891996be237448c4c21907a21b2593c7df0af5244606a800c918b258c002451d9a720e32059c009001602ca13ccc43030902de6108d3d016e188c6df8db6816f308469e8c3d016e147432788c5122209d433c86dd1b6a2d1c6e18b2704f234f45a283b71a7e2d4c07180691b2124464628c211a7a2d1461e80b701c6193c03489111b5a09f4254867916a61b746da8b471b8636426d6cc3d184234f45a28dad016e038c3278069050a07145a380b5076e370c69f8d9116a536865a8822789a6089a488cb59184234f45a28c3d1b5a2d5407180b70c9e01a45a581491b4206bc0e2866b168e02d43ca8dc3030e26a44bf89c904421b1c5af895d122136866108d3d168a2d640a488c5187a02dc071864f00d219e436e8db5168e370c0c389ab1302295c14284a9199313a45a948c59b5a30f409580271189116622c846507bd32e65bb86350f35318e4c289ae987b36843178635016e30f45a386dd038a19e401688c4987b368431a8c211a7a081405a83b7187a2d4c2548db9050e123422d4c3d8c9e02dc6108d3d1b42) (ReplayFast.packedGroup 6 0x2d421cac39516a113065a884c116a5131e2638b52854f0a9c5a542a5854a2d2a270c37f09c60a34270484190822d2a26bc4d7169513465a984d11695133e2678b52899b2d4c5a584cd16a1317662e8b5289872d4c2618b4a97a32d7c5e88b5a8c1318245ac46118c222d62309c61316b12fae5ad8b4516a22fac5ac451b8a362d5a286cb570a1a2d522e8c5d116ad2dae5ab8b5916d62d5228bc51716ad142e5ab850b16a9146628c8b568a27144c5aa450f96ae143c5aa45118a222d5228ac51516a915d62ba8b5486770cec5a6423384662d1a117c22f168d08c61188b4697372d345cd8b5c922f245c5af491392262d7a2c0c58116a915fe2bf8b548b0b16145aa45838b062d525f1cb5f16aa2d145f18b5a8af715ec5aa4bd796be2d345eb8b609147228c5ae4be796be2d445f38b60908f211c5b044f789ee2d4a31ec77b0bae16bc447854f0c7918fe3bd81810b5e153c2eb863e8c871dec447854f0b5e0604321456d8ada2d5204bcb55012e2d32054cb55168a02a45a6419d833a2d120cbc197168902865aa80a1168d029e5aa8b45014e2d1a04ec09d168902665a28099168d028e5aa80a31699066e0cd8b4493a327445aa409b969a026c5a2408f968a023c5a641a183422d12056c301040a060405640af830208142a780ae87970dfc447818106020d7c1e543c98602138c1bf835f111e0f2216ac30105a90b4e180835f05a511de18084e311e2081423b4b6f96b62dbc5af45bf8b7e2d5a2e1c5c316ad169e2d38b588b53175c2d785a88b5716bc2d545ad8bae16b22d0c5a116ad17062e08b568b4b16945ac45c98b922d5a2cfcb570b3e2d622dec5bd16ad02c60c0854f060202c209ac35f04ca16bc09a412d84ca0d7c0c0812c82630d7c2d78181026105ee1bf828d030205ea0bec37f0bae06040be41a383462d120d2c1a5168906ae0d58b448c1f183c5ac45218b5e14820ecc26503b1075e10281d683a7099410281d28a3f153c28f46d396aa1b4c5af46cf96b61b3c5af41ff83fe2d2a0fbcb4b03ee2d1a5b6cb5716da2d82254cb53169e12a45a444af969212bc5a744b596922d3c25a8b6089572d845a984ab169d0db61b68b4e824b2d3c0928b48823f047c5a4412396ae2d140918b4e876b2d3c5a683b516890e7e5a88b4f073e2d321ddcb4f16a60eec5ae43b996a62d141dc8b4e87432d3c5a983a116a104a65a7812916ad046e5a2811b169d0e8e5a78b4507462d420bfc37f0bae0a340bf43cd86fe223c271818106be0f321e3c37f09c60c040c0835f078d0f3e1bf83010302223c27183ce835306a45a241a7834e2d120d6c1ad16892fb65af8b4b17da2d4a2e6c5cd16ad049e5ab81271691186e5ab8b450c362d6230bcb5716b6185c5ac45cb8b962d5a08bcb57022e2d3a088cb5702222d1208ecb57023a2d125bacb7516b918b65aa8b450c5a2d5a318cb5716b618c45a24ba7974e2d72315cb5d16aa18ac5ab462f96ae2d743178b5a8c672d745a2863316ad2f365af8bcd16b5174e2e98b568b8b17145ab45c78b8e2d5a2e7c5cf16ad1c9e5ad872716c11cd65b0873516911cbe5a48b610e5e2d6a5f2cb6117ca2d6a3c7c78f16b51c665ab871916b51cce5ab873316911c965ab872516b51cae5ab8b5b0e562d8239dc2650b5e1dec39d472396c21c8c5a4472196ae1c845a4472d96ae2d243968b5a8e7324c43bd85af0e711cfe49882650ef616bc39f47718ee22d623afcb590ebe2d6a3b0c76116b51dd63ba8b4a8eb71d6c5ad47898f122d6a3bcc77b051a175c3bc476d96961db45ac477396961dcc5ac477796b21ddc5a5476f8ede2d2a154c2a916951da63b48b5a9a472d6c6918b4a8ec72d2c3b18b5a8ebb2d2c3ae8b5a8f371e6c5ad47918f222d6a3ccc79916b51d0649882650b5e1d0225bc4e312620d7c25b43af96a22d4c1d78b5c874f0e9c5a943ad96a62d141d68b5087832d4c5ae83c116990f165ae8b45078a2d4a441c88311121eaa08fcb45023e2d3a48dc8bb12352c7e5908b1e9acf108c4b04b7d924e24a46b388b711721eac32986d316f9359e6578d6717ad37ce0c7818b0106052c1d3cb4d074e2d426f8c6dd0da2194a6f7c08701062d54373c6e7168d37b6042818e9bd7187437287989bb31e643cd875f17c937361f481bc9b4f1b943748b55010a2d1a684c149031533e667c85ee88a7117c22983de935b369c535498388c2070c119497b97ca1e5a170c08301ee061417089ad063e260c5064971915206d435f897092eb277459c89c692e30884684890685c3020c0c289a712f627741378273047608e40da81b30c962a94553897112ea25bc51c800505c20f5a6d4c2df05ba350a305c59f0c1526164c28a2e906f20dc5a74d958b3a182a6c6c5390c1536160c282730106345e0d7822b84562d1a61ec899185b062c5cecb0317232b3c4d64a3b915222ac31a498981a236324c0c725173925fe31487970f321c645bb48eb835a047469781aa8c6b28ec1eb44df8d8a1e12124cac5159226244bf89e713920a641248218897f01a419c445186720ccc01582d6874b020c1cec6c519510df61b4836b067e0d0c15882b51add0cb64da818e845b11445c8412f897e2d2a05bc49d093e1cfa05ac0b5187a18ec0978b4d016e1c945ab872916922d1407c862316b201a41dd83a516a62d440a5818f1356)))) (q (q (ReplayFast.packedGroup 6 0x24a45b0488b96b2222c5a8492b92562d8226dc4db16a1243e4878b5e921b24345af4467968e2d4c2338b4c88af2d7c22b8b4c88c72d7c2318b4c88bb2d1c22e8b5288c32d1c2308b4c88cb2d7c2328b4688db2d7c5a6846d168d117e5af845f16a511ae5af8b4708d62d4a258cb6109622d3a251cb4f09462d4a253cb61094e2d4a5f0cb4917c22d82256cb61169212b45a9449d969212745a744a196c212845a44499969212645a94b7396aa2dcc5ae46eb96aa2d7c3758b46858f2d3c1638b4c859b0b345a642cb85962d32167c2cf169d0cae1958b4c8afb15f45aa433386662d3219ac33516990cc61988b4c85872d341618b4e858b2d3c1628b4c86730ce45a642c985922d32227cb53089e2d3222dcb4d08b62d4a5bdcb5f16f62d325fecb4717fa2d12234cb5f169a11a45a94b87970e2d725c4cb5d168a2d345c48b6083f307e45a341fb83f62d1a2a0c54116a9151e2a38b5881232d540488b44812b2d5404a8b4681272d1c0498b4c811b2d1c0468b4484af095c5a4425d84ba2d2a128cb4904a22d2a2fcc5f916b1180e3018b588c0f181c5ac416196a205845a2416796a2059c5a2416996b205a45a2416396b2058c5a2417796b205dc5a8417396a205cc5ac415f968a057c5a54165968a05945a5417596b205d45a54171969605c45ac416b96962d440b58b448e532d6c3948b4891732d7c45c8b608dc32d543708b468dc72d7c3718b468dbb2d1c36e8b5a8a93175c2a785488ecb2d6c3b28b588a732d6429c8b548b47168c5ac459d96b216745ab45f78bee2d622fac5f516b117ee2fd8b588bfb17f45ac45ff8bfe2d625b3cb5916ce2d5229ecb550a7a2d622a2c54516b105be5ac8b5102de2d1243acb5910ea2d7243ecb5916ba21f45a8417996b22d440bc8b4a82db2d645a2816d169521ee5a8887b16b906660cc8b44865f0cbc5a643a996a22d341d48b44877b2d3c5a283bd16b90ece5a78b5307662d325e7cb4f1b322d421d5cb5116ba0eac5a643c396ba2d341e18b4487632d445ae83b116890efe5a98b45077e2d321dbcb4f16ba0edc5a6471d96b61c745a4459b96ae166c5ac476b8ed62d623accb590eb22d6a12cc259169117562ea8b56977f2d5c5ad8bbf16a92dde5af8bcf16b51e563ca8b5a8f2f1e5c5ad46e796aa1b9c5ad4225844a2d1a2b7c56f16a91b565a386d516a91b5e5a386d716bd1b465ad86d1168d1b365ad86cd16a923c65aa8b7716b515e62bc8b548aef15dc5aa45738ae62d52374cb5f16b61ba45a346df96be1b7c5aa46db96b61b6c5af456b8ad62d5236ccb5b0db22d52372cb5516b61b945af46ef8ef608142a786ee8de308143bd88f10de11bb63bd854f11e21bb2422cb57108a2d82424cb4f10922d5a41bc83716ad2eee5dd8b5486eb0dd45a7494d929a2d824a3c94716c1250e4a18b60929325245b04945928a2d8249fc93f16c120d65a7883516c12e3e5c78b4c86e30dc45a7437986f22d3a1b9c373169d20be5ae882f16ad20b65ae882d16c120e65ae883916c1227e44f8b5c913b22745ae483d96ba20f45a7483196ba20c45a7412b96922d5c0958b4e82432d245ab8121168906560ca8b4484fb09f45a4437b86f62d3a1bbc377169d044e5a781131691043e5a7810f1689067e0cf8b4484eb09d45a44119969204645a2419383262d12086cb49021a2d1208acb57022a2d2238dcb610e362d6a5e5cb5d185e2d822f9c5f316b118865aa8b450c422d6230ecb5b16b218745aa45718ae22d5230acb5716aa18545ac4ba996ba2ea45a2462996ae2d6c3148b548c6f2d6c5aa86371689230e5ad8d0116b9187e5ae8b550c3e2d6230ccb5d0c322d5a311cb5d16b6188c5ac463b96ba2d6c31d8b448c4b2d6c5ac86251689223e5ae8cad1689189e5ae8b450c4e2d62320c77b030216bc2eb888f0c811bce49888f111850b5e478854f040a1bca132c35f05ad04de1af8265030216bc09b488d96a22f2c5a2413384ca0d7c2d781810265152e2a7854a8a9b175c2a6437f86fe223c2eb888c978f2d745e38b60910322045a8485786be24c444785af10ad2136498888f0b5e213242ac93106be16bc42a484f92620d7c447884e918f24c446342d186020d7c168460d8c1a2d62145c28b16912f065aa8bc116ad2d8e2d78b6316b121461af85af111e2142497c931125d2d962eb8b6490a724c42d7835f111e214a130c26504c112e6498826509c612e212fc265051a097a5edcb6117b62d42144c28916910a161428b4885030a045a4428385062d22143c28716910d6e1bf835f06b50dbe1b78b4e86a72d3c1a98b5086af0d5c5a8435986b22d421aac355169d0d761bf835c87330e645a84397872e2d42191c32316990c961928b4c86530ca45a642ef96a20bbc5a642fd86020bf217cc2f916a10bd617a8b4c87270e4c5a842ff86fe0bfa17bc2f716a10bce1798b4c864f0c9c5a642fb86fe0c0417d48ef91e223ba101c28d04050806102820083ab081413281d4897b0994498835f09792f665ec8b50897724c4271826506be12ea237c20509c60c04237447391e20814271847288eb23c4180820508e911c6478830109c611c224fcb61093e2d3a1a8cb5106a22d3a24dcb6109362d4a12dc25b1691132e2658b5289eb13d45a944f389e62d4a26ac4d516a113c62788b52898b13145a9439b8736) (q (ReplayFast.packedGroup 6 0x38d62ce8e338a8e1eaa718cac71c5f2ce450d4e2d90661eaa715c3411b5138a635386c10b09389e3ae8b469c4b1a745f24e1f8d4e1e6a708c6e91815383e27c85ba9bd3049c006463980d232e44e8457594ba26bc0c54325840a1fa2146cde91c2218e45e58ba701f6385c44e8bc7051a0c942ba8dd500d2063c4d58b0115961e1c664c6c10d8a27422bac0fb07b20f6c17887e512c213847068776864b18e45e58ba701f6385c44e8bc7051a24fc4a189290aea0c941fa83ff1c1d0c9607d8cc9064a372c042846106760abc70ac4eb1ba7294c194cb3914360daa192c32506521012664c0fb19923752069c28b01a60a122bac61f1c2a23a43f286531ba637542bc85750cf1385670a82f10296062c4d389ab16722c0450d8a571396387c710846106760abc1b54e2384a20a12710c44709d9387e03489d1064a0ca422386c5080a38760d782209c2b37542b887e89c1b052c701ccc103150a361468e1707b20f6c5e38945113a383470187e512c213843b4428d9c2e18bc46186391c2a0a345e58e1b810a111c07d8d909c3322d44814e159c2a385e5c38bc69c2b2f943b08bc7128622744748960851b38545a387950ed21d8432981cb05193856494875b129e1e5c5e3889d1c021f944b04e138296062a708c4b10c720f645f080f707f20fc4707ccc9067538361788e029c17015c17f4e098e6a381e39186529c0b187c4518875178d18e631c8b889c070fc41fc83329c030fdc20083329bff06bc2024dfd8ca21a445b14dfb8d4e1b042c14df9821a04640064df787e20fe41984dd987f20cea31cc6391bb218ec4478df58d8232726f9c4611bdd37c647789609bdf070c5ef4deb930a0e3a6ecc3db11762dec4898dd50fca2f1a31cc63b17fa0f6c31c8dd91bd30f6c45d8b7b1bcb244c6eec8dd178d37662238c549bab0cd41f983389ba70fd41ff83329b93046c4464dc786a6043c5f44dbd86a637126d5c53d0c21369e2dd84fb16c1369629185669b432784546cb011519366608d8c11001a0bbc19a4d8f81c6068a6c6c0050f4601cc6da4d4f81720032662c8b5120128ce5958a3307ad2df63c38b8504e52d862dd85b709fa36225afc2c316bb0bc41994b5b8da61b7c3294b5995fe063a5aac4030cee075a5a8c4f70982116a441cb5911062d4248dcb5f12362d825a6cb5f16aa2d345be8b6096a737cc5a94b47968e37c45ad4b579bde2d6a5a7cb5b16be2d646f58b5496972d645b08dd916b52d265af8da716b5114e5af845316a5260e5a48b4713062d324bdcb5b12f62d82305cb570c162d62180c3011b551dee5a98b4f1bca2d7a05acb5d169e02d45ad42498ef60922593cb5d198a2d4222ccb4708b22d7a437cb551b922d32413cb53169a2d846a78b4a8baf2d646c68b548b5f2d644378b5c8a9f2d642d78826840b175c2a78dc6830308140c0854f164d21b64368b5c8f17363c5a3428d968e0a343c58b4c9b2b36845a54915969a24545a7449796a6125c5a744bf897e2d325a2cb53169a37a45a7412f968a2d1c0978b4e89932d3c5a98b4b09922d326b5cb5d169e36f45ac478d96ba2d3c5a68b590f1a2d6a6b4cb5d1b4a2d3a434cb4f10d22d4a6b1cb5d169e0c046ee44d396a2134c5a54d3f969e2d4c6ea8b4a88a32d4c5a58d3f169904165aa8105168d0d7e1af8451169923ae5a58b5711d62d12116cb47045a2d4a04fcb47013e2d324b4cb4f16a625a45a3476796b62d2c3b38b589a532d5c6ca8b5893032d5c4c08b5a816f1dec2d780b7169d02ce180854f040a02ca4bfcb5716b625fc5aa4c7f968e0a346944c11968a31fc5a64737968a30445a3473196961cdc5a444e3968a2d343988b4a809b1dec271804c9ac32d145a58d6b16b1354e5af8b611aa62d1a6a2cb471ba62d12698cb5f16ae2d546b48b58984b08146124baf96b22d345a28baf16a134be5a38b51169a2d146b08b4a9a572d145a58d4516b1316e5a28b5118b62d2a689cb5716b22d146b18b4a9a1b2d7c1468d2b168d34065af8d31169508a65ab822916c133fe5a28d2f169525065ae8b6112822d7a62fcb47051a317a43bcb5d10ee2d6241dcb5d10762d5a5f9cb5717e62d52615cc2b16a5339e5a48ce716a5337e5a48b6116a2337c5af4cf1968a33fc5ad4ba5974a2d42668cb5d1a1a2d3a657ccd1168d18e65ae8b4d0c722d1243ccb5d10f22d625f8cb5f17e22d6a656cd13169131d66578b5e985f2d4c5ae8cf116a930a65a38c2916b52fbe180820509c62fba498c77b0b5e24c463a4c0f968e303c5a24bc996ba2f245a74885910a2d62444cb5911122d42443c88716a121ce4398b5c90ff21fc5ac4927924e2d8213fc27f169109de13b8b48839b07345a441d183a22d220e7c1cf1691238e4718b5e91cb23945af48dd91ba2d7a129cb4904a62d2a12acb4904aa2d2a484c90916bd242e4858b5e917f22fc5af48b796be22dc5b042a185422d2a151c2a3169523864708b5e89672d242598b6091772d7c45d8b60918323045af44a596a612945a44263851a098a0e4c1c9168d07065a381c1169107165a381c51691070e5a481c3168d072e0e58b46838f071c5a341fd83fa2d1a0f9cb4703e62d2a111c223168d07d65a381f5169511565a68455168d18163028b588c0318045ac453f8a7e2d5229dcb550a762d622a1c54316b1237e46f8b5e9253) (ReplayFast.packedGroup 6 0x40c17183c51d8222743c3852d1d6205b40d581a901663b0e01381349d8302243618103078a228c31387871d632b1c5658b3916022a2453b85670a4e39662928da696d30dac1908a1b1672281a473c433063d1f760b4854a8a5b040c5638ad115962ce452e8b0113ba286c5448a0f14ee09bc139836b0b76159c11b81b1056a36a418f843306fa14b42958d868e7f2ca4473468985c60f14249846b09ee121425e83fd0d1220ec081873f0fb9231659488c48fbb0f142358c0b122631d435386e30ca613444ae895b12aa228c5d48ac716722774544826f1d6216da344c7a90f4a215448986330fba228a171c49301ee1a2441d82e308d62da46708a5d15a22d0471c894499c3288c4d7836b031e0abc034808707820cea5b4c46b01ee18ac3758c8f128a1f8c5a08e7114ba01a44d7818e928b349460542e381ee0b8c1a1836916d2286a171c6891076124c67082e301ee3384137823b0f8e25144d389ab16722c0459b8acb1cb21dfc3a2874f11ba21cc30c89611146247427a893b1d7f22944894e59966e286c07b8cc3154e2b0c56d87a3173224f2171c0f704e606d40d881b304de25144d389ab134a2ce45808b4314362b2c4c38369067e0d0472c82e29d7b237464242e3849e0aac4e98b1512d62a8c0028cc30c96078c0a1806b05c61dfc34280509d772d6c3298eb98a1615ea6bac5c10b3635365ad857a99c303dc4ee8b699672269c4a2468981ee1a244a289a713562ce458089dd14362a245218acb04de09cc1b583690b6e16ec37f80cb036606c40da87b906860cfc4a485070d861dfc603824f13a6275458a8af515462a045b48598980f1d3c3a68a9f8b32192c6708a7e9293297c5328b2915862b4c4b18a31153e27e43d1800507ae192c15f88d11ae925166f6818f031601a4041814b08d20f0430f8b9a8d1303dc249846b12921a241e088a1181622943de8945180e2ce44d3818f00d216141198673006e14824a2c0f712891a26249894908d603dc3448eb9128b021c0c789a71672277450d8a8904de09cc1b585b70b761bfc32f8021056235344a24eb981ee302c45287bd10aa207c451861f0296062c604cc09134d3ad666c89b08d13124c4a4846b1816323c3de88550f521a244e883390676109c17f80071cf51a2623580f71d6a269c59c89dd14362a24137827306d616dc2dd86ff0cbe00841f48d4d0d113ad675b84d0929311ac07b86a70dd61b5c37186530dea25141e086891d6e063c03484f718ba0cec24283f907bd1a2607b89a71356269459c8b011686277450d8a891596261c137827306d616dc2dd877f0196197c01082af07d20ccc19d8d4b0e7a0b640348688928b03dc043818f134e26ac4d28b3916022d0c4ee8a1b15122b2c4c3826f04e60dac1b485b70b761dfc065865f00420ad415883431a961cf46d486898d0a1a240a1805089272f2c5d38bc71d3a25244a28493128e302c37584f707823ad41e24eb7828e062a249cbc71d3a25242494eb5810e03ec3538b590dd138ae1c783431c553aa63c981d9046200a43c94e9382e2183a5a9c6e90f3525165e38e9d12923aa45a9872f128a381c27b8e8d11421e5c3cd870f17992d4e75a88a11d523a745e38b531d262f34367875912f53a4e6058c8f1d261e4445c88e31d331d643294b539d6a0f144508ba71796040c7548e9d178e2d4c4d38b39151216ec27c8eb70dca3a646474eb7974e2f1c74e89490f8e369c33d8be5092536e60a48085030e36e44d3864516722a246d34ea9978e3a744a48ea9078213da754cbc71d3a2e9c41c8bcb1d6a227c1e288a101f6020c0c78ea913562c0456589451d5e1dfa75acbc71d3a252427b4eab89863aaa4a4c9490936129c48988e507bd3ace25684f69d63161c11a87169d43223c0448ea09d5f1d1446e89609d5b16dc3bf85870e8a1822703c94f18ea06447034eab98ba0f7a754c6a70d86302c64788b90fc63a5e2bd8e970b053a9e2db85bb1b120ad4752c7b106413a8e353877e9d431b0c5d48627158e2b4459c8a5d1512273c6d381e1043d3a7e0f18bd29d3b117c615473b8cca1bbc328873a9d37002400580ad0b093a663f1857a9d2f00b42904e958a7e15ea749cbe5128e238c6424e9185620daa4a2c943128a124a747c083030d3a361438285005e2d52249cbc711ba124c745c94f105722ec6154493927e24ac229891286b720ac249835a9d132954743cb2114113a162c185850fbe1f143d54e83810a3742515cb0114553a0647089129cff0ce4212822e9cfb1c343064e7b88021f0c1324e77898239da73cc6110c1a1c342d54e77898e0f7a73ac71504c5049608981250019399e5668e6711212626029898886031f0c1804e7380a600324d6c64b135a14da738c6eb0b0539be1618461066d39b6009865b0e7939ae04188051cd3063c5ce88989ccf2b3c5814e65929e258446f8be49cc7117c48d4e61888632fa72fcac313f1397610f831f03b60b640334e5b8a7a34c42c1894b0eda2d6a72cc6fb0f05395e29e85829cab110c62a4e538f6a24f2728cbbb1145393e3c38e4d95a2296e52e8a5b1a712dd65ba886d1145392e29e860c9c9320e44364e478afe160c33385209c8b1b147204e4398d21842720cb7b067538fe2e1857e9c7b1ddc3084e3b8eee183a71cc6a70f0d38de0448807064222645048b2115f9))) (q (ReplayFast.packedGroup 6 0x1ba45874d8188d636047744949805611ac4a48ed71b031ba44508b530f323bcc647494980561ba4235849312922c3e4508b530f321c140c88740929311ac27b8485097a0f641fd83fd18be237c48b4531961e051c0418185134e26ac4d28b3916022d0c4ee8a1b1512290c4c3826f04e613741b583691d2208dc11d81b1036a0ad41a189491b52141c2dc859914fe2c5456b896b15461e8c002864b03ba14c402849d993b21342502cd811d8a29c454a8a930d622ce45a18a89140a3c1a760c2df063d29363b4879893b3276477d802b092629341e28f1b1e3a3c947918cc3103e21543d287c11d813c960d681ab01a204d4003817e9e4702cc7618f2183523c7e029817e9e3b124c3728cc30f361e6440f870510aa1d043d287bf0c9a0b8a78dc02b09263bec526802b18d2330a715ce2b07193c664ed89c504de0a4410f4f17968628624f3c9e7144a0a741c6838f046e0d0c6d44a4d949a2c3c778c765169d2c3e0a380851bda269c4d289a916722d0c59089dd14362a244c38a0904de09cc26e836b06d216ec2db8237047606cc0d883430f72166453f8b1515ae25ac51a89f507ae0afc2198ef0949b051c68489a71356269459c8b011686277450d8a89166e290c4c3826f04e613741b583690b7608dc11d81b3036206d41a184f90f7225245268507161e2c5478acb2d1e27249449c49d989263bec015863b1142230c3118ded134e269459c8b4313ba286c5448b37144a09bc13984dd06d60da42dd85b7036606c40da82af06860d0427e858913b236e40a587c710ce3b04788cda9071d2c3e56b896b146a1e8c00283d705ce149c0ee805093b3093c49e8b0f13b13c3e7858bcd0e3a3c363ae87969e171e6c3cc87290e3a3c263b186529e0f0c7c16f8da68db70f1431d86da9e0b3bfc5e68f038e3a3c063ac87969dff1e6c3cc87290e3a1d7c3294efd88be13da77dcefb11423b5e74e8ed69df700ac763cec71df31e6c77bc7990e0a1ca43b086529d8f2f3438e8b768db700ac24988a3103e21543de8ef70db62f3438e8ec69def1e6c3cc8c851de71c14394869b0ca53bae372858499870f1431d88a2949b01a45a480851186161251cc65f004206fa241c0fb1d6e269c59c8a1b09ba2a242db85bb13522c8450489a5168628944c389ab16022b2c4f689cb149a051c0418e9114720f5c21982db09060acc18b4a39946a28dc51c8b1515ea2b0c53f8eeb154e3bcc1a1834119861bdc77a820d0efd330e6618ba30b313bd637f86f705313bce1b38303070d137619f836889073a447758af5146e26dc55284dd042e08840ef8cc307ae1bfc37e84829dd72b644b78eeb05660ad47788ef3063e0b7416f80050b221e8a779c3070716204c3e487a29de30d0c1a087a3000a36a40ee831f0f9a0142775c367062e0c841a182df0f621e8a015ce9d00553b661a083689d1b28e41eb42e38af6161402c854c80573b64775802b1d1a20ec17188e119ce13dc44f83c1078a2284268895d010603ec7658147134e26ac59c8b011512272c56585bb0b6e1dfc2c3874f1d5a183c02f817b0172035c0688281035e08640ee8eef0686204c6874eef8dee1d3c60385990a063b8e4bb8a849db33bac01582e31d1a20ec76c84930d4e1b0c60587bd10aa208c40f88e11856339c460840309ee194c77183c1078a2284268808301f63b2c74b89a716722a242dd84f90b0a0164056854d00123bb60bd860e9dd70b8c746883b1db23b5c249889f191e244c27987bd0cd221543298edd1042100c77189609dd313dc773cc5d19cd00ae171849308d600ac27b84a519ce108c2108ee70dc63b744894ee7922e1e4c0e28edc9dcb03ec766c9b51d6d00ae23582e31d1a20ec76c8493113e0f0401586e31d9a302a015c653005630aa770c9b51d9500ae23583d9094a070c7708ee31dca10143e084d105a6001c015820317bd3b963de8855104224244b04ee38e0a1c3c1424ee188d6317c2684edf83861e4a76ec7bd118d3b6676c864d0926237c76dcc85191e1ef422f88c69db3124c498864d0dae1a4434a8ec7113e3b5441089609d8f3b1c2298ed789ee3b4e2528c2a9d9703ec0c74ebf9d7e24f2763c3db093212347654e8d85c6124c3d487a510aa3b1c3d287a911ba21cc7698ed50ca63a34390846b1226231c20184a5050a1c5438789609dab1944348892e9d1b3b4c43988dd0dde194c31588a30e423b546158961094a117c3878e8c9dab1c84496871508a613cc746ce8d12253b4e46e86691da33a74489492f92c2123c4974ec789261e9475e8ecd1d8e231a767c62b1d713b364608c2a9d970a1c142802f03ad3b1e1fb89188a5b19dc62f42e389260b8c1e2852d0f521e9442a8bb58c662dd2344c1b3036a22ca296c68905c60f1441d81030a5a223c451881f0f561eb43de87bf1d8e1a9c7658bb50f0d3b2e7638b5b0dea1a9c0818787158e2b4459c8a5d13ba286c522827306d60da40d981b1036a0d0c19f83411d9325242834ec7878a223c4518c850b0a15ec048869f0a9a31a2762cd810bdd14b6171868910761b0c3c38ac71672286c08183c506d60abc2968ec188d20ccc19d8e9f883e382a296c83b02061a243618787158e2ce450d836906820d0c1b589dd04de2a242db86ff0b762b4452e89cf011214b43fa831106fa087c0f28e9e8a5b1a2404486c31076) (q (ReplayFast.packedGroup 6 0x3dae2e8857e9ed3024404e8577001a04442ea4b2790722c9c451497992f227ea7b3c6c116b13d9650d89cb1ec73cdc1be4f458b9e15ec39985c51e893d861198bdf1bee1a5c17782029b6736cc7794f5f898e130411683df094e13da7aec7970f363d3e3ad8b469d3f05243a78f4e927721e40a4893b049200ac5ba80fb11462164439886d10f61efc3e08e9f1b723d640438189134e26a459c8b21151229d46cd87450ea61e643538f5b9b6a369a6dcc1490e9e36e26cdc18919f2366c4d385250a5216342c48b3917a62a242dd4f598dce1e641718f578d3215ea7aac6e70f361c9c74b4f539dfe3c0c5a34f518d821e1a7a7c6c119513a7e2338b9b1d3e0cca7a6c09305de0ce27a3c64f0dd93b264b0853911dd07a66a581e90e7936e67978782998715fc2cf810495b3143c2bf493b849200ac5ba80fb114621ec6348147031626a45908a75127602143638a939b6a36e249dc24916ea03ec451885910f631a44398bc7028e062c4d38b3914362a247a584dd134a2d0c5498a2513562c0452189dd10da1efc3d68f470056330c2f785230afe01a449d8ad90f45330e26e87450ea21e5c3cc88f10b7616dc38e858d06d609cc00f81b30cbe3b2256cc14719f21f641c7493b81f6062c4d38b39166e2b5c56c8b1515ea2cb45528cc30ea21d4c492864b115224ea661cad915ea28dc56b8b15165a03ec0c589ab160227b44d38b39166e366c2c4892519c6330a7a5c34306d135ce3d185351ae62b527a4c2df05b635ba7a3c24916ea228c43d8c691dcb1d3c7724a6395ea298a771c14902823b8c2cc48558f521e9442a4965919225927a2c6091e131a4437844998932098a097c12f1841092612484d08ebb1d747844c21835630840d64f418122027467f800d021e06a279ec4e31e72308608d8cfe84930eec1248968954f258c39b81ab1e7a06b24dcc11b0019258e087816303510c76553864a84930924418883d0f561f1c4ce8bcb00563d0444e863b111e189c362878715a22b2c5668a5d16022b3c50789cf14ee2c947a28449101202245d58ea10ace15a44828907044200642918529119222ac3f482d9063a0b044f989f916522b0c4b189b9184228e27a2c3bb16893d0e455893c9e830eec6b44f3f8eca184279ec11b02d2003279dc5b70b1a162c6a14f39835606a40878c109e6f077c10f4f3585862fa269fcd3f0987130c1164f3383820a02124c2491e570eec4b44f298f061e1c3a786c10c3d397e78e8db3898208b26b1c28112621c2c63f424984921342682c925126533d669181750c212fb65f4828104a20d725d5c7ff17890926418883d0f561f1c4ce83bb04922eac07c8bec985f1d943044bed9ad2230c6dc862297932f2404288c297570eec1248f2d085600ac6b48b451856230c311808307c21b1c4048d03135626a45808b211396282453a8221064215a40108a390f720b0472f89b8849309244ce80f900560eec362878715a229744d78b4516e7020c0c74249849210ac0158bcb07761b143c38acd159e2c945688a5d135e273c4f88ac716722a24418883d0f561f1c4ce8d69175616dc2dd8bed010a020c03b861f185e2dcc22d874f0b1211ec6d94cc387ae22ac4994bed8442061c010813b097d2eae418883d0f560924215802b17961b143c38acd159e2c945688a5d139e1f1c4ce80f501d212fc0418a47898a116a25fc21f1bae08840ef81dd000a258c4b38b29165626c458988db120222ac45481be8927020c25f424980560eec5e5899d1ad21b143c38ad114ba26bc2678c2b028e09240c380690106108e161833a8493051c362878715a229744d789f1158e2ce459b82490e9e341430f4249853a0a7c0ee81df01ea03a4002896f15ea28dc5d5402b892600ac1dd8831107a1eac124846b1e55092601583bb17da108c015883d049221b4661477b8b6e16ec2c5858d09fa13fc6a1424988463ca401583bb1e6610ac234845308f61dec418883d0f561f1c4ce8d69111e189c75086c3011205643a78ba919ea2b441248a5d03ba273c610822112de06cc523477b8ef6114c23483bb023e1234245828117d200d46b14f33805620c441e87ab0776124c795cf2b09ed108e01583bb08462fb669f877b17d93a963dc8ea49e630b0c7204f2b892e128c4728c8f122619a44634ab189522fb2211ce9d1e5200ac418883d0f561f1c4ce83bb08463cb407c8d69028e230c3118085030e269c4d58b3916022a244f68ab10b6e16ec6d3858b09fa07843a986b10a4a1e8c671868f15b2235457a8b1688473ca40a3802b106220f43d58423113a21d45e4856f8e9e2cd2211c02b077620c441e87ab0926228c79584f7092e107c21187e90ade323a797c57515a13cae418883d1e561eaa796c4a909ed3cae46e8c8f12263b5433486ee9e5300ac1dd8f279e3a13042294f1d89ee131c24b4f1b9706269a783c6c3010a2d6277dc6c3010a3ba2779c4f7098e339a774c74f029232a276dc6a3122d36063118b0f90fa228a511ca9113b3297451146db86d238bc4d3402b8056133a25ec4c1098e114c67384f6805712f4015862f0db62f3438c8b76929338bc4e348e3856a20045b446db907618bc249879b13021c944718eda8a3f175414180370a3d12f601584bd13b203ec08186da897b00ac249846b129236045878bed098612f41fe8e10961f) (ReplayFast.packedGroup 6 0xebc0a388a10782227c12480f301ce23cc034808700da00144b3896f12e62cac57a8ac314d628dc5528adb13ba1d3c5188785158e2b445658acd167229745808acf143628bc54c8b2515262eac18687a30a6a21942f74a9388820c3c21a8b7f07ad0c365d587a3068621942f7838b0d160c344824a318d561adc7148dfb0c96142c29f86f50ca5277604380690a7627742c1860913e31b8436a8f1891e707a41e283af028e23cc65549dd8b82330a479c1e9078a0ebc0a3856f00561b04353883b03d2228444f853b0af63b3c298c5c110ee3c82241c92b129d0b8624181e9078a00ac1e0844901060ebc0a388a1049223cc07d8e8f134e26ac4d48b3916022c844ee8a1b1512272c50484dd1d22375c4f8853106d20dac1398341056606d475387f305c127c64f8821f0442077c1eb8a31165226c451c85ba94ef3bfc78188f093e31a9c36389c90f321ca438e85bb0ca613e47ab48f3890607a41e2802b0782112404183af028e2284124883b0f8e27c474789a7135626a459c8b011642286c4e58a4314120df40ef82db043e0c7c479841493e3051c07b872d139233ac07189cb044206bc279828a890707a41e2802b0782112404183af028e09243628483174e2f1c07d87c713e126be29d8eac890700ac36281e9078a0f042248083075e051c1248a77090603dc7478531134e26ac41d8b3916021f1c7b24483805607a41e083c5075e051c362824909062bfc7474483890603cc07389ae94ef1d3c1d249af90761f1c36284490106051c67589ae93e33a3c4d389ab16722c047b249cf9bae368c10f49af93962c8c25f44f180a605ec00480ac88f30ac419042ad83c21d3414f41e988f2092401582ad099637ac67384f10c6618ec447862702063ca43a78ac715a2133c6158b3914ba05641f089dd151227c44e282730b760a7c11b823b09f613fc0f4496b9d3e37aa278c479055a132c6f58ce7049203dc4b588c30c4618bc0a484cf185613c475b83e119c2269c4d58a5d16722c0454889dd13da16ec2db827309f613fc2c4858d1a961cf43a98db692d711e415684cb1bd6339c12480f7135e00aa156c479049200ac54986330c76189c36282ad178e291c3e384cf089205644b581031d4125ae523863b0c6612b44b580e31d4125ae31d86270e9e3dfc11a829d17022ea2156c02b08f22a4c31d86c50c4e223c31982491e522b1c5658b39160227745448b3714ee273c08185bb0b6e09bc156893909fe16242c6858b047224945968b1515ae25ac6c649cf959a2b3c5928acb160229dc5688a5d139e3b4c2248089101208846da8eb10ad2008407784be948f291c74fc4a718552a4e1248f2301ee11e40158e9f1f06230c31186c7010a05240c389a9164229d45494f83849200ac23c8f2301ee26be7948ad114ba26bc7b1ceb7099d3c8e01584791da611241248e9f01f63c8c4d389ab13522ce45808b211436272c5658a751e52230c31186c7010a36d47b184ce9da73b4c5234e9f9d3e18aa132c26506693df60ed829e9eb7105c143828b091a0fd41ef4f2396e63adc764cef316a2113c6734e9f8c5e18cc30c80851d3d36c6283892519b2297a512c0051b622cb24a4c6091ace3b2249dc6930afd126e253849b07bd11e649d847904922dd44a484cb1bd628946734f218c123c663b586529bd713dc4afc45d185511e65ba824912762524265808d0e6e3c6408180a710f202e40158bfd101201a45d281591146216443687ad12be3e1c23c87510ea62f4c16e85290ace37ac53d44799f0e13ec23c495f92be34f278ccdf919ce06a406b8f7e9e2f1e6c3cb8ec58eb22d1a69ec6a70d821e624f3c6e70f35252649d894904922dd44f38a25974a3c9443c4a0f8f361e5c502c75b11e1279e4a4893b035606b46fc805d13ce017c0b4816716ea092401588a310da1eb43df857f011228124f3ca471bee30aa4e4c6a70d8a1e6a4e2c26f053a33ec4ed42ad89fa0ab46d749499c2e2dd449d824900562e9479089c912923c8c43c49498892040c42a80690122027400680b910f20564451885910da1eb43df8a0f1efa271478c8b43144a0e3c1c682df05b60cfc1be89491ef527164e282211ef606c426e8f1713cd27164e389c516722d0c4ee89e7152f06c413949c984923c845ba8103174a2154034893b005602a4608808f0d8e02e443c81591a7a228c42c886d0f823b1454b89c71396272459c8b010ea62a2453b8f5a9d8b0ccc26582fe952f10ac22d847b1ef527264e389c916722c844ee8a9704e606d47624a47948e13da7c0c5290acd3c865ba8ba5049201a449d802b1f063e0405988a318d221b43d68f21140b056442c880908921b1c0718df9007a3ac47c28f8709f628143a8885912be1e5c394871d0ca619ec5e983410b1a0e342db8bb1144d3e1e2dd8cd799ae15a27c2c74f09bd3e06608810d1f013e0e49d8091013a37e40068f818352035c7698f7f89ee0a041fa8c2a9efb1a9c678876105c5283e22486c50e9e1e045688acb14ba2c044e78a991bae087c2f685ef03ba162c6b987cd08921b143a7878115a22b3452e8acf141e2c9418f832117560acc6d44f7b843e08840ef81dd036606c44de4d5b9ab616da7bcc4fb0ad13dde27b8bdf07f607627bacf71023a04444468f738e6e06aa7b8c1ad0352058439b4f6f855e00ea7b6c9810ba9))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc04a86150a7a170a772c06913a23b940c74f41800e002c0964f3d800e002c096861b02d2023c0d54f39823a04440064f29912a0df4793c9d916093c8e442887f0f553c8614e829f046e08e40ef89bc9e3b01a40d64a29871e0c7c7438a289e2f05a40b1800c9e07399c3c14af390d62aac5794ac181062b02773c65d0a113b964018ee397222c0c44d45fd8c2a1824308859f10de17f276ac8df0ee22582767c7f90fda331a766c85d112d3b260c7818d01ce03cc0a08c8284af095c1ef4499851612641414ea7979a396a750c7590b36252a72dc79b15ca1e626ccc02d0019349e382894a99db06a40d6816902c62d0e04e800c96731b0c69a4b2b835206b40b18c1096532264590cb9d03192c563728790961300343d586970fc2019a580cbcd0f312bd6401880715df11a419d4aed914e24ca15bc31d1bbe2e8415b8c8295cb1d7c4c045c38c1a166c2e186e18daa15f208bc117025200322fec5f90bfa2b945b5857e8dab1b8436a865295cb017429e8ae515cf14342bf4ae58b3616743d585830afe1fa428586950ca52b8e28586e10af92b863618787158e2b2c5c18c1d18da09cc49e81b315bf198438f4add8ada183256acc11001a201c04e4acf959e03dc0c78ad3934e32945c88c1d15962c0c49e878711ea226a567c0f7031e269c6528b91170630745658b0304e624f43c3865b07da1c7a561c6df1d712b0636288050892226c5828b031bce318c55ccc4d043e063414a8784956f185472d49738f5225ca527c10f1b3126ee52789ba93f7293c4fd4a17949e285a18ecac306392abe5618ac0955b2b0c55b4a8395862a0a536cac314d929965618a6493432b0c4d049939586264a4e1cac313852a0657a8a8093ef2bd44fb4a1395ea284a500caf514012aae58a8d26946b2c5451a43d7962a0f5a554cb1519d9298658a8a6093eb2c544fa4a41965629024cccb2b13310016595800494fb2cac5844a69965629f251fcb29147d29765948a6893fb2ca44fe441594ba10521f7ca5d07dd033e52e80ce80a3297402849e594ba27924c3cacf130d2a3e5678a8e95372b3c54d49e3959e278a551cb0115452636580898c92fb2c044be47db96421f6a347cb210d1d26565908994804b2c84012481d967220723ddcb390f75198e59c866293172ce44c54aa196862a82381cb430e05263e5a1898e92cf2d0c4b3481d95da2072551caef10391f6e57387da95432b8c3ed4a4595ca1f6a3ddcadf0f75290e57087ba8f472b743d14a4195aa1e8a51fcad30f451c0e55c87028d1f2abc34746639556198a51ecaad0cc5192e554864a946b2a8c32549999542192a20aca450829265e5218414932b290420a498f947e10521f7ca3d07dd0f5e51a83d6819f2664067498d932e033a4c5c995019d01464c78050930f2634028497d931601424b3c98700a100964be8024800b259c0024b4d96f62d3272dc1751cb52506223894092e719444b94d99875236625b7c6a716dd3a7e2bc8f689cdb031c7714c219e8230825afc39f16bd397e34a8ed4980f1bdc6034d318c2a34c26c7c0fb1b1d387e3608e1e96bb0ea45ae4e59828e0a72524c6c5149133c63628cf0981f111c60749dd8c2e277253bc61d14ed383e1d38ec896a30e9c5a84deb876a3cf26f4c3b51e7137361d08e5e9b8f0e847934db787423c726d1c3ad0979366e1088e6c9b1b187c6b54b4587662d12264c3b3099135160908d1299d718ac4514bd18d9e2f42668cbcf19a133861d18dc6998704343984c25803e37325d4c6a318492e066a281110e6d2dfe14185d504aa2d92261cee7098613da5b0c53f16492cde0828bc0964b1b542bd4adb83d2134256bc17500191e262e887890afd2b3608a8de8954b0a2c54cc1c50ca52a2607b8f6694eb1ccc39086528a8f151c3064a1b83820a0a504c50f001926be145828703820944006494982e200323c4c5c913121832186c5c90c1d0b862cf860c83d307a41e083c5114225241708069010e2d5c2c185850f361e6434c866d0e0a194a170c2e1129207a41e28249061a03ec1d7814711421e2441c8bc70f8e06244d38b39151226bc5a3871b1eb926be4d7879b0f322f9433d86991b4e3d524d7cf1716961c6c5a3478985c225240f483c504920c3407d83af028e22841e0889f005621543c48189134e26a459c8b21151229d44d78a09101236d472c85669413383c7ac49af8312269c59c8a890d4e1e643a285bb09f2195c7ac86af16c2219c6cd47899e2e26ac3738b470da21e24383860f0c12017c2a549ab8eca1e624a4c1e9078a092418680fb075e22840158eb7134e26ac59c8b0115122b2c4a480690f0e16ec27c8e28929309240f483c5061a0ebc772824903d20f1418680fb075e3adc4d48b2114ea26ac5808acb134e2ce454488a10782227c0158949178e28244d788090ace148c75649af935e282635386c10a76383c2bd494981f63adc4d48b21141226ac5808acb134e2ce459b8a891436215426e8ee10f0e3d442db87450e921d342c38949123a24cc47c88f514762a4e16d831e861b0b840f488a1061a28c65188b47146f1c647ae4a318f361e64517c7611301277678b89810da21d7c3cc49738ec223ce474892e861b20ec17081e9078a0ebc45083c1113e0c3447989dd0e9e3b324b7c2db070d0c360158ba703d20f1441d87c705c2) (q (ReplayFast.packedGroup 6 0x111469c8a5314a2295452c8b831c5e306c61f8c4d04e606bc84e8a490f021a9c36290851bf52926137823504e600f43a2874f0e8e41046ed80010682076c0f98a49070e0d8c182821ea13b09cc0d7815902a241043c086a70d8a426e0f9822aa08309bc11a803d0e8a1d2c3a38ddb208207ca84cc7ff056a1eea130c60f1bb6166c13050979be64072331c8a90cc5425615a836aa1270d045cb4b7596ea0e1a824c9d9209142463b48f8f0f2d423e37389d10b054236222908b810e3642844c75f210f02d4329508580c608aa239c41708e53c3637d826e964b14e42868b2498bb3c345a3445198ba339c22850839a461e5a5bace2f144d0816102862f16e9078e4bb81e302112f163fe8bc4a10304e40a38d230c1d41fe1ec84b6a0fb0cd419d841905fd41ee0d7803aa0f3175430485191d3141de5668730a0eb23c42bb85a10ba941ce1fb8edca0e3148c2f5506f80d20cd2836caa919a60f5a4ffc9ff05d141ae28585c10c123a663af8e98a0d334e452b8a59194a313482e87830e96419e8309066a0bb21cc82e806d00f225da439c0e7027e062a102c20510e5419e3c187470c9541760c7818d01ce03cc0a289769e8b417483484470afe01a436284ef14aa30fc11081af043e29646268a57194a1e2482b90671e8a1754141828b0b36121e2438262a0d305e471e506781ee06143c08295108141960bc8e3aa0c704e40a38e3aa0c31adc3c3505f8eae2af651a8abc8a6320ec29d862b0a1614c282ec57f0af6041436a859f20b71dac30450599b8a0bf620f82fca0af002400580aca0ab110c6595053888641460418d90a09f2b1c5688b831932318c13984ef041e063a826cddb04c31234130504b86420c7c15a8da8a09326141b18305070d411e6638ba11bbe09145cb49b18e7e26c40de50458d56408635b8dde94931adc3558a490c960ac48108976a08722a46ef4ca185660ac44de4a0399062e5c4ea8a03049a0f5419f82e9070d1dce07b836906d609cc49e834307d61edc3308ca08baf1dcc2eb50419f863f5c5c9503f8d8a2d6281ec59f10dd40b6816828aa0771b0c72a503981e22e5a81bc7450c1d409656689aea04703dc6c8496d8856244a102d02312da081435386c3107623746478bb588ca2f62102d023204a2ed41028087206b3ba44205033856a0c6a7dac43f1f6940ae6728a84a0472ed41029023204a021c815502d9a0229d2102cba712da08140348bb5010a11b419d883b11ba244c6478401204d3f7e3538c0a840b40b44b6902510f62e9c41d882f05e223747ef87e9040a1a64328892ea063070c140502f96f6244a816cbb520464094815c14b197540a65d3883b11ba244c64783fd204f19a476e50258c322dd2811c96d005540861a0836292db25b44ce501f86a6027a00ec01d0215407626b8c8107bd266e16183308217266c0854fe1920a3f842b34a0185d228040f7501b93fe0baa80cc00d013e405e162833aa02b1d3c62c5013886213b24b6cdf512d940460a58caaa01f0a1c806cc8117c1402e1198bdf0d2e080a4b6c1e9099a2ed45ba861912da1b0407b9008a00b22ac8024a8988060a224b6c1e9099a2ed4769808716ea1864360814b031a26a461f8e8719ee25b4544500982962bfc0c54f2f8e9e05247978784a00f30fc7438cf712db2024224856904420c84752865f00420ac44b64a89810e2a2426150058882241a801c343198d400628d800c9fff07cc0064ffd8eda1dcc32946f38cde1bca718ce310f0d3fee33586ec9ff31ed47734ff79a32159a7faca631bbd3fce2468dda9fe326cc4fb82be8db704f407383410db6062a4ffc00513fd3fbe5d58907174229947734fed83860f7a7f5c5251ad93fa640b89389fcf3d340064fe58272062a7f1c59f0c1d3f8634588da9fbf0bc47eecdd517b13f6e4758091013a3ce467f81a89fb326147154a01940227027ebc0fd152d3f5619d82c519fd2e065c088ea95672acc3654fd397e622327e8c2b706413f3e0d681a9013a22327c8cf9104613f360a78fcb846e0a727e4c75917993f1e3cb85c712953f1604681aa9f8706d41394547907621d42a34fc1836201fc1104fbf868203ac1b44fbd915224f27ddca6516193ee611b8bd48a8f18cc2a3883a9f6f321c4d88c2506d53ed60d982209f67110c2764fb1800e00240bf4faf8e6e06b27d5c341017a0da26d5cc690eee36aa675ccff02da057c287809d17e617542bf8fab0b5921ce6758873107500662228ba7107634e43e38a5314aa38bc61f8b1f044212fc00c8fad85660daa7d4c86707193c567d48f149f5714fc32786f09f530d0c432838c84cb375413245478b92047479c8f170a8d3e9e28c865292cb0c7c4b289049f4b1da43cb4fa38a6e3e865368b189f2b0b6c7ca4f9f82da38ea7cec6c5014e38a278acd3914a233ec5298c1d053a08ec11c8a351e293e6e3608e4e9f3320ec4398ba712e626027cbc81112713e5616f88da82c306b40d4816118213e4e15983209f2308ac22e81d89f1f26043b08f8d8da21e627c5c33f068635ba6dbc7610eb6194a297ca831429125e555852f1551113e6db8b51089e125a7c4c6a70d8611ac6054f839eba1e5c3cd87610cce0b5a7bfc50b11e2194c3b087909ed302143638f589ecb23846474f59900615a26ccc0531b313d5e516838a9eab218442e8ba08b87) (ReplayFast.packedGroup 6 0x1b0c3c34b5588da1504647891314ea1b8c76e8b5514930f6c5244487891237d456d4395878e433469288dd07ee397c53a8395125e194c3bb86670cd6175414582830b3e121a1cac76b0b360e543074d25810e1b0440484451a7232cc52a8a7b1b4a2592675c5e30ac116863a587470b41330e244820519861b0c042903b20220eaa661c4890a8e081466183ab21c637d4236854114ea2a245aac46d0a822d5480e4cc3891208141e38087108215be0a4856e96ff11643c94b5583860a0c145825507fa194c3718c0a8c570d041c3461981ce25da11fcd4b047e1cf22d0c6b50639150636b90b68a6322a447e4489840a12241d783b1179e0eac41d853120d223741fb86a70dd6020c81a43f7990a323c1fb8bd88a6320ec1028489075e21ec1d88bcf075618ac2a385310c3214ec2ea8f451ae912265d38adb040a12241de83c3207a18ac2a3883b105e227c69290e519d6150422184ef14b231342d088dd16aa2dfc28587810d4e41ca5bfc8dd0baa2d844978b5b1d2a1de25aacb550baa142c2878cff034a024474f800d190a330c2018edc96ab435c5b085ad16b600245aa8c8496c31c3487345a1888643b22a0cd2521ca33ac2a0850f21e2168446e90f88b43029c0d281391a72294467d829d046a0a1c14181c3090a12da2a0c0a7034a17545b0857f16ca16845bf854102fd33ae3a2874f2182110c2778a55187e33ac46e892f04aa407414383fb050533ae67586c5034a01a4048809d044243540064d25a1ee43a478a88dd1a4a43e287ec8a50d4e321287cd0fb0dd6142c839cc8520e6323a874c7450e9e43e4860c0a721e2430428786d50baa43a42bf50f78b9e43dc78a88dd21f6349622184ef18a2294c3538c1d1a4a321287dc0a70dd6161287bc74521ee43e622184ef14a6307449c891d12c231cc46e50f7814e16142bf86d50fc61c244b050f585be0e3a879c867198d24ee49d85849e2b34e452c8c4d14a2306c3c08f9d0d561b1435b850f21e2056478a50f199fe40a605381a4891312245d3448f96b63212244d03d15b618ac2a38205133a20ec417889f078e438c244848f15131d3c63e448f907623743158205105e227c872848f0eea1dbc3298b5b0a16323c1978584891f20ec46e8205113e20bc2a38961125e123c80e871516f640a454489128913122463ecc7d09d543be22390ed996a137a875c6530daa23ce28585848913438c87287450e9e31cc244865111e512264e884890b8216142bf86d521d31f8c873c71112c112262ea850b0ca6095414382830e2e12240e184b6a1cb173c53a8e5f1d29438e07b8e0ca1c312bc80e50df820a08aa86ecc81195a40c6818901ca1b7020c3628caaa0e3351c838503da07a31a43158547107614c430c853b0baa15fc2cf8b42a07b2b6c634862b0a8e08144ce883b0a6218641e3853b0baa40f42bf50d997161e1a86bccc3050609542d64fa782ae0b741c74b7f99fe07041418b7f04aa3e9a860d0c1034943560d78cc2a1a704e471550d18386129414550cf80de050c0c64dfb999237ea800c2b5064138ce1288dda968702445a146198c32081441d889f0b8a173c29d8609182615ea28cca831741145e80086530a32145c719800ca19b03dc8494ff79fee2b2a865c1c119fd43260e0822aa18f1b140828dfa85c305cc1704d1380d2344a476c2f311da1fa2862c0f71c0540062a1854520021eaa861ccff03e6376a860cbf319fd42fe36280a71bf542664539098a17b0c8418f82dd194142ee36a8b3699f322e43294a2f8a4a1ac42b34a0584720a724bfcf4b18ee35b22e9c7651cb6174c3cb475f940a28bc4bf46338a4e33e22e9c9810b8e1d7c34986088a8f151c31786330ba62dda85cc8b90eb942de46f8c8ea16b331c58b50b396ee26043b086cf0f31424603d8b969cbb3d743cb879b0ec20b5a319c5470c5e038c10290b3216a0f141de83b103260f0c0cd81211e7211142758a5314aa38bc61f8e870ba618cc26e8fbf1eba27240448f7a8c672024848876919e202243cb87990c66397285ad0b30a8e18bc07185d31eba1e5c0428769197207a2859c5470c5e174c50250a98dce23c422386f509de294c52b8e2f183a32947a584dd1f7e0dac0c2801500d62bb65cb8b31174224945764a0592fe28143cd50418ec21d6c47882e292cb3a1c58f89649f8f0ac422083209b27050c09e8c828f13396c3cb8fc70c671a4c4c045478f12048410283c50c660ef479c83c303260ec4071883b0a8e1f1c46e8d9309de294c52c8b831c5e31347df87830e9e41026c9c42b085a323c1be8cdd8d4e38c2524c3d909c118ce1028789078a3ce4090819b0786064c31983b1077a038c524854685ef22e445d88b7215a194c1ef87ab17b60bdc66e4789a1521e2410283af0756038c84990530c561bac41d85d111ba161464780691b251e263c4820521522f3c1d7906907551e2610290a9075e0eac071887d212618643c450b1920e24043f888daa15f1b8c32950ad91be238432988c107bd42ae02c87e8a1532b6c0718e0d18d2186456d80e30b92418c7014f21853e077479047898f1220ea853cadb040a0f1c4ce4a93886a2a4a852c6e30dae3ff432982551bb5428e1158caf04051e2629d8788a143310c69c427984f234e284fc8a90d76241a84ec139028e36aa849c0871b9542168498e8c9493))) (q (ReplayFast.packedGroup 6 0x4bc3138ea3179544de5ef82310cd61b5c3294ea389d6296462687870f061aa435a8747063a3a8a89ac6a70d521ad4118831d03ea35447464e31885644b489986530dea095488f91351c621c148959137077a068c67f81c117be432e14081f5195938c62158255226a432c8428e3106c9432e1de811f0506432c0d15137a10a0d9450c8a21183631341c483870efa1d142f2912b0c4e34aa89ac3b118b637e40f98def1b29403e12a876f201e44ae6fc81192185421619f9084848710ac0348089010201d421684450872021c18a912b225a44cc32986f506120c3c1218c6f2269447e354911ea26b44a488f8786a26707143718232a23f1a9c35a82310466192c0e181c112ee042405c847b03f300340fc83de937b11f406489bc9c93289c522ce2f06c9090e00c912b00d210ac5228c7d0e921d347248e8d048613ac6418a591bbe313435a87869c932e5c18e80bd01961ad427d8787176616ca522ca45193e08c254ac159053929160ed8a4504661a9c3c38ad11af61084805806300b60a6c3a2874f0c4e390a522c2251eca44b40e286530dea08940e18019223e0f7c031806100b611ec74689b302122e5c5998e49191e232460588a5118e1eb452287a10b2244cc40c8811152a038c08f85b714460d9a54ac019034a068c31383bd0e9e053c2f680ef13162a52899c019226624cc0d281a3167a189c1de8a8d01de3cea522c019124a331c89981a50346189c1d883bd029e219c2c68527068203bc4c58a44a267038c08f836b127244be50f8b3c9c9339246e18bc6a25b1b5c118823303f607f488f512ba25e2b1c895912ca263040c2d9512fa25a2e0c0268de304dd44b66f19124a2571e1c3c1867d0d6a1d246a551298e9a1aa43c2512793c62962892c26d22472e0c61a51218e9e31a243bc961105221da0dcc4eb14a629645c18c4d037209b288fc1c3038244761ef800d08f602e44de511b8c621d7c72ece5d16ed14be40d85990a5e0d3a88cc62312f5445e09d8c829c4f389c6ed51159132444e6598b04a22320dc42487aaa21f04e4886c0f9185b30b444d510b900e2252884cbe50f29441e44d81af160644161198c4d1c71440e4f28b04a2033b8c0c750ff810640fa87cc7fb113543de35c8786a1db2e445818bf4a1d31b7c45c8c0aa1cf32143f488b70f55433632990c18dbe22e464250bd8a7a0032854cb91214f2c0c44b50759596137a834c06b00ee2e5a823cafd11353e0e22480831f060c7a803c74b0efd3f26041818c9f433b8c5b94f83941a2e440c74f7f8e0e16aa7a2c809010e15a2741ce0b066538ce33286ec9c3f1adc5c94d0782e238ca098c00702612fc60368b96974f2a4c85e4aed89ba26ca20ac2db08292a5e29e80970b05259627c85848c5f19943784395824a0a0200cc3950c5e00647a28b7690771b945df875b0f2120be3cb8fc90f35151e36787990d362fc2102c0f1152d0066576820500320f0c1ca862f1e8a3d7404490691c3e20241e284450a8e1e5c7c187610eb6175469c883b105e227c52a89650b5a002c2a44b6b968e1e62576c3950c5e1d7a501c0eb133b08dc13745f18a722daa00cc3950c5e3d1400c8f83040a17c41d5906900320e543178fa11e8a151c2ea8a03088e3a0a2f8c019072a18bc7a28f83133a006404385f1072a18bc7d08f450a8e17545018d390d8e401c52a4a038f2e1e6c3868b468be341a47d082050be20eac87183b68be326747d08019010e11148114019974e08147d09069072a18bc00c83ab076e429c7a290e513ce111c0a584eb14a6294452a8a571c5e307467d8c1b187e2c7c65285f11efe1bd43ad879110761a9c3e390c100d601dc3f180e712ee280c58d829d052e1d4c0ef864b11b622a448047e39e9613741b4834115d917c610283950c5e00641db8fa120d20eac8538f4521ca279c2758a57194a295458f8c3f14a2351c67d8a53183a111c0a585470baa1f8c41d858700d221bc3e381851a0e41d486080f30f2215ec35f87450a460a7414f85f103ba21946d79046a14f2e9c1028019076e03dc83483ab02960e543178fa11e8a13ac52b8ca5030a01a45df875b0f2220ec3e390a88fc70e545df862f0a8e08142ea857f1076227c3f18b608033429c1028fa120d20e543178bcf1e8a433487289e70106052413c80e721ce3dfc3ad87910d4e0062873c205214e2f3c7d083950c5e3d1486689e7010641a4872814904f2039c2a385d5105e006435387910b0a1d6c82b85aca1cb3c2c3cb86d90eb943361028fa1214e2f3c1ca862f1e8a43344f350d780b6003286ac25511e1433607b9052a183061407980e7097d3b163cb8ec51cb541ce0a390c4a0d33d141ca862f0eca1e5a81ecc1d170631dc7c6c273198624f23b1c7631f19404680882c0929305d44a45011938627e27d0c3950c5e3d140f48fa49f3307a48414f45872a3e6278ac1a503823c5a751ce8d09d6294c5c18c1d12721204136804d04dd3a5629b8fa111b5330e33083ed1a952d56010873c872b0e545d348a18362320a244c7470efd121e16d838e872b081441d889f072a0f1424388dd09d6294c52c8c1d189a24f449c88a5123a32147578ea2890f08141ca83c3078a3e6c244439590761f1c102889f105e22844ce84890a8e2b6c66183950756121c46e84eb14a629645c18e2f183a31343b98b551a4b) (q (ReplayFast.packedGroup 6 0x39343c1515f81d22e5a8aec07901ea063a8adc2ed06714566041840c9e6f10cc79b515787823b4a8aac31f062e1ecc1588d6ea2a71dfc8a8c6570b75445e0a09116956726645594ce98c8a13ec674514f85a610128a6c4ff0ad1452e1ff81d8a2931f9c032854ca28f000400191428a5f033429751458a6e13f42b25143933a25da8a0c74f0f0544fe11c826ea27b0f946a5513b84d60a4410c50d780e63dea824c2330462034401790d69eef06ac0d480911bf13c9e6768df9012205a40d54edb9b4209ca724c46b09ee1e4c11980551c92108410183fd1db5353e0ac8e2a888309bc7938272881b051c0c643158dd2323a184c627154d09f60b681aa82b70c24043815b0856110413e840d01120c541878069077230ac2658ef3034a038c6a74ef382da3c5c0b481c7201535e64228f229a832bec5fa45598e0e183a251cb971ea90c260ad842b088209f404383ad081a0c5418488631aca2c144c29048889707045ef842120151106043815b0856156422083ad1de511062ac842b010e056c0448d79094610342208315061e01d404080691a82186c22584f70842067c7bb8c2b2273070c86882330d2e38227bbc44b088202240ad842b1ac7134461581c31ac64342225c15b061e01d40408ce7080e2fd457d8e2f183a112a6a0c4a30c7a226c57d8e2f06d60d941a08d409ebf434461545598856021c0ad80891af2128c2068441062a0c3c03a80811eee186c2ac8f5f09a24476431874f1e0541261c7815909a1156644d8afb15f22c0c7178c1d1a8e31341b58365127203ac40c847f172e2cc450a834f10c624943a386fd0efa15642f34f779af210ac043815b0946040c2068315061e353a793c3e51bc53c760e18c2a9af310ac0348089062a1104206823114971a9c644444b86d60d940819085095a0f9e1f3893c881b1104044808702b60c3c03a808100d210ac00c83c509ee09f4313840d17be0fec615440d885613dc03481db094639241f083fb094a08cc08186a706d628745108a8f0b6e16ec6ad877b0b1a15543a58b970d1e292c20688cb089509f6044808709ee01a478e81ab04fa392421082a700b60fec805427d97be08c433583fb005e076413e44418112021c0ad831506120c3c034842b1af22f7c118866b0dd210d42208f270c760f1478e84f7005e3ddc13e4f278112021c7938969877225a2793c08700ea0204793862511362bec5828e2f130a41242669103a10a0d926bcc08902b60c54184830f085635e4374843508820224112808700d2128c88184cd223a18ec1e282a7035544760408075210a226c5228afaa207021c04484a300ea020403491031e4e189444d8b05130a4126267908502b2218c1c54f5f875a3d7a793cbf51e4e4122881c63b078a06ac210805b20154126043807501020dac1b280e3210a0eb478e44a3877213dc2518e4989ee121421083de9af3056c268815b1c9235e4803c3e118553926044808702b601a42158233062a0c3c21a8e491855347644a8d1d071d39260e181cb07f6100c88284f7122e0eb41dc86a312ba194c3ca87990e32189464fc103193e35926bcc089010e056c034842b04660c54184830f00ea02046bc81c303960fec80386530d3a1e6427b863b0c4a0eb41dc8159210a218c724838aa00f021c03a808119d61c64382879909ee18ec31283ad077235940ac9085020641245824d7982b630aa28fc71d19d5056e18a808700ea02040448069085610b4222843902b61ba41188233035e147c6bc81c90ce2072c62d911d200e440c5fa513581c6069288ec1f503e644726bcc08900d21ba41198087046244146bc912d88063842882c6e9003218ec62d8e250f321c143a04d79811201a43748233035e021c1188075010235e48828625225a44e4803512d83ea0f7c23d8e8d172e03b42c6911f913616dc883ca8f16054416374889b18da2784803875d0f31401e6f1826c9c4b1ba45a98e250f3135e63188f8f16ed147e04480870856056c03484450dd208c411981c30382020403a842d087244b4899865303f21c7462d8315061e35e428f41f984b2096c0fc4d7981c6047c6a7c89b193f0ca457d4c5b8c761e6a28fc6e90a3e1c7462d82868a3f1c7431887910e1a17543df851e98b71ba444d8afb1c5e327c62d8cac99d71d6c3ca4c9f86d603bc5cb8e8d08f60f7c62dc429191d056e21580690112020403a842d0872056c222912d2266194c37a911f19d60c5464442698d52401a121d12704d1056e1218439085a01d4040808900d210ac883815b17062b1c3c187870df61a9c35486b5226a08c41198ddf038e07cc6a78c8282b7020403a842d0872441c675824306120c3c043808900d210ac882815a937b0e8c62d415b82b609cc0d78c9f0465056e4de80e3017a00144d18d7909d60e8c5288c1b07120e1c431815aa20b26f488280e31af20f24420510584e60d8c0d791051441441e6758315011201a42159139220e09b289ccd1b13c126e608789b89af3316c0d1813902da13ac4318d789d4707cc150800d0236068a2d0c7830b421e1a718cb83176209cc2d984fb037933ae0348089010201d4043830f061210b42228439048638c400c83151d46040c420908506c6286450e8a21183633dc4f18c4d070e0e24139826f0186320c39e8d9b157e1914323865f0efe33ac3ab4ea3877a) (ReplayFast.packedGroup 6 0x24437861f1dda161435382791efe33743c34f7f993a0f02776c01916fa009c29d85390c3e144c0198ffd1bfe03ec7564e55801221bc13c801916fa2d84013853b000e187c2c286a71dda038c6fc80310efa2b1c5688bb118c616dc2c38e5520fa4192776c00910de187c2c286a704f200645be8dff01f61df45638ad11762318c2db858719ba39561d590630315337630f801904f22df46ff80fb158e2ec42db8587004e14ec83280fb001221bc0038cdd20f937fe1e184e296fb00645be8dff01f609e4004810518d2009c29d8539000e187c4518e550b0a1bac36a8e4d0ed6153c77683aa9cab144c78c8eac9bff2d845be81c1001204140138539000e187c6fc91791f5e428c1e1856b00761f0416883d907e63bca5becc6904f207a45b080270a7614e430f801911462f1c5be80fb20a60eac5f7c1471c052df60f480190a46003c003809d1bf20ec41e184eb088646145298a5514b21d143a4874d1c5e307461f893d1272229448e89611ace1384477847b17de302c353856b16fa03bc4c38c831bbe22c4330916103be086a4c3c1dd00e20b740a9898696fb003c1b583691e963a441578341124a00ec59981af03c6086a5b0c279004e14ec30f801902062df404e8e5516c207a47bf83b10786110c2728a53178e2e0c7178c1d227e31dc7e18f4b12724614492874d1ac30c745984b619caa2df404e80190206009c29d85390012187c0b685150b0a3e6463488a31f3e0f0c5e38823088612ec3d585ab09de1ef43e08d6116c2294c4868b83203a37fc1394f99878a06aa7c6cfbf09ba093a28ac61f0a2a144c2d787ab0ca63ff42d1860e9cab2df404e80270a7614e430f8e551a5600cc2c290fb0daa35863b68c690a9e358272acb7d04f2187c04e8e550032040c013853b001e2f1c275918514a61d243a68b83183a3e327bfc1ab0c0a228a72ac1e9078a09f25bec2790032002472a81050266040c013853b0a72001c30f8b7d0ad6144c01b8ead21463ff272ac61f1caa1ddc01385390a76006413c81031d5a0024099861f16fa01a4437903f20a600aa5beccdd16f93ab630f801909f2145428985bb0b5e1eac3298a910b46318c7f2860e96fb161401d86a7035e2df266ec2af00720dac66e85849cab006408181e920a641cc1d5887884f331a413c49f193e21e4438e86528e230414373858484f309e438849f18e521e42388c61f13551b7e81585988aeb1c7412a828284f3187c013853b003215cc2b586e50dce23c48b588a304f20f1422387590f2e29dc38381030c1e13bc0c98a53170638bc139836b035e3dba13cc61f1146009c29d916b11e215ac2b9801901f615d47cc83c1075e1c1c5ab9081030a09e44d34575803203ec37386e5088e13bc5298279970638bc1b582af04f1153e3888b611ace23ba13cc0fb001229dc099907b04e5009e004861f005a009c2a786e511e21d646348e7d0c12168c38387ab1f3214542bf806910de027409c8019107a03ec13c454f8c3e00b435380090aea16bc28a857f00d20284437809d0dbe153c09c8caa8a9f006435380090a9e194432786f11caa00aa36fc74500323b8441e45758aea187c00480190dbe183473e88230b5515d6013861f013a15d42bf89f10c111b7e30f8027005a1a9c36f86091efe15fc034801910461eac756883c9eff187c36f8609004e27c628a88230f5515d630f802d0d2202742ba857e8dbf187c01689f102721d1430f802d00123dfc2bf886f21fa3ff41d286de9eff1a442bac5131e31009e30f802d001200643d48875004e15fc27c8513006e00cc6fe8653226239f482d813900321ea42c38f7f0e260a0c00c80f90b6615d45484e7d9cfa1842898c61f004e15fc01981ad2322187c013857f006600b428980190f5221d46fe8d2b03d2194c01b84f900120ef41e18d3914a61dac5d886090b0e3dfc38991310505464630f80270afe144c00c802d0f5221d46fe86530ed6187c013857f0a26006401687a910ea37f4329860911ba2d82013c8750f52187c01686a70012006403480a110de0274014802723161b9447884490eb2184430481391efe1c4c7cc828301f2463e64b8184a31b12d4145518b80321e1c5688c631caa3b2c12451898c1a193c2d54ead9d9603ec4d38ca517622b2c756402d8b0600b42bd51878a761842890cb1f14a943f68c291210e9e1d343a48745001e07a400c90fd01f6461c2768d9114a6295c52c808717623294626861f031604e488b860f1bbe161c2d986570f0d461e00c90fd01f607a42758dcb14a60c3c19450fda30a44840f48bcb107a20c472687ab1d5e237448e84eb14a6296460e8c4d126643f43c3518598fa07a28c1c61f19a146066058bef09c1246648c8bc6a2ff10e42744a1b800e37e450d517d83160634074806d190545ee0e08009000e1cdc6fc900b05160a041ee870b04c545e66fc81a4a2ef14ec5e34a7d94fa2c4a8bacdb51fc145ce03a8f80a2e342fc78ac0a70a7a14e48518df91e2945be78b81a4a2db14ec8b5c831107a1eaa8b4c23922cf0c745988924a2cb3a445cc88b2a2c33a346508b9702020daa184c3bd061139360f48445003239343a4874d22c213b452b8a59194a31348ae8787222e40828b0c01903d2458456887870d6e192c69c8a57194a062c0c680e900da458e8ae8976a2c3296c0f44e4d83d2)))) (q (q (ReplayFast.packedGroup 6 0x46a612580191006346a8d3c203045d46960ee829e9dcf22a47fa8ee6a3471d4c2928a708b5b03e407b8b6d0b5a2d128d0ca170c954676133829696e31d9481585fc93ef01ac6414935a15206322d6c0f90032353407880f701ca16b4402893513ee2dc426780831132456487c886113523a1c85e51938a1e17525b8c4cf0892020c5828c31063e2bec60e8daf1b5127de4fb8018926b353407c80190b5a201407b8935089227de4ee8dcd029235945828c6309b21d7e314875e926b03e400c85ad100a24d468d8b3c926b24d448f8938926b16b407c80191f7a1e8440289f707a222ac49a881111262bf458f900511fe19fc5b849f781f200643cf8d4d0b5a201407880f7232619ec4c0919d11262c146318de7186227dc7ae89dd0c52467e0438d02a33b00648cdc85d099d464e2d680f900323ef43cf880501e203dc072831d1bbe27e464182c100da0c847438afd1f2e224a4fbc0830892464c19089f70581464e2248971232546663148582a327375c6ef51918a1e02842be505785823b764fd87a2977f0b3c00645ad9a9a03dc07c80e31dba1d943ad87610ca626045df86290b5a3d725dfc149003213644038b911606359426745ad8c52142c2ea88370b5a415c5df4edda32218a43729193162a117c4c0872511be3b74642519786a22fa28c8c4cf0032464426c8b911606201c6b291958c2e42ca85eca3f1b5227cc85e51938c521b943c890b7130146460a38dc6a3172be444b5131870e0e3c40a834c9a9b03dc07c8b6d01f200648988d4d0f062b2c6368ac7183a226c3d7893ca26303e400c8d4d0f062b2c6368ad11af6318c5638c1d01e203948988147140a063444b8f5510ba21845cb8cc700822cbc14c823b1e2546262868f22a30b212444051319a9a31f426750fd85e24442865c23b04d942ee2cd859f0b3a42ea864cb5f2221431e402889aa17b0c7c18d83e3058142760a481471115422645b8c849a9b03e407b874f1a9a421e4429110a0e73b8c0c6505b9eaa225a052c7d9009e02922dec6130b7a18426a6c0f901ee2b0400c90731a9a416c267507b95921e1a82dc0f101ca416a839c0f901ee2b0407880e5168a416e3a6874918ae1e1c35a8ddf222e320c0378cba9a9b021c4038ee308192b063a787450c2a40c42cd859f0b3a42ec3a787452062167c2cd86150032416c2fe8611158234c46cc8d4ca0b71d3c81550318c2a1824815c53b22211b8630a883710921eac29d86090b36170437045f18c2a089481586530a7207ec2f8857ca05719442cd820300c618226a5c65f0042352a7f5c44508861ba27ccc7690f293dfe2938fea9ddb399c3c24ead8d0e1f446b64e978e9e222a73cc6ab0ef939ce30786110b4e42f272acffd0c1e18442d185390ca539363338ffc9b57002c29e8e788ccf160c333857e99cf029c13e4b7d9bf206a2300c61f01b635aa166c00d020a395a089c7cb063d036e06d81130dd60b321b6c0f91b950b3630f801922d620f429d88dd0af63a5c3398c8482270eec1de8019088a036c08980f9192e31a4013861f0316063c09c8147213a418c0348777001a169c2d28e430daa14e429d85850ca614443d5411398d20ef43008e4d077631a430081131c9d05c60ba8daa82271ddc6348601004e187c089836d02e2094472182cd20610db61b6800c8227044c092836d8a7a431a166c17104a232b41b682cd01c11cc611190ca8c031b9c013861f0eb218045be853d0a7200340928653038a02d439490a30e612df65be80188c03187c00c87a70c02160c8448b628c03187c29c90870c011d663ac871d0f21227e691879881b7227c06d460191e22d9c2c240db8c02009c30f801922d620f429d80db11e22df62c180b51d2d036e32787591cfa148430480db1ce615fa300cc690c012a0646e916a8c030ef4041861f0032462c8b586a70f521e9429d85830af63a5c82b8d99231109e6162907c804f009c29d827922d5156630086050a290b362fa85f90a2909e630f8b6116fa09e416645158842376a261cddb084208021d7c3c1104d0b36003809d1bf234aa13cc2cd04f2006400780fb075e130c0418b730d721ab477089a71c5e2ec42dd85b70dee377c5318a810a0e1e7c15a8599019a0d9a261c3af0d4e006407d8b7d004e14ec29c80090c3e041428a43af875e0b3400c80fb04f22df45b080270a7614e4004861f19ba041426185158b0a144c7fe8eac8987006407d8cdd0dd6393c26143af859a006407d827916fa009c29d85390012187c2ac83af02f2145482981050b0a1a9c72786ea8ab30b3413c83c70ab21a9c6738def8d8a00aa673cb6116fa009c29d85390012187c08281c119cd15665b08b7d059a0f1c00c80fb04f2009c29d85390012187c66e810503821564673c585195e4324019851519ce1db615082808ab309e400c876d17622b1c3be874516c20b3407d8cdd038200240828b7d078e187c36a889f04aa3aac27984f51bde0a1415385588edb2d8413c8019059a03ec66e8009020a2df41e3861f0b7616dc27c85870b0a1b543b6889f0c1e3aac15384f51bdd337657f8b72859b09e4013853b0012001c30f886f1dda16143538cdd10fa16bc1668f7f20f93376004886f0c3e3bb42c286a704f200645be80270a76001c72a874519ba038c0188f7f20fa05e430785870b6e2ec4563878699bb) (q (ReplayFast.packedGroup 6 0x31b4626827304de0da42dd85b71136225c3c1865f0df6206c3e4867d1ad9074e63a8103098a13442678c2b08a60f8448d840521d21a9c5ad86eb035e074c37a8707000e003c01482ff066e48fc6528a8d143e28ac2db84dd1a9e3adc3154d4f90c6353a315c6210c1e04e4715885d10c23d543d18a830212166416d862aa47f27844e58acb04d61dfc148913b043648f603884331bc548de46f88e111ba1eac8da8e0917ca31d491b849b098a13442678c2b08a6211c3e08f89080a48ee0d7810304e627845c18a8d143e2b1c2dd85b706d23efc3bf84fb2473206c603523791be238446e87ab236a2f949148bc7246a13ac912846ca46b3f7c64e52298d8632728dac7ad18ea253c41c8847093612146008be107be302c08183e10d4e32743728bcd0dea13ac5298a5514ae38bc5d88cf718da0dac1b4889b112e2fd43f688150f462e844fd8a83057e000400a84ff0b6a158c2ed859898eb20cc63a88dd236931d6914801918ea24a44958c8516b640be4b69227205d31d66429229122630044a782290e561b5c63a86d2a46718c48595231900e40ba917c75b179932461588c9099270b6c2198c931e6d48a69148ed0931b0d040758237131a2784135522d85ba077418d8a0d139a0862648c43f1f6a3244190522b870a0e041b28f2113de2882914c8dd236d31d63618c7518a9489e2779225900e31ea63ac42b18e9488e328864f0ddd48864318bff97fe1e1290fcbf31816323c2c18e7b11c2237419b806505fd48769088255236132fe4018cbea437295c63691e2a433188c44f5217a3ba294a90ac2ff066d1f863f08336a4271f7c2a54ad797be341c6ed81c115ad46c65a391b10ca548460fb86d10461483e3948284a41b0e7c19d41c7846608c40e38ffea417070c6ca52099af6318c0a0818d00820a7a903c079172d481600a8366a40717f4307853d159a47ea900c6ff04d5213640f884ca3ff05040358186a3fb062c0c78077222d47ee30a81730bf247e68c9800ca3ef200c0429100a3eb0e9c5234e6d84de14665e1836a8a0b39b42cc85050a3147be1a78a170f4547ae01885d495bf2b7c49e50ad981642b464750af8dae42ba8e6c4cf23d6473475b8ca5159647ba296cc0b0a82323c32988e10a5947be71c91eea3e747cc10151ef88ce47ba8f9c06300b6184a8f8ce63185547be6058541191e238462f84031855473626791eb08ce1ba475b89a7170647bc3ca91f11a1a473439451f188ce15028f7c46723d61d843ad86530dd242ac61551eb83d2133c75b8b91160647ac8f7437f8f4e1e941bf51ef912e218c3b2889b10061b9c8f6c61d0f3147ae26781e923d33adc6528b9115962c0c8f0906123cf477c8f2c31d23c7225c44d87f71ea94786355874d0f09477e3a487829ec30f641fd8f60a3bb2e0c13951db93a20cea8ecc1390292252a8ebc26305011e2e2628c2b04c6070c3c58280a3ab1bf449951d39e3a08ca8e8c0f500f206228e7c61d0a72160a394c71d0e52194a8e6c1af04e5472e3f78ba0a393201463d8d388c67021c3194025856613fc0125145972e25dc5d08a6f100245128e3c6231ea547160da826a95d329b45744ce989fa16d2574c31d0d7a33a2405ca4115d2202a8e1cb97142946ce5ea801323311a6634c8582a11f1b9c4e8908f0a7a14e48d951c1a2b246fe2218c96a37b18043c651bb8b6e1cb28dcc231046607140e0865303f600328dbc833236b21143d551b38eb22a6654c90a2a363071411951af8ff62e828d5c5070b6546a623483b309ed18d60da81b30c6946363e78567148229ac29b50c994822ba440650ab87b2072c62f506b81c603ec8c6501f973a06226cbc897220e16ea174cd9705d1406e0a3818b0022103206ec49101ba098a6a6c1d70ca62d1c6a64d59930a2a726a6c1fd04611c4e389826292af255c3524c2f8a52149c80d4b5f925224ac5e68b7b0b5b3d941ef418381f216b40c18c49003123965ec883b88c643220ddca5718da224a0c1c1bb01f2353407b883b0dca060c88883f791ba0fda0c1c5ad028e060c65d483b81f203dc41d9110911310ec277483b907603e400c8807037603dc61781390292051c444839f05e237141a88b7b16be0ce419983df058a239485580ae985f060c65d85ac907703e400c8807030606ec2d680f708da20ec65d81390292051c444839f05e2371480f8338907703e407b9110830706ec07c80190b5a03c407b80e500d2060c41d88070ff202140378b9708da0064888837305b20bc47aa8d59071d0dce19c8373066d20ee6a681bb169201a407c86290b0a173c41d41bb81f200642d68d4d01ee46a40dd84eb14ae41ac6368069222230bc44b889b10c620141788e6f17b146664628991011541ae07c80f71a9a16b40dd84eb14ae32948d4906b160a340c617c6e70c52006441b91110a7646448d5800d0b3e46644e888051126216461751ab8dce18a40058b36a0d71b9c3148c631932340c277844513a240ac2c141bb8b5a111c88981ba842f077410b41bb8b5a03e46a680e501ee03c48d48019037601a4035897720d646ac42d885f0f4646b63fb889aa357225c00c506b803240ac13d862920d615fa0ddc5ad01f2039407b80f11a9a06ea5b8c7f7112506ee8d48019235620143f587f70376225c00c885910b62dc28d5c89b003106ee5d081bb172d) (ReplayFast.packedGroup 6 0x24f449c859504da276c4f08cfb1836287c7df899f852e077c0ee8de1210a2e5c4568f550719165600c8239131a24944568b2d0b2a267c555523d93ca379c1368291043648f410c4f6d8f022b446bd8f209c97186c725926924c63c5c08e850f12763db2931c61b1c9649a4306853d0a723ce44c09262a4d3166c2e088f10b09498e30785d50a163a62725c61b013a02445a18f171e72167c30685390ada3db22e3c61b023a3ce42e38f171c9532560ee8c9485a30b440ea803aa16b42d446d4e7d81fa0d9473e826d13b6278467d8c6d11260e0c14e4e7d836639f45818a0d112648ac18c820f063539f66268e7ca2d328844f18c4d04da39f673e878081fb0acc07e85191fad263611d91688b2b0064430850f001e3d546638a8314da2cbc585853324c61a244928595090209b44c689e1172e36a40ee926780e225f2931c6f50c8e2d6c459857d07c214e416886530ce200ea87dc31d1ea927361498291139a38aa814ca2b07113dae1498291071e273610d89cd145939f61098209042206c414d904b141627b2370ce7d0c1e14f429d870f001a1eac41280e0886b186c370843520511b86053861b1e7214f47b545bf8a1616fc32985390c1914c679c81a4886b029c30d8f170a1e15fc78b80a70c3610d436a8bf2886b14e478b811d0a1e186c2fc85d513020064114816d14ea05bc30180a70c0a1b84007816302721bd47d780a7086a0efc87d84eb14a6307449c853110222184932453189d6294c52b8c6d14a2306c449838d0fd60d0c932443587920b4c714843510ba498a21ac805086a21849314435a4ca2b1c58e8781200a1d342988daf1756229c15a8b41086a23f44ec8b1306ca0cfc51945319742331c18e8b170a6149965c18c1d127a3ef449c8daf11562e8466380ab165e06f4492848104d9498e402889315f62c1460e898524c336bc715525fa1761832248c11f0e9e12441da91c9249e1bac31081a51e2e05a40e08caf214632b4498828a8923047c3a781ad0346188478b81690382493c162925d08aa118465683df050212445f4525d97be402c2128330a4b70e8c0b781a2a4b31d143a78f2312c1495e22c8916a4ab1fb45d05253875249465fe81a2906b20d43d5524f900e31227f3c10f02363f9a926c3b5034d48ee1da81ac91b30b7c16d88d8a2df203c3d54e49885a0422703c64b0d6a1df2214c0e30272069218ac8071e050b4e57a83ad078a0efc1dc846b1c920c548b786a70dd642bc4948429249a1e9c2798c2b117631d4703923b17be101404c82d2a49b30ac45d81d3122510a636b846b044a10a42798c2b1176101463a87c110a1453e3a28eec88531e9c92689090852126c1018c2b000e453a926c82b122545be72491f083a725540e9469b8d46323a18ace4915ea11ac374869b034208c418a86a317ca25743ca431588d60c5234dc6e908d638943cd87990e5e1c9c5f2869b1d5222ec48b50ab8c3645ba724cc2b15ea0f141df924d0342029c72490aa8a5b42bc29650ab88d61ba43cd87990ec21c148558652a49b11ac92786e92499493e57a83c5077e11ac72486eb249b08cc925c4031815492644d8afb16062e0c62682730f06038c081874f1f13186c0d24e49900e226c57d8b03183a313449e8787114a3e2257ac46b185607a492484f707f20fec72486a70dd21bac57a8c88a493029c5fe81e9100e11ac61584f707f639243538c890dd13df66bd8f7ca48f018419c515586d6288c2dd512383864072866c8b5063a2c323bac775219916b648d85ac9fe30c441f18ff09037040c40d912304e5206e081881b07aa491c2758a5314ae2e0c7178bb118da09bc1b583690b7616dc44b823b046e20543dc852f1adf16645418f549037040c40d8a91176227944ec8afb227e0dac1b4889711360fa440a87b30f9235ba40dc1030b7616dc2758a5314aa295c5c18e2f1d0e31b489f836b06d2226c8a9881b060e0c4c3f7831122a9491e08183d109d6294c5288a57170638bc5d88cfb18da09bc1b585bb0b6e225c11b801f0cbe17742f08f21248b334c39e515380420fa43dc8ff09f6f2a240f44d5999322a42627c3ab176f0a345ec4681976e09cc4f08b83151a2b1c8a941eb8d02040c7db874f02b2271411b823903d60b746508c4f1c2a07a20f5cfb702061d3c0ac89c5047608e46ac81eb248a09cc4ed89e11836287c1c7886706f949163a78103176f196c32f8bb69f6f313c0f481030e9e05644e2823b04720b6c91b8d5914a6294452c8b8319f63134139829f0efe196c0f54c4f82061d3c0ac89c5046e08ec11c8863189e0b6c1c78a27145a2e0c5d889ef04e616ec14f865f1f6d313e43181590206313c67d8c1b1a8e0a7c7d3838f248217bc65082df0d1a327c40387fb1ae5313e50c8af906fa1fbc6b2468182b21d3c14f8cfb158a1e0a0f5c1590e9e040c7db838f10ce218c0f481eb056a38520f5ccc70f46377c0f5868102121dfc627917e9f6f040c5138a2d170638bc62682730efe1a041048fb6a48716242db4d59868649046ac8386a483162c43285eca47f096408682869d130ac42778e89062d48de21684eca36b0b744be4fdf94a62b1c27787871a9f10ac7ef494d9c5e30d20e9c8dd0f56237c470895b12ba46d45f28e09246e2f1c4238c7502061eb43e0894d03a632742758a5314ae29645c18e2f1762))) (q (ReplayFast.packedGroup 6 0x3c5c3c4c7650f1128de30d83bf035a3ce479e8122933f16fc30d8ea710e2026c51b83bf133d28de43882d301d61b0c00c89cd90b234da4cfc469171d25f6623889890e3216443845fb82de0e8c0d345f78136186c090872d034a17fc21a409b8c36026c2fd897d0d3e17da4bec5fb0ec91c9618f832105be0fa400f90568ddb2af43aa45fb803203ac42c809b011a1b0c69b808e813717ec04d859f00322b5439b8859167203aa2fdc09b0bf6186c34fc5c50f2d0c5682a8b04813701a42df861b01361bb45fe8315168e396a18ac0eb0032201c30d88590e4a1a9c360869f12961d1418a469f8a961a7c40f87ab0f7a3212376c6ed01d61b0c6bb80188e4b226457e8b0319ee31342b3877d0a461c163a2894a8ddb026c30d8f39086a1c944c08e9912961a4c3cc41bb83763eca04dc859003204e478b816302de003c04d8ad5103e44443d587ad003218164498fd9160917de0298059129516fe2fb85bf0b362164075861b00321814047805300b2201c750894b0d86453a302c5f70b7e166c328885901d6186c00c8f39242610d44c087050d86252c3c38f171596026c636910a8bef16fc2cd865101d6186c04c8737011a3c5c08892131a4e10d22dfc5bf0bee047478b81211e72166c327865110b203ac30d876b1296018c30288711f221bb416984d090e335fc00c46058c3628da2fbc5bf0bee18123c0c8b718e918163278e99023a3c5c30d87888bef17dc2df45f987520cd22fbc85901d604840718f23003221142facb3910062b822e3c871160516fe2cd865110b203ac30d8019086a26047c4816d0b7e1b0c12fc25f130116fe44b8595960a2c0c64c8c4d1ea213ac16944358baa207c3df87aa84bf305400c41d5883e0bfa075c25f0c3603ac29e8f3903aa18140d2429183b6086a0eac25f0a7a3ce429d853903aa03ac21a861b00d202a42b9856d0baa260453a881f22221eac3d687bd01fa0a4435c81b50a2e13442ca842b0892302a2cac8590442271c61f8b83159209b43c089cd1d2d145e2218fb308bf31041104291886a02a400c80eb10b20a4426884079afa3eca1acc805089230cc4494291886a097c29d853d1e72186c0ea856d222214e42ea8a7504522604054801901fa03ac40f87ab0f7a2d0c05c85730a460d6444587ab0f5a0a421acc8591d2e1d343a48ddf19060b740a98987145a0e3a1abc8191249097e0ea861b06ae3c5c12f86671d72199474f4357813a2b6212fc1d50c36252c12f8f1885a31fbc760425f83aa186c3b8894a83ab03ac30d859b0b3a17fc2cf85f7168615fc5e086670a1e1434584865281d710d430d8e4b01d607542ce859f04be0b445a186111782199c78441d583aa03ac30d860d0a7a14e479c85d50a1e143428586e10ca50b4629e8f390a7614e430d859b0b3a167c32987ab0a2e2d0c00687c10b0a19ac01d425f8b3e2d0c69841d581d6392c21a861b03aa1c142df84070af617d47cf861b01d6075438285bf086a392c2038585015215ec29d85c70bea444429c86530caa08a453a8b4301721d14168825f06ae0d643d587ad08be3e742248c51099d117e07e84db07be42b41f0842b08be314427786ad14a6294460e8cfb127a22cc58388c5190e077411d829a84bf0384246825e880f1c14348862f16b50b4600c8e4b086a186c07581d50e0a16fc3a285c70a4614e429d85f50452194c32a86650cde16145a180b905221e7c3d687fb056a1eac41280e1046a45a473e42918b0a2d0c05c806901fa0a4416886ad080e2d0459f89e51af6261c4bb864b047609b4104829a880f03f449e893905ca101c4598b07118a321c0ee8153047625f44f68298880f10fc15881b3062e281c5c18e2f04da0d941a1898c85cb0b746d48977123e192a168c781158e2b4460e8de7193224f479b8fb509d622cc5838c0b0e7e11ec22942919f3a20142248781192a2b2c5cb8c6d1eaa224a0eac0eb0c36184430785390b3616742cf8653168619945e040eb9c9610d430d8019027205b478b816f02d2027408e850f17e615fc49d86a70a4614ec30185f92062175453a82290cca18bc32986f505a20b940ea803b055e1f0407541d58a1e24ec5f986650ca61bd453a8229003215fc29186a7001e06bc0ea926307c21eb47b6923d168224f449c8291140609b411c8925165a2aac1eb8aa90fde01c4649429193b6278467d8c1b143e38ac7df8f551b52267c5cb829100e2259a172c00f0f3e203c42e83430f5638ac3e08a27145a306c01d8b831c5e313457c81af04da0d943c0889306222732168c00f05920754168803b101e1f043d542c987b20b24231921485a30b443c08f6d158e2b445c18c1d1af6280c49e829f11623782168c74d185613ac5298a511706307467d8c1b127a0b448928a030366267a168c939127a0b44458898c85a308e449e8939131a24940da88ad165a2aac1eb886105ca101c7b582ff085610bc1df833881d70064287800f05a20f847b6874d01d646d45828b41127a165449c51b593b248f4133836a81d739b407591b5127a2d0459f923d130e2f528dace6d01d646d414b899f03be07745138e2f220546d64f489ed170609b43308bd51bc201c48da52638a1e15fc29d87ab101e24ec5f986650ca61bd453a8229003218bc353800f035e00d40ea83d907c20fd417f83371eda1d3491e8b051682) (q (ReplayFast.packedGroup 6 0x26344958986932f335c2d8498d92c2253c42c8e091226321421586a70dae263462a84c4931b48c459c473591be23843298e0917c224a44a741d18e6a120c4c688dd11c22f841ef894f03a2249c3d587bf0f8219e44868404931b1cd42418987a462292c642410780161d143bb87710ed6194c45c8107103638244a98c850d4e2d6c60b923109071284241495392a62384088cbe1129d041e083876b0ee2194c45c846912ba244a083c00b0ee21dac32988b902221ddc1698745020e2d6c4acc95d037122860a9898705ba3d5a3e9c07102a6077416e89668c3706cc13944158866077c20a4531821226cc32592010b1e22820f3c43303be0b6c4cb41b9898a114c48b410780b2041a088ce09095a25644a741078112201c0818c910efe3e1c5638ad1159613f45c18bb11bce31b468c913f0b6e3cdc44a85670212204c3e987a281d71dc478c400b80161d1407581e70372044402c8531020d0c3604484491bae026e8c6831e8017002c08e8f170136186c186411183ce002c09081b9020e0064091811d1e2e044479c80eb100e026c30d82610e6e263435387430c22018c68b9248931b0064075810703ce201c60c800b0032041c30d80eb0136047478b8a1b088a10ac08882610e6e3ce430786110b36018c89b45ff8e8a1842130d2251f6506e60058121023a3c5c0888f390136186c1304163885632ca005c0eb0032079c08388070136186c005816302da344c0dc86c3003226343a285fe931b1a7c2918e3c837302646954163946e079c0b181070016003c0758439088610b456a898d157a477c89486b5063a3a3411c81b895ab002c0b181070886026421580190012001c30d8faf22f645e41ba83c902dd2af60f3898d0f0d28de0b18a1b81d600649138106939b150c352499f8a861fa22a2c8bb18e9058e0f380eb00b2006469d810680b31b0436182d28017079c075800b0d82006408388072156306402c400b801642ac3bb80588017079c00c800b1e2e03ac08388070136186c16986c301121e1c5658d190ace148c60c861080173c5c04d861b02c6002c4cf860f0c2201643d6859b0a8a194c32a898d108a00640f3810701d6201c30d8f510f0e1aa469591df063a2c3444d8afb160a307464c893d09de10e4459400b82c6002c0f38f1701d6186c3a2898d0f0a1b0c39b81a4931b041c00c8bf901d5058e00c81e7020e03ac403800d02c61d0e3a28c7100311a7e7fb87848bff1844291856719ee411a298c019100e305a02ccf170136186c0b1800d00b21842225c6bd036a08820f3cabd0136186c0f38f170eca396c3cb89810b8a1a4c4e641e78c36026c3b2869f0c1d041e30d8107077e079c3a181ff1e7a3ce20f3c1070c3604840ff410781d6186c00c810703ce3044088816316560ea42ff877683cf079c083809b01d6186c00c85d30bfe05b40d28f39022209863bb82610c21079e0f3810701d6186c0908531034a35148558169245211b42254531820e03ac9148bfc83cf13ac07585f50031041e3a180eb0c3600643b290b302c6200c6088ad50ba6079c090872d1a8a0694855879102d2003c353898d1436139c2988a5314aa295c4538e2f163e31b448288930fa2217408387a3068227ec4d0c2bf06c9041e00c885d10c23d543d189a113f6041c15f836a943710ac223917b143607045a3825b20fe402a4c6c43d115614c6273912116f1079e30d876502c630442e9874303ce14c23a1c61b02460ed459545318136186c0b68a370a61174e0b783a90355079e3b281631822186c56a801909d6295458f8c3f14a2306c67d8a53183a38bc57090b301d63efc42e88610ba604e478b800f161226340f38431087a2e3c3a1833f136636bc663474389d6294460d8cfb14a60e1c025829f0e861bec9324b8fa10a27fe4ff838683cf218442e84eb14a638bc7df8a55163e2f140f38d42931b30747de86af127249944c686f90539079e430885d09d6294c60e8fbd14aa2c7c5288cfb1c5e200c5bc8905178a22ac3d18cc713f60afc1b2833f1366334c0f38ead04761d0a584c6c7088e2f147aa8b9700e62b960ee821e8ba7186c04d85d303492b8600c861b216603ac4018893160a3264277844714612b563958796946f33d4691826180c609824e6d07915ca18224cfc09b0c36058c30786111c6a0032476c2d9066d21c63fc92548f131f9c19a41638136186c0b18fe28f033b54493892b0f560f7c2a188ec8bff13ac52b8a5918da31348948ecd0f0e1e0c35a87491bbe3b3c44d45f5900631ea2dfcecf1bbd146e091924c8137221404d41ff877e2caa027cc451c4101260278049071d026e04d851b1a8a17fc0ff80eb003205b42df88590c3606940718f3902221e240f980630bea1ddc69487ab0c0e1e023c4c16d0eee41320ffc09b0a3635140b685bf0c36348c0d28111209a17fc04d851b0c3605b40d28f391a4616fc42c80eb003207cc0ff89810f222f34303c803088e44522ffc51b02da026c30d81a50f12186c04d851b02da069479c85bf01d617fc36086c308d607cc89b45ff81d6006404d851b1a8a273451b45f7871e0e3416f90028a37267c075851b0d82006440188591a69146e04d88710bee28dc0758019133e200c42c861b157a42ac0d286070bfe10d44498f23160a146c7c78d3d0f82379c01d84490112387255ec61b023a) (ReplayFast.packedGroup 6 0x18422c847b085613bc5298a5714b230746368c4d08431e0c154c19921f2226c49c87ef0df209764928cc7165d06667cb889682ff0b4c61d889b21f2201c3f784eb174229645568c4d0f0e1e0c32c874d0d9502de0bf825d016e018416982a90332261c61d436f8fde217c44c42a9816e09740bf8061055222e445b88bb0a82194c494836f06eb09dc647436f8d4e1bac484880724b23bb442c89610ed60b3e4318bd88553244c13bc8dd03a509760bf80b703961d3c0bf8783158e30745e5916b127a229446e891283970ef43138d6a838f056414f417f82fe1ba41188233038e316c3389104838f1ba4119823102fe071c7128b7721661e64338875b0e8107261ec8202838f018405b82d3249e18da05bc0b70dd2484403087690f2a1e645f2863b0c6e2fd457d8c1d127a229470840b7a03a072405b8cff039608cc0e383ff07f6043c67081a3077a0ee40fcc8631afd072e05b8cff02fe072c5ef81f3001a043c0d181f90779072e857876f035e08946ed84d1046a44920e4c0b719fe05fc3bb81cb04622f7c6ed86a7035e08d40e481a503f2189a0e5c0b719fe40740f981f7001a043c0d181cb04ba16941b780e0839742bc32981cb046507260718b8d04d502de05b837504ed02de69f811b034605b40d682cf04ee26f4004806108421bac31682330462071c0e481f703ea3a8c154865307be24b405b8717104616a2210c863188e442a167c27702fe0ef469f8bcb22d62374489848507fa12e213bc11b137a09dc1de842117d20b3c80e4421801220c426b835c84ef00240fc81c72039095e139826d017a093a0fcc06103331bac4038a4a82ff10841dc817f038208cc3538c9d0dd105fe2108375023e05fc0d28421077a07e40cc8257135e0a1c0f98255226d095e8998257215e1bac609870b0e4218f456b82250501095e1198231038609dc0f981f703ea003432983df0e0e0d5407041f9a2661ba411881f9050e1a6c39441f98466070c0fc91b91a9a095a0ccc42107720e8c08f817f034a0ef40308199001618844038bf5160a2c0c6bd8c99189a13b42168439084610942488782884b0a2c0e18287046a44cc42381d31e46237421286a7215e305c38a8eae884b08c425081db0e8a0a6a211c783191244a424887490d4e1ad470482330462192c0e181fd1aa204220ccc86302b210920bfc42107460ef408f8139033233fc78b8863084605fc212c74f17fe225c3538b051efa08c20bfcf1719fe1ba4118805b02fe035c143871d0a8e1ca2211c3750843047c0d1842119fe3c5c169842300b608c435390150dd1108e210811f0346003421180d7038612bc1404421823e068c0e08bdf084a10846564425838245ec3b64423823e068c00680d9023e068c78b81ad22660184212811f08461e943de91111c22302c31e86ea884b047c41e842385aa2fa425a8cad118e3a02030c3b517fa11b4211833906760b1416382c3084a047c89981a319fe223402e8061001a08c489b82590dae19dc179916a8cef32b417f82870fca38244638912884b0ed45fe846d06760b0c162842519fe068c41a810f1ffd18ae31d8b9a884b2ff423683b508460ce4351864d0dc618ac21289170cee39fc8d3462b88da18ac19c46a397fa11b41da833906760b1416181d900c22f7a315c2f522d510963f2916a80c3018421282030d461b5c64745958b2a226a211c62b023e20bc087800d08da2ff41da8423248e20d65ef82310dc60762211c46d084518ae417862b08da2ff41da88350671261e4528c0a906b0b640d181391e2e218c68f482f88da2ff41da90168c5711b45fe83b50c56068c80b888c8c5711b41da8fe6859313ec35e81b51479074e423883483a320bc5a5871b1799041e4a7882110a1033e247882b091e074476888e1019e24a44958b5b1cc60f7a067c48f1da2238446f8111130e30ac26881d3099e203c41181d1020e18843078f17013a003c09c86090a7a148c005848f05a6040c4c683e111ba232473182c916b61bd4067862b0b6e166453f8a8507ae2aa40f182db24ce079a315ca91150e276420a87d31942440a067c6210c1e04e40058103046e0d0431580cf152216da315c00b02062634310860f02720d044c5823700063c5c00789ef070e18ac16d82b5175a48ac510874d13c6471429849ef846e000c5138a2d14562e0c4f781e7146d262e11b80030e760e345138a2d1706262c4f78a37a38a0ab42984987891e256c768473b85b640a40f3448f83a2041c005873b130e123c50dc8591afd27361fa89430cf1261e005810703a21cec4c387a703a5261e005810703a21cec3108f23091e237c470895503a6044440d88231f3d04467048110891f2584494848e8e7722ec45b88b91e46407440d893f094225844948b5a83a3002c0e8898703a21cec00592291036407423292348e771cec8f8499f89fa13ec87d498d89ba2f0c89f473b83a2002c3538987131a3274470849b12aa134439d894e931b1a9c64e800b03a2261c768473b8e760b4a4c3c8bb1856206c80e41d1820e074445d88b711723c8c49f896117b630ac80e8927125224ac27087ab0ca6107c4cf493f917222dc45d88df11ba23843298e090f56208c49f83df04b61c5a250cf2312c22f6c4938929125613843d58653084227320e8c1d10e6a261c25684a1205d261e08381d10e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351456d4eaf89a220242358eab8dd2147c29649dd8a0a27742674ea79556284489f8a03069d27762688149010e060c0c38b9116062ab456d4505810e13443b28ea7081a2e445818eab13ba021c2688ea7081a26a467b86e90d4e3d1427d8b470dea3a1c4048a9317222c0c4d38b8317ea471c2828f2a9d571e645fa86229d4f277404384d11b9a03ec0c78b9116062fd40f44ea390c63032750d1dd134d3a7e0028977172e268c3d18f5510be057274ccfe90b31171e2e385669d2f01ec01185689d13039481c4e81999a1df25aacb470da2095490749af83ee07cc4d7439583e60a8c1ca4129854e04a21f6cb831762307413985bb1f7a24f41f68b549cff08cc11881c303ea0f7a73ec6511e8d39d681988b2854b0a9464449af8e5226ba62ecc5d0f35360e0638d829cc719448264e5b960a225a152c80510062742094c2a50251049e4a48175024e26ba725c793046206bc0348e3d84e63c6c0c74dfd84aa070c39182848807052c0c4435b97be100c4a740e18b4a03841ad87168253070c6fe4035825200d45f44e35930218c43c84e25900a443270ec3431249382e1b4836501c63dba6fec28113122f7a6e4c2330b0a2fcc28581d89b1b44bc49e4d7d9e920c7a6bac9a7194a2e445d88acb160616dc3c1878723c61bdc6b5c6ab0d6e0c72340c7830d022b1c5658b831c5e3074636827306d60fa438f4d518b1216345c94d4d89b22e748854d459dc6136269fcc0315f534de0928f328be716142f9858082fb041436a823280a7014c0be46dd8dba1c9c3ca4c1f983e24f269ad1c3069d1b7e36f8f8c994320147c943858d8a1e1c5658c6d15a230c440280830892436c44c8385063d141607b913f04e614144d38e2f06d63a4415989b08a0b280c07b8273227e3b2c0c5915d010e01b44d8914319423a4453391551442141c547879d0f3e14142db4635a27e09bc139823b0c69349e30e879083970a1406981ca99f325844a7876b19f10d861b085ba9a3f07dc0fa81f31c122f846fc89ae9a2f22dc6054cf585be1fcc18f4c418b1616da61dc3b1174916a600c81b30b52040c015843b0d97485c27745a9987616a436583e1188233d461d8d13877a34264478d6899eb10ec3618c5499db0ef44478c20988307a47554c3b8492310467686cb1876006407c83e117923aac21d8d9099db33b40154c3b87c230ec6158ced8d9633b45e481370876373c8e0878c99db31040f44c3b96a6310461d4cd794b2313452b8ca500321ae435686c301b6052c709818d01ea03a40358c831bbe31ee3a3878298831b2c21d8137003213bc52b8a59194a31343c387830d721ab436180db1ba2384c3a3807700d603a45c940db9b1a036c1db4c3b8d962d4c21d813717923c3c6e8862296a70eec55846cb80c230ec62083bb087231ec3658cd716a6339e1f0901c96a7471c6e7808711863bdc5a94cd78d9604dc61d8c41077631ec21c8061003203e42778a57194a384c8de9219010e1032365cc3b18820eec8bf806118761b2c09b80191796295c652915d010e06346c98a59189a294c60e87870f061aa435a8ccd1bbd1b2e00c8061026e30ec300814b18820eec3658bca98f710e466b4c4389da310c2064c41987631ec21c8c4119af1a9c62a86e898f707a469f46cb887213bc5298a5714b230746528c4d16f21e0c3c38ab50e961b2c622c6591279310661d802b22d62f2c21c88dd190a22946024c3b87c23062619c3330676109c7054c1988da215e8b58bcb11ba323c813891286e311b48ed430d86a20dc45bd8332826f0f845ec413390120c32004c133001204da429c8570f4e214a2f8c7430ec9088e11185f0978718549014505829214125c6c4391d112de68e8917c88bb117489c4b4d9096114a595c05f23f5009604080248a9f19442a74b098f6a3b9a57ac3d91de52b8630a8d7495ab41043b24abd92562d32556c863221518ae1e1862a9497200c9184a3d8d2637f251bc0fb226928b607c906a81b7036c5e74a2b8e46403a4f7c72b223526f6041906e93571b0485f498b8c2e3b124c3c14b20c524b60a59080913b1b047ce4835830634223d9c7b31fe120c64c49048905f188479347158c42339a389c63713cd1b5e00390c28d37222c83245498c2e396a0b8c61f02e105861d481608973188467644958c5a3f6a1aacc011eb50c0606f871285f700d48a541cb892a39d205bc4fd100215a2030c69b077a12e403082d30d362a240e54061816e029c34d81cb077a0d540468061025e0c0480e83d905f622748b588dd0a8215243f443018d360ef409780b7013233fc1aa873700c20d4c6ca8301113a45ac6e287e512250c0618083fd19c11a6e05b869b03421b5c57a8d3e8dc71d143ca469b8d361b5e05b80a7249e0182351c6e90f311a6e1dc8af5025d108e1d18f7086ab02dc1aa83bd00c2029c235842b244d0d5603080b701321cdc22c846506aa043c6008546816f108c05b867789ae1162211c0b708d6108c33b81cb0e9e32da33bc4230b530ef425cc63b1ad1108e21186e9097218944d5454797d21f0416a44b9816e11ac2159113084601846b884b917ea18da25cc3a31ee237240d544858e8a32c2211c0b708b2108c24284d6894335f427644918c4234aa242c46b08b210ac49584ed14b2313442381d311ba49643c144258e9e32c2211c0b708d6) (q (ReplayFast.packedGroup 6 0x18c202cc52d1356034c268813105a625a44318897160a261457d81591746016435d86311bbe2ccc27a85f6974714b4268896902b226ac069813105a6218c44b8b05130a0e3419f88031a3a1bcc5818c4d15fa2c7c57d8ba30c622ccc80284f51e912cce0988aa5877e3b4a4b4c9ab09a204c43108b3312d218924d5c6d113562a945998c8899d721843ec8d1c9667134409882d3100a200c1df882e954b1b4409884d105a61a9c02c917093571b44268813105a6218c0ac874f112e2be46a385ef0a4626ac91049ef902e1bf46b646d19df23d74368872892d701643be496980b232223c5c7831ea21d3c310469d919e2412296c13112d1147e018802f24b913d627e909889e704c41d68f7488bb1adc3be422d9e9a3ce20fdca171665067e3168f7481a704c4279852d095a034c391923f0a3e1cdc142823304b608b2069c52d1e3a04c44b583c509a20b4c1df88050772226c5828c3109e60eb4069822b0f2601a439b842b045a02e423d8ba681a714b40698e09095a04c40fd8df9050214b409880d31c1207ec6fc86a10d3a25ac1e284d105a6067c1df880511362c0c62684c51856098c180845d01ae029c0d080591746252a069c4d112d614b425684f30a3e034c27a878a8a3f14b478e419f8a5a12b4279813112d61cbc28f8ef90f2a067c3b08aa48a5b13cc4b58c710a5a1c6c675452d826225ac63884f3078a134416983bf100a0eb41dc852d0dba1e6432989ef0c6e189433d810310c6359457d8b05176226147d38d5a98e304c41e284d105a60efc40283ad0772322435b86ab1ac6040c638898d1c4a226c3a48afb160a0c7451a864b170638bc5d8898514fe451c74885b70b323a341a1885d05b60e226b1d11d001514b6098896b078a134416983bf100a1d14638874509e604c44b583c509a20b4c1df8805075a0ee43b2852d0ec2056443186310c6e194c0818655112a2bec57c8e2f1a8e17b492085ef0b1242547bf44f3826225ac1e284d105a60efc40286a709e632247a744f38d4e04c44b583c509a20b4c1df880509e624a46448b4689e71a9c098896b078a0ee41df84d105a6132c2798d630dba2d1c36889ef0e36253c3de88510f52207c6f84d6389a204c464582d28be3060c5638ad115962ec46318c6d0316063c87c807908d6225c2f885b71136204c8e545f1959631b40c18ad118c6062c0c7889710b2021c0348139106a2b1c71786151a621834307853b222217c4189836a98df226c5828b0318c6317e626867f8cfe1862414c8290c1124563c191df0f0e43e444b874d1eaa454418e46f3868621741c646c99c5e2e0c139836b035e0abc202467f8316063c03c91168c3347843c187870e924082282c8051dc504c609884ce88d7050409d8b96854b2b2c111cc6d218d07f60c18aff1d6d04c6268813103fa060c75b8ca5159638e42688c2b098a08b4265813103d207f40c191e90446237c9258c5e8447060c8f48c8e83fb1344235867f099e07f425484d1026207a411182a508ce473407184cb1856358c0e1891521a2212437942a5828e201444d8b051606318c62684d923c2477c152878716f24082152c6190f05088e26881e903fa25ac1d9880518de04c43c384d1026207a48f081fd12d60ecc40286b71dc6051c5b68b790407477c6ef41fd826213440f481fd100a080c35b86ab11362c145818c63189a477c3258ddf0d92445c2828ec8840707f42688131191607a20fec4d1026207a4235820303fa1a9c73e86d48407134409881e919920a920fec4d1239a03ec233813103d211ac10182330462071432981fd0d3a1a847128683044539f64018c889c4b1d3c75142238c2a088c8c4857c956b167c2ea47218c2a0b84006817724bd1416282818a8d932014645889b0d6e2c146ef807918c63b22235c95f08d518663a7908715811416036861888d7194423584cb0d9111ae09884d103d211ac3538e7d0a0a1c8464591cd1c1e038c55a8bff10b2218c2cd876b0c2a17f42b585d4956b1d143a7859b0c2a17542b5850d1e4617f2282c13109a207a42358c8b1c4a1342235c65109a214142358ab51c4b473407d8b449b9b12b439189291d152ad6375808709a22ad45828d0d98c61034267446b88d619447b286c98d92134255ac46b09a207a45fa86eb191e2384364c6c918551eee2a28c2a8a0b1c8426881e90a0a3b5c3dd83cb099d1eee0958f5e8d93070c62f450589a2473407187211ebd04c62688131239a060c0718b4501f61cb47af4203930639da098c5050dce04c43b291ec826314143af84d1029204c41018e2503d114b67ae85018f321d845f2420388d61344296846b0a0a1b9c098850104663d9411884d10ca2193c10180070d91140623586e709a2028428086510c9e3434364d12d03b11406235852d09a104c628286e709a2147c09885010cff11ac29641318a0a1b9c28f875f09a225ac39784ad0f2a1d8432981c501a60a2c082837702622a62280c5050dce3be4461880509a205243af889b15f62c1457c8afd18c626146a38b1f031a062c8e88b7900d201b407d80e9000a2aa455a91d31b9a29ac508842b045a218c23d85010f42162c92085eb0ea614d2280c34d07160c146d488a70f762eac28088ff0cfe1b22760c50b0ba93abe39689e69a8b03ec88049dd810e43b40c7450593ba3abc26885050292) (ReplayFast.packedGroup 6 0x6407c83b708da30643748e111c96323c70081f3084d02be251814b010a06346528acb1a4a0edc2ca84b9015e0ccc19d805702491656231901c815f0edc25c83330676015c05784270052323c2ba8bcc89730b0c42b44a3876e0064251863f1ad1128e23684538dd215043948f98882b133c24c84330226016400581e901fa040c4c68415143a28847178a1f1d0e278c5478c4d15f62cf450189151de211244028daf174e224c03884a2882b126421981e90226002c02c84530972323408184150d0230543a486988973126421981131f7e016407e8453172e10cc0f480590eca2d3c224880519e23252229c1e9022610cc24c800b02060dac15a8f4b17422cc47aa87ef020626344498afb1706307463b8f12822710cc24c800b00b220bc1d683c5097229dc26885950226105620a8a21143e313459e91df0f0e1a64229441590c2217420a86d9167a2cfc6368c4d21f21e1c387c69917411056430885d0c92477c5688acb158a31b487c8cc717422c5c53688d30a6610543e987051d222bb2382c10101de2e5a36cc86110ba114c54186990f0e322456387fb1762331c5978b0b127a17dc459865d0b7616c407785988bef0f4c2fb46998d721ab418e445390ba3d5449e90f9115a1ed457d8b03176231342dd85b10f0603bc603411380b2225c57d8b05160638bc60e8c4d23be1e1c35386b90d5a377c18e894516322cc44c28c3100b210ac229847b0bee3a3416d8415071e044c0a9814d00fa320a2fbc2b1127238741b24595897229dc41783c5019e126228fc5870e0912e653b8433105e0f14402851f00b110ce1df80a90c4212e4219452d83624802213c4270fca0bfa25cc621097200c40ff451f8d8a322225cc00701520efc31084b90ba600cc252d07d0a7615fa24cc3b908b911e64128be888eb24744b0445d897218844b1811b168610ce78b81aa87ff14f410042d38fde1fec3d141a190c6101a0ced0a922b1044e46c811311a5036654d8b028133026471281e881a70efc06980a9033a036404c419d824218b40d640d983d2218c02c874f02b23b5c52384df158e2b445658c1d1af635746369241092e2dc444887eb198e3ef41568dde81a702640f488630e9e01643618bff03d102660f481a11da6068404c80d3013a2d0c08686371eee035c06c819d0172218c034815900b235c45828c31130a2e7c22e8ed6833b12a42a3828107fe2fa2069c09900b202cc0698631033a0b4c2548ed71e5a0d5420b871d08ea0f6c1fa91d685a701641698ed681a7026402c80b31e3e06a408f80d3024106860d08b051ae1068604c819b03420ee41df886300d2056402c8c31130a2e7c2198b4301723b1c22ec449100a2e9a219c0590166034c396879b0f2e39743ad866b0931034e02c82d31d8d02660ac8059013218ec318863710c6034c1df83b90112201c6b28b0515f22bf461889851a8e33dc4b584970866192c35e8f7888672e7c21f845d0866042222ec321056a117221fc43f08f1125e2c487510bd90b4e4038d6515fa33dc582898518620224431815908921b1c65080b71c55034e04c863b10c618dc318815900b2034c7698089100e359457e8cf71dae1b1c05b849681a7047c0d180d31da5098e23484f681a73b5c08f84a900b23cb41aa84170e3a11d41ed83f50502035c131409981320ee408f81ac81332a94763809905a6034c50742d39bf200f409080e300b21b1c40482d303d1125e02c8449160a30c44c2832108bb0acc71542d380b202240ac88632346359457d81319762356a04ccaa500b23b1c2248159035a0f14431880501321b1c0448d65160a2bf4618898519ee3f1c5498ca122e642141c640998132016406987970f3623c436c870f050e0a0c25281d681a71ca436686990f31026608c8fb10349016626881e901a6134409882d30a5a016404c845d10c613cc28f8103112e2bec57e8e2f176230747df836b09ba3d2c2db85bb1f7a24e46d7893d004616244558925165a27d45308aa91556125c1eb82bf0a0e0b743f688cd0fb5147e3188a3089e71d3c606445d82620eb404c805901a614b426882d308ba13cc44d8803033e18dc2338ac70f1513ce57d8b03189a119c3c5863088cf30745d88e2f0206119a22ec09901a614b402c84d102620b4c279810308ba200c44d8afb1c5e2ec460e846786d216dc6208939019a11fc2c4892503f707ec1a7445d82620eb47b884f30132016429680d309a20b4c05381ab02ce22340078031005e1174233925c88bb040c402889b15f638bc5d88c1d212a0da42db85bb188224e47de847f0b1236c204cc4cf0a3e14b402c81310016040c06984d105a6117404c8c710eca17dc5b58bf50dea2bec7178bb1183a13747df8f4b0b6e24e4492859915062cc204cc4d102620b4c22e851f100a02640d58f73035201a405380d50b2a2fd43b28afd1a7a252c67b8da48133257c04c45f78eca1b9c3cc409982623c5c04c8af51855147e268813105a6119c1df8bfd08ba07fc0d58f1702d2147a22ec6210c4a200c2ca4059826201641d68db280b3034c268813105a626ac4b4886302b2225c57d8af9160630746a38c4d00b218b431b874f08ba1df42f785ed1cf224f44538d8911ea33aa02cc9ab09a225a443188971606313457c8d4702b217dc02c896b8ea630da2fbc13109a21d442f6858912d6))) (q (ReplayFast.packedGroup 6 0xbe46e143158122080c1098083013a110c18a840795a21e0a18ad0f918c630c40c7915d080e03a46a1427b8426024404e90f901063b3413c87a30f062cd4568813d18c6458a0aec2130d86080c048803d013a43e404184430d721ab413d8a5314aa295c5d88e87194a0c54203818d22ba320c00289771bbe268c3d187491d9a057218ad0f9000203a40c789a91d0e101c18a85910b6d101e3f7831f0faa226218accc7147e377c52f86f7235509ee7d9820284f31fbc430889884033b343d1409d862a080a048c6a70d861884048819b0d86036c35386c3033609e44dc8621013a17ec6958203088613b46588a570e9231b4247409d8d86080c0cd86a70d8a09e42218621013a2d0c78b827b090a101c308860f1ce614e429d80df0b4a194c3d588bd0f5a08042d784ed1962295c3a48c6d12d116be1018443090a376a100cba90402106c48b44078d4e1b0c0cd827910b2101c101427b8d86027478b8b430406066c35382790c420e8c1a98fb314ae29646368c4d0f061d1413d8dc50c221f9c17e457b8406110c889848f91361fec4b4441d9176407213cc9b90c420ed40548baf0b06069c29d82791e2d066e35386c30406084c35c86ad091e038c0cd841d0c4215ec6fc881b02da16a45298ac715f63ecc3c188970a3e1d1442c80331222183a2d4cb831c5e2ec41378fd706d616ec2db87b90a0e1bfc7fa457b8d86107431086a70123024472b441d8d96084c0cd848f01c61c3c765419b8d4e1b0c109848f0af6066c365841c83371b0c353848f0c3e16a42c2819b10f116a636286a70d86080c109848f0d7215ec29e8df90b521dd430f80e309f22a3c1e18fb314a62e0c7178bb1183a09bc1b585b9127a0ad437f8a9b116515ee3ba861f0b0615ec4c488550f7e1eac2d788230c191dd6013861f22ee160c4c4861f178e20b443a8dab1222183228fc0a90b09123e109851f13ee242c4fb851f13de084c10186c30d721ab436286a701521dd421d8c47091e30e438f49ef8426080c362844313de123c485cecb01f61c3a28fc9f70426080c36186a70c3e009c485857b09f22b0c2218cb315222bb407d8f171962147c2d84aed8d86187c353857b09f216ec1094ac38c3e160c2bd84f901523b2c07d8d56921727dc20ec6c3004e14f4006853b0c3e084c10186a722ee10742d787ab1146169c48584431b820f0c552c8a518123b2a485ccb109de1d1452b860f194a04e40c68f16883b1a9c36287bd1816321421587ad0d4e1b1436191770406187c35c890b083a31a43df88a30b0a0cbc6588fdf08de30741f0893d127222cc37c8a9b8d322c32547c8a30f7e16ba50ec1011f5927de10a80690426080c36186a713ee14f450e80fb0b0213e4530c4ef146335642dd4a1d8d8627dc29e80690d4e18842c149f7842a01a410186c30d721ab435386cb0c4227dc01385830b0a3c5c006853b034e02e41e1807100fa25dc32586f516ce16bc3d584851ce527de361821500d2084c10186b90d5a1b14353877493df080c35c86c519623ecc5298a57183a31b438f82a987a60aa23bac6210b0a13e424784ef14a6295c5d88c1d18da16c449e89391136225c3d787c913dd1b2e10a821304061ae4356806b00ee1b2a387cca515961e0c5c88b03134e2ec444d85bb0b6e225c3d886f710261b863e4870e8d9703ec2778a5314ae29645d88ca5189a062c3c185b70ba3031c2e0c6f71725084e10186c30d8a1a9c00587750b8200a42e8825901ee084c10882150d95174636185c10a7a1dd400586150d4e038c566821300d21742109c2032046063c1098ea08ba317442c242598a7614e429e861514ea10d42ea850d0a16143c3d58653001a208412c86e10c061c5a014c00b1a62166c2cf859d00d221bc22190230051170610186c30c2a1a9c2bd85c10c2a15ec2868f230c2a160c034800b197a1832016c6150af600b456189491ffa17044a547758d861dd428591110b8203aa4d5cffd129503ae30a853b110a03ac30447758d861854353902b0af519e63b787748a5b299418e852d0a0d080e3628e9d04050cb648588df022102b607c832c8053002c29c853b0a7a15b453a86530f5602b43de80290cf1080e2688203099d22fe44b868190be216c5d042038d4e1b1434088bf23e237bc36182031c4a1052101c20322b2329c4d549f58fde46ba4d5d0f923be25a634c905a917f13443408def099e1b143538c8f181621a446e83b922b2051c4d28ca5172230ac60d8acb160622fc8ef90f90f561a644078f5521ea2e822f8c5f10f05257e29d8ae10c191a0636286a70d0224524a2c3392292160248ac3b3191e133c46ccc2b11ba0b0c61947e5884e245a340c681099d045608a859f14ea1752340c68109a11f6e36780e701e61e2e6c986d9990601ac0c646cf831e062c03b8d928d031a0436186c50d721ab43538c0b114a1b6421984c5215a1bd46ef8c090d9d080e35c86ad160a2c0c6318c4d0d9e080a36cce251bdd1b3e75b8ec92036039c4fb46818d8a1a9c8f844a39c262e445818d7085e71bdc82f41d59e1643943668728830305140c440af80de4242029c053003203ec706405784e6454c2dd4053829600641db80af01f2062c4d38b8304de08d46b4863f0946165400c83b71ad218fc3b484b906660cec02b8181084e014c64781d50d9e0bcc1008dda8947) (q (ReplayFast.packedGroup 6 0x237461946e18d4e1b141bd8699042a1b2c1018cd709dd085634c837b0032024410186c30d721ab435386e101f608542778d9114a601dc0358bb11aa216da10ac0190d4e08545528dc08dc302a444783c31ca11a661bd801901221b1436182030d721ab422186e1196213bc3a38a5314aa295c34c864b1c5e30747438ca516622c3450e893d20ba459444780ef187625dc2fb807105ba33ca370c37b0d86344c35386c504060dec1fb844301221b660418dd087ef0fdc8b546cf85de025c19c46cba2d623741bc8c8e8ce7216c44b45b9887610bc08445af9076365228dc8630719144e1768cac891f10bc276437b8406024435c86c509d6294c52b8a59183a31b4626871f127a066444d889718f622bc3704377839e063c0c58077027e2e5a191c7a310be225a109c00f0022063431680a919fe146a0e7c06b19f9027642f885b198d024635c86ad04260244387809d0a260c8c6ef837b06ee073c13dcc03134d073e36286c304260244387809d06f6225c44d87c90a260c8c35686b91bbe2bdc57581cf10d61e7c13d880c86f71ab435c83231bbe084c0488b051606318c626878320be47f407a80e9222e1b621bbcaf71136225c3e4881110d62e840e787af18110c8e2898aeb0426027438786c50d860c8c37c86fd123e1e0c5638acb176231b42d8889b112e1ec43e489f510190c8e04e8b8b0a26084c04e870f0d8a1b0c3c191df0dee0ddc52f8d3f15ee226c44b87c906f621ac4fa8323147d0dde109809d0d8602442898af70e1e1ae41bb8afb1136225c3e4837b10d627d4247437797620dda289c213013a1c3c04886c30d721ab4532831d0a26225c57d8b03176231343c186f70df20dde2db85b10b720dda289c6b90d5a0c74532870f0406315c3c191df0dee1be41bd85131082123e109809d0e1e1b1436185af0b722bec44d8323891e1ec419145b9976230742d887b5126516be109870f01221b1436186b90d5a15ec3ba8afb00d601dc5d886728a2709ec04e437b90ba21021bbc0f50a0d066e17881d2813b066c35386c5040602740e987a90f4a221446e8c8f190a439c20c88bb08de0f7c3c0849f1256251c67c43159e463b5204ec19b0d8614ec0e9827b013a1b0c2b8819b062a0e7c5ec83db0586391218ac70f0d8a1b0c28982a994a6295c60e8c6d1d9a16ba0e7c6cf01ea03a43c5409d84060244387819b0d4e1b0c10986b90d5a0274154839f039e01a410a806b0b0a13e41bb831510ba16e4658437783361b0c29d81d2862b1b2c44b41cf86ee066c04e82a9073e1b0c362853b0a72024438786a704261ae4356837b0eea1eb43d58315112e21640e78ca514ae144e2758202839f06342068139130e39543bb85a71ce621bc1628513039e00ea18acafb160a2c0c5d88c1d18c631340c6818f081a04f40a180f512ee192c3c183150df21ed4499841d096a38245eb47758af62bec5828b031762318c626818d031e04f40a180f512ee299c339c507062915ee766889b112e2184864437b81221c3c36182130d721ab407c818f2202269c5c88b8317622c0c1bd437783360ddc04e437b8b7616dc44b87b10a5a3d52154c6c3033614ec15443238b6229e4499409d813a1a9c361853b04061c3c362832310b2225c57d8b05183a326449e84ef114a15ea191c19b03a50276361853b033602740e94137824a035481b80ac813b080c04e874518f9027638786c30a761a9c04e858506460dec051886f0a72080c36286b90c1e39cc2d287ab0ca622f433984ef14a6295c60e8c6d127a066438f848f026d19ce3628d4e8af710ac605437b8d8621bc03480910e1e066c362813902e606344d38b91183a2c0c76685af03a50c8e0cd82a983a609ee38782030d8a1ae47d98a5314ae296460e8c6d189a1c7c1548782813b0c8c361853b0f7e1eac40785390406024404e82130d721ab4412881f10460dec13d800d02e6416213dc4f90a26194c37a90531f6603a45298a9f04f50dee048820308861c3c36191c10af6121437a860f0ca6144c4a443238d8615b43538bbb0d8615b429d809d0d8a0c8c83e833b06f3118c5ec43238d8614ec3df87ab10462094407819b03a613e404e82130d8a1a9c162837906f60034290866d0ce619d4605842b06461dd40b98dc48eeb027400682130406024438787751292035c27682891962295c07c85b9194a47fa3bac4850c1d1c3e361819b01b509ee5d885b0813b066c36180db0d8614f401e809103361a9c36282130d721ab404e80970b0213e417c827b1d9a1b2e57d8b031762313418ac3150f050be61cf817705de0ce419a8b7b058e0d444418dc484f70be435386c30d8a027429e80970b0213e4048803d0336084c35c86ad0b7209ea2e0cb7b0b5909ee27c803d000e0c545488c9904f516e604886c50d86084c35c86ad062a2ec45468b3d15f616be49e848f912e226c43087af21910c562dd85b101ea03a42e042f98d4e1b0c362809d0a7a025c2c084f90406024401e80070336084c35c86ad0f062b1c5688acb1762307464c8c6d05f209ec44b889b0b7616c443080f501d22e5c4bb8ba10c961ebc8ea427b82ba127c5a685ac82bb0574336827a85f30e7c1778cb7067109ee423852082bb2f5c42388b90a41027636286c3007a027429e819b02ba09ec18a880f112e216440882f90f56211c5c5878285f3) (ReplayFast.packedGroup 6 0x22ec73241b989a2033c42c88630592060c04d876503721b9446f88ae83731344067885910c60b240c1809b119201640418147030a26a458f8e87187e11244028dd7064206e435388f11f6a088448186f5036a1edc86641b990c618743b28859115e14e48e784f11e7d026e02c8083028e06144d48cf71d0e30fc431876510ba21644b08927125230ac04d81b9100a1f7430e88af0a722d8a0dcc8bb03711f760418147030a26a467b8c3f0d8e11246eb8f83016e32548c6409b90ba218c3538bcd11e211244028dd7016e325404d42c98eca002c31287990f2e0b245f28a3d0d2a249c4b042c98cca002c02c84150e821944384870705ae2584307860911ba1f72067c4d100b2218c1018957019e34ec20a40cf92ae016410188630592322c06742c990c6255c005805904061344430885d0932201c04489a30efe44a43a4899f1f0e265c2b480ff01da29ec68c8c070b3230c4164866114fe42f43db922d1551268e044880710c221744318ad1159635ec6188d19042202dc2b390bd1eaa000c0a68a6d055a14da4abc059040613448ac8ca51596020c0a3818310ba32a487b87490e9a0c744fa910092a3225c4a8895709a1262602c820312d3020c655495780b2020c0a38059040632aa4a8c86317ea29da13ccf5510ba11ac09e81431d3d080687c82790401244664d8b051682066413c90f91742242e66088bd8316063c09e8143240d22be5f28d26910306cc21d8dbb043521d63a985ec90d7040c5c18e2f183a09cc137836b127224f438086611f1a2fdc6124825929a1372406c76317ca31723f4c3890bc20e1a3efc389070e1ed643381571a851ea674682ab0156163471840c988fa032415547a580020acc5ca82aa8f1745dc72146c5803203ec32d86db1982062c0c7803f18ae1e1c362841b127a00541878b3d23322a342ae85ba8d8b1a9c21588a511f2302a11fc23f0cb6092233ace830675196e0488c9c847f016411f8c9d00b211141db842b0d4e1b04664833b06720b14163916b0fce16042908675046508fe21580590eea2b443c386a7084e1e0c33e8b4107ce1b1423d84eb14a6295c5c18ca522ba08fc32d874f081a021c06d465b8cfa1a9c73f8069031a052c6c98abf199a1d5a11fc05901f209cc1b6826f1c06196c01f823e8d8b0164215877515a21e1c3538427085a0f9c66086c4884f0edc25c86c3191e0ccc04984268eeb326c02c46c5936611348ae8d9316f11b0e1db84b906751ae6852822507291ab6867870f0cf3062c0c7813d015d18ae1cf8f4d20310f9e8038c3907cd16a63a7862710f114fe44692528a371e5485b87288a333c6c41a45118a3209ca245cbfd0c55121604981f3046111be00b9198883703ec6c6836a883314a42b2432d8dd2316a012c10100490bde5c18bb104de16cc37f824e859b187c01382cc842b04e40c5816e842301fc8a641a19a8e462a0aec0bf0a35024617b820302ba085404886c30d8a1a9c0d082110659105e0a58b211ac90cb68448c851176328c0a4814b0cf222045ed4211842a1ae4356832d0c960bdc101815d012201dc03589770422325c4394211827e13b452b8ca5031603a45b641a18d8a237435c86ad065a192c10a82f70406057404884170e8a1d3c10881a12046074a0d0c6c5012208540ae81a1065a1ae4356864b082e1d143a7821111ba24fc0e9890b18e9084647088df19ca1a9c108808300ee01ac2e08977125604fc20c893f0221106623d80e50316269c5c18256882f1b1446e86b90d5a0cb4325815d042a02443c18ad118c6073c20b807712ee21cc0e944178f062b4463188dd166a063c09f897701e6074a196c0910e8e0bdc658820285ef085410186c30d721ab436286a7085616b48748c8f08f6237c2dc86530dea192a0d0c2150d8a1a9c0d08c85117602447db901c834308543628ddc82bb085436282f711ba2f1c36282f711c2237c0d0820302ba085404886b90d5a218c24288bb11720f7c329847b0dea192c2dc84a085ef1a9c36282150d8642240d0820302ba02446478c8511760cb420c842b02ba024410186c30d4e105c17b846f0152160a196c88f065a2e2220cc523085610644b0881f1771106643187450cf205642768d550bdd0cb620b846e85ef223c171c8630941068636282150d861a9c494892b124e16b40d090c12112321432987ab117614fc1ef84190836255c3f441a18d4e1b1410a892b0d86249c2e0892902ba024446e88df0f56194c28881a1111e0b8a0aec6c5042a1b0c353815d125224ac49385ad065a0bdc64288dd11be23843d5865307be14444e6432d91022544844415d8d4e1b14101821502ba1b0c1bd8bd909b6210445d85451236206c1968c84890b057410186c5042a1b0c35c86ad18ea044408185a91fbd057636282150d4e057413bcbd9117609dc642415d8d8a1b0c10a8bcb0d4e1dd40d080a9076a170424f848b02ba16042428339191e0194213448b876a046c162848b17d1121621582150d4e1b145e581a10b8224ac10181d311ba1f7c24289608f13001c162878920f9068604881a104051dd610a8b6c84cb18b405483a90a3e2fcc0d3850d1e720bbc13246e18242069234cc3df16f6456a1bdc88f07622c9a10ac6c306f61a6410a83b70dc23422387c0f522bd1b8634c837b042a0edc36286a70d961b842158c8f0972)))) (q (q (ReplayFast.packedGroup 6 0x27c11243518032196c34185ce83af024460a403582560d441438281006a1ccc0eb468d8296218c49a4225850e1a2c22a921c831311b43748484824f1cb40c48127168e2d5411282551c4d1a2e143828b04a63fb232fc45508c20f7a30bc4612039173e00d846d0b9e094412a809f215e46e22e7c12b21b917160488c548b27217443087a28a8724f449c86fd147514de8e480188a13218c88a44d98e5a262a254d20b0515104645d8bd88693051c65d43478e5a0a1c12a8bcd1f310bae2a2901c818b448c1458285159a095412981f3215e2dfa05dc0c501760da2111c0c1019a0da2103c6e91f31062630b876680370064927801a81cb04ac072845904a64372072c12b22464384816401b8032201c0c4800b099e006c57e8d64803703940c4801b0b8a002c39586310f2e134402c879b0d220b5c5b68833108a1eac26786c70112006440380991926056443191a319221f1c32a8449187e3a1c67b8b1f1f820c847ac82b50a12297c5318b111616236c70c418989a2016407284490d8e022400c8807099e32548ac8c93134a26a460d8c3f1d0e33dc11083211ed23a5c1f48ea50cbe142452f8a65118a1cfc7aa834681cb006c3dd401d8a4e331a00dc05901120064403801d05d61b1c224801b0016226c4318afb160a2bf471b8c3119ee2c7c2e68cf51eb228bc802890700462c247fc8fef123e164c52f881d06921cfa00dc01905d6007402c801b22b213645c88b0312a1006e02c82eb08921b1c00c801d0112201c00d895108222c1457e8c63186233dc58f8cf519421f747b485671756241484f85090d16297c52e88c5031214da00dc05905d611243638019003a0224403809b044639ac6a688991c6e272c59180e50036050c57e8221043e241c4bb8cf7040e299c7fc44118b8a016417584490d8e006400e8089100e1cb409584a912a20a2c5828afd035e379c6188cf7163e08742e687dd0642159c8028bab0d1a07c474b901085d7171491985c50032007402c8089100e105c8ca401d8b8a01640448019100e10443638449003a002c2a190c7160a2bf46188cf7163e328418f8f590f9e45cc5d58905213e0bac2844543875a002c3188059024606b40d480b31b32150c2ea883716ca1944327870d05ae38d200ec059082211243638019099a1714044880709b2007486391f7160a2bf40798c631bce30c458f8ec9044210fc84f89b7037d136600c818323ed007600c805908921b1c04488070e5a04ac254828b035e08844e58ca51a32063c26c8c53003a3da2208c5c5246617142668019100e226c5828c63233e4652175c41114be27f4175418981ce04fc0c4401d827600722e6c2db11cd171602c82031a760062200c4010f86231a2a1c4cf13461c044c0872d0e561d842e785c50b9a1c640c180190cf642cc4438b470a8613bc69c842b1dca08c4350857d107b200c6244543830619ec5298a57170638bc60e8ca5227e31dc1378273127a08dc661883d002644440c28d030a864762443c183088e13bc5298a57170632948ff86428e03133c4d1872b0b8a17344c0869b0e02444444389729347133c2e6801902c24724859499f8446295a380c72b13021c6439680f7003219ec4cf89a30e0213bc22390b28e0303dc5298a5717063074652826f04e624e443981cf031e37b438091b293472d1c0fb8e4b08c236524cfc0f720a62d1c0fb8e4b085613bc6c88a5314ae01a40368079170638bc60e8ca518da361484a819910e63a7c44b4957888e32fa41ec369127224f440c866123420d3a321c26f04e631dc7dc44358c2a221421a456d8dd618543d3850d156a2cda050c61501420414390859f0ada17521ecc8dd11be152a09bc06100b211b44cf80690126027c4e88841026e268c755413791160e7c1a988411b8a0bc40348bd905860f644ab87ab109220f4321813717d20db4656495785860e7c4ab89a38306372a4cfcbd905860f6c1cf8e4092af04942578478925724ac2d6c4590b590a3e277827307ca366a135c6fb0555095e60f8896808f32ac12b8047193a016212bcc3f20f5011e10c8047052a09ac5c2877e808f08640238221081638f407880e5155200144e98787137e2b1c0f88b83183a19241368c6b04ad09ae0c1828f04d50f8e0d983e30441240e51c865f19951f7616e8071063d1ede14e829703c21d52099c927115e25846b388ef0dc9026e431885900b2134406787650592020c0c18147030a269c5d8809b026616dc2dd858709f21edc30e86e50c1e182429e8e9b02f51ede268885910c6033c164818300b2020c0a38185134e2e0c4d48c3f19ee026c099913f176216ec2db89a510c221744038dad09fe1e8c7aa81b90aa213c67da8f37021106e63e9856712ee1ac42c78ae88267218c8ca409b8136016442c886309a2033c16480830306051c0c289a91d0e30fc4d28cfb134e2e0c430885d089220144b88dd7063e0c8416e8c770dda3f2c15b409b80b2216443184d1019e0b240418183028e06144d48cf71d0e30fc3b2809b0e56185c3c88133162a23c436689290b3625846b386090a7623ba099c6a710c6185c041876510ba216440385690ace148c3048f3f0b3e166c0bd8bcd007a112475281328137134442c8863019e0b240c1876500b2217404d81b9100e1f7447088df093613c432988b912aa3992278c9291856) (q (ReplayFast.packedGroup 6 0x1d7a009c4cf1082006c009800b0c5a00d41658ad119323ecc27783a902c210ac3678f38806b006401a80130016210413285450e9e1e0c6068acb10b631b40bf42658036029c375862d1fa6099201ac01b002618b409183a31f9d004e4208013006a060c170c091041f413c3c340c3841e13ba01ac0130032210406182cb15a2318c01a84090a8900d600988410122030c774808300d20e7c41d8699093a123401a40c38026024442080c31f66110c0418a5514ae296461f8ca51571030e06180130036222c17087450bfa14e453a802917850b86009809118b1030e00980911082006c061808311162b046548139003618544af911081870de400d861510923c8c88880c30a760b8443740a1936a20d2009c84115120064420801b0c2a1444050818311161514567801300d234c40e485f10e8a1d34307903d134e08520e4c01b0c2a1bac2368e710462372429c853d03910286445801b0142170e2e18acc8143006c375870d0a72096453a80a11a611c3600d861523221c82371c01b0c2a274469882591ce11446445801b0c2a1bac41b9111166e14ec17044f78ed21e42204c09110e6073c1918b9719121e1c5638acb183a31b449e88970f5e1a02191c07701e6063a009c013002a1442174d0f90ce60c8a16cc6eb13a2260c6ca40d38036125205ec083008f46fc0c640298b362d6c014401b8e1a02f4023801b00321024005871902b2034c43186e3112e2bec5828afd1c5e379c4c28cf71f7e2e7c40180590d8e0d1c43180d302b20efc2628c2b1a3a116c1f082d909ee37dc0348f7b1b6a10dc17446e388120064023800b0e32218c27992328c9f059c0d54557972e1a02204c70d017a01640238019010a1c640a3840d134e26945c88b831c5e351c58187330e56359443187f90fda25ac20481831f8625fa204c70d0032011c05e8059010a1c6420689a51836051c399872b10c62e445818d650c9e26a461f8d470e5a155c5cf805918561bcc1c783e11d9e26cc0ef8409043d155e35385570dc617ba399c80320e51cae8ca864f8c9e1c6605e84ce8e1b02f400d8b448d4347dc02c464f808e02f402c8085081a329456582030f0d17d61d98ed28adf194432782d70eb1136609c9072817b006441e80bd09b248ca2afc2391249136605e800b1512011a165c74f01221e120aec46b031503c60428cb881cf11844cd40bd89d600642fa80470596051c00c80bd09d632ec5288a5701ce306c636889b0de621c205ec0bd008e0b2c0a3801901e22fbc2758cbb14a201bc03d8c1b02ba042a05ec0470596051c05e8085197502f602382cb028e006400d80f117de13ac65d84d914a201bc03d8cfb1836042c05f80bd071a0e1c72c829710c21d342078a008a8b15145ec454981223cba165c0470a9202142af82cb2329152616586e90a92330402381490dd2006c2368835031a1cb40348795226636da2a4c2cb0a91039e03d80af08d6039c701455f829232ea165c019008e006c35082cb010a02447748c890ff2157c6bf88150e1a03cc38c83d3087615bc277822114a60fa4522456f938e30fc7178a5506ca123c3d984ee8abf1fb43fc8af318290b2e00c80470d42311c44d88970ff20b2c340856f0abe02bc0738f2e85970064350801b008e311c44d87ed0ff2225c57988150e1a03cc165806917b20f8438cc4eb1976294c2358e2f13f22682165c6a10032006c623889b112e1fe43f68af3102a203c23682cb072613ac19b8a53055e2912386c94d06d10b2e236833906760bc43d582cb17b107ee40c81fa8d43006c472422f8d4e08ba346c46d026e05cc31546799f7a192a023c04709a110a65cf842909b918c6021838e808f006441e8046868f01cc7c040c581221e1a023c019018a011c125c1f9001508b61da8fd503450316023801b0752031431888eb09c6023c79c40c58cb6006c02383a91a5e11b411640478032011c401889b04960164062801b0cf1011e00c868d049601640428047068d1a3612584cc8cf32c146318ded01ee13222d7cecd1d9d092e062884101e300641258ca518da03c413fc89b1d9a21c2078d0cf1d1219e2061d0fd0d41011e00c80c3008e01641018e7c808f006407880c300b2080c06282eb010a1e1c0238cab158e2b2c0d88143027a30746368b97033216ba078c4cd0187006441e82eb0032031434180c309d6294c52b8a59183a32946368c4d0332433c3c3827f031a063c09e80f1172e16be438889a8187031400c801b0b5e2b3c07b806f0186157c3c38ac715962e0c60e8c6d08bf09cc147cc6115bd030e07b8acf1912226c57d8b051706318c64c826f0316030c147427f8abe226a072c6fd1271031626880c501ca210422f8018818b031442080e50036300400c8c81195a0f34396868c81cb196c00c8683018a006c420801901ca0f34236827f0d1b40740e1868d1bb11c060718dca8d430e7c19c427f94ea09fc680468d812641dc04f45cf8296218c61e412783e6024c84b40c580320314420812708bf02144ab83478d1a4652093c019068e21041e680c50e5a006c0938225204a052c43180e30126225c57d8b051c5e261464c836b055e0d461c784e705b210ac19840c580321a0c32d801b08da031453a91231a010d1e00d812b06a21cb414581af044a02141a386c7088e117c277434782560d1a112c28704a2) (ReplayFast.packedGroup 6 0x3d0400c884100b20f3400d89d102461a9c6bb87770a22006c30a8e3b129200c6018907c82471ddc288801b0c2a0064420805900220f344e882cb10fe048a165c029003618544e88e3b17e62522152c01b13a22b34114c1f3212d04ae0959008808b210400c804510c630540228841025700644318059002604ac47d84a08257006402c8c471ac90116420801100362744009861500521ddc02280f70142045c42c8f230a1a24ec714825e82473a1454b907c822f004407b801b0c2a006400985fd130e14e40c580bf95a608a2050c7770036185421a85d501d63a4c50440458eee00a400d8615008a10d47918b2514e9011600d86150bfa183c29c894914ea464a01ac01b07521252008c019002600440718123008a20147d08013008a01642228019100a4454009804500320044091880501c600d405085e51859028602282a50f0501160088123025600d4022874f0141011600c80110246038c01a84a3022e006c04b82ef073e37546ca40118022011405f80588427296c58241d7900a042e22291148023006450d8010808b4614008c035008a1d3c00c8013021601641018c23002106ee79b84a48023042c00883b9003618b405481ac821700d4022874f002643bc01a80190026042c40284450a120044211410b8022006c31680a7247501160088537008a004401a80190026042c402884110c606ea085c01b0c5a37aa022c01b002218b417580a715b243c2008c0350032004c00d8045158205240088805074a312402c40118036011456081d70032004c01a82cb159635745688c63012231641d981490a920e7441a81cf0022042c06085ed10c643f4260845b0925075e022801b1582016462c801b13a20bac00986a71bf6172c2c041a18ce61fac3fb87a2808b00d400c8013008a20144208863029635945948b0501061152022c045108202fe01a801910c6075a022c0350032151443180bf008a396a05fc019006a218c0d08e5b003200d40a588630036318c4c28e13031a084c05f40458032218c02c801300363264809814b18c626147098045031902fe06086312331011600880452332022c05f8991071627f468845458036274488882f11cde3652211c01b0c5a108a29bc3b901a50256431814b0129068600c803510c6052c0d085ea89b310f427744a59bae236a175c01300320bac1b9d0c7160631340628372891b431c5828455993234e402c42a580260a9400c4373802614dc02c42eba2221f9c01a801905d602443c38acb18da35c40098c73099d0bae00d8035003227447378373085601641718bd880b711546564035a10e004c00c8035100a002c00d848d0b360bac02d86d5010612943bb84d90b79129601a80130036016c00586a7003220145608c1680b71234175859f0b3616740098019006a2014005801b0c2a016c2be8069020a02448398c17027217fa02dc01b0c2a142c287850d0ca600343d5877111d2184402d86a4891b004c00c8035100a006c3a1903085d7006c81540358036185401a80e3022e025c29e842101d62b9c79140eb803614f404b800b0c2a004c2fe860d0e8a1ddc3b5877102ee3adc3298ca520ea2b8a01ad087003603ac01a859f05d600a201ac01b0c2a40c43b58771182600d2210c01b0c2a38fa17ac697001a1eac17a806681d7006c888853b0c2a00b475c80ea85d721bc81582598036185400985fd0cce1dc4378424b8ed61dc453a80359d82194a016c01b0c2a16742cf886f178100a600d86152175004e00d875f005a002c00980290032218c02c8203182900b601487bb0032004c0148059040600b40a38c1510b2218c4c4801b0c2a0064009802900b2080c01a824b05d62d6c2cd876b0c1214f4566825885d7006c30a802908d2004c01a801900b2080c125802d028e487c54b806910de2b34654859f0e8a0964304424b8f0e30545638861170638bc60e8772806b004c0148059040600b40a38969168900b626880298032004c1258013003600a401680350ebe09963a7809105963ba46288ad1041635ec0e34035805a00a401a8201998220d201ac02d005200d40098e25003100d600d86291d5d00b601a865b0059036628e84ea812b359406c85ea805b0bac01480130032218c60687470e96006c2758c9d14a62acc60e8c448053465432d802d0032004c014814709d62fbc65d86db14ae038c0798c6d012a080403689768393060c5f740958052006c4e881c90dc500b600d861504ca44443b587710a763aea014c01b0c2a42cc1758421012a00a400c8013005a29d407b8910884300a4204848c812b00a404a84098886171204ac2eb081200a400c8013012a038c64d882515a22c145a08420812b006c30a80950eee0bac00c856d1e46213c2ce8e9323f110263bb82658036444429d888515c240c2014c01b0c2a004c00c8265005a00a453a84a5079a102407b82e0894b1ddc288911080531ddc288801b04ca006430a801322220f3420480911aee006c30a82650eee14448888409002617f40148e3b1d262524287886f23d61292014c01b0051144600d853b110a17f224ec0a917c5123600d86eb091900b600d86d30a7200b2246c01b222214ec0164095803605d404a853d1a622b8c4d544098036004c37589d108da0dc45f983391cf61f92132c01b012e2ada0bfc4691229004e00980358036))) (q (ReplayFast.packedGroup 6 0x7f406b8be108ae07645a48841029607c465141fd84a609545bd8bcd03b107c608a812b085607645e682550aea035c1fd901c83b31cbc3ca90b9181504ae08a812b0c461e34075880c833f111c64b41938e5e1e5a095c8410256438c420814b022a060c397900d0449060e0428d0a82572f2c08ac00b1082045402986230f1a3c3c07d86db02563b2c4d38b831c5e2ec41378f4b0b6e1bfc36f41318dd24862095cb49243104560058841022a03ec075812b0c46471c63492191eba21ac5a38707134e261c0c5412b801603ac07d8841025621ac4d38e128257002c07580fb108204b4034806f00f6004c2159211243a1ca489182828027139c5298a551c5e30740958b1f0c921abc3f187f1002504b600580fb0806269c4d48ca51c5e307467b8a5709ba3d2c1b5901319ce042439f89f31b5e0afc3d184ff0fe2149c2b2412b8262002a08ac841022a04a6706878c8247002c27e84fb1ad904860fa8cad135d04766918d07013e487456b4115801603e408a83b70c2e047404f80b504a21d743988ddb203a12bc094411d8672484420f8729195a089208ac1151081045e23c8bec822b111c0428dd10f1903de1d3882681e72e8451f89c3160e07c41e884131c3103ae70d800a81af1cbc14340d398ba1d8c39440d184460d3a05fc00b01f6028e0428dca814302146c8409780160214765404580161b1c27e8bc51b3a367a01dccb3152100d6038807d172d00be5a1864e80371fac6a14019847208dc69a401391962412005c01b0ebe00640058373002500b60488c88802306bc28b400b806a0064008800b0e9e00b4431802f00b2080c5ff402f801607e400c402d806a0044005874f005a133c8778012805b00441d4801b033d004601a80110e9e04ac01740299abe17b2008c029006a011404881fd0036185400880bf0b3e00b4437803b014215fa01dc01b0b3e21bc016850d0ad63c8c12c40118122006c00c8c1510b2028c01a8011012e006c30a8019007617f430785390a7a29d40bd85d501ae142c2868653109e208438b404580b2011464e40bf817e038c5668d7901d5011601a8029008a016205fc03b108a1444716404580261adc355801909d6295c52c8c6d189a479a014c035005201143a7812a808b00d40098029012201140c180bf23ea111c27790ef14a6295c3a68749170632947e191fd1bbd02fe00c8013182a322486c87eb0fee204457940459116006c02280a38b3e00b443782590ad60286091853d15990116445801b008a00ec04bc0e301d62b32014c03500521d3c017c783006a05243a7801100362b446318873031606340799209233100a602c8011006a004c04b8183014200a40688215025a32940178a57159613bc71c8d8a8053222c014801b0c2a2744307876b0ee243aa050c029111603ac00d861513a200d400c80130142183c2fe82150a7202fc59540a1803618543b587710daa194c851850b0ce2175204bc0290036222c02285c3007501165e185fd0a7229d201dc01b0c2a092a01ac045002600ec04b8447001600641718034812f0efc0694035806a00ee0228011012e03dc05180a1008a025c01d80910eee14442e4801101ee006400981150272062c56991b6822b006c30a80191aee38ea051c011012e03dc0228013022a00ec00d86150b921a6a01dc011012e03dc022811d007602860958e130e961d1c6528193159643da01dc11d0022025c07b80450026006c30a80a30eee028408b903f1e4601a4286803b0b09028e00d80a2823b004404b80f7008a004c08e811582561d2c3a384cd088e408c277807700d6294c52b8b83194a3f0c4398b928147167c016886f0077006c30a80450026048401d893b0c5d025e00c8011008a004c00d80a301c62b3401e8841012e04ac4318e130b9e1d2c3a389a517221fac3fb8c1b16063b345d08d73150604546c18596812f006c04b86150a7a05d42108e4d1295064e00c80110026377c8f28b9d0fb504ae00c80110122004c26f8c1717fe2b443f587f710b6318c5d0832310e6073c5cb40a38146011400c80110122004c64487870fee2b445658c6318da0c8c43981cf0aae225a08ac14b0032218c0088013012a17ac3f587f7153a351c6318af9064621cc0e78ecd1a85038617782f10a99028e00d861501c204ac051886f0aee25242cf85d7022904ae02281210247006c30a893b14ea00ea090c01b0c2a0114009850b0a1e14342b58ffd0de22524694860b05e900ee00d86150baa16742cf803a81c3047400d8615002200b407080a310de25242eb8a75022a10d456e40e18036185454b8bf30b0a160c00689490a1614e41288ffd14ea0384329411d808a006c08e859d0b3e00b4090886f0075048600d850b0a1a15ac7fe88830bf900ee00d8615002624ec2bf86f10a7614f433587ab001a1f0401d411d8036185434d404580b2006c4e880450c5a2e04090812301c6047479c819303e604ac36a876f0dae3fcc11a865f17be13ac0d78242825707cc00d89d1090a08ac23088f303b1048e4208019008a002c431801b0c5a274487881a50a1e04e4091812b1276097a095c01b0a1e006400588630c5a17542c3889715f241c42bf41238036143c316889d0025048600d80450c5a2e044e881210dc243c428781c100760cac1538bde808b210402280e3025600a40088045054a) (q (ReplayFast.packedGroup 6 0x445407c801b0b9e17fc30a8445100a440403c806d0a0a062c10987a10f3a1f543e88e9f0632031c1f5862d16390fae07c801b0b9e17fc2228805220201e4109879d120a23fc35b83eb116a2c3453285070c2f17542754213900a075c30b821321f118c65d882148c5b2ec413f461795e6204c2874615900a03e463745ff81f2006c2e790ff00b1173e07c801b0c2a185c31885cf118617fc70989a71c5e329452b880d010611144d48e8719ea2f2c07c923706f917fe3b4862c8b9f111440285cf20a217fa318c01b0c2e185407c8630800f001c094462d918618b2318d0a11d6d185e30a801b0c2e230c3188769086e3e92318c01b0c2a185c0f4462f836a1afc110462da2321b345a5461780b2020c07c8805013639a230ac4cf0036185442090a110691856267801b088a03e43b28d9100d22d5c8e788ae8c17408c5e5449b8c3a182a07bcfa100b1006e07c801b01ee185430b849b1c1a18a630f8027178e20e429d85888c2f006c46180f70c2a03e430b8e1317de32944068a571c41185e4618c690eca009c5e3882d107214ec2c48609054a1694437461580360ebe0f483ae81ef006c1d58bb701ed16c61d588c3164d03de00d81e901ed039e43e861f1145006e00d80e701f217f42d8818b027a050c2758a5314ae2e0c5d88c6d04e608548f18021172d17f602c8203207e1e1c03b806b15a22b2c6318c6d03163b3409e8b97113617863f587f71741039e8fa80e701f2131e2758a5314ae2ec46528c6d04fe062c2f0889681cf47d400d80f901ce13ac5298a59170638bc5d88c4d04de0da413f87830df611f4297449b80d240fc4e840e7873e126c8fa801b18e636544e880e6893747d400d8597073e31cc4e8841b81ce2f6200dc0f90836131c2fe86150936216479185ff0f5a111c2768a57194a31b40c7818b1d9a226403b806b027a006a30ac0f90945126e30e8d230bfe388452b8ca5031604e4496849b0c2118362a788f08c171b9c3b345ff8c3a1b9c44f45fd9082131e20d80f917de106c10084c681cf066c07344c78836131c1cf80f917b218e4161819b0669131e44587650c3a431409c8f3f0c1e126e29c853b0a9e23c4457441b81f2106c26684a30c3a348c84184378f321c6c478441b883610dc263849a886f2d4420dc05901f2051c75b89a7134a26a45c88e2f19f62c7c5818ecd168a46b48f184dd1136225c2c98aaf0fd6218c6638b0b18560f8408481df086e0a7c14b86fb0eaa191435988cf1989002e20d800a8be321ac00545d59462002a2e5cd97001502b6056800a847f08fc00545c98e1e002a2e1c7050015015e02b800a8b7b1ea400542f785ee002a012c025001516ee530800a837306e400544f589ea002a233c4670015125e24b800a8b6f3c9400542118422002a2dacd45001516ce50e800a8b6335d400545af932e002a1b0c361001502de05b800a8b57354400545318a62002a1f6c3ed0015167e620800a820f041c00540098012002a2ced10d0015166e429800a8b2f206c0054591909a002a2c7d243001516368a2800a8b17490400545899c8e002a2c0d155001507ae0f5800a8aef36ac0054575947a002a2b6d161001515ae8ae800a8a8b28dc0054537945a002a290cdad0015145e5bc800a86db0db40054511993e002a287d11f00151436887800a8a173bbc00545099d62002a281cec3001513fe765800a89fb356c00544fb90aa002a26fcf3b001513063bd800a894b3b8400544959f0e002a249c5ab0015116e6c7800a826b04d400544558c7a002a228c63f001510d6320800a88471ce400544218e82002a20fc9310015104e6d3800a8807214400543fb9b0e002a1f1cd8900150f36578800a81f303e400540fb81f6002a1e0c4fb00150e962c4800a81df03bc00540ed81da002a1cec58f00150dce2c6800a81d303a4005432b89fa002a191c59100150bd62c5800a8203040400540ff81fe002a07ac0f500150bbe27f800a85d7140c00541038206002a171c5b100150b2e2da800a854b2d8c005427f8b6e002a096cbd3001504a6290800a8027002c12580130012038c0948840824f118419d40138496038c00980f10e5e1da43ca80eb99022d1c5f08dfd2039004e12580e3108203ac0a5812700d20214037807b0452049489180130856339c2189211243a4214394828504fe40741fc88ec81d7471c075878c824f092c07180f1025a049c092427f96ea0da212fcff30cbd09661b5836907c60afc1a18edc8497025c26842438782114204bc84103b2025a11acc4d046a062a112cbcb001603e411f84ef1b22294c52c8e0300de01ec5d88c4d046908562dd800a83fb296462687870122089204bc1fd042a025c42084eb14a6295c52c8bb1194a313486782251b96380c03d823580161e1c3c186a90d6a15742e885b2844b002c23680fb0f0e1a9c21342159bea025a0fec65b012d04ae095800a83e316bc44d4097812e21040ecc00b09d6295c095cca518da1ab413f4115990204846568225203a1ca40e18c28812f210408a812b03b2348c098878d012e329452b89a7176238bc44484e5085610bc0f88bcd0dea002c07d8bc70f8e1b6c1b484dd068604244d98cc7150a166467441f18c46302c4a387908143002c07c80a083b321040ec812b022a002c07c8e13194a295c272842b083a37920ecc12b022a) (ReplayFast.packedGroup 6 0x6fc10e43ff9a4618742eb89f121aa0ffa04ac03f100a226c58280f7010602546318091031e060607c8a7681ef123401f4095807e201444d8b0518c6060402c80831a06133407b80fb01ea03a401f801b100a226c5828c3103020164224808306422bf458f87dd05a217244bb89f914de02548028bab0581025601f86bf0d6616ac29a809481ef060401f880501ed06068e4803e80db01b40c045598e0e1c2c1ffc60f1bb6252c2ac83fe8a2f03ec02c820319b914563648a528523259410a41858c9a04a205dc8f10176095428a8cac81771a9c47886cd04aa376c148920e8087348c2c1853913e100fe56d804301f2006c01f88c3017616c40c2887b03f6294c69c851683f72e0c7178c1d18ee280c89f8369127207ec1ab418581f213ac4c68a5314ae2e0c7178c1d194a09cc63b836906d624e47de81850b9f0d5c75a8c248b63210401f87690176230c021801b06de31a40b88b611292003427d8f3f0c1e39cc2d28539125e3204477436f81f2383205dc03f0086084c05d828591863342109c8c3076e35a205dc0f91a72295c6528e130c0100fe021801b01f20a14109818b031e13ac01f8a5314b22e0c7178c1d189a09cc05d878718c2366a142c04301f20a145f7836f230603e45f781490e9e16c43c1436f81f211146dc836e850b010c00d8285108116c65688c63030e105e034819a850b03e411f84ef14a629647018cb1170631340a5826f0f0e418437d86ab20bd010e56d801b0086230c0ea813b088e0a142778a5314ae32940c2887b082e145e1d588a2882f03ec5b9813a830b03ec717836b06d230740a38341030a3a3c834807713f236bc7a182be850b230c6688bc9088e373c8de413b8dce3bdc4f340438036010c07d808b0426062c14281490276039e1d580e6827703ec09d42858086006c04588408427269c6528c1d14ae2b2c49e84ef11f21e1a045c0fb0d8a13bc5298a571762329413f8e130316161c30f8c69130d010e02191830086006c04581490e9e1e0c5688ac918c6379c64c8b1f1a7245ac3e3819b00d227444378cc9030e111c05c80f5097d066e8b582f1179e3f72045c8410087006c11f8043028e13b46588a5714b21d3c6528c4d0c3e1e1c30c851722da37ea021c0430c3e31a43bb80271292461c8b54043803608fc0a5808b18e632c427689d10e96294452b8a59183632946268e13031a1e1c142906701d203d43538a1512ee0414021847b2261022e0a58cb109da393c3a5874714ae1adc65285171bbd006e0cd8213003603ec5f780fb0426006c0458e0d0c3e1ddc01389490f15066e0458bca8037022c5e58841011603ec00d8213189e04ee69c8a5714b2329462f41058cbe39fa00dc08b0b62006c461872f13ce020c10990e5088a105c651408b8426311c09d819b0426006c8f18c730b9e294c52b8a591c5e329462682850bfe1ddc891808b096a04141ca87231a0e1b5486f408ba3c6264c07d84ff0316225c8e4803f01160e0c90245ffa3c21e1c35b91df063917460fb822a850b31ec6b58786820b388c142828b020a095409286d5213506860d0889a827704ec42045cf89d6084a0e2c7a3142e0da413f80cd069d05063c38bb304fd04ee0cd813b01ea050488b81c509b229620e2c13b01f607142e78212828304ec07d81c5042617440c691c900d205022e8c13b01f607141098ca514ae173e69c89d10281106e44d88970fee1a0209dc1c50426173c0c5818f00d204ec20d8d390281106e109819b038a173c0c5818f027601a452c8c4d0cfe05061cf841a827704ec0a091c92332005470a45cf9982084a0e2c19b18e6084a0cdc01b038a1cbc0cd80e301f612d406b825511e23e620cdc01b0336128c53b41c58336006c39782130a0a1b9c3ca8a771b6e071429b84a28a0b388452b8ca518da3adc20680e9075f41a48f1419b80361cbc0cd88051082105c1d786e70f2a36dc0e2853718590ebe402808320e5066e00d872f108214140cd86e70a6e1e540e28db68337006c420850501f61cbc20b83af031a0e7c5ec82c3033626f2282c01b0e5e084c20b818b194a0ebc52b86e713a21e543b0875b109646c220bc139029242743b2861d1e7e183c3c8853b0c190ebe0cf8212852306bc14843858ffe4002109cadb099e084c02c83850426201426780590106006c20b8a768427133c10983af168a03ec2fe44d9989a1862109c4cf003629dc8ab821316890fae76c8976842703ec251401b8bfe006c2228c970036173c2ff84450426182c036807906de03e40c5813f190613bc5298a591706313413787870f061bec822436f81f213bc5298a5714b22e0c6528c4d04de062c3c387830df61aac35b829320bd084e2ff801b100a084c52d8b0521f2226422280f91eaa325c45e4213803620142e785ff01f2084c26c83eb06de217c5828b031e0639a46318c4d0e961d1c03c806d03161e1c09f8e1e89b3201487c910119122bec03c806d0d561adc5d885ab04fd0fae40280f907d601e403684d90d02226457d8bb109bd13665328b97027e0dcc0c589a7194a2ec456582cb0f0e1adc28343eb81f242840c74213803620142e785ff088a03e4880807900da14140c582130f3a0fac5038a0d1d0e282c5d88c4d15fa295459187870f06226426c86ab0d6e1f442e888ff059622d47dd850687d7006c2ff8445100a))))) (q (q (q (ReplayFast.packedGroup 6 0x31c07b83f708ce269c5298fdf031e13bc452830f001503de00d809500da414c375800511860a140728a4c818f025400d8005018e414c07b81c90c02022c09840f7800a031c06d884101cb07ec61a40c7803600aa04ac09500b2274400d846d0dd6001406386c30a82302c1b783ab06e2251401c8e7a818f274437580590c3e161427c8616812b01b404a8e0d000a02541d5887b1146230c2a48840812b01b400d80050c3e009c04a894918d221e40b8877701b638ec27d83ab001a39cc04585a50f561b9427b84210f7e06441978eea8187161c0a04095812a072405dc3ab1b0102560488787158e2b445c18c6319320814139826f23fe06cc2478de280db006c002802a80d70c346e2400580360014035809500b2311c44b889b21f200fc3f789f512162bcc05d818b0ad601b409f8e9e8177269c6528b83183a295c139917f15bd025682984d080d7006c035805900ef311c04a406b803601ac03b8095912e03dc44d407789462bec5828b8308ce318c64c818f168a030c139406b803600143bb806b09a20b8407b86e50c3a44043c8806904ae3baa035c5cb112e2bec5828bb1183a318c13f818b031e031c03b806b1552231453f8a5f012a03942cc40958f3e205c283865d1265001600280590392025464d8b051682225c44d90f903321f241008af2812b006c04a8149106a16745c880f7214d025600280590392006c05d80f71136143404a8afa81ef00fc3e480f6807f204c01f8f968177274437585cb112e13e457d85f3012b07ec09b4005800a020c880818f0fde1fec4d38b9117062ec4581913f04fe225c4098cc7165e025457983a5124a09ea04ad1c10135001600d8095022a0524002883510be167405d8631134d045600d811505c23bc208ac1150b3a050e0a384ce822b025400d87c9233603da04ac01b0b96225c27c8b0518c63adc0c7883500d2133c170809481ef02ec86482150f5e06fa05dc7b12191025630e8eea807f2cf4546827e800300040e7850680772a0c5cb827f03ba3bd42cc401b8076006c07b8115007e025407480f914ee03145688acb18c631b426783af0819025601d801b1ec603dc01f81150036025453b87650c3a269c5c88b8317622c0c13f82151136225c2c388130fd61fdc2f088590c1e18245798a830a7a05ec05c85990c92191c2964095812203141d3903f19122b4403b85e118c6057201dc03b01f200fc08a801b007631cc282809501f60e7c07180f7033e02ec09c817302ee063400682c5137a04f61cf82ed073232b45f440bb8eca18741cf888b0c1e18445ec85390a7a0f6c16184af0e520c045f4828906a60734006403b81ee045401f801b0a0a222c639861d0eca00ec09c860f0b0e38843168a528077045401f801b0a0a03dc0c58b911606226c44b87eb0fee0b3c579401b803603ec04a8b45108204f401f803b031a006c0a185c924360dda01dc0f7007618743bb8115088e006c07c80fb01d200fc034906906ee295452b8c3f18da478c0bc80bb00850dde7108114827b067c08a403b98e6045200dc01b007e045401d84d1088e13bc6c88a5314ae01dc0358b83176230746528c6d04de09fc6d7818b112e06640658e9e807713441ff8377007e1fdc3f580f7022a111c01d8c970316063c834813d018e2bcc13f9107112d00ee08a8447007e03dc01d43ff81ee045401f889b15f62c145818bb118c6313413f818b018a161c09c83fe86ef03dc08a803f0bc20ddc223803b859e04e41d383ff0b0e00ea1d3c091018a05045658813184d0dde07b803f14ee17f426642cf8316269c5c88bb1160609fc4098896843b3e143a78d48800b1e8442d814905ea09fc5488a8718c627946a391ff030e125c10e887500ee14d453580051332073e11b91c481ef073c08a8095003600fc16780f7034303ec07c85f481ef0524251818b074e269c4d28b9118c63b4c5c18bb119f62c0c89f859d04fe19cc44b81a10fee0e942ee809d165e03dc4558ce302110b3e0e78115012a006c01f82cf11362bec5a280fb0946119c70742cf8fee1fac1678afb160a2ec4631814517420bd426480fb04fd0b3e20d8897028a218c4d383a71da6119c22741cf822a111c01f81cf009e04520e7c41b192e05160e785c906ed045608a801b007e016404a8145091a0b3c0e480f90c3a1b9c4e88765111611bc287850d0937161c307446f8fd61fdc2c284f90b9608545798a8d167a3e5a167c61d211d051608a803f00b202544e88c571982450441a86e7130613ac52b8c6d059e225a08ac03f012a274400d8115091a1b9c30e849b028a161412bc0f909f219b410a85cb08422a4442c870718c63f9471d41459a46448c2e889f0822b00fc04a825711362bec5d8811501f216748808215027e05142374115812a274424686e7020a00fc2eb842b09a6128c07180fb022916c6092812084af175c01f801b11ee16c412b45d7807e016425085b1807e218c420448d891a00fc02c801b19121e1c5638ad1183a326449e88f709dd123601f801b00b2123444d8afb160a307464c893d11f213ba246c05911f623d4602421d90b60bd42f541bf951a2cf449e40f79682341201dc03b04fd025600d803f100a226c5828afd1bce30c458f80f70892020c190831f012a40145d5890711524404025c0e901ea03ec07c82c113e627e446280ab0096) (q (ReplayFast.packedGroup 6 0x50c839403781c600da041c683000901e65d882f706e60b2a03bc72f129e22dc45c84031b6e207c49f896080371fec43182f51e21001600280fb00ee2f2c00280f901f601dc25a801b00f21bac0838847012a022c431808281170c547918e09011633e449f894e812b006c03b800501f201e404a80cd10821d3c3ba840681071dd472d407981060014073807901ee134405e844301ea3ecc2508a5704f231b487c40f781222bfc8ac407981ce020c03b800501f2006c372872f00f23e64431819c81cf01dc00d8083000a03ec06d8409099d036e37282768107006c00280f901f601dc0cc80830dd611b41ba40838106024400d800501f603e403b80db025212d4071826501ce064487488b711763c8c3c08e090ca60a1c55e876b04b6359c27040e78856315206dc46910560642041c077000a03ec5e5801b000a03ec07c8077096a46a4372808300f2218c0e9889711ba2c140b18c8e810701dc00280f90e5e03ec25a801b157a2f9a03bc00501f203ec071801b00ee036c04180e7047e03dc2e2842502f903de07b8077000a03e40f4814481cf03dc0418077000a03ec00d80f91186039c12491c1027503de03b800501f6006c04180f90426455c11f85c50dd611b4213408380ee001407d801b01061bac1fb40838036001407d807701ee0a1406d8083012240d203bc00501f203ec071801b02ba05ec03b81210cb605fc0becc81195a448c140825504a2094c22c817c82ff057403b800501f205ec090865b0036326c5688b4123be1e0c3c3874d188a2aca090c05912a2080c699407782f6057400280f901f603a4071801b0dca05fc0c0814b10c601dc44b81d51f322c143948c631f92048486e8bd104a615c422c8e7e83030604002417f82f6057400280f900b225445828c6322b213420bdc15d00360aa40ae817b09d6001407d801b00b2080c1d984d1028e30ac65582c300d22bba0bdc01b02ba001407c80fb0dca05fc0fc8a7682bb001407c80fb003604a40ae817b03162a24420418b80b20e841018ab101063ba20bdc15d0252001407c80fb01d2006c0bd884100ef05240c58c9b160a43e444b868100ee089c755418b829202f20bdc3a109790576420801b000a04a444580f902ba133c20484eb14a6295c52c8bb118da313487c88971136477c3c387830f9219f45798ab31026195c171415d8dca1d9430e87910e521c7429c88df1daa20a449741298036001407180fb01f204a209fc2c317b104a61cf837917b20b0c257803797d20e5c1994007806e04a2002c01b000a001c09f80590dd605740bd818b1c26329452b8bc711ba212c647418b81b60f1c702417b8036001409f80070dd611b448c415d803600140df813f827e414c0ae41078dd624aa066c6eb1116062c704817b0116337c5ec88bb08ca345c083408b9c121dac32988b90906254c92b40078036022c09f8007019a00140df8bef083a1bac26b8459181506fe3758bd908ca246a0bdc88b03161bac0bd418b8dd624ac76a417b82f6127c2d6417b9116074c49588dd19f1001e045800500360574375846d13a217042a090e91a2e302c647891b07ba23740bd84351ce21614003854c82f723743d586531e461dac2d1841d127e47cc754415d82ba006c002817b0316066620e8595032343a439a891283172fbc09f417b82f61c8c5ad84d50b8105ee5ec84b311762af44a7415d81160244107813f80b2022c066808b00b2080c3c38ad118c600142688eb723e9022e00d8005011601e437280c70ed221048848e1311be32946478a5710950256372872f0f2a36dc45c84830b59022e00d86e5000a47c203cc6e50eca18743c888af0e3614e446f90891e460c5449382a480ef01e45f8400b827e0dcc2f4400580360014005807702f605740a280e7011618040668e13134e32945d88acb0f0e1e0c63d874b012905ee0ae884082f308542c085bb15220c3c6df415d8036002c03b81e902ba36e464d80cd15222b445a086eb059a085413f87870f0624e405c8657102e301a0aec077001607a400288c320a604ea0a2c01b16a6145c073c8c31e1d01de0058005003601dc0739157028a022c7098ca515961e1c353809113a2260c60c41458036001400580e700ee03dc6dc82d901221e1c0a090d9158e2b441d28e2f18c60da40a2847f16620d5a07bc3ab10f6228c36585790335039e00d800b000a230c78781e917de0eac5d240778036002c002802b14ee036c04580e6801701dc263800a818f05247014077800a006c03b80c7019a1bac07b912302ba269c6528bb11596085413f87870f06195c33e82f282bb063c03481158cee08ca07bc00b00ee031c066801b19362a4456882150f0e1e0c8ef86570e9a2aca066c09119b9031e002861d001601dc8298f52812b085432b8ab280ef006c03b800a808718744e8908f0085002e00280590016020c0368a77012a25440a5901e812b00140058059010601b400d8dc714ee44040c78b911606225c17484d100b2020c0c789a7176238bc4d281490b660da41b5827f019a0c1c2ed897703ba259a036c05904062d62005c0050016128c707400b80b2001400d8a7704061e1c5638acb176231b410a84cf0af61ec46444005812a001400d80c700da414c375800b0392384c4d38ca50be2295c277823f11862932005c01b000a025403690530dd6) (ReplayFast.packedGroup 6 0x2f2c43d916b033623744b982f10649022e006800b00261e34045846d17961b0c05e8069047e36440fe84ec8117002c006878d002602445e5878715a23264045809f847e13b2045c3b722d60de417884b9066500de495808a801b00340098c47020d003608e800d006e1d3c0a49141013e2cd4565806d1a3500de77d8004801b028c07c80e3001600dc006809f8242004a006c46d073e04dc0bb8173001a027c162813d0661047600580a301f200dc2368eaa806f001404280130692028c005837917b20e7c07c84af058600da051c0e90145041e5fa80048147041c05180051b7203d475b812b134e2e445658bb116061e1c10a855b1135041e0518f070009031e374891b17b1028e00580a308da3aac00980a30392031c07ac00b0d19028e00980a3000903a64ee800480db002c236811d00d9032e00287f9220102be1cf83330a262fa2036c39f000a01a4057833b067221c416382f122dd004e009800500da016404284ff194a2b2c062406d801600ac009800500b2021400584ff17222c0c0368807112a133c04d83cb1dad01b6005806d0026032c25680771b9a2d7c4aa8bcd11763212065c013000a016404284ff134e38bc07d84cf135230fc5d88521042a0bbc06587ed0ab6096206bc39d03c63bd2065c013000a016404285b4810721c45418ed90b3101b6005802b0b36004e041800b00da2d4c041800500b2004c0488787159604ac2664083800a0164042801301221e1c6868ad080db03e40098059000a0214036401389a22d1400580590026020c76b83bb01ae0014403915917222c0c4d48cf71d0e269467d89a71762051c04288951aca218442e80cb01d203d485e832b016e0b8c35e86b1041a3bd454f40cb800a201c8ac8b911606225442e88611aca26a474389a519f6269c5d88147010a148413f821514820bbc55d90bd01960e743db40d7968a004c041800b1dae0eec02c8005100e45644d48e870fba02141688b91160633dc44a8d6510ba035c07480f5217a163435880b681af00148ac8b911606201c6b28765112a26a467b89a71762269404281070d4e1e548dd8521042a3d542c982ef0aa206e2041c059168a004c8ac8b911606002c01580050136442a009c00b1b8d004607c8005010a269c4d48b83176230fc89f827f0442112c10f81b303be07740f085308017004400286c101ae002c07d8b588017020c009801101ae002c002824b01c63d9a06bc011000a02146fa8058817707cc2428bdf04ea19ac7fe8dda802700147cd8011802605f422280bb002203ec0028809010e13fc4d389a91c5e3a1c54980d682fb002c268417b96d2238c27382b114a629547178e871e9613746be40d799ea0df2008c0111796002c06b80f9002202ec0098083088a00140438dd102c71da43118c691e161e5c39486950d2621dc72f40d78026035c041414583e616c205dc00b108102565e78d8081070044124401380160044002801300160014125801104860024264400b810600140058087081a329452b8d390129002e0088005001637d40f4400b8106002c07d8144801700443c6809502c62f2c0bd80f901ea03a40418147000a326c2758a9d14a6294452b8cfb183632948678d03190625dc4e080bb02fa39640e381ef12d6002c433847d13fd05f63a887530c9604b40f786bb233a198a05dc3d107aa02ea0bdc083028e060c0024163810605165f780948177020c07c80fb01ea03a40a3800500de13ac0578c8314a2285474689d519f6306c898840f038e0a5c3a8824c810700140418059017603d40a28087088a058c2778ca314b2445c26c4163810601640a28445000a021c05d80f90022373c8e34145802202ec07d80f9010605140aec4af17b1051607d8bcf01c6066c04f83531e6a2f6205ec87b179e45ac178819b017a027a05dc00501761b043c38ad11932020c27580588177020c02c80110176031c8e34143824615a208ec0b90c55002e002807b00de1924292800b19b502ee0418059017637d400240f185de085205dc08300b202ec06bd08d000902ee041805900220eac5db808300b2004400280bb0292035c21880f100de01ec28c844081e3016421883e7000a061c4d389a91706307467b913f019a210c49e40d780b2035c2338c6481af052402c8417231d033600283c105de3a344d8846b04e63c6c0c340bd82e636f2041c083002231cc0f440838106004407d8bcf012a0014042819f1a06360204ac01103d1020e00880f103d1012e4d9859f198d004602580bd01c603ec07c84b5023a025406680830e5e035c008828b0952094412981c103860f3c2a3835d0f4e0b5423c4011823a00143638095010e02f407c804b0e5e004429b4095823a00140ec80948253211c7914095800a012c05e80e3023a025c04a868301f21cbc29b81c317b104762688059023a112426780050d8e021405e80f901ea03a4401840d192a26a46418c3f1d0e33dc4db822106423d641f48a38823b068405e40e784be047205ec0bd01cd04860ec800481e303c40024107800a02140c789a9172230fc7438cf71606088405b889510ba1c9207bc6f704fd012e002880318920334002880300b2021436380e701c6092c2248bf5008a2c1457e8de718622c7c18f8321200a427c02540e78d420012066c09500b202f641e8004812b0014401808512ae))) (q (ReplayFast.packedGroup 6 0x2faa0a4c00509c5051e0028d2e828b00145d7413d800a2ff209bc005182104c600283a8825700141e14125800a0692090c0050351047600283b8823700144464117800a0ec2088c0050779043e00283c4821b00145c44107800a338207dc00516b903e60028a4e81ef00141d640f5800a05ba072c00502d503460028cf08197001460740bd800a057a058c005032902b6002810c814300140d1409f800a06aa04bc0050235024e00281a6811700140d64087800a047c1d181a3111a0b1409e85f8810b0f0435e856880ff01fc0398b9680f700144dc810f18220be2037c005014e1242036c00519d9017e002811f0502094c08b405d800a18dc0ea402f800a0e8c01740538ca2108201fc6b1234500be0028637001a043c01789b8806f03b45cb401380be017400280a9066a0b1c2c44011800a05bc31281a8801b001431b8fce8017001431b8c2080132bec5828b831762379c13f8f370a610016029800d001600dc009801101f6003400280092126025a005c013002203ec029800b000a10ac845846c806f004c00880fb2246372c275806914b208cc6268084802301b40028087002200dc0a5818d17222c0c5568bcb006e01b40028011007e004c043814b031a2e445818aad194a295c04f403780da014c006800b00de3204656807b0116211c01b408b80da01bc029800d00163204656807b224600fc04580e305020a2c12a825104a6108c22c83df11821e4c20281f3177d022e045803f00da0014043800d031e269c6528bb115961e1c35486b501ee417a045c03f18fa004a03dc00d00a6002c85786b904aa25240ba8d3680df0014043803f001a03e4056818f134e32945c18acb0f0e1aa435a8f0d20bd01b6009806d000a003404b80e30016014c236807b1c263294565806f024a1214042c6a7010901ee005805308da004c002800d012e01bc092809302ea02ea037c06d007e004c002822500260484036c39f007e001404584511ad2004c006809701c601b401f8005031e032c6528b9115962c0c2d088be80db00fc1cf8005011611446b4800d0026025c071805300da226c002807b00de00fc57d8b0516062ec463182348117014c07a40858f0e00fa029c085002600fc81d800480970f6c798403f801a002c04586e9007e02c4103403f8026014c00280a1010e13fc6528a57002248dc07d89a71706002c006808b04de2ec4717803f02623a4426e8fab009500fe005808b0dd20034103803f01631ca40fb80d0807f0284045803e8143002c045800d00a6004c002809708da0024229408b80a602f40094053801a002c05086e901ca022c5e580530022004c002808701f2063c6528a57246e269460d89a717622e0c006808b00160284098814b0dd209cc1378521035e041c21583e70f26340411981f3016a02c4329800f0dea16f4064823d1a1e0e1c4328da8820f03e4009908b0009012e00285210296003402582ab10ce1bec31940a18022002c045801300a6003422180a11e1e1b6431140a18026014c22180a1000903a617783c11361022e029800d0016022c37480e5007f002c374800d000a021c07c818f134e2e445c18c1d160600fc3b4910903ee40742328e4a81cb0514068d01d0147119476f408b8026014c130800480a70034009800b000a0214045813100a60034042800b0116028c098408b802600140068097010a002c0c4812503b2004c623889b00da0db2042c013000a02140068701012d00fe005845e80232104006c013001a03ec5f78011001a03ec0028087031e269c5d88e2f0116004c0bc8369094a09fc1e0822324710046045800d01f600446dc803f1c5e2ec460e836904fe24e437e847f0a5d00fe61a80128023002c008846d007e0eac0068013017f0a345e3883905e20d7a01fc00d000a00fc04388070b6900fe008800d0026165c005846d007e136c00585411aa6194c4948411022100fe0458013001a03ec0028db9188e226c44b87f90fda00fc57940bd817e0012045c00d01f602f4045409591ba19d2045c00b01160044374809501a21cbc3ca8ddd1b6e22e448b848308b10346005808b01a2003400880e50856031a072c005010e408c0094095801a0254068c00b0022022c23680c6812b03ec074408b8026003407d8bef0116003407d8005010e063c0058ca514ae004c272842b0022269c5c18bb11c5e0dac1b48e91085a3aac00680fb227e0252066c36904fe167c0684095819a0d82045c00b002211b40088013001a03ec00580e51d55011e2cf89248023001400980bf001b00345e58011001a022c0098005010e011c3538091012a08fc621409580162ed404a404780223274009401180160044374800d008e10ac04aca81191d011e009808b000a021c6e780468023004c04591c1001a002c5e78d6910f6004c0458443000a021c0238d03135230fc1fb916b0d4e48bc5b7878f11ba00445ec81af12c212bc0e54047801a022c0098005010e02540a3810701f2011c8e34107801a022c0028087012a10346528a57134e2ec45c18013020e471c89f923722fe033410a4107800a004c0458087237e1032045c00d000a0edc045811d0016041c236808b001a1ba421380a2820f022c00683b7000a041c08ec4511ad1041e00280850116052400680130146089c005800d0026292442b40bd97de004a051c00b000a) (q (ReplayFast.packedGroup 6 0x292a068c26308d230ac1fc84cb099e3b5c13288850ce9014e0048b770dca1e646db866f0cda1b9475e8ad480130024268402982ee0342004c0530252016400481ff02e605dc2678099100602243638c9302b2112451482df0052040c79440298112200c0ac803f089200a43a886c71aca2c1457e8de71862261467b8fc1043e0884317838d016e37841a5872483ff07a426780530252034440480590d8e002404c8449192a0564044803f00521d446b28afb160a2ec46f384fd1f82087c31780ed1bc104a60bf8a4681a3283c38d872711e236dc3cc405389a207a4004805302ee034404c84ce81a3016440186c711222bf467b834704222be46a38afb1762034426740538012016402986c71006224457d8af915fa2ec46a38cf704220d1c267809901a3056424b896b09fa03b44bb8bd5025a198c325405380120cb4507800900a620144488b0515f2379c6188d47099e03440048159092e016422487dd141e1e643a28db705d2162c2f786550cda148c2be80691bae33d47e840d1801220144488afd163e016422486a7182623c44828709119225841bf859080a705fc5a280a9044a133a004c76502f21e5c0ff872f09a2099463481ff04ea05e43b287990f2e2f94349814b00a619ec02c808910121cbc22480d104ca325409481031922225424a898d078200220ffc1790eca1e5c3cc80530cca016406881ff05ae194433d86930842052c16d81e902c50b6e04488090892442c1ac8afd05ba0b7c16d8cf7163e3f847d1856683ff05e43b287990f2e016412d88f10d9a05b42ac40538cca016412a81ff02fe0b5c0298a46862b110c08184e514a6294452a8e2f19f63a1c1b28f4b01120c54121836120950d960d8802486bf34841af430b90021fd41858f8b0711028e259820d1bfa42bc051436190021fd46a1435f8a4a1aa42b3435d81ee39dc2538efc849f040c139826f184a0d8c19f8341049d0d460b58117161d07460bc81d086930544641433d8272028208cc3c1042902d60bb812502320b3a02ac173101a039408b809f02420cc405a80b3041e1d7402a8e6312f50ce615a8b990656290a199c1031d4d0b2607a8203041e025c16443318242027c0598502865f3ed44ba8166865b026407b800c84eb05dc5a588f10e363c020e0c13d0856032c11881c11ff6061c348827904ea068a0fec12b03fa027c0b2817c839f05bc0e74327835e032a033c13d02da06e403780bb02fa0c9c29e806684bf04f40fb825f2421022e08f808a832b05e40ca43258ff21fb443887a3063a16e40da8239224909ee0bc86e504f50c560a68fca861f14f4107402982b21b1c538852900520c3c4f689eb1aba346461f8497042218bc4e7430f853a28141fd8f7b0ad20c3668c89ca8487054c8d241bf8006435a0c6c131037e3d340be824282cf040c30d4161831a05840b3820e86130da4180c36502020afa174c37305d10bf629286b103c21a3a0a7c1c1048500a61b98fcd029e00a217cc0a90262024c10784730d9d09de066821504fe28441e083a5146906163f88cc6815b04c40b080ad02fa04dc0b3809e81c304c407282ec807302a409881770856064422382771dd60ce419d87c501c200e40c24191826205dc373819110620bb217bc32b056a1602179c0ef1db1073e0e780bd030e072408c808a85db05dc054809e85d3053c2f6400d82ee00340e7811902350066501827304de26c439e801902a6334a00cc33d022e03d443e801923de371401e87c705f90b862738a531c5e16cc52a8e8702f603bc82542d982da05d40e583c9014e070c29e81f30726019a16ac5390ae627c2168c15319dd0b3e0cf8179024a05f4164c53d0aee1e9c2c442c78e3a2f32161c2490b050aa60b5812b055102ee05d817c855305b4154808f03b10aa6045809f02d205f2008c1790262004410982a5811e05f20ffc17f03fe02b40be813702d2027a060c0c105c50a5e1a3812c851706040508139030e0b141a8428982ee02a4045428782f2160c09285390c0627c20cbc181032e04dc045427d8fa608dc5cb427b830202a413b8a970f12083c0cf8092800b0014214422d800a08b213cc00524a109de002849c84cb0014164425b800a105212cc0050931095e002851e84ab0014219424b800a0dea124c0051e29044e00281128487001429f423f800a117211ac0050659089e00285a88133001404c4225800a16da111c0050915084e00285d2841f00144dc4061800a0182106c0051a3d081e0029252840b001492d4203800a17ea0ffc00503fd080600285f883fb00146ff41d9800a2df20e7c0051eed072e002882e839300145a141c3800a45e20dfc00522f506e60028714835b001413e41ab800a43c20d4c0051455069e0028712834b001436b41a3800a44aa0d0c0050611067e0028f1682c300140b0419d800a3e7a0ccc0051f89065e0028962832b00145534191800a3dc20c7c0051b4504be002812e831b00146f4418b800a37aa0b4c00502d1059e002816683130014695416d800a05b20b2c00502c9061e0028cfe811b00140464119800a04620c1c0050e6d047e002811e830300141da417f800a0efa047c005011d029e00280a681530014054417d800a37e20bcc0050c4905de002863682eb00143104173800a18ea0b7c005111d05ae002862682bf00140cb414b800a) (ReplayFast.packedGroup 6 0x40c58d87a311aa167c5488a8b13ca015431a408786f204fc07d81d28103021c09b815d020d01563a982fc80970864139826d03ba03fc6f14013826202a40258bd880170024005805500260384222880901021da407581730222045c406897b032634f4044867b020613945298a55193238bc61f8e87163e0ce47a5812f08961f7467a80f281030154070880900121114009800b01d605cc088811700ca1b1c04480810e5e1e5c72e87450eca19540ac8a710a4e0482040c089012d004e02a800b001202b43b4808100261114404809502e6044408b81630f2e34f40698729177a022433d88a71152139c0bd82e114a2295c077810105ea0d0c5518c1b05ca0e2204ac09500250206056876900120154005810f088a202409381730222045c3cc87971a7a040c3328bbd084222ac37a84e702f6294c5288a5500d201d40408e2f183a306c58f80051f7e1f8c48288cd0ad9049e02a8009001602b40eb810f825604c40c0880311262bec5828b831c5e307464c901304e102b60048055001602b4070844501d6044408b84e714a6294452a8e2f09ea306c61f8e87163e16cc1798e2b02b2471c363808919ea12fa075c09501c300240058055021e04aa056c0ad0262098c0c0405580aa00a2058cf7b002a2e5c15f81dd110101560bb80550dce02c452640d182ee029c373875902d2473c54c40b18012002c009805502ee04ec056cd3914ae31b468a8111015a045a02ac17700aa075402a80130012002c69c8a5314a2295c7178c1d183631b468a8111022e29dc2d980d080ab00240098477001634e45298a57183a31b468a8111022e12ec08180ad01c1007e179844701c605f47a5836b007a2a5c2f086a7172e005400f82208027002c095859b0301002e004800b00261da40d280b102e625ec0c9880d021a1e5c4a08055101235a408183310272061c00784e514a6294464c8e2f18360ce471540b18016004c3b481a5001202c43978f990c0e03aa085ca7d116902c6004800b00261da40d2810b001600240098769034a181c401889915f638bc058810306d60abc09e8127203902c6004800b00261da40d281650c0e04f4032880311322c1464c8985035a02c414541ad827a1da436e80a104be083c5f28653203a07cc494846109620d6a0d2c177086e013a0b2c013108104be22286c717b904862728a5114aa351c74383850799025e081831509ca294c5288a55193238bc60d8c3f06ca0ce410f82951c5501967ae871b0e4e36dc5b540138016004c0b98e16809f05dc5074013812a004a022c1770dce14040d3402b900a3982009c00b002605cc08640138012043c054802b002600240bb800b04ea089444b804f0275004e0bb828905da083c04b80128057002c01540318a9e0354249402b801209d401c84a08017002401587690062111404a81730f321e5c420800b101201940698089008a09dc273817b14a2038c0808c1b21a60482032c8090cca1a9c22284210ca20b5c097810309ce05ec5298a5500d201d45d88b1f00ca06b2005c7690f3207540058d390dce12ec0818a5308ee052660e80e1a03a24f445286c8806300ac3b4805302e62e1c3cc87970292199407088410062108415281fc806319940a48b870ca21c2c16b81a5027a00c404f40e182e6052417680a901c20594018c031030d09c608189390b9624f428784dd06d20dac8a988ab0dfa0324138427782e635a20ffc6c712e213a40df8a5314aa03fc0768c1d187e24e47bd8923139d042e404810a805700ac0ff805302e635a413b8159001213ac5298a51183a306c6a38b9f071a25ac24b8343050b24f449c88a922cd09de0b9887884c713ac0818a53131a2e0c7178c1d04e631dc7a5836b127236bc630801f057e249466c89f283ff07fc0b98ba4837f111c36384e914a629545c18bb1187e2c7c89f81bf00cb019448241ff8056043c00441fb9ec212da087c80312f9019626088cb09f9011e63b8046805700240bb802b088a019404a8d6909ce294c5288e2f183a306c2d980ad14ee03460ac9260815b11142738a531c5e0bcc2d98a51183630745c18103127236bc4c68c771e9638ac4928153144902560eb800880cb00240068d3914a6295c6368d15050a015e08181fa805705dc054802b00a62e1c451886d0f821efc83e833500ca15fa029cd7f001100ae0bb802b174900fe054817702960c3c0a2402b82ee02b4054802f0426225c2338afa8013134402c802b02e605e40bb8009023a03dc0bf803f01310026015817302ee05e400480591dae034408180530112201c44a803f15f62bf45c18e2f176233dc89f8a2f04ed014e00480d11dae040c02c802b02e605dc0bc846904c6133c26584c5185605641fe83f9131a025444a851115f62c1457c8b831c5e2ec44c28d4700ae09cc63b8a031e9608541c7896b17aa0b9c091402b801201645bb80530056047408780f702fe00fc04c82c71dfd00fe0448807112a2c14618843f0b9a2bec5c18afd15f2040c1b2898d1e5209bc31a8e8d0a5609f2015c0530012016476b803f099e0344081833101fa04e4015880705ee1812068ce9d10d100fe0048ed700a601645a2846904c600ac08184cf0996131461583fd07f203440ac822500d204dc05c80951aca00fc57e8cf703fe48bc4ac41ff80b22c043cc86f50d4e0a5c24a4095812a)))) (q (q (ReplayFast.packedGroup 6 0xee009800910b2003c00f886302da05e479f8769023e049416a800910b2003c00f886302da05e4009811f024a008c0c5819d0ade02cc41184928027003c004801f10c6008c223885902f206742c3816d1e7e1da4009895709de294c5c18bb1183a00a47eb803982063ef41658daf0a0e29947aa40138a4605b40c580130a7214f410781250392037c2614013900a004a011c00910b205e40ce8a4d16ee1c1c5e6401f9082003e00488590046003c26788630eca05e477f87970e521a54349857510522582009c6c70112171c5fd400f801e3ecc007899f0025003e0098e2114ae31b444d80090072218c011801302f200fc4ab80a91c42294c71782f314aa30fc5288cfb1762217422388590bc2007c1678aaf050e049400786a711e204e45cb86f5007607743db8267043500fe08f81968073004c011813112ae0032015cdaf0139008e00480230056026c267403784e609bc0d8827c8057004c0158022806303fc01b40238012216401c8265007205e43b280130012111c018885d1c42294c5288a551c5e2ec467d8b1f007e040c179836906d60e0c011804717321ee415c82bb120e3c8435986bf0dda1bdc1654047802600c401f8e2114a638bc081836b09ba0bcc52a8c3f1706111c00485931eaa27ec05886b30d7e31dc18e402390b2178401d800f0046067c24d82ca807f00e40238181047d00c60098447007205e43b2800910b203d40a5860f007e13bc4ab8a53015214e429d8057028a04cc018403f92ae00fa01cc0130012218c01c84cf0206217c42d8863088e13bc5298a57170638bc6368369235a0cca01cc00910c6113c0048863027e00e402380a903a60bc4100404792ae004a01cc013088e002401c8177008e319c6d74047807202a422388630262217c42d8681013a28fc5328b2f13e601dc2748a5314a22e0c5d88c1d19f63ef449c8081227e011a040c0e301fe024c283813905c617747904077888e0f8445581b305f224f408d8b41001e0af41f74039888e200c3638bbd114e1a040ff81bf01da01fa009c039002600240788863031e3b1c13081768073004c00480f110c6063c763817710be216c01c8077189230d460e8939176238bc3fc8871155628fc3d18a1113e613ac52a8a57187e31b4040828f010e0da423f80cc810f03bc2e1807f042d020621d85b908fe0c2201cc13f0101004e00981d100260024431835d012a040c01c844310be02b40438e2f212a025a043c0090072004c431808706b9036e11d858f1b4209ba04ac00910c6004c06d803900260024431809506b9043e52a84e4812b021c5c18bb101290386225830d0109025642d885f0112201c22184e514a2295467d8c3f1d0e33dc2258321145e104c07f80ed012a1d4411d83a504da0a6c10480e0812b048c20c82b6810f110c632403980260744009800910c60d74043810310be216c04a86e502ee00e412b84ef09f2175204ac05314a62bec27780951135014e0818b831c5e2ec489f85210389004e004885900a61d9413280131f66311c5298bf5183a1b9449e8939114a24746b39181001221641328c4717ea015c01740138012216402982650eca004c430885d09d6311c6258a53123a2e0c7178c1d1ace24f4270847b021e09ec0818c7717320972087c89b0ff23b3c5978b0b124a1a248654013801221641328013020f015c61a40138eca05e4004885901ea183c0a5801300f6080c047813707b216942d3892e80a700244318053099e216c7d98a5314ae2e0c60e8c6d127a24e487c809d165e2c2c344826d0476157a029c00910c6133c004886300a6015c5298afb09de226c04a803880a7014c004886309d6294c60e893d114a0de460540e18b5e0d1c195855680a70024431813f002604c442f885b0d4e2f3437a8379067601a409b810717b20ff41f08913119213ac5298a5514ae307461f8cf700aa31b438f800b064a112a005ca2f02850026004800b01c2048402981731e1e293407986a7179a1ba43728feb021e040c37a80fd01120cbc2728a5314aa2e0c7178c3f04de3efc26e821f08960aac0f281e30c950486005805302e604843b286a30012002c0298121025e05cc0798ec701c2040c22184e514a638bc7a58a5118362e0c52a8c7706d63a4426e85b31f7e09cc15a8da9036a38ac6f081530c862e5c2b68ba111a22652097c1171b010486005805302e603cc0048ec70206038409086e9046a1e643a287610eb636dc32a866f0ce204bc0ac89c5046e04ec21584e514a629445c18e2f183609cc2d98e911f4e1cf209dc91711c231fa097c053024f05cc08741218016014c0b980091d8e03840798443020603f4087815909ca294c5288b831836059c1378fa7090e378a087c117174903ce0888d6881e305e478240e180160384029817302562e1c42088a310da1f0480e8c8108c619d2070c00b0012014c0b9812b170e35a443c88a310f621b43d687bd0f8203ac0708ec681d711b411140e18206056407084e514a629445c18e2f19f6186c1398c771fae0dac0da8f21057e1d4c4bc40e1885630cc4b640d388da1ba409e91331b6e146a03bc72f00ee1e546db88b912a6245c2418b7a80ef2f34494807709b62f82056c103227e449c27240979c5e2ec42cf81c4812b10bc21d81030fda1fe404a89fb0b7208e489f8e6d13c20afc54680f0812b) (q (ReplayFast.packedGroup 6 0x240628ac9163e2b2c68c8ad11bce024404488091e6e088484f8211200a333a008c0090812002e006800b0251003e3c38008801b196c004400b8012002c0078011001a02640f4868302250046004800f001600440f480130046218c3418174804700240f480910f0e2b2c6368d5d15a235ec5b8889110061fac12d81590e9e162c24b8a05198e2cbc49290d880270024005800f002207a40488787159631b46ae8ac7183a004c431868304b5004e00481e916e2224440187eb04b602a40ac874f0b16125c2f78ba10a46160c3338fbd0de219ec18e401198e60022007c4cf001b0024639800b8012002c0488787158e2b4460e8c9909d600340048469030224540078913114a19a44998401123a0cec4b080a90d221bba007c46903022362006c46912b63afa005c181027e002c08f800d015e0cec1a98136801b047c09f818108ae2dec65691968017133c0c08161001621ec8b5819b05e2057c035400b801202440b08787158e307449e88a5127224745688c991bce2e0c09f800b02ea03d4445807b17b23b5410283e108c601a404780fb0a9613a4489842f12ba012c309804d0185002e0048161027e060422a80a9066a03e41cd80a08013002442c800d02e6002c3b487970f32003c406876316d61ba438489611ace23bc45184fb0221003e006817300161da43cc879700122164007897b0d2a250c4b0400f8026003c008800d0016134400480230052058c02e8865005d00a600584d10046004c23b800f020612ec69c814914a5008e007800d02e6002c268801308861da43cb8799001221647878bcd020612ec384901d12c2139448689090a29002e00681730056002c0328011001e008c081898d006600a469c8a53170638bc60e8c7704e60dac1b48fbd0b9e24e2014c033001e002c01181030056004400681731eba002437480290f32219c0ac87450ec21d6c6db89c50caa19bc3388237027610ac2728a5314a22e0c7178cfb04e63a442d9924506f900ce0058023001e0044006817300ca00ac13180ea804700340b986d0801700ac00681730012003c0088037021a110c0118ec70e5e00cc3cb89c9101202243a2876510ca219c2728a5114aa33ec7438cf7152a00e48258245001500e603e8f92806f0044007802b001a05cc004885900463b1c22384e514a6307401980370eca3bfc3cb872912721a5423a4037801221940178012806700340b9804f0e521d843668798805f111c404808905c1008e007802b002200240818013131a03f4011844309ca294c5288a55170638bc67d8c7702ce09cc5018f4b06d20dac0da8de107020e0c15a829f1d5a1bb43428995006e3a32015c00d03d1008e07e810302b2219c432844309ca294c5288b831c5e33ec63b816704e6280c1b4836b06fa3c840da8de107020ad4756898e802700340b9800910b204ac4514011801a049a007c00d02e603ca006c009001e0164006801310c605e40b68011004600ac1e4819903b100ae011800d0012004c431816d02f21da4007813d01ce07cc0e140238022002442c800d0026218c0bc819d0b0e003c0118059020600ac01783c9037100be0078013001a0024431802302f221640ce85870022040c015813d0312035409a80330e2100ae401850e8023003c004801310c605e442c800d02da3cfc008830f00dd004600680090026218c011800f00b205e4008818a80272104006c00f00b20024006886310ba05e40328013005200ac22283c909ce294c52b8b831c5e2ec460e8c6d0b660bcc5fa81cb020600e484a8c771add00ae0078009001a218c014817900ca004c02c826300561b9c021402b801e00240068863005205e4032805900262fec57d8b051c5e307464c84e7202610f46d7859313f6042419f830109b900a60bc87650d45004e004800d10c6003c0ca818100c2016442c80290026029c06880b48027003c0308009001a218c0ca8013030100a6402844510ba34e45298a5517063074743893d1b5e22ac2c98f5513f6005416e8f49006244fa00ac31f06320054160400d805e003c02c8029001a011400884db09aa2f8432f818c801b003c02c802f23920032009c0590023111465f400d8026003c02c802f005200240088131001a2fec5828c9909d201645fd8afb183a10ac21e8431031a00ec23d802b136500ee09e813103f60162017c029001e1ba4017872f007e1e5422c8db71172120a017c029001e034c763817700b22fd45828c9909ce004c00780590052034c763817717ea2bec71785b315fa33dc5828c31183a201c078800910be216c216815b005e425415a832b01de0c6c6178564805f056c02c842d087216cc5d08a3f198e2c1c4d9802f0a5245cc2b28657107d00be2e18b97068a0da2014c00f00b2004c017803b0052015c52984ef1a7210ac0c8403b801e016441e802f801e016400986e9005e05dc02281a70f32015c3b0875b1b6e294c337867109de10ac09d402f805e003c009803b176a00fe00780c68077015c6a0402f801e004c02c846d020e031a009c00f005e004c5fa8b051932016400fcd3900c1004e007801309aa197a009c13d027e4832007c00f09a2003c0048859003e218c0bc816d1e7e148c0118013007600fc0e5853d079205f40548124807f200c3638bfb15f62bf47178cf70ac2159c108832b00e6164c7aa85c307d5) (ReplayFast.packedGroup 6 0x36bc274801b0856014c06582310902091c7fd89370cf6410a02ac0090d822b2458f8acb1a3245d2026c049009a2f2a029c00900460004360858b087a10c44d98e8d1386013c00d832b0ad21584020852503dd006e2c590f30035013e3fe8184809b000400480230e9e01840188ad11af6012c7e68acb1aba05642c58a05193226145638c1d1b5e13a421e84311366284c663834d10ce0e443ec85ee809700c45688c990092008c00080611a7204f40cd4049804607e4023c0451081010e0d486d5008500563a3874b002901160118c570061010e000820d005a08aa01fc2f506860b8c27c8e0a80732b4401bcc99006b13ac011403381c605f401e84fc80634504004400d801245cc3be87470e96003427e80ef025900be0008131029e3d340be402d8002448a006c00d0ac100ae000813d01ca04c404f40238002016200ac64b063a27ec58c8f95002900362ec82e28003000400684d0803b047c09580a1030e0b1402f81cd2039006e2f7858b003900460958010802f0a3480e40138cf2002e2d982f312ed0006004800103d231cc00980010256002c008c16b10f1002e0058009000204ac11381e902de02a47288b9b19622434487896c8017002400880010256089c0048159000207a400580910efe2b1c5688bb11af6261464c829f04860ab444481df09fa03bc0808b8f210a3ea2008c0110027000400981e880230024000811710f607a40488227189e228c3c290d902d605bc5638acb159224745d88c1d1a3224f44528011068e005c27e867b00aa2324642896124461de200bc009001600040f4809121b21e145638bb1183a2b2c6ae8d19068e005c108893d15a232642e18b0d00360f0419588b307ce13a200dc56105c6149429385ab115a2e8200bc2f50b3e3e5c48f85e705c603bc292812c80230024005800103d202443c28ac7183a24f45658d191aba2b4464c8d7b17622b2486c87af0022202c3e487cb0f9a0ba402a85ef0bce05541d284fd025a170c2b18b31124a13a4240820b0535004617a8f970bce154c17140018012024400680010022002464486831c4a201412a4011801200040488c8b00220024000800d025203145688de7158e30745d8809110061fdc3f582550152006c2f08a651f7a008c0a0821507c6141c0f0801700420862011c0090e9e03145688d7b0016170c0aa91a48037002400080c5158e2ec400680f710b60bd42cf821d01c60cf2000c00d005a008c00080990225000600480230016006c00680910206033c4c680010efe2b445658de718da22540178341068627d4169803509e10006004800b0036008c081898d001a033c0168001112a2bec5828b831c5e2ec46f38985042a09fc015803100e22674285403180121d343a4800b02060244278913b036a192a015c00b02ce040c4c687a106860c8c1b38031060a0e22000c0090e9a1d243a7800b0036008c081898d001a033c01687ef0ff600ac3d189f514822a0c5328b1311a600cc10a827f0b320d04000873b13c2042450f8e908067002c5488a8d13ca079c0b381088057002c0158022806300243a687490e9e024479b84f11d1a29bc325853305d622845cb402f8012002c081898d0122379c4ec898506ce0c1c1888313071605347bd402d8012006c403802c8057040c7a58a191442306c4f1826f05261bca00dc009001a006c12a8e25099d00a666c8b0680370024005800d02fe3b5c08180910f0e2b1c5d88215170644fc0b38acb18da2b446bd8e2f02821484177801b00463b3444b8c8901063d542c9839d172e054c06b4023801a133a00dc009001600340bf8ed7020602443c38ac7176208541e0852102821d3c712859f0b1e0dcc7bf801b0fda014a00dc00901221a7c59c807f0d01004e2048008802300b4004400b80262f2c004801300160044011801b00560962011c4ab023a047c7598c2b06aa0fcc1fa872317d20374140401b8012002c044801b100a1124009809101c21e1c5688acb1592379c68c8b1f1f6a159c05b8905120e1f5c08580308037004c5e5800900160244008811d1dae008c12c874f0efe2b2c6ae8c6d099e056404d85ed05d2359400480910e9e1dfc5688d7b02b228145658d5d0b16002c4c28de705a6006c03e84f08047004408e8ed70016201c267809b1cce002400580130022008c267811d1dae026c044880701221dfc894874903a622543e38b0515fa261467b8567010a01244d640238012002c04488070022047476b80910e9e1dfc5688acb1bce35ec68c8fb50422133c0ac8f20802700240058091002207a43c38ac715a22b2c5648bb11bce31b458f802f089220145d58905120e00a444887d11152008c009825b0d0202745328b17006201f426f8b970a0e0302018c009089202440dd4013801202443c38ac9163e40142248907159634645688de7158a022400982110ad2375c79b8221097e240c63c8749073a248c3814023801207a40488787159631b4402889115922c7c22489050fa22b446f3802917562b1c5d88b830046096c340885b00621e8c89f821509be005c278402380121f445688de7089200a44028acb1a3202440448dd71e6e008c74a8566805f002400881e901221e1c08e800b1dae2fe412d802b8056026c279402b8022133a014c009012201c457240239596346405b880722e6142401886808027))) (q (q (ReplayFast.packedGroup 6 0x2b1c5d8813d000e006c0a38207029e04e4001847b0cbe0a7c0ed8bde8037001c01940038012007c00e86c1002a1df40018ac715962b2432383a5176230746ae8b1f0bd20b8c2f6827f0a52149c2a985550656170c5868b19174223f47cb88b500360f4402a401f80121d3c42040038002002400e86c10efa2b2458f8acb1a3235745688d7b158e3074003801f007a14a40be85e90bde051c17a8cd30a86006c00181230f921f444824003801214a4001801d0d82001c2b185610082013c14c89d50499007e0048001003a1b043be8ad11af62b1c5d88007002a13f407180ef0202051c66d829c803b011c0038045003e009400e8001000e011401680a70dd60452012c0010146407200ec009002a00743a3874b004238bc5d882f3004a055c2ef812d05c500960048023002a00743a3874b004238bc60e893d005224e45d88025067e248406c88670bba048c17140298bee22c46b040258012008c0108c1d127200743a3802509de294452c8c1b189a16845988e8d06ae25ba012c0230012000400a80211c5e0bcc00e874b02b610b42b68e8d0a520b744e185a103da0144568401f8002001c0168049027a11b40958bdf03e605f41538278803b002463e8022800f00240008015000e007c0108b831c5e00740f5804b14b23134830878718f61aac32589bb19ca093a00ec0230002008400a801f009200740b78007021a098c2f84021986a008a00fc01d000e0054024801f0096294c233824a803f00240008049003a05bc00380150206043401591410e9e036c5638ad117062ec460e8d7b04e6280c89f859f042a24e463083ed004224940aa906d1659007600480231bea001a00dc0230856012408b80bf0029001e00080150206012402b8bb1000e029c375816f0521001e0118009000200540818057170609cc1378bb11c5e007401280490036007c0148007009a014c1ea83d3067e090411e84e50f4a36a45288a59183631343f482691a960b2a029c023009a00540818057170609cc717801d004a012400d801f0052001c02982b1036e0d8c1a08da900b23a1c087405986320c5c3fa80751a85014e0048023003a00940268059198e219c024801b003e00a43fa8f49000e00542728a5114aa296460d8e87189a09a40298319090e3e9c159834880b3000400a810300ae2e0c139801b136e275403c83c1004206f202bc023000e3192029c9b314663d246638b130fea219c29388d715410136024801b003e00a400a810305ed009600a81030b3e288c7a5400780460004004801f002a007400d8103009210ac014842d0872014c003815b004a2e0c7178bb104de09cc0d782330d4e42bc37a87a5019216f41b1823d06220c0c66a805b19ee44f45648268804b012400d801f0856014c003801d005200540818a27009a0cfc02b827313be27840128a8d143e167c1b18bad06060e1c1c481510f69001e00086eb02de43a468b8233000e1612026c0090046012400d801f005210e4216804d1d19015e011800900022b1c13480490036007400f842b0052056c0298439035e08cc35384891a96015a029c02300020024024801b003a007c0148439002a040c03480a7030602e4029833f00b22e0c7178bb104de09cc1b1824105660c44181805b227a0d7c134405b8012000400a81030d6a0f0466a82cb14f626143f440598002007400a8053067e060c05c80490036007c0148103144e01644f08a8d143e167c1b18bad05660c0c3ef40598046002400080a7158e09a400e805308f601a4024801b003e00a421c8015020609bc13982411a96015c35385ac80af008c0048ac714e6289c21c842d002a1dfc2b485630bc60c2a029c0230002029c024801b003e00a421c842d002a040c74689d700a62e0c03c80e904e5014e00080230012012400d801f005210e42168e8d014e013656385a08053008c0958016803f008c0008015003a006c2f88c34803b210400dc0090002008c00a8103009200740f5813d08da04ac19d82af0036374c272401b8012000400a8103003a07ac2368049025604f419d801b1aa60bec00f8273055e1d3c0ac89c504720f94226840b038e0ca44f4401f8012000400a81eb027a1d3c4ed8b8319f62b1c0e3877f03b608ba00ec023003a32d4004800100362f64232874f0efe1a9c48d401d8046000400480150092006c627824b020610e4216815b003a2b1c5658b831c5e2ec468c8273140644fc2cf89b31d1a284c055834f06c60acc1888c250d6a335200ec02300120004024801b189e10b421c824b0e9e44a43bf86a70d6a007423d85ac803b00540818e8d01b60c7200dc009002a040c8a080db158e2e0c5d88c1d04e644fc10a859f127224f463086611ca6249401488b2802b01245e5800100460024024801b1082014c00e806100da202422286c1003e294c52a8a59183a3a1c58f8c4d1b5e4014482909f002a1df200fc0230002012400d8053003e0076000811f108204f4026805b0039014e00080230012006c024806d00c23d445688c9909de0024000802300c201b47a88ad11932012c5638b8308560134071820f04e607cc193404d800204f4116404b9a72008a00dc02300020184024811100622b4464c804d009634e409e808b02de2f2c0118001001200c45688c991a7204f46bd874f038e076c54a8159159634646ae8ac7183a) (ReplayFast.packedGroup 6 0x29447178c1d1836005c49c893d123a22a400d86a7011a00bc37a8083007628d40098d67009e2cb40a9847b06ae33ba00dc005010a016402980af0b05005e002808500b202fa005c0bd23c600dc58240058072002c0028061003e013403b80170036040c029807304ae016c27c81af1db6085200fc07100c2007c0298073013601bc02f807f01620354043401f80c2007c5fa8afb160a2e0c7178c9905e602b40148025020609bc26e8e9104d60042014c061003e2fd45828c99015a2bec71782f30b6630c460e8bb1100e003c01f803d127224f40158033013e321c0148977160e0b7403a8e74806700fc030891f0dfa248c171855d0656412c0198d2c80571be404e401f801e00fc01e8061003e040c0088021813a1bec1378b830041007e036807100a201fc012801d00aa018c032806b003e00ac1ec892e80c701b401681c300c6023c02e402384c6008a001c0030591019e00182a88003000c00080668033000400180188183008c000800305b102fe00186288177000400180ba80df0004001806e8013418400440bd8bfe002205bc0010cbd02d6000868a816700042f840b18006000416640af8002000c12440ada46e008a055c003042502a6000873080c3000403040a79d020022052c0010729028e000820c8143165c011409f9c0e002204ec00320bd026e00080030371009e00180268133000c05240979c66002204ac0031a0d024e00081a28123000400181a0811f000c00090a4811b000436a408b800605c2044c0031e45021e0018e92810b3d44004408380061daa040c0030a7901fe0018c6880fb000c445407b800207ca03cc0011be501de000846c80e70004375407180061dda036c00302d901ae000808c80cb00040c1405f8792008a02ec0010455016e000823280b3000405340578006184202ac0031c85014e001817480a3000c0b5404f89c2008a026c0010279012620f8008808f000c07a40458196008a021c6c1001101063558008807f1ad4004403d8d52002201dc74d001100ce21c802280631114011402f8f0a0022015c0030b4d007e00185a4803b000c307401b80120004001800b000a018409e846d002e040c00787830d4e1aa435a823320be06bc37b82731b4209fa00bc001000611b409e816d0eee320401680bb04662f7c85781f305464074141828107f21c1c19b8001000604f417f87e10fce184a006c00320be1d5c1e08abb157e29a40f88afb1c5e2ec460e82f31d320b8a005c023001200040018061000a13ac5298a57183a31b4007800d0016029c00887490e9a2acc32c8017127a18a200bc0230792165c00ac003039500463c18008801700040118009000a01842758a5718da00340078a551d0e294460d8a531c5e1aa435a87830e92192c6ef80110016008c0a9807505ba33bc5c6831f067e3922008c8010fea331c1a182f30b660b444bb400d804600240018001001e1a9c030813d0022165c766889b0f061d243a6800d02ea0b0a006c0090d6a16fa002c8410012008c0018001001e1a9c44580f500c21e0c3a28005000e00342cb817504921842006d2250069001e0018350800b000c011800100c204f423680110b2e00bc11940038046315c01880030d4e0012001c02300020124001816f014e001c0fe802d003a08cc1158caf08e207cc1f8817d0eda070a002c0010012008c0068015003a00c400b8049000605bc053800703fa11140e781170efa2ef43a3874b1152229c00d84e714a6294452a8e2f18362c7c002890510ca3ab200dc0010046005400b8049000e000c0e7811702de029c0fe801d003628ea006c0010012007401880170092000c0b780a7000e07f43f987ff001a1aac35b8e2911ea0f8c27c893d14f20b8a006c0010012008c00e8031002e0124001816f014e001c0fe8445039e045c00a877d0e8e1d2c006833f09ce294c5288e2f183a306c00280130bca33ba006c0010046005400b8049000e000c0e7811702de029c0fe801d001a006e8098a5314a238bc60e8c1b050a004c1a1815719dd003600b801d1476363400640178002000c0538007008500360118001000601240b780a7000e07f40e78117003a1fcc00a837d01c606ac3ff8445005a28ec49e8b3d16762a3458f803f216a2402001c003001a2b42001c003001b326400b40038012007400188090d82005453d8a910019005e01180031a720072001c02300120074360901500120004001847b0cbe0124095813d003a001c016810517be07dc0f981f51c6605f41ef8dd90d15000e001801b0012005c3a5801e80370004024812b027a001c09c815904f208a40be40178012008c024812b003e1d3c00b80010012008c00f87470e9e000c024812b027a0074360802b050a2d0459e8b3b19322a3458f9013003628ec01989072162013c58b4033804600040048049025609e405e8007005a00740e08d8b03ee0a8471982828057001c0168015003a21941a1802b147624f45a08b3d13b22a347a5803f030e116a015c0230a3a404a00fc009004600743608c5880070024000800710820074360801f0efa2b2458f8acb1aba2b1c60e801500061494019803d005611ec32f803b031900f617a8f970bcd00ce0118049189d00ae00480230c921b0449e8939115624945968b2f07ae013c218869c80070024000801d0d82007c3be8ad11af6)) (q (ReplayFast.packedGroup 4 0x241422d8687023209fc37b809c801b000c004807100da004400680930176094c05b4011814601e480e400d800e00140018009001e2fec57e8b1f15f630740058043005e200c01680a7001a19ec34389050856011402d809705460a0a007c02d00e2047c037800f190232b405a80a500ba025c34a80491286211c0448960801f047c038806504a202a404a400b80da2b2c636800b17f6000602980590182070c03d800080172b2c636811f17f601ba004c003000a00e4042800f00220024037804101c60082003c003000a001c005808500a201b4009400b800e000c048807100da01fc028801d000a021403780d5004e04d2003c051000601b40028ac715962ec468c80070016004e02c808b0385002e002800300ce01c4036807f00a200742c380550a46024402188090ace01a42a2827e800f2b4464c8ac70122012c059801280070014005804700fa001c00a80850022014c02c874500ae02040e180a1000500565658c6d17f6226c0298059100a02aa003c007001700e4005401380a20432005c0050026002c0484013800a0214029800b00260054011810c802b004c081803514a638bc7a58b8314a233ec60e80050016021402c80bf020631dc89f80051b5e3ef474885b306d20a1401d801880270014005807f010a0054095804b14a6) (ReplayFast.packedGroup 2 0x62104001806d000a001c004800f000200140018009000e002c401804317f600bc5828afd186233dc0068069009a01947ac8567006202e4177868501320c7a006c007000a000c004800f17f62bf458f8afb1762002c021802f100601b4006803100be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700048 : (runProg 6 (evenMask 217) (s700048,get4 s700048 0) p700048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.filledC 31 (by decide))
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
  intro h16 h24 h30 h40 h46 h63 h64 h80 h95 h116 h118 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u31 := (R u95 Z1553 95)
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
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s700048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z562 u73 73),Z3503,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1323 89),Z2020⟩,⟨⟨Z157,(R u127 Z2828 127),Z157,Z157⟩,⟨(R Z718 u80 80),Z3666,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u25 Z1466 25),(R u41 Z2174 41)⟩,⟨⟨Z266,(R Z3075 u64 64),Z266,Z266⟩,⟨Z989,Z3830,Z989,Z989⟩,Z1729,(R u41 Z2295 41)⟩,⟨⟨Z353,Z3335,Z353,Z353⟩,Z1161,(R Z1868 u116 116),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z591 u16 16),Z3533,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u95 (R u89 Z1379 89) 95),Z2063⟩,⟨⟨Z182,(R u118 Z2882 118),Z182,Z182⟩,⟨Z761,Z3699,Z761,Z761⟩,Z1536,(R u105 Z2211 105)⟩,⟨⟨Z288,Z3114,Z288,Z288⟩,⟨(R Z1015 u24 24),Z3861,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R Z1763 u97 97),Z2364⟩,⟨⟨Z398,Z3378,Z398,Z398⟩,Z1229,Z1906,(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u118 Z2775 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z628,Z3575,Z628,Z628⟩,Z1409,Z2080⟩,⟨⟨(R u1 Z201 1),Z2988,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z908 u17 17),Z3755,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u95 Z1581 95),Z2240⟩,⟨⟨Z305,Z3190,Z305,Z305⟩,⟨Z1045,Z3879,Z1045,Z1045⟩,Z1801,Z2380⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,Z1245,(R u118 Z1956 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z669 u73 73),Z3635,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1434,(R u41 Z2127 41)⟩,⟨⟨Z244,(R u127 Z3032 127),Z244,Z244⟩,⟨Z944,Z3783,Z944,Z944⟩,(R u95 Z1600 95),Z2264⟩,⟨⟨Z329,(R (R u127 Z3258 127) u128 128),Z329,Z329⟩,⟨Z1101,Z3915,Z1101,Z1101⟩,(R Z1839 u40 40),(R u127 Z2414 127)⟩,⟨⟨Z519,Z3455,Z519,Z519⟩,Z1288,Z1993,(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2648,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z569,Z3510,Z569,Z569⟩,(R u25 Z1343 25),Z2024⟩,⟨⟨Z161,Z2832,Z161,Z161⟩,⟨Z722,Z3672,Z722,Z722⟩,(R u89 Z1480 89),(R u41 Z2183 41)⟩,⟨⟨Z270,Z3081,Z270,Z270⟩,⟨Z997,Z3843,Z997,Z997⟩,(R Z1737 u33 33),(R u105 Z2308 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3341,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R (R Z1170 u24 24) u31 31),Z1873,Z2462⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2724 113),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z612 u80 80),Z3539,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1383 89),Z2067⟩,⟨⟨Z186,Z2958,Z186,Z186⟩,⟨Z768,Z3706,Z768,Z768⟩,Z1540,Z2228⟩,⟨⟨Z292,(R u127 Z3134 127),Z292,Z292⟩,⟨Z1023,Z3866,Z1023,Z1023⟩,Z1772,Z2368⟩,⟨⟨(R Z403 u80 80),Z3394,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1233,(R Z1920 u97 97),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u118 Z2779 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z639 u9 9),Z3582,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1414,(R u41 Z2090 41)⟩,⟨⟨(R u1 Z211 1),Z2999,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z923,Z3760,Z923,Z923⟩,(R u95 Z1585 95),Z2245⟩,⟨⟨Z309,(R u118 Z3202 118),Z309,Z309⟩,⟨Z1057,Z3897,Z1057,Z1057⟩,(R Z1813 u97 97),Z2386⟩,⟨⟨Z500,Z3434,Z500,Z500⟩,Z1249,(R u118 Z1960 118),(R u49 Z2576 49)⟩⟩,⟨⟨⟨Z141,(R Z2809 u63 63),Z141,Z141⟩,⟨(R (R Z692 u16 16) u30 30),Z3642,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1438,(R u105 Z2146 105)⟩,⟨⟨Z251,(R u127 Z3042 127),Z251,Z251⟩,⟨(R Z960 u17 17),Z3794,(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2268⟩,⟨⟨Z333,Z3320,Z333,Z333⟩,(R (R (R Z1119 u24 24) u30 30) u54 54),(R Z1844 u40 40),(R u127 Z2418 127)⟩,⟨⟨Z530,Z3462,Z530,Z530⟩,(R u25 Z1296 25),(R Z1999 u40 40),(R Z2626 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2692 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z580,Z3521,Z580,Z580⟩,(R u25 Z1356 25),Z2028⟩,⟨⟨Z174,(R (R (R Z2861 u40 40) u54 54) u64 64),Z174,Z174⟩,⟨Z737,Z3679,Z737,Z737⟩,(R u89 Z1490 89),(R u105 Z2197 105)⟩,⟨⟨Z277,(R (R Z3099 u116 116) u128 128),Z277,Z277⟩,⟨Z1004,Z3850,Z1004,Z1004⟩,Z1752,(R u105 Z2319 105)⟩,⟨⟨Z380,Z3351,Z380,Z380⟩,(R Z1174 u31 31),Z1881,(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u118 Z2764 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z616 u80 80),Z3553,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1401,Z2071⟩,⟨⟨Z190,Z2965,Z190,Z190⟩,⟨Z894,Z3721,Z894,Z894⟩,Z1544,Z2232⟩,⟨⟨Z296,Z3158,Z296,Z296⟩,⟨Z1036,Z3871,Z1036,Z1036⟩,Z1785,Z2372⟩,⟨⟨Z470,Z3412,Z470,Z470⟩,Z1237,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z113,(R u118 Z2783 118),Z113,Z113⟩,⟨Z646,Z3614,Z646,Z646⟩,Z1426,(R u105 Z2106 105)⟩,⟨⟨(R u65 Z221 65),Z3019,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z931 u81 81),Z3764,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u127 (R u95 Z1589 95) 127),Z2256⟩,⟨⟨Z316,(R u127 Z3248 127),Z316,Z316⟩,⟨Z1070,Z3903,Z1070,Z1070⟩,Z1820,Z2397⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,(R u25 Z1256 25),(R u118 Z1969 118),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z149,Z2817,Z149,Z149⟩,⟨(R (R Z696 u30 30) u46 46),Z3652,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,Z1442,(R u105 Z2150 105)⟩,⟨⟨Z258,Z3052,Z258,Z258⟩,⟨Z969,Z3820,Z969,Z969⟩,(R u95 Z1633 95),Z2272⟩,⟨⟨Z341,Z3324,Z341,Z341⟩,(R u118 Z1128 118),Z1851,(R u127 Z2425 127)⟩,⟨⟨(R Z538 u9 9),Z3467,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u89 Z1315 89),Z2003,Z2636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2699 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z587 u16 16),Z3527,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1369 89),Z2059⟩,⟨⟨Z178,(R (R (R Z2865 u24 24) u40 40) u64 64),Z178,Z178⟩,⟨(R Z746 u16 16),Z3684,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1529,(R u105 Z2207 105)⟩,⟨⟨Z284,(R (R Z3103 u116 116) u128 128),Z284,Z284⟩,⟨(R Z1011 u24 24),Z3856,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1756,Z2357⟩,⟨⟨Z389,Z3370,Z389,Z389⟩,Z1186,(R Z1897 u33 33),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u118 Z2771 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z621,Z3560,Z621,Z621⟩,Z1405,Z2075⟩,⟨⟨Z194,Z2984,Z194,Z194⟩,⟨Z901,Z3733,Z901,Z901⟩,Z1549,Z2236⟩,⟨⟨Z300,(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),Z300,Z300⟩,⟨(R Z1040 u116 116),Z3875,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1796,Z2376⟩,⟨⟨(R Z480 u9 9),Z3418,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1241,(R (R Z1949 u46 46) u54 54),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2787,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z653,Z3618,Z653,Z653⟩,Z1430,(R u41 Z2120 41)⟩,⟨⟨(R u65 Z232 65),(R Z3023 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z936,Z3771,Z936,Z936⟩,(R u95 Z1596 95),Z2260⟩,⟨⟨Z320,(R u127 (R u95 Z3253 95) 127),Z320,Z320⟩,⟨Z1084,Z3909,Z1084,Z1084⟩,Z1827,Z2410⟩,⟨⟨(R Z510 u73 73),Z3449,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1272 89),Z1988,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z153,(R u127 Z2821 127),Z153,Z153⟩,⟨Z705,Z3658,Z705,Z705⟩,Z1446,Z2169⟩,⟨⟨Z262,Z3068,Z262,Z262⟩,⟨Z981,Z3826,Z981,Z981⟩,Z1712,(R u41 Z2288 41)⟩,⟨⟨Z346,Z3328,Z346,Z346⟩,(R u118 Z1139 118),Z1862,Z2430⟩,⟨⟨Z546,Z3495,Z546,Z546⟩,(R u89 Z1319 89),Z2016,Z2640⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z564 u73 73),Z3505,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1324 89),Z2021⟩,⟨⟨Z158,Z2829,Z158,Z158⟩,⟨(R Z719 u80 80),Z3668,(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R Z1471 u30 30) u31 31),Z2177⟩,⟨⟨Z267,Z3076,Z267,Z267⟩,⟨Z991,Z3831,Z991,Z991⟩,Z1730,(R Z2300 u46 46)⟩,⟨⟨Z354,Z3337,Z354,Z354⟩,Z1164,(R Z1869 u116 116),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z593,Z3534,Z593,Z593⟩,(R u95 (R u89 Z1380 89) 95),Z2064⟩,⟨⟨Z183,(R (R Z2891 u116 116) u128 128),Z183,Z183⟩,⟨(R u95 Z762 95),Z3701,(R u95 Z762 95),(R u95 Z762 95)⟩,Z1537,(R u105 Z2212 105)⟩,⟨⟨Z289,Z3115,Z289,Z289⟩,⟨Z1017,Z3862,Z1017,Z1017⟩,Z1765,Z2365⟩,⟨⟨(R Z400 u80 80),Z3384,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1230,Z1911,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u118 Z2776 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z632,Z3577,Z632,Z632⟩,Z1411,Z2082⟩,⟨⟨(R u1 Z205 1),(R Z2993 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z920,Z3756,Z920,Z920⟩,(R u95 Z1582 95),Z2241⟩,⟨⟨Z306,(R u118 Z3192 118),Z306,Z306⟩,⟨Z1046,Z3881,Z1046,Z1046⟩,Z1808,Z2381⟩,⟨⟨Z497,Z3428,Z497,Z497⟩,Z1246,Z1957,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z670 u73 73),Z3637,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1435,(R Z2143 u46 46)⟩,⟨⟨Z247,Z3033,Z247,Z247⟩,⟨Z953,Z3784,Z953,Z953⟩,Z1606,Z2265⟩,⟨⟨Z330,Z3317,Z330,Z330⟩,(R (R Z1116 u24 24) u30 30),(R Z1840 u40 40),Z2415⟩,⟨⟨Z520,Z3456,Z520,Z520⟩,(R u25 Z1290 25),Z1994,(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2650,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z573,Z3512,Z573,Z573⟩,(R u25 Z1344 25),Z2025⟩,⟨⟨Z165,(R u127 Z2833 127),Z165,Z165⟩,⟨(R Z723 u80 80),Z3674,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u95 (R u89 Z1484 89) 95),(R u41 Z2184 41)⟩,⟨⟨Z272,Z3082,Z272,Z272⟩,⟨Z998,Z3847,Z998,Z998⟩,Z1749,(R u105 Z2309 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3345,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R Z1171 u24 24),Z1874,Z2463⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2725 113),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z613 u80 80),Z3540,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1394,Z2068⟩,⟨⟨Z187,Z2959,Z187,Z187⟩,⟨(R u95 Z769 95),Z3708,(R u95 Z769 95),(R u95 Z769 95)⟩,Z1541,Z2229⟩,⟨⟨Z293,(R u127 Z3135 127),Z293,Z293⟩,⟨Z1026,Z3868,Z1026,Z1026⟩,Z1773,Z2369⟩,⟨⟨(R Z404 u80 80),Z3395,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1234,(R Z1922 u97 97),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u118 Z2780 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z640 u9 9),Z3586,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1417,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z212 1),Z3007,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z924,Z3761,Z924,Z924⟩,(R u127 (R u95 Z1586 95) 127),Z2247⟩,⟨⟨Z310,Z3203,Z310,Z310⟩,⟨Z1058,Z3898,Z1058,Z1058⟩,(R Z1815 u97 97),Z2387⟩,⟨⟨Z501,Z3436,Z501,Z501⟩,Z1250,(R u118 Z1962 118),(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z146,(R Z2813 u63 63),Z146,Z146⟩,⟨(R (R Z693 u16 16) u46 46),Z3644,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1439,(R u105 Z2147 105)⟩,⟨⟨Z255,(R u127 Z3043 127),Z255,Z255⟩,⟨(R Z962 u17 17),Z3799,(R Z962 u17 17),(R Z962 u17 17)⟩,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z2269⟩,⟨⟨Z334,Z3321,Z334,Z334⟩,(R (R (R Z1121 u24 24) u30 30) u54 54),Z1846,(R u127 Z2422 127)⟩,⟨⟨Z531,Z3463,Z531,Z531⟩,(R u25 Z1297 25),(R Z2000 u40 40),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2693 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z581,Z3522,Z581,Z581⟩,(R u25 Z1357 25),Z2029⟩,⟨⟨Z175,(R (R (R Z2862 u24 24) u54 54) u64 64),Z175,Z175⟩,⟨Z739,Z3680,Z739,Z739⟩,(R u89 Z1491 89),(R u105 Z2198 105)⟩,⟨⟨Z281,(R (R Z3100 u116 116) u128 128),Z281,Z281⟩,⟨Z1005,Z3852,Z1005,Z1005⟩,Z1753,(R u105 Z2320 105)⟩,⟨⟨Z382,Z3357,Z382,Z382⟩,(R u95 Z1179 95),Z1885,(R Z2483 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u118 Z2768 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z617 u80 80),Z3555,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1402,Z2072⟩,⟨⟨Z191,(R Z2970 u57 57),Z191,Z191⟩,⟨Z895,Z3726,Z895,Z895⟩,Z1545,Z2233⟩,⟨⟨Z297,(R (R (R Z3179 u46 46) u54 54) u64 64),Z297,Z297⟩,⟨(R Z1037 u116 116),Z3872,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z1786 u33 33),Z2373⟩,⟨⟨Z471,Z3413,Z471,Z471⟩,Z1238,(R (R Z1946 u40 40) u46 46),(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 Z2784 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z647,Z3615,Z647,Z647⟩,Z1427,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u65 Z225 65),(R (R Z3020 u57 57) u63 63),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z932 u81 81),Z3765,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u95 Z1593 95),Z2257⟩,⟨⟨Z317,(R u127 Z3249 127),Z317,Z317⟩,⟨Z1071,Z3904,Z1071,Z1071⟩,Z1821,Z2400⟩,⟨⟨(R Z507 u73 73),Z3445,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u25 Z1257 25),(R u118 Z1970 118),(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z150,(R u127 Z2818 127),Z150,Z150⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z3653,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,Z1443,(R u105 Z2151 105)⟩,⟨⟨Z259,Z3060,Z259,Z259⟩,⟨Z971,Z3821,Z971,Z971⟩,(R u95 Z1634 95),Z2273⟩,⟨⟨Z342,Z3325,Z342,Z342⟩,(R u118 Z1134 118),Z1853,Z2426⟩,⟨⟨Z543,Z3488,Z543,Z543⟩,(R u89 Z1316 89),Z2010,Z2637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u49 Z2700 49),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z588 u16 16),Z3528,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1370 89),Z2060⟩,⟨⟨Z179,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z179,Z179⟩,⟨(R (R Z747 u16 16) u31 31),Z3686,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z1530,(R u105 Z2208 105)⟩,⟨⟨Z285,(R (R Z3104 u116 116) u128 128),Z285,Z285⟩,⟨(R Z1012 u24 24),Z3857,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1757,Z2358⟩,⟨⟨Z391,Z3372,Z391,Z391⟩,(R u95 Z1191 95),Z1899,(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨⟨Z87,(R u118 Z2772 118),Z87,Z87⟩,⟨Z622,Z3561,Z622,Z622⟩,Z1406,Z2076⟩,⟨⟨(R u1 Z195 1),Z2985,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z902,Z3752,Z902,Z902⟩,Z1550,Z2237⟩,⟨⟨Z302,(R (R (R Z3183 u30 30) u46 46) u54 54),Z302,Z302⟩,⟨(R Z1041 u116 116),Z3876,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1797,Z2377⟩,⟨⟨(R Z481 u9 9),Z3420,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1242,(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z2548 u54 54)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2790,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z654,Z3619,Z654,Z654⟩,Z1431,(R u41 Z2121 41)⟩,⟨⟨(R u65 Z233 65),(R (R Z3025 u57 57) u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z941,Z3773,Z941,Z941⟩,(R u127 (R u95 Z1597 95) 127),Z2261⟩,⟨⟨Z322,(R u127 (R u95 Z3255 95) 127),Z322,Z322⟩,⟨(R Z1090 u81 81),Z3910,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1832,(R u127 Z2411 127)⟩,⟨⟨Z512,Z3451,Z512,Z512⟩,(R u89 Z1273 89),Z1989,Z2600⟩⟩,⟨⟨⟨Z154,(R u127 Z2822 127),Z154,Z154⟩,⟨Z707,Z3660,Z707,Z707⟩,Z1447,Z2170⟩,⟨⟨Z263,Z3072,Z263,Z263⟩,⟨(R Z983 u81 81),Z3827,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1723,(R u41 Z2289 41)⟩,⟨⟨Z347,Z3331,Z347,Z347⟩,(R u118 Z1140 118),(R Z1865 u116 116),Z2435⟩,⟨⟨Z547,Z3496,Z547,Z547⟩,(R u89 Z1320 89),Z2017,Z2641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2646,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z565,Z3508,Z565,Z565⟩,Z1340,Z2022⟩,⟨⟨Z159,(R u127 Z2830 127),Z159,Z159⟩,⟨(R Z720 u80 80),Z3670,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u95 (R u89 Z1474 89) 95),(R u41 Z2181 41)⟩,⟨⟨Z268,(R Z3077 u64 64),Z268,Z268⟩,⟨Z992,Z3832,Z992,Z992⟩,Z1731,(R u105 Z2303 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3339,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1167,(R Z1870 u116 116),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨Z61,(R u118 (R u113 Z2714 113) 118),Z61,Z61⟩,⟨Z595,Z3536,Z595,Z595⟩,(R u89 Z1381 89),Z2065⟩,⟨⟨Z184,Z2946,Z184,Z184⟩,⟨(R u95 Z764 95),Z3703,(R u95 Z764 95),(R u95 Z764 95)⟩,Z1538,Z2221⟩,⟨⟨Z290,(R (R Z3131 u57 57) u63 63),Z290,Z290⟩,⟨Z1018,Z3863,Z1018,Z1018⟩,Z1770,Z2366⟩,⟨⟨(R Z401 u80 80),Z3392,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1231,Z1912,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u118 Z2777 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z633,Z3579,Z633,Z633⟩,Z1412,(R u41 Z2085 41)⟩,⟨⟨(R u1 Z206 1),(R Z2994 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z921,Z3758,Z921,Z921⟩,(R u127 (R u95 Z1583 95) 127),Z2242⟩,⟨⟨Z307,(R u118 Z3193 118),Z307,Z307⟩,⟨Z1050,Z3893,Z1050,Z1050⟩,Z1809,Z2382⟩,⟨⟨Z498,Z3432,Z498,Z498⟩,Z1247,(R u118 Z1958 118),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2803,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z671,Z3639,Z671,Z671⟩,Z1436,(R u105 Z2144 105)⟩,⟨⟨Z249,Z3034,Z249,Z249⟩,⟨Z954,Z3786,Z954,Z954⟩,(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z2266⟩,⟨⟨Z331,Z3318,Z331,Z331⟩,(R (R (R Z1117 u24 24) u30 30) u54 54),(R Z1841 u40 40),(R u127 Z2416 127)⟩,⟨⟨Z522,Z3458,Z522,Z522⟩,(R u25 Z1291 25),Z1997,(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2652,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z575,Z3514,Z575,Z575⟩,(R u25 Z1345 25),Z2026⟩,⟨⟨Z172,Z2836,Z172,Z172⟩,⟨Z724,Z3675,Z724,Z724⟩,(R u95 (R u89 Z1485 89) 95),(R u41 Z2185 41)⟩,⟨⟨Z275,Z3088,Z275,Z275⟩,⟨Z999,Z3848,Z999,Z999⟩,Z1750,(R u105 Z2313 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3347,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,(R (R Z1172 u24 24) u31 31),Z1875,Z2466⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z2762 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z614 u80 80),Z3542,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1399,Z2069⟩,⟨⟨Z188,Z2963,Z188,Z188⟩,⟨(R Z772 u80 80),Z3712,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1542,Z2230⟩,⟨⟨Z294,(R u127 Z3147 127),Z294,Z294⟩,⟨Z1029,Z3869,Z1029,Z1029⟩,Z1775,Z2370⟩,⟨⟨(R Z405 u80 80),Z3397,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1235,(R Z1923 u97 97),Z2522⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u118 Z2781 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z643 u9 9),Z3591,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1418,(R u105 Z2101 105)⟩,⟨⟨(R u1 Z213 1),Z3008,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z925,Z3762,Z925,Z925⟩,(R u95 Z1587 95),Z2254⟩,⟨⟨Z314,(R u118 Z3204 118),Z314,Z314⟩,⟨(R Z1067 u17 17),Z3901,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1817 u97 97),Z2389⟩,⟨⟨Z502,Z3437,Z502,Z502⟩,Z1251,(R u118 Z1964 118),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z147,(R u127 Z2815 127),Z147,Z147⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3649,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,Z1440,(R u105 Z2148 105)⟩,⟨⟨Z256,Z3045,Z256,Z256⟩,⟨Z967,Z3803,Z967,Z967⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2270⟩,⟨⟨Z335,Z3322,Z335,Z335⟩,Z1123,Z1848,Z2423⟩,⟨⟨(R Z535 u9 9),Z3464,(R Z535 u9 9),(R Z535 u9 9)⟩,(R u25 Z1298 25),(R Z2001 u40 40),Z2634⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2694 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z585,Z3524,Z585,Z585⟩,(R Z1366 u31 31),Z2057⟩,⟨⟨Z176,(R (R (R Z2863 u24 24) u40 40) u54 54),Z176,Z176⟩,⟨Z742,Z3682,Z742,Z742⟩,(R u89 Z1492 89),(R u105 Z2199 105)⟩,⟨⟨Z282,(R Z3101 u128 128),Z282,Z282⟩,⟨Z1009,Z3854,Z1009,Z1009⟩,Z1754,(R u105 Z2321 105)⟩,⟨⟨Z383,Z3363,Z383,Z383⟩,(R u95 Z1182 95),(R Z1892 u33 33),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u118 Z2769 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z618,Z3557,Z618,Z618⟩,Z1403,Z2073⟩,⟨⟨Z192,(R Z2971 u57 57),Z192,Z192⟩,⟨Z896,Z3729,Z896,Z896⟩,Z1546,Z2234⟩,⟨⟨Z298,(R (R (R Z3180 u30 30) u54 54) u64 64),Z298,Z298⟩,⟨(R Z1038 u116 116),Z3873,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1789 u33 33),Z2374⟩,⟨⟨Z472,Z3415,Z472,Z472⟩,Z1239,(R (R Z1947 u40 40) u54 54),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 Z2785 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z648,Z3616,Z648,Z648⟩,Z1428,Z2117⟩,⟨⟨(R u65 Z227 65),(R (R Z3021 u57 57) u63 63),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z933 u81 81),Z3767,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u127 (R u95 Z1594 95) 127),Z2258⟩,⟨⟨Z318,(R u127 (R u95 Z3250 95) 127),Z318,Z318⟩,⟨Z1076,Z3907,Z1076,Z1076⟩,Z1822,(R Z2403 u63 63)⟩,⟨⟨(R Z508 u73 73),Z3446,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u25 Z1261 25),Z1972,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z151,Z2819,Z151,Z151⟩,⟨Z702,Z3654,Z702,Z702⟩,Z1444,(R u105 Z2152 105)⟩,⟨⟨Z260,Z3066,Z260,Z260⟩,⟨Z972,Z3823,Z972,Z972⟩,(R u95 Z1637 95),Z2276⟩,⟨⟨Z344,Z3326,Z344,Z344⟩,(R u118 Z1136 118),Z1857,(R u127 Z2427 127)⟩,⟨⟨Z544,Z3491,Z544,Z544⟩,(R u89 Z1317 89),Z2014,Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z2705 u54 54),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z589,Z3530,Z589,Z589⟩,(R u89 Z1371 89),Z2061⟩,⟨⟨Z180,(R u118 Z2869 118),Z180,Z180⟩,⟨(R (R Z748 u16 16) u31 31),Z3688,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z1534,(R u105 Z2209 105)⟩,⟨⟨Z286,Z3105,Z286,Z286⟩,⟨Z1013,Z3859,Z1013,Z1013⟩,(R Z1761 u97 97),Z2359⟩,⟨⟨Z392,Z3373,Z392,Z392⟩,Z1197,Z1900,(R u49 Z2490 49)⟩⟩,⟨⟨⟨Z88,(R u118 Z2773 118),Z88,Z88⟩,⟨Z626,Z3570,Z626,Z626⟩,Z1407,Z2077⟩,⟨⟨(R u1 Z199 1),Z2986,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z906 u17 17),Z3753,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1551,Z2238⟩,⟨⟨Z303,(R (R (R (R Z3184 u30 30) u46 46) u54 54) u64 64),Z303,Z303⟩,⟨Z1042,Z3877,Z1042,Z1042⟩,Z1798,Z2378⟩,⟨⟨(R Z483 u9 9),Z3422,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1243,(R u118 Z1953 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2791,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z659,Z3620,Z659,Z659⟩,Z1432,(R u41 Z2125 41)⟩,⟨⟨(R u65 Z237 65),(R u127 Z3030 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z942,Z3774,Z942,Z942⟩,(R u127 (R u95 Z1598 95) 127),Z2262⟩,⟨⟨Z326,(R u127 (R u95 Z3256 95) 127),Z326,Z326⟩,⟨(R Z1094 u81 81),Z3911,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1833,Z2412⟩,⟨⟨Z517,Z3452,Z517,Z517⟩,(R u89 Z1277 89),Z1991,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z155,Z2823,Z155,Z155⟩,⟨Z714,Z3663,Z714,Z714⟩,(R u25 Z1464 25),(R u41 Z2171 41)⟩,⟨⟨Z264,(R Z3073 u64 64),Z264,Z264⟩,⟨(R Z986 u81 81),Z3828,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1724,(R u41 Z2293 41)⟩,⟨⟨Z349,Z3332,Z349,Z349⟩,Z1142,Z1866,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z548,Z3498,Z548,Z548⟩,(R u89 Z1321 89),Z2018,Z2642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z567,Z3509,Z567,Z567⟩,Z1341,Z2023⟩,⟨⟨Z160,(R u127 Z2831 127),Z160,Z160⟩,⟨(R Z721 u80 80),Z3671,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u89 Z1479 89),(R u41 Z2182 41)⟩,⟨⟨Z269,(R Z3078 u64 64),Z269,Z269⟩,⟨Z993,Z3842,Z993,Z993⟩,(R Z1736 u33 33),(R u105 Z2307 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3340,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R Z1169 u24 24) u31 31),Z1871,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2719 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z600,Z3538,Z600,Z600⟩,(R u89 Z1382 89),Z2066⟩,⟨⟨Z185,Z2957,Z185,Z185⟩,⟨(R u95 Z767 95),Z3704,(R u95 Z767 95),(R u95 Z767 95)⟩,Z1539,Z2223⟩,⟨⟨Z291,(R u127 Z3133 127),Z291,Z291⟩,⟨Z1020,Z3865,Z1020,Z1020⟩,Z1771,Z2367⟩,⟨⟨Z402,Z3393,Z402,Z402⟩,Z1232,Z1913,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u118 Z2778 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z634,Z3581,Z634,Z634⟩,Z1413,(R u41 Z2086 41)⟩,⟨⟨(R u1 Z207 1),(R Z2997 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z922,Z3759,Z922,Z922⟩,(R u95 Z1584 95),Z2243⟩,⟨⟨Z308,(R u118 Z3201 118),Z308,Z308⟩,⟨Z1056,Z3896,Z1056,Z1056⟩,Z1810,Z2384⟩,⟨⟨Z499,Z3433,Z499,Z499⟩,Z1248,Z1959,Z2575⟩⟩,⟨⟨⟨Z139,Z2806,Z139,Z139⟩,⟨Z676,Z3641,Z676,Z676⟩,Z1437,(R u105 Z2145 105)⟩,⟨⟨Z250,Z3035,Z250,Z250⟩,⟨Z956,Z3787,Z956,Z956⟩,(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z2267⟩,⟨⟨Z332,Z3319,Z332,Z332⟩,(R (R Z1118 u24 24) u54 54),(R Z1843 u40 40),Z2417⟩,⟨⟨Z529,Z3460,Z529,Z529⟩,(R u25 Z1292 25),(R Z1998 u40 40),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2681,Z35,Z35⟩,⟨Z579,Z3515,Z579,Z579⟩,(R u25 Z1355 25),Z2027⟩,⟨⟨Z173,Z2840,Z173,Z173⟩,⟨Z735,Z3677,Z735,Z735⟩,(R u95 (R u89 Z1486 89) 95),Z2195⟩,⟨⟨Z276,Z3094,Z276,Z276⟩,⟨Z1003,Z3849,Z1003,Z1003⟩,Z1751,(R u105 Z2315 105)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3349,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R (R Z1173 u24 24) u31 31),Z1880,Z2472⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u118 Z2763 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z615,Z3543,Z615,Z615⟩,Z1400,Z2070⟩,⟨⟨Z189,Z2964,Z189,Z189⟩,⟨Z883,Z3719,Z883,Z883⟩,Z1543,Z2231⟩,⟨⟨Z295,(R Z3156 u121 121),Z295,Z295⟩,⟨Z1032,Z3870,Z1032,Z1032⟩,Z1784,Z2371⟩,⟨⟨Z459,Z3399,Z459,Z459⟩,Z1236,Z1924,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u118 Z2782 118),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z644 u9 9),Z3613,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1425,(R u105 Z2102 105)⟩,⟨⟨Z218,Z3009,Z218,Z218⟩,⟨Z926,Z3763,Z926,Z926⟩,(R u127 (R u95 Z1588 95) 127),Z2255⟩,⟨⟨Z315,(R Z3207 u128 128),Z315,Z315⟩,⟨(R Z1068 u17 17),Z3902,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1818,Z2391⟩,⟨⟨Z503,Z3439,Z503,Z503⟩,Z1252,(R u118 Z1967 118),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z148,Z2816,Z148,Z148⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z3651,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,Z1441,(R u105 Z2149 105)⟩,⟨⟨Z257,(R Z3049 u121 121),Z257,Z257⟩,⟨Z968,Z3806,Z968,Z968⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2271⟩,⟨⟨Z336,Z3323,Z336,Z336⟩,(R u118 Z1125 118),Z1849,(R u127 Z2424 127)⟩,⟨⟨(R Z536 u9 9),Z3465,(R Z536 u9 9),(R Z536 u9 9)⟩,(R Z1314 u30 30),(R Z2002 u40 40),Z2635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2698 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z586 u16 16),Z3525,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u95 (R u89 Z1368 89) 95),Z2058⟩,⟨⟨Z177,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z177,Z177⟩,⟨(R (R Z745 u16 16) u31 31),Z3683,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,Z1528,(R u105 Z2200 105)⟩,⟨⟨Z283,(R Z3102 u116 116),Z283,Z283⟩,⟨(R Z1010 u24 24),Z3855,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1755,Z2326⟩,⟨⟨Z386,Z3366,Z386,Z386⟩,(R u95 Z1185 95),(R Z1896 u33 33),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 Z2770 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z620,Z3559,Z620,Z620⟩,Z1404,Z2074⟩,⟨⟨Z193,Z2983,Z193,Z193⟩,⟨Z899,Z3730,Z899,Z899⟩,Z1548,Z2235⟩,⟨⟨Z299,(R (R (R Z3181 u30 30) u46 46) u64 64),Z299,Z299⟩,⟨(R Z1039 u116 116),Z3874,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1791 u33 33),Z2375⟩,⟨⟨Z476,Z3417,Z476,Z476⟩,Z1240,(R (R (R Z1948 u40 40) u46 46) u54 54),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 Z2786 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z652,Z3617,Z652,Z652⟩,Z1429,(R u41 Z2119 41)⟩,⟨⟨(R u65 Z231 65),(R (R Z3022 u57 57) u63 63),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z934 u81 81),Z3769,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u127 (R u95 Z1595 95) 127),Z2259⟩,⟨⟨Z319,(R u127 Z3251 127),Z319,Z319⟩,⟨Z1082,Z3908,Z1082,Z1082⟩,Z1826,(R Z2408 u63 63)⟩,⟨⟨(R Z509 u73 73),Z3447,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1977,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z152,Z2820,Z152,Z152⟩,⟨Z704,Z3656,Z704,Z704⟩,Z1445,(R u105 Z2153 105)⟩,⟨⟨Z261,Z3067,Z261,Z261⟩,⟨Z980,Z3824,Z980,Z980⟩,(R (R Z1658 u80 80) u128 128),(R u41 Z2287 41)⟩,⟨⟨Z345,Z3327,Z345,Z345⟩,(R u118 Z1137 118),Z1859,(R u127 Z2428 127)⟩,⟨⟨Z545,Z3493,Z545,Z545⟩,(R u89 Z1318 89),Z2015,Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z590 u16 16),Z3531,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u95 (R u89 Z1378 89) 95),Z2062⟩,⟨⟨Z181,(R u118 Z2870 118),Z181,Z181⟩,⟨(R (R Z749 u16 16) u31 31),Z3697,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,Z1535,(R u105 Z2210 105)⟩,⟨⟨Z287,Z3113,Z287,Z287⟩,⟨(R Z1014 u24 24),Z3860,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R Z1762 u97 97),Z2363⟩,⟨⟨Z395,Z3375,Z395,Z395⟩,Z1228,Z1901,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u118 Z2774 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z627,Z3572,Z627,Z627⟩,Z1408,Z2078⟩,⟨⟨(R u1 Z200 1),Z2987,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z907 u17 17),Z3754,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1552,Z2239⟩,⟨⟨Z304,(R u118 Z3189 118),Z304,Z304⟩,⟨Z1044,Z3878,Z1044,Z1044⟩,Z1799,Z2379⟩,⟨⟨(R Z484 u9 9),Z3424,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1244,Z1955,(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z667 u73 73),Z3632,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1433,(R u41 Z2126 41)⟩,⟨⟨(R u65 Z238 65),(R u127 Z3031 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z943,Z3776,Z943,Z943⟩,(R u127 (R u95 Z1599 95) 127),Z2263⟩,⟨⟨Z328,(R u127 (R u95 Z3257 95) 127),Z328,Z328⟩,⟨Z1095,Z3914,Z1095,Z1095⟩,Z1838,Z2413⟩,⟨⟨Z518,Z3454,Z518,Z518⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z1992,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z156,(R u127 Z2827 127),Z156,Z156⟩,⟨Z716,Z3665,Z716,Z716⟩,(R u25 Z1465 25),(R u41 Z2173 41)⟩,⟨⟨Z265,(R Z3074 u64 64),Z265,Z265⟩,⟨(R Z988 u81 81),Z3829,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1725,(R u41 Z2294 41)⟩,⟨⟨Z352,Z3333,Z352,Z352⟩,Z1148,(R Z1867 u116 116),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,(R u89 Z1322 89),Z2019,Z2643⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700048 ok700048)
