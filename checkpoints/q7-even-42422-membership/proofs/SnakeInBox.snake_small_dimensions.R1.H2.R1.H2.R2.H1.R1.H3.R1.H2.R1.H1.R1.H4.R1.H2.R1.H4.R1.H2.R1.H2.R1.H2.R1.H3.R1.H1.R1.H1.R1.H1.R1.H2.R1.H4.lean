import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7315693637) (lf 57349) (lf 57349)) (node (lf 120409073901723) (lf 1153060609606779068) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655831) (lf 3178861) (lf 3825655831) (lf 3825655831)) (lf 131406606491851)) (node (node (lf 1812045835) (lf 16040943787) (lf 1812045835) (lf 1812045835)) (node (lf 1008893188419813520) (lf 3514795) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 12550758555) (lf 1671244) (lf 12550758555) (lf 12550758555)) (lf 9003002018649834291348)) (node (node (lf 1171471) (lf 202317723713644) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 3211559) (lf 828759099802173604) (lf 828759099802173604)) (lf 21475344440) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 13872496543863466033208) (lf 117108525703317) (lf 117108525703317)) (node (lf 131403519221931) (lf 3342663) (lf 131403519221931) (lf 131403519221931)) (lf 50033081278475) (lf 69825498701915))) (node (node (node (lf 4630683653) (lf 7986798663) (lf 4630683653) (lf 4630683653)) (node (lf 10478164998020038606868) (lf 14093884494345342271550) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12282290327) (lf 3178869) (lf 12282290327) (lf 12282290327)) (lf 114912858284177)) (node (node (lf 13624270987) (lf 62129722466349) (lf 13624270987) (lf 13624270987)) (node (lf 99517413531813) (lf 3326221) (lf 99517413531813) (lf 99517413531813)) (lf 8389107741) (lf 16577667287)) (node (node (lf 43433863667727) (lf 68727597867061) (lf 43433863667727) (lf 43433863667727)) (node (lf 129204227498123) (lf 3457325) (lf 129204227498123) (lf 129204227498123)) (lf 125907571875973) (lf 14832853147)) (node (node (lf 30238650327047) (lf 69827377979451) (lf 30238650327047) (lf 30238650327047)) (node (lf 97318524526761) (lf 3408207) (lf 97318524526761) (lf 97318524526761)) (lf 59929625469003) (lf 105785658223678075989245982))) (node (node (node (lf 2617434119) (lf 16711999657) (lf 2617434119) (lf 2617434119)) (node (lf 34636696870927) (lf 9445881521099197104318) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279021593) (lf 3473785) (lf 66524279021593) (lf 66524279021593)) (lf 8855378520966094717072)) (node (node (lf 42333143965709) (lf 62129856700463) (lf 42333143965709) (lf 42333143965709)) (node (lf 56628540153895) (lf 3162391) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022027194524) (lf 53332287332425)) (node (node (lf 113810124955783) (lf 139104664330421) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318390292645) (lf 3424565) (lf 97318390292645) (lf 97318390292645)) (lf 12027736550504854511622) (lf 68725987057749)) (node (node (lf 963870386419851398) (lf 140204578791611) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 483383) (lf 3490135) (lf 483383) (lf 483383)) (lf 121509793849485) (lf 9371954918371161194654))) (node (node (node (lf 1677860869) (lf 1117024664419893416) (lf 1677860869) (lf 1677860869)) (node (lf 12819095703) (lf 1157563659344281824) (lf 12819095703) (lf 12819095703)) (node (lf 4094124059) (lf 3506557) (lf 4094124059) (lf 4094124059)) (lf 6241820741)) (node (node (lf 112711552835723) (lf 132507192058031) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035923583082487942) (lf 3391773) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216607263) (lf 119311441666201)) (node (node (lf 11879456909) (lf 13798732086115580952630) (lf 11879456909) (lf 11879456909)) (node (lf 34637770743823) (lf 3326271) (lf 34637770743823) (lf 34637770743823)) (lf 5973286981) (lf 123709890928845)) (node (node (lf 1269787) (lf 14020088513050675347548) (lf 1269787) (lf 1269787)) (node (lf 7852171285) (lf 3473761) (lf 7852171285) (lf 7852171285)) (lf 61028197523471) (lf 15101305041)))) (node (node (node (node (lf 1106053) (lf 6778560549) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 69827243728991) (lf 1286173) (lf 1286173)) (node (lf 7986470967) (lf 3211631) (lf 7986470967) (lf 7986470967)) (lf 8781650092566125297862)) (node (node (lf 2885804043) (lf 1126030764498567338) (lf 2885804043) (lf 2885804043)) (node (lf 123155772539024) (lf 3211529) (lf 123155772539024) (lf 123155772539024)) (node (lf 1548349) (lf 2031736) (lf 1548349) (lf 1548349)) (lf 7986683991)) (node (node (lf 17043571204103) (lf 24696987758) (lf 17043571204103) (lf 17043571204103)) (node (lf 58827026571307) (lf 3408169) (lf 58827026571307) (lf 58827026571307)) (lf 55530505183301) (lf 8255152219)) (node (node (lf 99516339626117) (lf 16712130805) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015105904807) (lf 3490121) (lf 105015105904807) (lf 105015105904807)) (lf 120410416455883) (lf 53332690001951))) (node (node (node (lf 13221601413) (lf 1958119) (lf 13221601413) (lf 13221601413)) (node (lf 10537361549) (lf 141304358985919) (lf 10537361549) (lf 10537361549)) (node (lf 3825655849) (lf 3309941) (lf 3825655849) (lf 3825655849)) (lf 123709085556937)) (node (node (lf 7453250302387237781643) (lf 68726792233005) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125906229469349) (lf 3375377) (lf 125906229469349) (lf 125906229469349)) (lf 68723570745373) (lf 14967038103)) (node (node (lf 96216999387275) (lf 68727329169461) (lf 96216999387275) (lf 96216999387275)) (node (lf 1053944579064422538) (lf 3408175) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1026937276964864197) (lf 16846119115)) (node (node (lf 10256777044238889312262) (lf 69827243630683) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132503030849705) (lf 3539279) (lf 132503030849705) (lf 132503030849705)) (lf 59928551661581) (lf 140202833862871))) (node (node (node (lf 11208351879) (lf 16175112361) (lf 11208351879) (lf 11208351879)) (node (lf 52228882882575) (lf 141304359002353) (lf 52228882882575) (lf 52228882882575)) (node (lf 136901614297241) (lf 3187075) (lf 136901614297241) (lf 136901614297241)) (lf 745557)) (node (node (lf 42334217674757) (lf 69826438291535) (lf 42334217674757) (lf 42334217674757)) (node (lf 10847144912192706764806) (lf 3293463) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 8523341883) (lf 48933972287513)) (node (node (lf 7600770206283894702214) (lf 2023543) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915460059277) (lf 3178809) (lf 103915460059277) (lf 103915460059277)) (lf 127008023060679) (lf 68725987057693)) (node (node (lf 5972893719) (lf 1144052309766652090) (lf 5972893719) (lf 5972893719)) (node (lf 1532087) (lf 3277145) (lf 1532087) (lf 1532087)) (lf 990906280989769924) (lf 1585320401457348696))) (node (node (node (lf 4899151877) (lf 8255283307) (lf 4899151877) (lf 4899151877)) (node (lf 8191210140077751713934) (lf 3219847) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8254906427) (lf 3441023) (lf 8254906427) (lf 8254906427)) (lf 5704818709)) (node (node (lf 95118293082253) (lf 140203773485263) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751782949) (lf 3522845) (lf 2751782949) (lf 2751782949)) (lf 140200551866527) (lf 123709622493337)) (node (node (lf 1220629) (lf 136905775440087) (lf 1220629) (lf 1220629)) (node (lf 61027123585063) (lf 3440961) (lf 61027123585063) (lf 61027123585063)) (lf 119311039013063) (lf 123709890863261)) (node (node (lf 50029725442059) (lf 14020088509751603462204) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622741) (lf 3162467) (lf 12416622741) (lf 12416622741)) (lf 12322920480632667160590) (lf 17248821457)))) (node (node (node (node (lf 1089541) (lf 1876133) (lf 1089541) (lf 1089541)) (node (lf 51129237069837) (lf 69826975227999) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123407757334) (lf 3309935) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8781650092566125265038)) (node (node (lf 5033517067) (lf 68726792478797) (lf 5033517067) (lf 5033517067)) (node (lf 55528357437477) (lf 3391755) (lf 55528357437477) (lf 55528357437477)) (lf 33539064438813) (lf 7986733143)) (node (node (lf 43432789811215) (lf 16175194289) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827026554891) (lf 3522857) (lf 58827026554891) (lf 58827026554891)) (lf 55531042021381) (lf 6376087579)) (node (node (lf 954862087519273109) (lf 16712130745) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015105872015) (lf 3260747) (lf 105015105872015) (lf 105015105872015)) (lf 120410282221707) (lf 69825364451407))) (node (node (node (lf 882795696851353733) (lf 16040911047) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 14832345237) (lf 140204578889951) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136281) (lf 3228023) (lf 66524279136281) (lf 66524279136281)) (lf 123709085556881)) (node (node (lf 42332338626571) (lf 69826572574827) (lf 42332338626571) (lf 42332338626571)) (node (lf 125905692565637) (lf 3490065) (lf 125905692565637) (lf 125905692565637)) (lf 139100906021021) (lf 9076798002144061472918)) (node (node (lf 113809185431687) (lf 13724918087123332661300) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538124849165) (lf 3522863) (lf 33538124849165) (lf 33538124849165)) (lf 1630279) (lf 1810525)) (node (node (lf 118208171548823) (lf 13946297033705294348346) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833297) (lf 3277139) (lf 132503030833297) (lf 132503030833297)) (lf 12249124496039062568972) (lf 140202699612367))) (node (node (node (lf 13356032135) (lf 16712081609) (lf 13356032135) (lf 13356032135)) (node (lf 10551960965571011592206) (lf 141304358904033) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136901614182553) (lf 3277179) (lf 136901614182553) (lf 136901614182553)) (lf 1794261)) (node (node (lf 81000834017446539126980612) (lf 110621361578709332567834702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338443943) (lf 3522841) (lf 127005338443943) (lf 127005338443943)) (lf 4228243487) (lf 66526963769369)) (node (node (lf 1187857) (lf 66528440279127) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 3359035) (lf 846773498580123812) (lf 846773498580123812)) (lf 118211393151111) (lf 68725718491165)) (node (node (lf 5973155865) (lf 68727732084797) (lf 5973155865) (lf 5973155865)) (node (lf 3825639461) (lf 3244381) (lf 3825639461) (lf 3825639461)) (lf 990904631520952460) (lf 193520556802136))) (node (node (node (lf 4899282961) (lf 7449960523) (lf 4899282961) (lf 4899282961)) (node (lf 10671562897) (lf 3285391) (lf 10671562897) (lf 10671562897)) (node (lf 94905178124558541550600218) (lf 1179664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14564368581)) (node (node (lf 112710479093893) (lf 140203773452463) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168335525) (lf 3490079) (lf 101716168335525) (lf 101716168335525)) (lf 140200551768223) (lf 136904298930377)) (node (node (lf 46731190509573) (lf 1144050661371723990) (lf 46731190509573) (lf 46731190509573)) (node (lf 11142328850567594852390) (lf 3547567) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14027399365) (lf 139103053717661)) (node (node (lf 10404224882845128286218) (lf 139105067245789) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16443220149) (lf 3309923) (lf 16443220149) (lf 16443220149)) (lf 114912858300615) (lf 876647)))) (node (node (node (node (lf 565253) (lf 1892455) (lf 565253) (lf 565253)) (node (lf 51131384569877) (lf 14093884496544902529118) (lf 51131384569877) (lf 51131384569877)) (node (lf 16577405111) (lf 3457393) (lf 16577405111) (lf 16577405111)) (lf 132505178595533)) (node (node (lf 11476770955) (lf 62129722662989) (lf 11476770955) (lf 11476770955)) (node (lf 55528894275589) (lf 3178765) (lf 55528894275589) (lf 55528894275589)) (lf 4094074909) (lf 7986667543)) (node (node (lf 43433863536651) (lf 1153054011731607728) (lf 43433863536651) (lf 43433863536651)) (node (lf 102816082665643) (lf 3309867) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 104576584825608357357895706)) (node (node (lf 17044108140551) (lf 9445854497302812229816) (lf 17044108140551) (lf 17044108140551)) (node (lf 8781442908838841073806) (lf 3457357) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1053962173263995018) (lf 52232641437727))) (node (node (node (lf 319495) (lf 16712081639) (lf 319495) (lf 319495)) (node (lf 8117414155484147122316) (lf 140204578693311) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66524279119897) (lf 3342711) (lf 66524279119897) (lf 66524279119897)) (lf 132505178546321)) (node (node (lf 15944059559941) (lf 62129856897103) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368103) (lf 3227925) (lf 1368103) (lf 1368103)) (lf 139100905906333) (lf 53332287348761)) (node (node (lf 96217938911371) (lf 139104933028021) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068532857727317475340) (lf 3277107) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 56630687899719) (lf 68725718605901)) (node (node (lf 100615985488007) (lf 140204713140411) (lf 100615985488007) (lf 100615985488007)) (node (lf 1080961229026295952) (lf 3473749) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 114912724082885) (lf 122609976598687))) (node (node (node (lf 4899086343) (lf 1117024664420122824) (lf 4899086343) (lf 4899086343)) (node (lf 10671579287) (lf 141303956250849) (lf 10671579287) (lf 10671579287)) (node (lf 1116994424494424216) (lf 3391869) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6241853525)) (node (node (lf 95117487743115) (lf 132507192090831) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617059360903) (lf 3277083) (lf 100617059360903) (lf 100617059360903)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 97316511015053) (lf 69826975162423) (lf 97316511015053) (lf 97316511015053)) (node (lf 846773498580074636) (lf 3326269) (lf 846773498580074636) (lf 846773498580074636)) (lf 1035945575462789254) (lf 123709890977949)) (node (node (lf 12416393365) (lf 68727329366109) (lf 12416393365) (lf 12416393365)) (node (lf 4094074901) (lf 3318163) (lf 4094074901) (lf 4094074901)) (lf 52232104534031) (lf 15101321425))) (node (node (node (lf 9740205152083120275460) (lf 7181262891) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 15100780697) (lf 3350935) (lf 15100780697) (lf 15100780697)) (node (lf 16845873339) (lf 1376296) (lf 16845873339) (lf 16845873339)) (lf 14832803989)) (node (node (lf 7526974222789667537028) (lf 9372026984762366017710) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716705222821) (lf 3260709) (lf 101716705222821) (lf 101716705222821)) (lf 175926021685304) (lf 9150593986187843240136)) (node (node (lf 10182981059645284720644) (lf 66528440164409) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91277957943849737030778894) (lf 3342661) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 50033081294923) (lf 9298167940976811278492)) (node (node (lf 10404369013426501148682) (lf 139104664395965) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9002857885867424645268) (lf 3457381) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 131405666967751) (lf 1925351))))) (node (node (node (node (node (lf 90117) (lf 7315693605) (lf 90117) (lf 90117)) (node (lf 981871590655615114) (lf 1139548161054572732) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 7986421815) (lf 3244397) (lf 7986421815) (lf 7986421815)) (lf 122609439694991)) (node (node (lf 2885787659) (lf 16846250187) (lf 2885787659) (lf 2885787659)) (node (lf 123155906789528) (lf 3547567) (lf 123155906789528) (lf 123155906789528)) (node (lf 16845856939) (lf 1687630) (lf 16845856939) (lf 16845856939)) (lf 1761367)) (node (node (lf 17043571204107) (lf 202317723713644) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400875) (lf 3260711) (lf 1400875) (lf 1400875)) (lf 21475328056) (lf 1794139)) (node (node (lf 99516071190661) (lf 13872496543863466033208) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524477583) (lf 3408201) (lf 97318524477583) (lf 97318524477583)) (lf 12175256455500821782538) (lf 53332690034719))) (node (node (node (lf 4630814725) (lf 7986798631) (lf 4630814725) (lf 4630814725)) (node (lf 10478164998020038606860) (lf 141304358985975) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16577388711) (lf 3195253) (lf 16577388711) (lf 16577388711)) (lf 132506252353743)) (node (node (lf 11476885643) (lf 68726792429645) (lf 11476885643) (lf 11476885643)) (node (lf 95119098552453) (lf 3211535) (lf 95119098552453) (lf 95119098552453)) (lf 33538661785629) (lf 14564384919)) (node (node (lf 81605370723237347941498886) (lf 66528306045013) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 129205167055019) (lf 3506477) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 14967070923)) (node (node (lf 47830836371463) (lf 68727732002907) (lf 47830836371463) (lf 47830836371463)) (node (lf 97318524526737) (lf 3440975) (lf 97318524526737) (lf 97318524526737)) (lf 51132458688525) (lf 123710025195727))) (node (node (node (lf 4764917767) (lf 15503794345) (lf 4764917767) (lf 4764917767)) (node (lf 52228882915343) (lf 9445881518900173848766) (lf 52228882915343) (lf 52228882915343)) (node (lf 94300641405253634983526424) (lf 3506553) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 8855446076609906933904)) (node (node (lf 42334217707533) (lf 69826438324303) (lf 42334217707533) (lf 42334217707533)) (node (lf 56628540203047) (lf 3211543) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 66526963769429)) (node (node (lf 113811198697607) (lf 1135043461982748884) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318390292621) (lf 3522869) (lf 97318390292621) (lf 97318390292621)) (lf 118211393167559) (lf 53332555767837)) (node (node (lf 1253401) (lf 140204578660539) (lf 1253401) (lf 1253401)) (node (lf 168229171806260) (lf 3539287) (lf 168229171806260) (lf 168229171806260)) (lf 114912724033677) (lf 1843297))) (node (node (node (lf 2751602693) (lf 1117024664285675688) (lf 2751602693) (lf 2751602693)) (node (lf 14966579351) (lf 3162371) (lf 14966579351) (lf 14966579351)) (node (lf 8254890043) (lf 3539325) (lf 8254890043) (lf 8254890043)) (lf 7852499029)) (node (node (lf 86321394720901) (lf 140203907735759) (lf 86321394720901) (lf 86321394720901)) (node (lf 1035927981128999046) (lf 3440925) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 96114251522628260181950494) (lf 136903762043033)) (node (node (lf 14026940557) (lf 140204444672231) (lf 14026940557) (lf 14026940557)) (node (lf 61027123585067) (lf 3350935) (lf 61027123585067) (lf 61027123585067)) (lf 1477229061188665412) (lf 139103322218709)) (node (node (lf 17044376608779) (lf 14020088513050675347516) (lf 17044376608779) (lf 17044376608779)) (node (lf 93091568025198314593222676) (lf 3490145) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 61029271330831) (lf 17248821469)))) (node (node (node (node (lf 1138821) (lf 13134604257418382180388) (lf 1138821) (lf 1138821)) (node (lf 15944730714125) (lf 69827243728959) (lf 15944730714125) (lf 15944730714125)) (node (lf 3691307031) (lf 3244399) (lf 3691307031) (lf 3691307031)) (lf 8191291231262545068174)) (node (node (lf 5033287691) (lf 68727060930667) (lf 5033287691) (lf 5033287691)) (node (lf 1351717) (lf 3293449) (lf 1351717) (lf 1351717)) (node (lf 4094124077) (lf 2064508) (lf 4094124077) (lf 4094124077)) (lf 5973401623)) (node (node (lf 25839664226311) (lf 24696987756) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827831877675) (lf 3424553) (lf 58827831877675) (lf 58827831877675)) (lf 42336097181701) (lf 6241869851)) (node (node (lf 117108525670533) (lf 136905775554777) (lf 117108525670533) (lf 117108525670533)) (node (lf 96218744414351) (lf 3539273) (lf 96218744414351) (lf 96218744414351)) (lf 129206509478091) (lf 69825498701903))) (node (node (node (lf 11074183301) (lf 2023655) (lf 11074183301) (lf 11074183301)) (node (lf 14832345243) (lf 141304358953151) (lf 14832345243) (lf 14832345243)) (node (lf 3825655833) (lf 3342709) (lf 3825655833) (lf 3825655833)) (lf 132505178579145)) (node (node (lf 1155085) (lf 110016382146554406048989228) (lf 1155085) (lf 1155085)) (node (lf 125905424130181) (lf 3408145) (lf 125905424130181) (lf 125905424130181)) (lf 95509714816837451367415836) (lf 16577650887)) (node (node (lf 113809185431691) (lf 64328208916533) (lf 113809185431691) (lf 113809185431691)) (node (lf 1417261) (lf 3440943) (lf 1417261) (lf 1417261)) (lf 1026932878649892996) (lf 14698504347)) (node (node (lf 10256777044239291965446) (lf 13946306041455445885018) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030849681) (lf 3162451) (lf 132503030849681) (lf 132503030849681)) (lf 59929625468941) (lf 140202833862863))) (node (node (node (lf 13355835527) (lf 16711983305) (lf 13355835527) (lf 13355835527)) (node (lf 52231030431767) (lf 141304359002337) (lf 52231030431767) (lf 52231030431767)) (node (lf 101716973658265) (lf 3195259) (lf 101716973658265) (lf 101716973658265)) (lf 745559)) (node (node (lf 42334217805837) (lf 69826438291503) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912193109417990) (lf 3326231) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 4228309039) (lf 66526426865689)) (node (node (lf 7600842271574581174410) (lf 69827109511271) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915728511117) (lf 3211577) (lf 103915728511117) (lf 103915728511117)) (lf 118210990497927) (lf 68725718556749)) (node (node (lf 3825410069) (lf 2072701) (lf 3825410069) (lf 3825410069)) (node (lf 12483739828) (lf 3342681) (lf 12483739828) (lf 12483739828)) (lf 8117504253868195217548) (lf 1585320401457348696))) (node (node (node (lf 4899282949) (lf 7315742795) (lf 4899282949) (lf 4899282949)) (node (lf 10671595673) (lf 3227907) (lf 10671595673) (lf 10671595673)) (node (lf 3959775259) (lf 3473791) (lf 3959775259) (lf 3959775259)) (lf 7852433429)) (node (node (lf 112710479126669) (lf 140203773485231) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541157) (lf 3359007) (lf 3825541157) (lf 3825541157)) (lf 105015642808479) (lf 136903762026697)) (node (node (lf 15944596496389) (lf 140204310323415) (lf 15944596496389) (lf 15944596496389)) (node (lf 61026049777679) (lf 3473729) (lf 61026049777679) (lf 61026049777679)) (lf 14027399367) (lf 139103322218653)) (node (node (lf 50031738724379) (lf 141304224768245) (lf 50031738724379) (lf 50031738724379)) (node (lf 16443187381) (lf 3195235) (lf 16443187381) (lf 16443187381)) (lf 12322920488879339945998) (lf 9445746397716005191888)))) (node (node (node (node (lf 106501) (lf 16443547845) (lf 106501) (lf 106501)) (node (lf 51131384569883) (lf 69826975227967) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819308727) (lf 3375473) (lf 12819308727) (lf 12819308727)) (lf 8781650092016033906830)) (node (node (lf 80396297311661228071944203) (lf 68726792478765) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 55528088969221) (lf 3457291) (lf 55528088969221) (lf 55528088969221)) (lf 68723570860077) (lf 6376054807)) (node (node (lf 43433863553039) (lf 17248952529) (lf 43433863553039) (lf 43433863553039)) (node (lf 10994736881380318609451) (lf 3195179) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11953868503918762827780) (lf 8255135819)) (node (node (lf 954862087250813060) (lf 17249018101) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 131403384938639) (lf 3293515) (lf 131403384938639) (lf 131403384938639)) (lf 129206375243915) (lf 52232909873183))) (node (node (node (lf 1105927) (lf 16577781959) (lf 1105927) (lf 1105927)) (node (lf 12684861581) (lf 140204578889919) (lf 12684861581) (lf 12684861581)) (node (lf 3825639465) (lf 3252619) (lf 3825639465) (lf 3825639465)) (lf 132505178579089)) (node (node (lf 24740957888523) (lf 62129856929871) (lf 24740957888523) (lf 24740957888523)) (node (lf 1026915284316102788) (lf 3522833) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 103915996946589) (lf 1777753)) (node (node (lf 96217938927759) (lf 13724936101521842143284) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723149) (lf 3162419) (lf 59927477723149) (lf 59927477723149)) (lf 47834058006599) (lf 53332555817037)) (node (node (lf 100615582834823) (lf 13946306040904549089338) (lf 100615582834823) (lf 100615582834823)) (node (lf 132503030800529) (lf 3293523) (lf 132503030800529) (lf 132503030800529)) (lf 12249124504285601153036) (lf 122610245034143))) (node (node (node (lf 891803995751956615) (lf 16712081577) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10551960982613777399830) (lf 141304224751857) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 833265998702641304) (lf 3309947) (lf 833265998702641304) (lf 833265998702641304)) (lf 1794263)) (node (node (lf 81000834017453136196747268) (lf 110621361578709332567834670) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 100616656707719) (lf 3162395) (lf 100616656707719) (lf 100616656707719)) (lf 8523341871) (lf 66526426767385)) (node (node (lf 1140973581) (lf 66528440279095) (lf 1140973581) (lf 1140973581)) (node (lf 792728653582860428) (lf 3391803) (lf 792728653582860428) (lf 792728653582860428)) (lf 127007486173319) (lf 105181121517887267174711324)) (node (node (lf 10330573028832560988180) (lf 68727732019293) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639445) (lf 3342685) (lf 3825639445) (lf 3825639445)) (lf 990906280989720716) (lf 141302345490653))) (node (node (node (lf 4899282969) (lf 7449960491) (lf 4899282969) (lf 4899282969)) (node (lf 15100797081) (lf 3293443) (lf 15100797081) (lf 15100797081)) (node (lf 12819341499) (lf 1245208) (lf 12819341499) (lf 12819341499)) (lf 16443449557)) (node (node (lf 112711552835717) (lf 131407143362735) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342766245) (lf 3522847) (lf 11342766245) (lf 11342766245)) (lf 860289795624386718) (lf 123709622395033)) (node (node (lf 46732801187861) (lf 1117028512710705334) (lf 46732801187861) (lf 46732801187861)) (node (lf 11142328842320922066958) (lf 3178821) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14564270277) (lf 139103053652125)) (node (node (lf 10404368998033204142090) (lf 139105067245757) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12148056213) (lf 3342691) (lf 12148056213) (lf 12148056213)) (lf 122609573945547) (lf 194620672491620)))) (node (node (node (node (lf 1409392645) (lf 7986864231) (lf 1409392645) (lf 1409392645)) (node (lf 51131384569869) (lf 14093884496544902529086) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819292327) (lf 3482023) (lf 12819292327) (lf 12819292327)) (lf 114912858316945)) (node (node (lf 13624254603) (lf 62129722662957) (lf 13624254603) (lf 13624254603)) (node (lf 10773348923201055662084) (lf 3195149) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 8389107765) (lf 103367511432038939215052822)) (node (node (lf 25840603750407) (lf 2007157) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218878664843) (lf 3326251) (lf 96218878664843) (lf 96218878664843)) (lf 125907840344261) (lf 14967087323)) (node (node (lf 30238650343447) (lf 2056315) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651726) (lf 3490125) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1053962173398212746) (lf 69825364418591))) (node (node (node (lf 581639) (lf 16175128777) (lf 581639) (lf 581639)) (node (lf 1302559) (lf 9445881521099734106334) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 3408249) (lf 3825541145) (lf 3825541145)) (lf 132506252353681)) (node (node (lf 24740152582149) (lf 62129856897071) (lf 24740152582149) (lf 24740152582149)) (node (lf 30239724216359) (lf 3277077) (lf 30239724216359) (lf 30239724216359)) (lf 851282596235411612) (lf 66526426882121)) (node (node (lf 113810124955787) (lf 136905641074869) (lf 113810124955787) (lf 113810124955787)) (node (lf 11068532865973856059404) (lf 3309875) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 56630687948871) (lf 51133398229021)) (node (node (lf 118208171532423) (lf 139105067163867) (lf 118208171532423) (lf 118208171532423)) (node (lf 1080961228892078224) (lf 3359063) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 121510062301387) (lf 140202699579551))) (node (node (node (lf 2751668231) (lf 1117024664420122792) (lf 2751668231) (lf 2751668231)) (node (lf 12819095707) (lf 1157564759124410608) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 3416479) (lf 1531963) (lf 1531963)) (lf 5973385285)) (node (node (lf 112709673787531) (lf 132507192090799) (lf 112709673787531) (lf 112709673787531)) (node (lf 127005875364007) (lf 3293467) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 114908697059469) (lf 69826975031351) (lf 114908697059469) (lf 114908697059469)) (node (lf 1433647) (lf 3211583) (lf 1433647) (lf 1433647)) (lf 1035945575865442438) (lf 139103053766861)) (node (node (lf 14563877013) (lf 68727329366077) (lf 14563877013) (lf 14563877013)) (node (lf 7852236853) (lf 3375457) (lf 7852236853) (lf 7852236853)) (lf 61028197556239) (lf 17248821471))) (node (node (node (lf 9740205152083657146372) (lf 109412288176133265261412394) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 15100780689) (lf 3416479) (lf 15100780689) (lf 15100780689)) (node (lf 12819325099) (lf 1409068) (lf 12819325099) (lf 12819325099)) (lf 16443416773)) (node (node (lf 7527046286980976582794) (lf 8855513644349823500462) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879653541) (lf 3309861) (lf 11879653541) (lf 11879653541)) (lf 175926021685304) (lf 8265118743802991411352)) (node (node (lf 10182981059645553156100) (lf 66528305946681) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 97318524510375) (lf 3211591) (lf 97318524510375) (lf 97318524510375)) (lf 58829174317131) (lf 9298167940976408625308)) (node (node (lf 102815008792731) (lf 1153060609606975708) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 3539303) (lf 1499191) (lf 1499191)) (lf 122609439695047) (lf 15705358564))))) (node (node (node (node (node (lf 90119) (lf 7852564549) (lf 90119) (lf 90119)) (node (lf 981886983818403978) (lf 1153060609204125884) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309031) (lf 3260781) (lf 4228309031) (lf 4228309031)) (lf 131405532717199)) (node (node (lf 5033271307) (lf 16846250155) (lf 5033271307) (lf 5033271307)) (node (lf 123155906789520) (lf 3383707) (lf 123155906789520) (lf 123155906789520)) (node (lf 16845856923) (lf 1835104) (lf 16845856923) (lf 16845856923)) (lf 6376071255)) (node (node (lf 25839664226315) (lf 202317723713644) (lf 25839664226315) (lf 25839664226315)) (node (lf 32438747504683) (lf 3309863) (lf 32438747504683) (lf 32438747504683)) (lf 1613893) (lf 6376104027)) (node (node (lf 117108257235077) (lf 1693419988264353848) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015240155279) (lf 3424585) (lf 105015240155279) (lf 105015240155279)) (lf 12175328519691929477130) (lf 53332690001999))) (node (node (node (lf 10000375941) (lf 6912794663) (lf 10000375941) (lf 10000375941)) (node (lf 10478164998020038557708) (lf 141304358985967) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9076653869361651826838) (lf 3228021) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709085573265)) (node (node (lf 13624369291) (lf 68726792429613) (lf 13624369291) (lf 13624369291)) (node (lf 125905692598437) (lf 3244303) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 14967038151)) (node (node (lf 81605370723245044522893318) (lf 66528305913909) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 129204361715851) (lf 3522861) (lf 129204361715851) (lf 129204361715851)) (lf 117111747289221) (lf 16846151899)) (node (node (lf 47832447049751) (lf 68727732002875) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 3457359) (lf 132503030849709) (lf 132503030849709)) (lf 59928551710733) (lf 140202833862875))) (node (node (node (lf 4765048839) (lf 16712081637) (lf 4765048839) (lf 4765048839)) (node (lf 52231030431771) (lf 9408965512754617893054) (lf 52231030431771) (lf 52231030431771)) (node (lf 101717107875993) (lf 3539321) (lf 101717107875993) (lf 101717107875993)) (lf 8855446076609772716176)) (node (node (lf 24740957888517) (lf 69826438324271) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628003266567) (lf 3227927) (lf 56628003266567) (lf 56628003266567)) (lf 4228341807) (lf 53332287332377)) (node (node (lf 113811198828687) (lf 1117027413064843444) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915460059301) (lf 3359031) (lf 103915460059301) (lf 103915460059301)) (lf 127007486189767) (lf 68725987057741)) (node (node (lf 1677910037) (lf 1144052860663316666) (lf 1677910037) (lf 1677910037)) (node (lf 1499317) (lf 3178841) (lf 1499317) (lf 1499317)) (lf 121510062301325) (lf 53332690051161))) (node (node (node (lf 4899086341) (lf 1925227) (lf 4899086341) (lf 4899086341)) (node (lf 12819095695) (lf 3187075) (lf 12819095695) (lf 12819095695)) (node (lf 4228341803) (lf 3359103) (lf 4228341803) (lf 4228341803)) (lf 6241820693)) (node (node (lf 95117487743109) (lf 140203907735727) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981531652230) (lf 3473693) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 105015911243935) (lf 123709622493385)) (node (node (lf 14027202705) (lf 140204444672215) (lf 14027202705) (lf 14027202705)) (node (lf 61026049810447) (lf 3375425) (lf 61026049810447) (lf 61026049810447)) (lf 114912455614661) (lf 123709890928797)) (node (node (lf 32437673631771) (lf 14020088513050675216444) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090997) (lf 3514795) (lf 12685090997) (lf 12685090997)) (lf 12322920488879339946054) (lf 15101272273)))) (node (node (node (node (lf 1138823) (lf 2007269) (lf 1138823) (lf 1138823)) (node (lf 33537051025429) (lf 69827243663423) (lf 33537051025429) (lf 33537051025429)) (node (lf 7986405415) (lf 3260783) (lf 7986405415) (lf 7986405415)) (lf 8781587041621250719886)) (node (node (lf 2885902347) (lf 62129722712141) (lf 2885902347) (lf 2885902347)) (node (lf 29140078370853) (lf 3326217) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124061) (lf 2080894) (lf 4094124061) (lf 4094124061)) (lf 52232775720983)) (node (node (lf 43431850270727) (lf 17248952559) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438747488267) (lf 3457321) (lf 32438747488267) (lf 32438747488267)) (lf 46734143692805) (lf 6376087627)) (node (node (lf 810733705035423876) (lf 136905775554745) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 131403384971431) (lf 3162443) (lf 131403384971431) (lf 131403384971431)) (lf 113813212455051) (lf 53332689936415))) (node (node (node (lf 13221666949) (lf 1892551) (lf 13221666949) (lf 13221666949)) (node (lf 10537312397) (lf 141304358887615) (lf 10537312397) (lf 10537312397)) (node (lf 8120639543) (lf 3162487) (lf 8120639543) (lf 8120639543)) (lf 114912724066449)) (node (node (lf 15944059559947) (lf 110016824868412175078228012) (lf 15944059559947) (lf 15944059559947)) (node (lf 99517413499013) (lf 3440913) (lf 99517413499013) (lf 99517413499013)) (lf 103916399599773) (lf 14430036119)) (node (node (lf 87420906365063) (lf 13724936103172250566708) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124898317) (lf 3457327) (lf 33538124898317) (lf 33538124898317)) (lf 1026937276696404100) (lf 16846119067)) (node (node (lf 87421443301511) (lf 13946306041455445884986) (lf 87421443301511) (lf 87421443301511)) (node (lf 97318390276241) (lf 3195219) (lf 97318390276241) (lf 97318390276241)) (lf 12249124504285601153092) (lf 123710025097375))) (node (node (node (lf 11208417415) (lf 16711983273) (lf 11208417415) (lf 11208417415)) (node (lf 52231030431759) (lf 141304358969585) (lf 52231030431759) (lf 52231030431759)) (node (lf 136901614280873) (lf 3219847) (lf 136901614280873) (lf 136901614280873)) (lf 185823505596500)) (node (node (lf 80999653353768227677749252) (lf 61029808201775) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059377319) (lf 3424537) (lf 100617059377319) (lf 100617059377319)) (lf 4228309023) (lf 66526963769417)) (node (node (lf 7600842271574581174406) (lf 69827109511255) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915460010125) (lf 3277113) (lf 103915460010125) (lf 103915460010125)) (lf 127007083520135) (lf 51132995575837)) (node (node (lf 5972893717) (lf 68727732084845) (lf 5972893717) (lf 5972893717)) (node (lf 1482805) (lf 3359067) (lf 1482805) (lf 1482805)) (lf 936861435992506508) (lf 193520556818524))) (node (node (node (lf 2751668241) (lf 7315742763) (lf 2751668241) (lf 2751668241)) (node (lf 10671595665) (lf 3252619) (lf 10671595665) (lf 10671595665)) (node (lf 8254873643) (lf 3506559) (lf 8254873643) (lf 8254873643)) (lf 102762974726248130400518164)) (node (node (lf 112711552868493) (lf 131407411798191) (lf 112711552868493) (lf 112711552868493)) (node (lf 1333096278779019300) (lf 3408159) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 140200551833775) (lf 119311307448473)) (node (node (lf 29139004497941) (lf 140204310323383) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 3506497) (lf 61027123585039) (lf 61027123585039)) (lf 14564270279) (lf 139103053717709)) (node (node (lf 50029859659787) (lf 141304224768221) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058213) (lf 3228003) (lf 12685058213) (lf 12685058213)) (lf 12322920488879339913230) (lf 843877)))) (node (node (node (node (lf 172037) (lf 16443547813) (lf 172037) (lf 172037)) (node (lf 33537050976269) (lf 69826975096895) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639143) (lf 3408241) (lf 12416639143) (lf 12416639143)) (lf 114912858317001)) (node (node (lf 9597722763) (lf 59930564993069) (lf 9597722763) (lf 9597722763)) (node (lf 55528894341157) (lf 3490059) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 7986667591)) (node (node (lf 25840603750411) (lf 17248952497) (lf 25840603750411) (lf 25840603750411)) (node (lf 10994736881380184383498) (lf 3244331) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11953940565910847266820) (lf 6107521051)) (node (node (lf 954862087519248516) (lf 16712114393) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010555477762724118670) (lf 3342667) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 129207314800843) (lf 69825364451359))) (node (node (node (lf 122887) (lf 16577781927) (lf 122887) (lf 122887)) (node (lf 14832345229) (lf 140204578824415) (lf 14832345229) (lf 14832345229)) (node (lf 3825639449) (lf 3277175) (lf 3825639449) (lf 3825639449)) (lf 132506252353737)) (node (node (lf 42333143932939) (lf 62129856929839) (lf 42333143932939) (lf 42333143932939)) (node (lf 1026919682362613892) (lf 3178773) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139100905971885) (lf 53332287348809)) (node (node (lf 113810124972175) (lf 139104933028069) (lf 113810124972175) (lf 113810124972175)) (node (lf 11068316684945203691532) (lf 3195187) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 56630151028807) (lf 68725987057755)) (node (node (lf 118207768879239) (lf 140204713140459) (lf 118207768879239) (lf 118207768879239)) (node (lf 797232803100295312) (lf 3342675) (lf 797232803100295312) (lf 797232803100295312)) (lf 100344827939107644646129676) (lf 140202699612319))) (node (node (node (lf 1677860871) (lf 16174882985) (lf 1677860871) (lf 1677860871)) (node (lf 10551960982613777399822) (lf 141304224751841) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116994424628740264) (lf 3342715) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14631485652)) (node (node (lf 81000834017453136398098436) (lf 110621361574202983892762670) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 127005875314855) (lf 3195163) (lf 127005875314855) (lf 127005875314855)) (lf 8523341855) (lf 103971162662587912732344344)) (node (node (lf 149534722342924) (lf 66528440148023) (lf 149534722342924) (lf 149534722342924)) (node (lf 846773498580123788) (lf 3178813) (lf 846773498580123788) (lf 846773498580123788)) (lf 1035945575865450695) (lf 123709890977997)) (node (node (lf 10268893333) (lf 68727732019261) (lf 10268893333) (lf 10268893333)) (node (lf 7852204085) (lf 3244383) (lf 7852204085) (lf 7852204085)) (lf 1695823) (lf 15101321437))) (node (node (node (lf 9740061028098951397380) (lf 8255266891) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 15100797073) (lf 3318163) (lf 15100797073) (lf 15100797073)) (node (lf 12685107371) (lf 1277980) (lf 12685107371) (lf 12685107371)) (lf 14832804037)) (node (node (lf 112711552966797) (lf 140203773255855) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653543) (lf 3178789) (lf 11879653543) (lf 11879653543)) (lf 1144019321196298398) (lf 136904298930329)) (node (node (lf 10182836931263069331460) (lf 2039929) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11142328850567594852366) (lf 3260741) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 972891882211819716) (lf 8265136760400524181660)) (node (node (lf 10404369013426501156891) (lf 139105067049149) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16443154597) (lf 3391845) (lf 16443154597) (lf 16443154597)) (lf 131405666967755) (lf 1892581)))) (node (node (node (node (lf 4630618117) (lf 7449927751) (lf 4630618117) (lf 4630618117)) (node (lf 10478020865789331144716) (lf 14093884496544902398014) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292311) (lf 3506545) (lf 12819292311) (lf 12819292311)) (lf 123709085573321)) (node (node (lf 10403045515) (lf 68727060930637) (lf 10403045515) (lf 10403045515)) (node (lf 10773348927599102173188) (lf 3244301) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4094009373) (lf 14967054551)) (node (node (lf 43432789794823) (lf 68727597867109) (lf 43432789794823) (lf 43432789794823)) (node (lf 129204361732267) (lf 3391789) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342661) (lf 14832853195)) (node (node (lf 47830836387863) (lf 69827377979499) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715618958) (lf 3539277) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1679437) (lf 69825364353055))) (node (node (node (lf 1543626759) (lf 16175128745) (lf 1543626759) (lf 1543626759)) (node (lf 34636696870935) (lf 9445881521099734106302) (lf 34636696870935) (lf 34636696870935)) (node (lf 8120639529) (lf 3424633) (lf 8120639529) (lf 8120639529)) (lf 8855446076609906966728)) (node (node (lf 42332338626565) (lf 69826572574799) (lf 42332338626565) (lf 42332338626565)) (node (lf 25841275035655) (lf 3293461) (lf 25841275035655) (lf 25841275035655)) (lf 1135011022429913244) (lf 48934106505241)) (node (node (lf 113811198697611) (lf 139104664461525) (lf 113811198697611) (lf 113811198697611)) (node (lf 90673421238057828838834188) (lf 3326259) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 56630151012359) (lf 68725718605853)) (node (node (lf 819742003801809030) (lf 139105067163835) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 450613) (lf 3408215) (lf 450613) (lf 450613)) (lf 121509793849541) (lf 140202699514015))) (node (node (node (lf 4899151879) (lf 1080990369708572840) (lf 4899151879) (lf 4899151879)) (node (lf 14966579355) (lf 1157564759124410592) (lf 14966579355) (lf 14966579355)) (node (lf 4228358203) (lf 3441021) (lf 4228358203) (lf 4228358203)) (lf 7852466261)) (node (node (lf 95118293049483) (lf 140203907735783) (lf 95118293049483) (lf 95118293049483)) (node (lf 127005338427527) (lf 3326235) (lf 127005338427527) (lf 127005338427527)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 11879456911) (lf 13798732086666477748278) (lf 11879456911) (lf 11879456911)) (node (lf 25841409253391) (lf 3244351) (lf 25841409253391) (lf 25841409253391)) (lf 1646665) (lf 121510733389981)) (node (node (lf 14564139161) (lf 68727329235005) (lf 14564139161) (lf 14564139161)) (node (lf 3557072917) (lf 3408225) (lf 3557072917) (lf 3557072917)) (lf 61029271330887) (lf 123709890961617))) (node (node (node (lf 1138699) (lf 16846282987) (lf 1138699) (lf 1138699)) (node (lf 15100747921) (lf 3449251) (lf 15100747921) (lf 15100747921)) (node (lf 12819325083) (lf 1425454) (lf 12819325083) (lf 12819325083)) (lf 14295802005)) (node (node (lf 7527046286980775231620) (lf 9372022478413690945710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416524453) (lf 3326245) (lf 12416524453) (lf 12416524453)) (lf 175926021685304) (lf 9150593986187843240088)) (node (node (lf 86321931657349) (lf 1693419988264583256) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015240155307) (lf 3260743) (lf 105015240155307) (lf 105015240155307)) (lf 43435877294091) (lf 1826911)) (node (node (lf 102814874558603) (lf 1153060609606975676) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228325431) (lf 3391851) (lf 4228325431) (lf 4228325431)) (lf 131405532717255) (lf 1876069))))) (node (node (node (node (node (lf 141837671120900) (lf 7852564517) (lf 141837671120900) (lf 141837671120900)) (node (lf 981886983952621706) (lf 2089087) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309015) (lf 3342701) (lf 4228309015) (lf 4228309015)) (lf 131406606491847)) (node (node (lf 1812062219) (lf 15772246187) (lf 1812062219) (lf 1812062219)) (node (lf 123155906756752) (lf 3178761) (lf 123155906756752) (lf 123155906756752)) (node (lf 9224227824150619963546) (lf 1966192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 5973401671)) (node (node (lf 43431850270731) (lf 202317723713644) (lf 43431850270731) (lf 43431850270731)) (node (lf 25841543503883) (lf 3326247) (lf 25841543503883) (lf 25841543503883)) (lf 46734412161093) (lf 6241869899)) (node (node (lf 117110136316053) (lf 1693419988130136120) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458762415) (lf 3457353) (lf 131404458762415) (lf 131404458762415)) (lf 12175328519692063694858) (lf 69825498701911))) (node (node (node (lf 11074117765) (lf 13208400242012120989734) (lf 11074117765) (lf 11074117765)) (node (lf 10537361557) (lf 141304358985951) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 3277173) (lf 1515577) (lf 1515577)) (lf 132505178595473)) (node (node (lf 13624500363) (lf 59930162339885) (lf 13624500363) (lf 13624500363)) (node (lf 99517145063557) (lf 3293455) (lf 99517145063557) (lf 99517145063557)) (lf 68723570810909) (lf 16577716439)) (node (node (lf 87420906365067) (lf 68727329300533) (lf 87420906365067) (lf 87420906365067)) (node (lf 1053944578930204810) (lf 3359023) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 125907840311429) (lf 14967070875)) (node (node (lf 47832446984199) (lf 68727731871803) (lf 47832446984199) (lf 47832446984199)) (node (lf 97318524493969) (lf 3490127) (lf 97318524493969) (lf 97318524493969)) (lf 59929625468997) (lf 123710025162959))) (node (node (node (lf 10134610055) (lf 16175112393) (lf 10134610055) (lf 10134610055)) (node (lf 34636696838159) (lf 141304359002361) (lf 34636696838159) (lf 34636696838159)) (node (lf 136901614297257) (lf 3162491) (lf 136901614297257) (lf 136901614297257)) (lf 712789)) (node (node (lf 42333143932933) (lf 61030076637231) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628540137479) (lf 3277079) (lf 56628540137479) (lf 56628540137479)) (lf 4228341791) (lf 66526426865737)) (node (node (lf 6420178585566483398790) (lf 1135041811574325428) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 95119232770189) (lf 3424567) (lf 95119232770189) (lf 95119232770189)) (lf 113812943986823) (lf 53332555702301)) (node (node (lf 3825410071) (lf 1135045110511911098) (lf 3825410071) (lf 3825410071)) (node (lf 1532085) (lf 3211609) (lf 1532085) (lf 1532085)) (lf 121509793800333) (lf 1585320401457348696))) (node (node (node (lf 2751668229) (lf 7449976939) (lf 2751668229) (lf 2751668229)) (node (lf 14966841503) (lf 3195139) (lf 14966841503) (lf 14966841503)) (node (lf 4228341787) (lf 3383707) (lf 4228341787) (lf 4228341787)) (lf 7852433477)) (node (node (lf 112709673787525) (lf 132507191861423) (lf 112709673787525) (lf 112709673787525)) (node (lf 1384489) (lf 3490077) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 136904298930389)) (node (node (lf 936845489248256140) (lf 140204444672183) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34637770711055) (lf 3408193) (lf 34637770711055) (lf 34637770711055)) (lf 13490512069) (lf 139103322218701)) (node (node (lf 50029859676187) (lf 14020088513050138345532) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622757) (lf 3539297) (lf 12416622757) (lf 12416622757)) (lf 12322848423038629232654) (lf 17248821465)))) (node (node (node (node (lf 9262121092) (lf 1876165) (lf 9262121092) (lf 9262121092)) (node (lf 33537051025421) (lf 69827243532351) (lf 33537051025421) (lf 33537051025421)) (node (lf 7986405399) (lf 3285391) (lf 7986405399) (lf 7986405399)) (lf 8781650092566125297806)) (node (node (lf 5033385995) (lf 62129722712109) (lf 5033385995) (lf 5033385995)) (node (lf 24741763391493) (lf 3358987) (lf 24741763391493) (lf 24741763391493)) (lf 8389107771) (lf 6376054855)) (node (node (lf 25840603766799) (lf 16175194321) (lf 25840603766799) (lf 25840603766799)) (node (lf 58827831894059) (lf 3506473) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150469) (lf 8255168603)) (node (node (lf 954848893111279748) (lf 16712130777) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 131403384971407) (lf 3244363) (lf 131403384971407) (lf 131403384971407)) (lf 129207314784459) (lf 69825498701855))) (node (node (node (lf 13221798021) (lf 1892519) (lf 13221798021) (lf 13221798021)) (node (lf 12684861589) (lf 141304358756543) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 3211639) (lf 66524279136297) (lf 66524279136297)) (lf 132506252353741)) (node (node (lf 24740152582155) (lf 1957999) (lf 24740152582155) (lf 24740152582155)) (node (lf 125906229502117) (lf 3457297) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 16577650839)) (node (node (lf 96216999387271) (lf 13724936103172250435636) (lf 96216999387271) (lf 96216999387271)) (node (lf 59926403964941) (lf 3506479) (lf 59926403964941) (lf 59926403964941)) (lf 1026937276964839556) (lf 9224371956933029609626)) (node (node (lf 100615985504407) (lf 13946306041455445753914) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 3227987) (lf 132503030833321) (lf 132503030833321)) (lf 12249052438445024641036) (lf 140202833862815))) (node (node (node (lf 13355901063) (lf 15369576617) (lf 13355901063) (lf 13355901063)) (node (lf 10551816850382935736334) (lf 141304358969569) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136901614280857) (lf 3244411) (lf 136901614280857) (lf 136901614280857)) (lf 1761493)) (node (node (lf 81000833945388945089052676) (lf 69826438094895) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218610196615) (lf 3490073) (lf 96218610196615) (lf 96218610196615)) (lf 8523341879) (lf 53332287234073)) (node (node (lf 7600842271574514024582) (lf 69827109511223) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 3326265) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 127008023109831) (lf 68725718556701)) (node (node (lf 48932092846101) (lf 68727732084829) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094107701) (lf 3391835) (lf 4094107701) (lf 4094107701)) (lf 990906280989769868) (lf 193520556818520))) (node (node (node (lf 4899151889) (lf 8255299691) (lf 4899151889) (lf 4899151889)) (node (lf 15100797085) (lf 3260675) (lf 15100797085) (lf 15100797085)) (node (lf 8254873627) (lf 3539327) (lf 8254873627) (lf 8254873627)) (lf 14832836821)) (node (node (lf 95118293049477) (lf 140203773452495) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824421) (lf 3473695) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833759) (lf 136903762026649)) (node (node (lf 46731190542357) (lf 140204310192311) (lf 46731190542357) (lf 46731190542357)) (node (lf 11142112669538808283150) (lf 3522881) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 119311039013061) (lf 121510330736797)) (node (node (lf 50031738740763) (lf 141304224768189) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058197) (lf 3260771) (lf 12685058197) (lf 12685058197)) (lf 100949364644899552838074382) (lf 876645)))) (node (node (node (node (lf 303109) (lf 15369543845) (lf 303109) (lf 303109)) (node (lf 51129237020685) (lf 69826438225983) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416639127) (lf 3441009) (lf 12416639127) (lf 12416639127)) (lf 123709085573325)) (node (node (lf 10403029131) (lf 68727060930661) (lf 10403029131) (lf 10403029131)) (node (lf 55528357404677) (lf 3522827) (lf 55528357404677) (lf 55528357404677)) (lf 4094074925) (lf 5839052823)) (node (node (lf 43432789794827) (lf 16174948529) (lf 43432789794827) (lf 43432789794827)) (node (lf 10994736881380318601226) (lf 3260715) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11953940565911115702276) (lf 8255135771)) (node (node (lf 1237015) (lf 16712114361) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 3391821) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509461643) (lf 69825364418639))) (node (node (node (lf 188423) (lf 15503777959) (lf 188423) (lf 188423)) (node (lf 14832607389) (lf 140204578824383) (lf 14832607389) (lf 14832607389)) (node (lf 8120639541) (lf 3309943) (lf 8120639541) (lf 8120639541)) (lf 123709085524113)) (node (node (lf 42334217674763) (lf 69826572574823) (lf 42334217674763) (lf 42334217674763)) (node (lf 1026919682631049348) (lf 3195157) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 139100905971869) (lf 66526963769431)) (node (node (lf 113811198713999) (lf 139104933028053) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068532865973856059428) (lf 3227955) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 43435608825863) (lf 53332555816989)) (node (node (lf 118209782161559) (lf 140204713140443) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 3391829) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12249124504285601103884) (lf 140202699579599))) (node (node (node (lf 2751602695) (lf 16711753897) (lf 2751602695) (lf 2751602695)) (node (lf 10551960982613777367054) (lf 141304224686305) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116994424628641944) (lf 3375485) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1744981)) (node (node (lf 86321394720907) (lf 140203907735787) (lf 86321394720907) (lf 86321394720907)) (node (lf 127004935774343) (lf 3244315) (lf 127004935774343) (lf 127004935774343)) (lf 34638576082975) (lf 103972048106303450790821912)) (node (node (lf 9731956877) (lf 69826975162455) (lf 9731956877) (lf 9731956877)) (node (lf 846771849111306380) (lf 3244349) (lf 846771849111306380) (lf 846771849111306380)) (lf 1035941177416278150) (lf 139103322218715)) (node (node (lf 12416393367) (lf 68727731888189) (lf 12416393367) (lf 12416393367)) (node (lf 4094074917) (lf 3293535) (lf 4094074917) (lf 4094074917)) (lf 61029271330891) (lf 15101321433))) (node (node (node (lf 9740205143287027253252) (lf 8255266859) (lf 9740205143287027253252) (lf 9740205143287027253252)) (node (lf 10537345169) (lf 3326211) (lf 10537345169) (lf 10537345169)) (node (lf 12685107355) (lf 1294366) (lf 12685107355) (lf 12685107355)) (lf 16443482325)) (node (node (lf 6346382602072256233604) (lf 9372026984762366017742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416524455) (lf 3227941) (lf 12416524455) (lf 12416524455)) (lf 4228358201) (lf 136903761928345)) (node (node (lf 10182981046451145187332) (lf 66528440393817) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11142328850567594819598) (lf 3293509) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1663051) (lf 9298167940976811344028)) (node (node (lf 10404369013426366930954) (lf 141304224522429) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16443154581) (lf 3424613) (lf 16443154581) (lf 16443154581)) (lf 114912858300559) (lf 1925349)))) (node (node (node (node (lf 2483200005) (lf 7449927719) (lf 2483200005) (lf 2483200005)) (node (lf 10478164980977407000588) (lf 14093884496544365527102) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16577454263) (lf 3539313) (lf 16577454263) (lf 16577454263)) (lf 132505178595529)) (node (node (lf 11476787339) (lf 68727060930605) (lf 11476787339) (lf 11476787339)) (node (lf 10773348927599370608644) (lf 3293453) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8389107757) (lf 14564384967)) (node (node (lf 43433863536647) (lf 68727597867093) (lf 43433863536647) (lf 43433863536647)) (node (lf 129205167038635) (lf 3440941) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853765) (lf 16846135515)) (node (node (lf 47832447000599) (lf 69827377979483) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959233624260750) (lf 3359055) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 59928551710789) (lf 105785658228184424664186958))) (node (node (node (lf 4764852231) (lf 16711999689) (lf 4764852231) (lf 4764852231)) (node (lf 52228882915351) (lf 9445881521099733975230) (lf 52228882915351) (lf 52228882915351)) (node (lf 8120639513) (lf 3449251) (lf 8120639513) (lf 8120639513)) (lf 8265082710607389065360)) (node (node (lf 24740957921293) (lf 69826572574767) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628003282983) (lf 3326229) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429847708) (lf 66526426882073)) (node (node (lf 96217938911367) (lf 139104664461493) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068532865973856010252) (lf 3391797) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027736550504451858438) (lf 53332555767885)) (node (node (lf 963870386419859607) (lf 140204578791643) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 483381) (lf 3424599) (lf 483381) (lf 483381)) (lf 112713566560397) (lf 8265145767599913156766))) (node (node (node (lf 4899282951) (lf 1117019166727536808) (lf 4899282951) (lf 4899282951)) (node (lf 10671546511) (lf 1157564758855909600) (lf 10671546511) (lf 10671546511)) (node (lf 4094124075) (lf 3473789) (lf 4094124075) (lf 4094124075)) (lf 5973385237)) (node (node (lf 112710479093899) (lf 132507192058063) (lf 112710479093899) (lf 112710479093899)) (node (lf 1035927981531660455) (lf 3375389) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 14026940559) (lf 13798705064517816729654) (lf 14026940559) (lf 14026940559)) (node (lf 61026049810471) (lf 3277119) (lf 61026049810471) (lf 61026049810471)) (lf 5973286983) (lf 139103053766813)) (node (node (lf 972878684850667668) (lf 68726792364093) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7852171301) (lf 3440993) (lf 7852171301) (lf 7852171301)) (lf 52232104501263) (lf 15101305049))) (node (node (node (lf 1006739467) (lf 16040943819) (lf 1006739467) (lf 1006739467)) (node (lf 86871888822416) (lf 3482023) (lf 86871888822416) (lf 86871888822416)) (node (lf 16845889723) (lf 1638472) (lf 16845889723) (lf 16845889723)) (lf 16443416725)) (node (node (lf 7527046286980976582788) (lf 1974385) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416589993) (lf 3162407) (lf 12416589993) (lf 12416589993)) (lf 21475344444) (lf 9150593986187843141784)) (node (node (lf 99516339658901) (lf 1693419988264583224) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318524510351) (lf 3293511) (lf 97318524510351) (lf 97318524510351)) (lf 50032947060747) (lf 53332690034767)) (node (node (lf 102815008776331) (lf 9445872513900345000124) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655847) (lf 3539307) (lf 3825655847) (lf 3825655847)) (lf 113813078204559) (lf 7852630117))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x11bc4f24e459576390e670800695e32a045784e418f6e238c3044d01908e340271fc4cd0342095a71ec7d10f9a197c3c181771a63193455a8c491755238647088db1a61383e707850309fe19240f783d307fa05dc71dc3c3156a38e66248b329c6f238446d87fa9c1f140c27f83d308ce383a71acc4915a538ce4298c789c63214463f4def8a0613fc215843508ce37bc0f84e2f8d8a073c2818b6714f6316471783bf07c207c44f28ad70e2e29b45d78e2c9c5f05ec55a8abd14ca29d45698c2903e211bc6c64e2d8d721b143264e2b9b7213fa714c5031c4f36ec4854e25887e1b44711c7d11c432f8c5408b6d0a05387e5f38e1109f938760bd846f1c3719ac4f24e1997c2385e60d8aae9b7336e45574e159ba21f42709c4ff1c232a0c5b74b0d98362c32707c1f71b0a05d2706cde50fa1382e5328bab0c9934365f18d0d13cd38264508e07920e38166d187cc9b2f23746cb4e0391ae1fea700c66b130d37863be8de1190d37fe1ba8dfd97b637ee6338b269bd337ec2338de89bf737e41e1817b08de1b1433589e519b61f426fcc3bf07a607dc27e8df78f0637d65b78df38f9a37c65418be69bdf0f0c6f6cad718662cda6f5cddb13cd37a612281f707861c5c1f089e518b229ec5ee87cc9b0f1b443e58bdd14f631644f389e90e2e24846c34de78f9a37966d1890a9bc7306c60c4de18f1e1e346468c8311c629026efcc8311c6321a6eec3d307c227a46edcc5914f6349a6ecc4b3095a0f2a6ebc3e113d137561e983e109fa36444f44a4d949a32226e9c7cb1ba32f8c5408b6d09fd373e21f86d11b9b13f46e5cb6d1b932a045f187d09b8f13f46e2c7cb1b872db46e0cbe517c536fe64b8dbd89fe36ee60c8db998362daa6dbcb69159b30fc5664db598b229ec6d9cb6709fd36c63d48a3f148621f44e34daf95062c426d6cc6718c936ae53f8c19121536a660a8da798b631626d2c64903ed368e60c8da198362f826cfca3f1919336e66d8c589b3b266433b880d128d366e38d866f1b331a7432a4d9791ae365642287fa9b27287450f881b12bd364662c8c5b16cd363e20983ca9b1b27944f387ff1261362e29b85e69b1322744854d8783ee05ec6c2cad318922ad26c1c999105220343fd4d81894213fa20cc419082628fa229c3c70792114a6bfc2a306b20c0425a82cd079535f607280e718f622846404d7b8f5623d409b86250c210d3e1a78c7a9af3328460a89089aef127c2814d6592ce25944b183cb0caa35943fd4d75926e24e449a8655079634ac3d4896509da290a6a7c4e71a9d35ce3d48d449ae3327c2cd80a7073d356e4db8d5a9adf1d8c3ab86549adb1ea46b5c965147d357649a8d5d1a56259451e4d698f56359e47a8a409acb0fbc40786809ac712746a1829f1666312457a4d619abe28fc51d84ed1a560f2c49a899907ca27f26afc4e7137228fa6aec937126a19546958d5b8f4a29026acc7ab0c4a1faa258c4b709620f2a6abc84d1aaa21043fd4d5591d626d451e46e78db61b9a6a9cc7f00e231e26a8ca3b148626e46a7c4ed0795353649a8a04946b28e451a839c9a9705ac0b78ce29a93142c2838ce3800e338c3264d47905a15626a2c9650d611b9e37386549a87126424683c29a8304bc094800e9a7f040409b82550f3a320a69ec3c3166a2cdc5348a6d16022c5469e837106ea0b241248823144134f618a87f110ee0b2450f824906ed34ee036806f1a71342642488471a1134e663f8d3790aa31e269ac8290b9e174c43f880f0ff534966928c789a670ecc41e891911ae34c642487fa9a5f12742814d2d909620fc3fd4d2b91d623c43fd4d298006005c19f8335111e0c5a693cb670a0534964298c889a47322442888531a11348648e89869a3f0cec68ecae51a37306c5904d1993d2261c62c8c5b1875345e018800e9a2b2f74689cc5b172d344609b81669a1f2b9c686cbe518c1342e3c68c829a1331e40398c7e9a0f211c3fd4d059232321a681cc8711ca2462680c83b0ff533fe5f887f299fb0c141ba4cfb8e92330465a8bab1892308267cc8e3123133de42b8c7e99eb1d5432a4cf386de0dd45808cf1903e0b22677c10f02a933b63ff8807067d33ae0038a7514e533a63c787ce99cf1f3c3e8878d0e8e320c30d8c8099cb33040038ce3976233866078a6e99bf252466eca3b1919336e62d8bdc99b3236c63e4cd797ba335662d8ae099a72464424883d0ff6236446d8c8318fa1e3409082550f9e33465758c6717b5333e4728c8c999b113422383ca9997163c2e74cc9930e3222663c6550a32174a662c5930151330e36c86e50ca9330639b87430c9909d613a8c70997f1d243e8416582ca31c265ec7d10f9e1d0c6544cbb899213f265cc81b081e1a643268bad176229a45388c2f17de258445887f2996f1bc437a8c7f00e631ca65ac663126532ce06c831b06a532c62c585ce995f131c3c181ef04a6095401e81a88cff19fc1fb8944995b1b344be42d198f20b4463e4cab8c2a1474304858d001d32a63bf87850c99329e36685628be317442f885d2994b31e463d82a506b1328e316851b0ba5328645988b90fe5327e050859a993b174c2fb85d099370d5c1ac837f0651326630486110142166264bc8a11215325630886130c361662649c9091216206c43387f29923261c4be840312c1323e2b1803b0a81) (ReplayFast.packedGroup 6 0x122411b8d3b191a13546ab8c89087e13f45b28a8515d6054c7008c8b097231ec0618c8100de071463f82570c521df43ce87eb1906336c6614d579cfe31dc69d8c8d09aa082c63a8237091239ec6d880cd1aae13f45b28a8515d6054c7008c8b097231ec0618c8100de071463f82570de218a47414e019b6239ec73f8c771a76323426a8d57091237de27e81a196ce29ec62c8b65150a2bac1058081003601546fb81a09aaf072c73d4d3b841631d42448e7f18ee39ec6d88081003634ec64584b107f63804261846709a2369463e83d307c2140c5b48a7d187a355c64481cd130d355e4b38d5700da31e2700cdb10416122473f8c771cf6020400d84ff16ca2da45428a7d15d630f47428c89087e054c02a81c5039a001c12b8a6314d61c445328a6d156a2b5c0fb83bf1c0205ea742cdb11cf601b40378de89a7739ec6d8820b0102006c71e8d3a9d03310c567cbe5159d34ee4e58e7b019a3a04213843f0876322463c8d3b0c9e1b6c4b28999109a0fc44a34e81940e122473f8c770416020400d8e8508ce13347408da49d0b122473f8c771cf636c427e8b6516ce2a1453d8aeb18b20682741c77d0fd506861058081003601540a981c5000e095c5318a6b0e2229945368ab515ae06840fb4d3b940e122473f8c770416020400d8d3b08ce13346d283d31d030f846edcddb1cef27944f4871710d226cc0fb8c531bab2f6456d4d3b841631d411b8e7b1b6203340558d3b190237543148e809bab173c2e98dd50e461fac3788e809bab195428c8e809a7712246d8820b18ea020400d80c318f637641fd8d3b190e22746ea84ff1cee369269dcdb11a7639ea740c06f18fd39fe066820b04de31d273ecd3b190d18d631a8c7e9cf703341058c751cf309e46394db1819a082c13dcc7504f631c26cec6e712ca36746d88d8f87ca11cc6c74db18f5228fc23c8db09cef2d9c2378a7b18b2279a6cecd9d07e2266273acb651ce7319c5754e71985e257a737cc79059a31f2736c8af11c617ac6414e3380ae38ca732c2bd06dd398e53580069bef37dc0034cf186ea33c41b74e5598f20a841ac4cc990a23322729c869136538761e08e629c1f001c0fb8def9ca629aa46fc8d911be1fea683cc8718fe320c48c88d911be341a56eca7915b92b4e73281f683e32b5c0fb41a1877e3872066c0cd02a2321410580810036068470781c3050e08ec72a8def1916082c63a808103c205a4055848908c20f6411c81f10ee62b4c6408a65018639a65aa84aa9cab2db45408be31c7a3952707c0ab02d207841058c75190a03340d08c8b0102006c639826b18ee39a47078b6d15022f8c70187310cca1c2c11c817709722ae463d8a6d018639ae5e887529cd3322c1058c7503c2006c0b480ab091211841ec823902ea1dcc55c8c8114da030c5ab84aa9cab1f343e8871103e639547164e6798662eba717c43f09f9068606681a10416020400d8e2f1c7b37dc71e4e2f8036020410580cd02a206840e18287047638bc23081f11ccb2b5c5368a6b1c7b01540034e2f819a05440d081c3050e08ec642820b0102006c6f78b6d15022f8c3e886d11c5d06860d08e3c9cc711bc72489e49cc323946a783969cbf0c746c3c849107a1fea0d0c20b18ea31cc1358c77003602040668c8503c205a4055848908c20f646c3823902ea0f0c3988ab5099a29947018a6315a62f6c00381f7150a04240d0878315d6095a71ec20b18ea31cc1358c77003602040668c851c1e2d945b68a8515022bac5f18e030e821c2c72f8df702ee19340038ab50f1204240d18a6504ae2b4c23381f69c0738f43c487cc9bef1c2c3328a631c0629aa66dc5890b9d03361058c7502d202ac0f08df704723214638827718e609b463b80cd191612c41fd84890102006c66d86650e16397c716864d0f121f3c5f18a8116da140c27f843508ce38ec0bd4e5f8e1619945d58baf1c0729945368ab515ae380a66dcc7504da31dc13b8cdb18e539766a788e50739396e36786d11c9f393c63f40cd819a082c040801b0e821d1438580cf15322a745328a6d15a62ae4701c1f7077e05ea46ec8dd1c0537de1058c7518e209b463b827718e637dc6424e5998f631e415183589caf38b40fb8e55975e394e6198ad69c9f21446444c479892311a6fbc7310416020400d8df708c20f646c383c3099a10ac7278e519b9614026c3c3d908c2361a727c6c5039e05ec55a8a6515a62ccc0fb83c30f061334726c7cd1c97370c2804df99c92261a31cc63918fd37de00d808104161cc466d4de999ee31e26eecb330785336e66d87d117c62a045b6850309fe10ac21a84671b4b0f0c6c3cb33166e29945368ab515ae369266dc6c5039e37dc2818bab175e2db45328a6d15022ad456b8be302f61f341228df8819b082c040801b1c9637a406780cd1152336c6ee8c89087e1b443e88bdd17c629ec5408c5916da279c27e846f048a361a6eec20b003625d46ee4e4b8416020400d849b093e123c0668a99153a29945368ad3157236926f4ca99153a29945368ad316662ae46f483bd078236966d2817a9bbb336c6ee8e4a99b71b1433587d119b627a2725c17b156a2af45328a7516662eac6148df70fa22f745f18a7b150231645b68d8d0a0611bc21583c29bef073c7168df70a0539261f0866b02f62ad45328b3317560f0c0f7864c9c8f)) (q (ReplayFast.packedGroup 6 0x13542688c8d0d5e31f26e9c6e31d4a3a9c0ef84ff032e2db457882529acf1a7435481de8d5f1abc0ef86a1148628fe45789088d5f1abc0db8a3f1486357c4fa89f11a560f2c15483f89a171cc43e84a9b8e621b8c7528ea71ba51dee6388d7918f231dc10a82090e623214066801b0156322c6b38c7b075a1de43bd87770e061c6c38f8a9b099a10042168c8919ee1f445ed8a8515d6094c127878d0202320c30d816699ef0f4c75d8cf6953732142ce821507a6006c75c8a9b08863854668c65f0d6e3a8254dc0cd00362d245a58a6514d22b0454d8ab701a205e4002807f0c8e197c0d48cd08ef716746388c7918f60eb46398c770e620f4c21380cd003605a4055864f0cae19bc0bc81df156a2adc55c819714ca29a45368b3317562d2c54e80d100fe020c3bd83fb099a0704127804715d6059c542861b17b6342c3e6477b8786110c263824f15d62bb45428a7b17b62d4c23889a70fa21adc32647798ef619443bc4d67991631dc10a82090e620f4c64280cd0036032c0598c811d7a1ddc381871b0e3e334c643889f1d7e3a7c32f866b13d2316462d8b6717ba13fc3e584c309aa13443c68c8d18fa359c6414ebf87a6133420084ff16ca2d9c5428a7b15d6316412989e90f1219ac7504cd3876618cc4298849107a215464487fb18fe246436688d719a613546464ebd98e631dc1e98427019a006c0b4864f0cae19bc0bc81df156a29945318007006607041fd8e9e9b2f365c48c4e9788b60f2a6bcc42918ee085439883d3190a033400d8e970e361c7c6bc875b190202d474f8db10cbe130c26a84d10fa2323463e8be1148229fc45788e5183224246434ebb8cbe1ad4750cd3102f136c610a8db09af33a5c38f871d0e361c0c328843d08520824638873107a63214645877b0b3a35e47508eb98036130c26384d509a20f0c6468c7d16662cec5208a6514ea22bc47a8a99156a2ecc64180d102f21e34042807f0cbe32f42f58eb797b63ad66338b9e9d4310a474ec21507a636c627f8b6d15022f8c34687d099f30ec467c468d842a13fc5b28a8515d6033400d865f02f23a7c55a800500fe2994560868c9af3085474e84c3098e135426883c3191a31f45998b37167229045328a6d14e234ac47a88e51842313c5f787fd1906321c44f8db11af13a7600d80cd042a02cc74f866b1d5213fc3c7878d16ce32346418a7b0c3631644f4889f190e238c48c815d0c1d3a5e21e8c89085231cc104873107a6109c64280cd00363a5c75086550eea1a0c371859d1d4a3a9c7548e9d0cbe1f2c5ed8a8515d6094c12a807f007a3ace0688eb1800e2a64757cc4914c53a7600d8179156a29945608b3317560f0c74e8ead95d62a14755cbdb0f993aa610a80cd003602cc74f84ff0cbe3712753c4c309aa13446468c7d12ca35544cc8d8313e228f2752c77d0f1e1e346468c8312ca26644f88a3b11d2360a74fc1791d3e2ad2751cc6716c93a86214821507a6033400d86570eda05e46408ab5016a3a7e5328a6315822ccc5d580070786131c0d18aeb150a3a620d1c4c703463a76657864c9d2f08541048731190a033400d8c8b0eee1de432b859d02f22ad455c8abd14ca29b453a8a6315822ccc5d58a9d18520f0c2638e9701a2001403f8e99150a2bac12782551d371a4c0d44e9996ca13fa346c24f04aa1a340d44e97898e0854066801b0166001c27f8b6516ce2a1453d8aeb18b236344d3864d03471e240d182529cef39dc3e64e95927212d44fe4e9398e609c46384e918fa23a3e6d189069d1b2424745cda30fa13a264578e8789862902260c8bd121112fe26083c7097d3a160e58e489d0721044ca87fb136a27f273fc31d18f933461278cd10fa139ee3058c829cf3214c643889f1c1939de66882529c9331c471ecc7504ee31ca70ec47115da316c5a9426d98e231d41368c769bf304b40074df7909a1fea6d8ca7b163a31644f389e90cd624c43f78807136611b419b4ad3982a242a105cb2718ce304a0d0c8bf12050336066820b18ea078400d8169015636c45698e851912387473d826f0fc631dc11c84890342322c2588a4b07f6323426a850316ca2da45428a7d15d630f40a981c5039a095c3cd8df88343082c63a81690156078456980cd0fc608e4244826f18ee39ec6d88e85191238740d08c8d09aa37da0d0c20b18ea05a405581e115a603343f18239091209bc63b8e7b1b623a146448e1d0102006c503850316ce29ec62c81a108ce13346d283e11c7a39da0d0cad302d207841058c75019a36c47428c891c3a02ac3f182390912140c1378c77034239ea70ec43f1cf137666ec8c7a9c0320941644d95907236526edc47908e628f26daccb11905355e1ba8d3b9bf62aa2569ce7b019a082c63a808103c2006c0b480ab1cfe31dc69d82390e621d643b58765191619543418d5715a6119c26a84cd1c92369424d8dda95a736c4066820b18ea05a405581e11a7608e400d80811cf639fc63b87310ed6322c3ac87650caa355c6da8e0115a61402470c8e1190d380673d8e7f18ee082c63a81690156078469d82390e6203343b58c8b0eb21d9432a801b010236c46ab8df691c3246463e88e118f12b4e23083d91b4a066c5b28a8515d6095c3888ad29b6b054c6d84d578d0610ac21a8da5091e119c6da8e1c9a7739fc63b8e7b1b6203341058c750156) (ReplayFast.packedGroup 6 0x242c4338059000e298c5338a6f14ca29a45388ab5180230bc59c8179115a0f0c33587ed09922584656468d842a10b463983d3084e05a427f8b6d15022f8c3e886b30d1a3ae24b2c42d18e61cc41e98427019a006c0b48c7502ea1dc43b9875f156a320432a8a650162380c5318b3317b6001c1e18a8515d635ac02c8c7f0dc2077c135819718ee0424127485798ae321c00d8e3101820854640876d0eb6195463986e30e620f4c21381691082215c4268c7f0ff6259427f8ea71d7125965b58b6d14fe2a0460c8be312121f443e688af1d761df43c08c8d12ca26d451d4e3198e61cc41e98427019a006c63a81750ee21dcc3af8ab51902195453280b10dc609ac7018a6318ee2f6c0038ea51d4e0424357ca850d5d315e39883d310a6322462b80bf0182085463d8c810eda1d6c71886549d7b13142648ccf999e31f2718c0ab10aa31fc36687d117c62a045b68e3109fd3a7e30c8c829c63212441e87fb098632bc63e84d109a631dc64689b50f76235c5204c57803631d40ba877318ad33164b28c8c9847321439880cd003602ac6458e31017e030410a80ad18f6308c75e842d04123214645873107a633143e88bdd17be2f845f18a7b14fa29fc5408c59187a30645b689091216360444b8e9f07862ccc59c8a6514e22ad45f78179192619ac4be4e9f898622bc645873108b6131c2628469099231dc63e89e5191a0e843358179156a29945f48ca119061ef40a28a4107361c7c44289c6998b10b43bc8c8518e60f4c21381690d66197c3668cd102f23a7c63f8703156a31dc42788430eee29940ef87fb0cea2ccc12c81ad035e097c1e1845b07960a84018800f0642331275ec42d07a6006c0558ebc9d831e2c5104ebd990e31ec424883d10aa1fec63f88650d9a1f445ee8be314f62a0462c8b6d09fe130c6578c7d098a134c1e18b33166e29945368ab51802313c0bc8ebd0c9226ca657c83d10921fec1d788db063a0e5c17983529847321464582e70e620f4c61183fd1b022d9c5b68a7b150231645f187d10f9a197c0bc8ab5157e299453c8c2b0d0a2eac6c6870f0c99308e1e9844316922d2c5328a6916662adc61183c302f232bc75fc65f0fa138e622183c31c722d22718cc8519160b9c639873107a6006c63a8175156a29945998e310b3a380c5ed8be3150a2a045758b6d1d7e10b41e1848f09fe35ae2638d6a9d7f0f4c00d8175157229b454e8ab714d22d2c63a8c73019a110c135840107fa31dc27f824f093e040c0694e0398ea380c6394ebd93ca279c3ff88aa9c63006c7188c87190a32046458731113a31d4639890b183229fc5f08e039c0635aa718c3d3003605d462bcab514ca298c64080b1000e215402c8c7e95371ab464280cd003602ac63c8c570412030410a80ad1c6231e421e8c8918e632043b6875b0caa1b8c21381691d7a2a6c75c4ebd98f210f46448c730dc610a41e9842702d2197c74f8eb998ee06c40ef4e9d9b5a2d9273bce190f9938c66408c79085210f4642873107a6322c7188e890fa22f745f08be314f629fc5408c5918322db427f8e7702f2192433589e913ca21a423483c3166e29b462789b3141a242273bcab5157a299453a8b33185239da744c43d1d0b3224643885100e231fa722ce4502f139de65783c29c6332146458c79087a3224214873107a6109c359865f02f22ad455b8abd14ca29a453a8b3317562f1c61483c308b632bc7188c870f9a1df434286d70c9a157438189a70f021ddc6c68c8d0cee31644cc882b14f621745b38c150fee13fc48489c71d1138c61e9865f02f22ad45328bab0d66109c6428e770eee1c0c75d8e309cef1cc433a86771332211441587fb0f9a32a46418e1b8c32162c2e64c5787a6006c63a8175156a29945318c570ee632040588dd380ae001a6bcce731551315e1e98429003605d455a8a6516660f0c55e8a75185210f464287311916315c3e88caf891e2f745f18a7b150231645b684ff08d2386c6c64c5787a610a400d8175156a299459983c31916123c6428abd14ea30a45d58ac118ea10f463987310cbe35e43b7875d0caa1a0c32689a71b1a315c5428aeb195e35aa6bcc65f07a610a400d8175156a299459983c31916123c6428c7518e6033464080b11d3e35ae1358c768d5b072c3564d0b991a1eec6b54cd387861dee53c8b3c8d5b3a147498c711af231e463b8731084e02ac3bd86ad0e061c6c38f875b1902032c63d83ad19a6130c26a84d1191a31f45208d2b054a0c041c6835299a731dc10a83d3190a006c669842d1b6100f61298255007a001c5318a6714ca29a455a8ac302f2191c0d44cd398f2322467b8e148d5f2bac12a46ad8ef631c46398d7918f231dc3988427190a03340b480ab1a1631ec1d68dd30eda334c32a8c871ace39dc6448e9d098613542688c8d18fa1ab474586ae9d3b10b474e46ad8d661b340ef8c7f0d5a18b42ba81670a3a35026f8cdf10fa139de39886e31d4a3a9c0ef81971ced374e6428c7718e6082439883d3084e033400d816919021dd405a864f0cae19bc0bc81df156a2adc5328a6914c62b045998bab1696001c01981c107f6110c1e181a315d62a145ed87d10f9a1e0c6684d0b98e608541e98427019a006c0b480cb016632043b68cd30caa321c6b38dd3191210b474f865f1a162f845f18a7f150230645b684ff0986))) (q (q (ReplayFast.packedGroup 6 0x10f463c842d02d2109c639826b190a32040a883d302f22ad45328a6316662e345d58be9185a001c1e180590076116c264846918fe380c5a58cc7190632a448585e70bda21c465085850ffe192c13b4cc7828a331a5a5cc7307a6109c0b486b319a225ec0ef870313ca06bc32a8c8b079614644a086809693134c26283c316662cd45328a69156a30bc0bc86470cbe19ac13b41b187a61f443e68cd103621dfc641461998e60f4c213816919123af426183fd0c322f7453d8c5916920f0c22d84c908d213146468c7d169605e433589e51916238c1e581af12ce077c21286f7059a354a5a5cab5156e29945348a631696374a5a4cb33167229945388b4914de374e6e984428c330ff426183d30fa2186432f8c7d02f2131471d4ebd89fe2db45408be30fa21f3432f868502f22ad455b8a6514d2298c5e380071d73016436b4e9b82a609c2663c3a10986298c5998007078600cc2648c8d0f7a23d4521885707360e74150831b063a20d400787fb0a4e00c20d8cc7307a6109c0b486b30d9a33440ef8c7f0e0606c430a8cc69a73185475c48e3927212d4502461998e60f4c21381690fa21f34359865f0efa1a140ef81791d4206c40d78ab5156e1c0c3bf878114ca29a432a8c83191a2ccc5a58bc711ea0f0c521845b0c320f2c4ba896312761b5c22186810aba0b9c291885c8c3320ac4b941a3990a1a341388cf71902186463b83d3003602ac0d18c7b1a72085c10a80ad11c63a9269ccc8118ee068c63d8d3907a6033400d8169015605d46da8ab51572001403e8a6514da2b045998bd1153638cc5758a8516ca2f6c752866518ee2a6c63a84ff091208e471e83c3085a10a46924e3d88b6123c10387030ea538ce127825508023a6a69cc10f02223bb20d1cc7707a6033400d80bf015e05d455a8a6514c62b045998bab000e2a6c0848caf0cca068c5758a8516ca13fc719848b191210b41e141a39536093c20081a2995f0f4c54d8ea51c7a2f6c2458a8507862bac200824e8c3302ac639826b18ea02fc63d80ad042a085c1e9801b0c32238e5f18a8116da13fc26183fd11c6001c5378a7116720f0c75e84c518fa0e9448c862b195e354a471c05700b234e230ccc7307a6109c0b487d10f9a1acc32f877d0d0a077c75081b1035a097c381877f0f0219546418c8d0c32238c2e986110a32351a776cc8318fa186447383a512312cf659e864d14f22ed2775ca711dd32ce41e14ee7879612c449c8a049dcb001c771c12514ce31345514db58036034c6da81749dc330cc55c4d979b2e323267bcc8504e2033400d80c10162072c67b4edf94863232769c6810ca933de63a83d318e605d455a8a6514c62ccc003826b18ee2a6c0848057006e31e41278aeb150a2f6c63b83d31da631dc63983d3084e05a435981df032e093c5758a8517b63a943998cd119ee322276ec85507852146643885118fd34461d38d109db722bc45e885709e2323276cc939054212d41fc4ed78c3604d40b34ed5865e241a769c7d10f9e199439987891a6205ea6fcc1271bf13b464768c7c9d9f2a0c5794a77800e29e453b4a7394ea14dc539800691df23bc6464ecd94d22dea765c4eb07953b1e1e187f316723a8e6078bee964f3a8c5934ec594fe2e1a138c1cb04e1338603f84f7049d303646a8b8594e2303242ac00719c22ce2429c39b18f909c6346885504e2214a13bcec7121109c66388c73190a2e141e9801b04e231dc13b8c75042e08547528bdf17c229f453f8c3d18323b141fe8a9b09aa24245998b3514ca29a455a8b49185e05e422186470cbe19ac763c97d10363242762c01b1c793aa64608908947b28f46464c5794e62f645f84b8598e2315c63b843d191210a463983d3019a006c13b8c75042e08547528e3d17b62f7c5f08a9b1d8a2a1453e8a7f16662cd46968aeb170a30645328a6918fe242455a8ac316f605e4323865f0cd2158c40e805f191e06a43c685e104a136d655c8c33153932c66da8c8090a7321c42a8c710d1a32140558853190218cc6588c79076634d448c4cb198e609c46588c769c7b37447524cb1887a322421480ab0c6631cc1e98d351b2a24646588ec504ee0ec46418c7518f61e3410b8ea89bb7376c6464db19d6a2d92429cc71190a315c63b8e3d1d8e31e464380cb18f6085c1e980ab10a632242168db109861344764ccaf18f93b1e21e8c890852321c10b83d31b2a36c4762c4c309aa13446468c7d136a35544c489fa999f13542688cce9d872bbc5d2cc1b1749215642a8c849d7732c43fd4eb9996234b2753c78d04a93a963e687d10d0a1e0c718c65f1d4121566458c7110aa39220d1c1a30785215610a82170036215427f8e3118ae31da718c3d3153613542638b33166e29945368ab5189e05e4324865f0cd61f445ee8a7b18b2342e4f28e5313d1315e1388c72984730fc5c2485598e60f4c5b68a8117c61f343e886850cbe05e455a8a65175619343c1827118ed214642a885118f210f46444a9b87fa131c1e1468d83961a324b2c4c309a2134c6858c7690af0e841ce839b059a0c641e546ad915e241a346cc850d5a054439883d3084e006c0b48c731536308c4e58c57190e215c644842d12ca082405f80c1015a32043b6875b0caa1a0c3468e031ad631fa701c6e103be06c41424d6b8d9a1f445ef8be114fa29fc61e8c191212) (ReplayFast.packedGroup 6 0xe8c63e414f86b6175411d814e829b0d6c11d85d502a205321dac35b05ce054419583b487730d6c173815111fe0ee20b3c16718e103c664080f118e9186e6408c710c36320a30bcc81190a185c64140e19902038463d40db9902036c63840e79902039c638462d98fe31c43168c808c633204642863118e118ae6438c7f0c563202317cc81190e18bc6424633990e31c43198c808dcf32243738c848b7716ec64047738ee631d22e0c5c11901171e2e38c808ec732143b18c8a8ee3322c3b88c748ed731d4645876b190932ce6458d6f19091f763ee8c848eb732043ad8c8a8eab32043aa8c848edf32043b78c748edb32043b68c8a8ec332043b08c848fa71f4c64245c58b8a320211ac23518e91d9e6408c850ece322a3bac2090b3a1f0c3ba47778f86272c10487768ebf322c3af8c748ebb32043ae8c74846f08dc63a4769990231d43b48c8493ef27dc64547e38fc632123dbcc8d0f6e320a3d3cc830f4e32123d4cc8d0f5232123ddcc8d0f7631da3d2cc8d0f4a32122f9c5f319051f563ea8c848faf1f5c64247bf8f8608ec2ea87be8f831f0c503823b0f811ece63b87b319051ee663b87b919051ef66418c8d0f7a31da3dacc8d0f6a31da517ca2f1919097612e8c7684cf099c63b47db8fb632123d7cc85191a1ebc63b47ad990a1eb463b47eb8fd6321252ecc7d18e232cc63d4a5b939625d450388ff14b523ce4e58a070f8625d452e47d98c1a1f6430948ed91da23cc3fd40e998e203a463d4f4f8da210fc3e88f4d930a29065ef8a3b987e30f220fca41083e28ea7a5c89f11421dce645877319013d2637486dd0ca937de038806d18fe1bce3798c729487290452189b512c637da7a3c9b511d229027a2cf450f621edc32a4f458c22183c52186ab0b1219527a1c3dd02f13d0608881549e7f1c944e4439d872a0e7444088f7905223da79ec94d1296380e29f864d1c062dea79dc35505f60d5a166c1af059a11142124f39923e247467b4f37857e0af462b460b8b1a182a541ca8316613cd62e380e701b6003c2a585749e2f213c78b4f3389aa04443ce82569e63162c3054f2f8a86182a796c9091e570554794cc1d15632f945584f279e4625fc4be84390d962cf2792c9e713d226844cf8f23923e248459e4cf58ec233d2790c8291056291278fc7f70ff2216a59ecb3d07853c7636887ce9e371d143e64f1984160dd278bc8430ff53c5619d833f060a0c2414682911d8d3c4e21e85008ef312b425787789cbb0a841fc4cc798fa39746464459998e31f222bc459078a115a788ca8315a13c3e0f281e31db93be60ce8ef8985b31246164f0d97621932785cb8913cd09f613e8c709e130f9c15a4e3d89aa360246dc8a31c790c7646d831c9e0f1cf4782c1e7044537be6f781f89bdb2e6460d8c5e971326744cf8b4a95032a045c44399878637b40fc431d863a0e62781c6231d453c0626884fe9dff134c50f4e879d0e323277ec8a31df714242db4ef98c9a2ec4607819914de001a77bc1e703c6352266dc5eb19b617b22e9c0ed0ba527fe4ff8c8a9deb2cf46a14ef3891213fa778c4a11ddf10f42814eed8ba6320253fcaaf14fe2dac6c04ecb873a31f275eca63000d2c9e593837489cb31f42728eca889f112422783ca9d772a0c55944eb89d631f248cc3af12313a961cc8c7c9d470ebc42488df12313a76305861110fe166274dcdb70a0135fe55784d11afd0e7e1cf8c7c9bdf37bc0034a6b986629aa71ec91d13d129c65388a6c9c7735e412a4e338c9a2b0c701cc4d1759315e3f98c57000d374e27e8e9d1aa536d63ce826f18ed35fe53f8b6b0a012c1e1fa82b494f329e45834d6b966a31345614d53943e28844ce899f19ef25344a58b4a99b714cc5ab4cc786320e52657c4d104a932a64bf882305952f467628c40874b0e946434b578af215ec5a5c64d0fe63a8c5d84b4980b201940034ac18f5e290255cc8c112092ade5208c8c953712842814a858156030c1acc35918f5129645484a5067d29f615d84dd06ed29ee18284d906e929d66b789b512d61fea536cbef0fe529a65f687f28f5b1eb46414a658a6617b2346c5790afa3522332c83d10923aea30cc76d0eb619521cdc78f09aa09520bac1cb02e909c60bd821794ea2af20d8c89f1215068e0038b7b189a299a0baccf7190a09c40a8868d0346321c0d8817504120a120bacc7707a6033400d8169015631d40ba8ab5157229945368ac116662d5c5e88a9b02a6085c002807d015e38cc5758a8516ca2f6c60984ff1d4a122433282391c7a12ac4ef890a842f054c1e9801b02ea2ad45328b3315362ae45368bd1156e29a45e38a63019a36d40038caf00b200dc332824f15d62a145b28bdb09fe127c24587530786192c3c1842d0dae1f3a0d8c271034631cc67b868d003602ac1358c75017e085c10a80ad1d3631ec0b4842718e609ac11d8c87190a32040a883d30c3210b40d88bdb17ba2f7c5f08be3150a29ec53e8a7f15022e7c62c8c3d18322db427f8b4918fa2d2c32386570cbe19ac1cd83c3166a2ce45348a7116b629bc271800700b200ec63f8e030caa2e3464188bd0f1617b25c6c61519b50e6e21e8c7918f60e84261842d07a6109c22d84c908d232344f28c8b1afe2e345328a870736003c0198d6b00f50e6e1d0831b02720d4c1cd82a51a552e3661682769697)) (q (ReplayFast.packedGroup 6 0x364638422d845a31d2071cc7501c631c20acc15918e105860b08c7081af31d406b8c7081bf320406f8c748eaf322c3ab8c848ad715ac63f45718ae231fa310cc7f18e21884641461d990a320c30e8c7e8c2b320463f8615190518a66408c850c5231fa31bcc8518fe18dc6384635990a18d46434ce799ce31c230fcc8718fe187c6414d7d990e3a7c6404623990e32143118c828c77321c642863b18e118966428c830c4a31c231ccc870c7231c2313cc8718e2189c641427398ee31cc1398c8494c33a4c63b426f98ee31d41378c8484d731d463b826b18e51f7e3ef8c84845708ac63a4231846231d213acc8504ea31da3f2c7e5190907660ec8c7282af055c6384229845231d2119c23318e908be1178c7484f331d46398279190909ee13d8c8482bf057c638416382c631c23f0c7e1190928ae5158c8c944f289c6464a29945232324c9c993191127be4f78c8a9227244c64349ed93da322a512ca25191924364868c86949b321c5268c8c949f32246428a4f191929566448c8b14aa3212525cc8d190a292c6454a59990e322452c8c8494a7321c6448a531915291e6468c89148e322a524cc87191a29246454a51990e32345288c8494af321c6428a5719151fa63f48c848fcf1f9c6424915922a321a33fc9750cfd25c64ba8a0712e1250e4e58975128521664ba89cb11fe1f0c53042b78aba25d447f885882a30cac15b40ff865608240a8859d01fd03e6104859d02a203e26a0cc7d1a8231c21ddc32b05ce054447f83ba81f70824195859d02a203ea142c2090f8608ec0a88284850f070c3e1815104760a1a140c2090f86070c11d815105010a2610487c302a2070c14448fb9afa31c242ec55d11fe0b9c42e45598aba15622aac55d0baa15522adc5d50ab5155e2ea855d0aad0d6e1ad88ff0baa23ea47cc35b11fe281c47c4d2b991a34ac63e49479396251a295c59d0aba14aa4a2c975128918363068c829ab7322c6468d5b19090e5e1cb8c7c9a5b32246968c7e9933167464c8c829acb32246b28c8c938f272c4e34c9f8baa327a47ec35b0baa281c47e4c9598e2325464149c9940e2722522ca45191935b66448c8d1ada32126b4cc8d18fa320c6b48c84840b082410244bd9396082425e420384760824101418d8412070c0c642838f8608240e1823b050535466458c8d1aa231f26b0cc89191a31f46b08c8a9aab31f46458d55191908e611c8c7486470c8c63e432786560c9a18fc31f18f535ee73f8c7a871f0e3c63e4381870231f21a0c34118f50df61be8c7c86ff0dfc63e4321864231ea18dcc7b063631f2192c32518f90ca61ad83289407280c64549fd93fa322a4fdc9fb19150e4e1c98c7c85ef0bdc63c438b871631f21c6c38d18f90e261c48c7c85e30bc463c437b86f631f2167cc7d059e31e2171c2e705c50bbe1778c7885eb0bd463c4383870631f216ec2dd18f90b5e16b8c7885cb0d6c17242db85b631f216ac2d518f10b4e1698c7885b30b6463e42e186b60b9c17042df85ce0d6c16f497392ea25ca0e0c23b038106fe0e1823b037d06f60e1823b037906460e182090321353e6468d4f18f912fe4e58209065612fa22ac97505ce1152257cc8b095e31ea18ccc7d063231ea6afcc8d1916357c63e49c393863232100c20118ed139e64684e718f913d6503823b09e90e461c88c7c870b0e1463e426184c231da132c26518ed096e12d8c76945b28b464644f386b608ec27944f1991a31dc2788c7c89d713ac63b44e9991a13a463b427f8412070c0a8823b04fd35ce6448c8d1ae63212304c609190518463088c828c27184c6414d71990a32346388c7d1af6320a293c5271901146e640851b18fd32ae6408c83195631fa291c523190115962b28c7e8a33320428c8c7e8a4b149464045298aba167429445c38b86320228fc51f18fd1476640851d18fd14862908c7e8acf159c63f4a5f92ea23fc3e18a0714bd34fe6388d3f18f926664cc8c8883bf077c639427d98e609f46424c9b993631ea1a8c35118f50d5e1ab8c7a940b28146454a019402322a1aac35518f535366448d4d191519062ea88ff0aba16740a886408c7b1f0c2ea859d11fe157431e48618aba25d447f82e710c1190e3e181510baa23fc2ae864290c70b9c4ba855d11fe218a31fc7c302a216742ae85d50c7d19163e188ff0aba16740a8864486a70d4c63d43b785ce0d6c19588ff076d0ad617382b485670b9c19582b290bf25d42ae82e710bd115e17389750386115a42dc2e712ea23fc42d4cb7990a32dc64445bd8b7a32022dfc5bf190117de2fb8c828b2f165c64145938b2632022ccc59d0b3135be2ea8d7118f9166e2ea859a8b231644640458f8b1e32022c6cc810b1a320a2dcc5b9190103f619582090b3a03f207bc2090656054407b41498baa054411d8148828f0d6c11d8151028d052e1ad823b02a217540a5426984d231da307c60f190514be2ce852e832b08240ca41938386064a0c7c2090386063a296c55d0a591c063e189750386157438046df98fe1b7c64446db990a1b6c64441bb837631da1a1c34318f50d2e1a58c7a896731d42598c7a897331d463d84b9191503be63d80ef18e903a60748c7481db320463880ed18f50d261a48c7a875b31ec63c83ad18e10e8663e8c7b074231e2079cc7b01e63202072cc7101ca31ea1d1cc7b18e2) (ReplayFast.packedGroup 6 0x320a53acc8119ea32123e1cc8b190a29d464647798f8616743bc8c7a92eb23fc4ba82e71e3d395672a8c7a90af31ec63e885718f13a0e63c8c8919163b6463d48e39912322c4718c7a9b2b321c6ca8c889cff321c63c8ec918f5333e6678c869acf359c6394e79991232346458e8318f12e3663f8c83171a320269ccc8118fe322469c8c828ccb321c63c8c830cca32020bac7c302e9351e6448c751dce322a4b2c965191115762ae8d469c37320c6438e1b190139b66418c7719023b5c6384e6198f239e46444d11990631e46388d1118f9397e63d8c7918ee3b6c63e4e5b9912322c74a8c7a8c33320430c8c8a9bf331c46fc8c769b2f321c6cb8c8899f332346418c8718e233e463d4e41990e32347208c82999331fc6648c869b3b321c63d8c7d1cbe31e24e5cc89139632346ce8c849c9f32347368c869a0732346818c7c9bb3396c6434d839bb231d2229cd831911106620c8c8c83870b9c0e184529bd3321c63e8e611919331e6638c8691df23bc64148f1991a23c463e4cd99da2320a474cc8311d23232475cc7d11d6323251bccd9190d236664188d9190d235e64688d7190d27064e08c8c937f26fc64649bb9376322a4dec9bd191528ce51b8c8c936b322c4da8c8c8313062463a418b831631d24b4c969191125ae4b58c8c946328c46464a23946632324b6c96d1919258e6468963191127ce5118c8c83f731d40fd8c76844f089c63a493d927a322a4c5c98b191126264c48c88931b2634644493f927e322a49acc89126a322a4f8c9f3191527ae4f88c8a938b27ac64541d583aa31ca12cc25918ed0e561ca8c7c92df25bc64649679912259c64641b9837231da25bcc75096e322a49ccc891272322a4a0c941191524ee49d8c888477272c50389c4840f08ec1034185830a31ca0becc7302fa31d20c0cc73030231d20bfcc7502fe31ca0c3c18718e5060e0c18c72836f06dc63941d783ae31ca0d6cc73035a31da0d7cc73035e31da222cc79088a31ca303c607190517e62fc8c828a93152463f454598fe1514641454f8a9e320a662ccc5191135766468c8b191232146ae8c7c936f32344db8c8a91eb320c63e88f5191935d66448c8d18fa32146ba8c8a946b323451a8c7c947328e464649b9991a26e464544ef991a13bc63b44ed991a13b463e44479912111c63c444999121124639444d9912113463c444b98e6112c63c4451991231e42288c729a6b34d4640498f931e32224cac9951911212e644884b18fd210e63f884318f120fe63f883f1911213e63f884f18f12106644884118f126464c88c88932f265c6444845990e21146444847990e211c63f4d099a12321a691cd23190d20e66438839191120ee643883b18fd243e4878c86896b322c25a8c7a896331d42588c8a93eb27d464549f993f2322a256cc75095a31ea37bcc7f19121bdc6394d379c9e321a158c2b118f50a9663d82a518f10bf617e8c7885570aac63c42af855e31ea154c2a918f10bce1798c78868b0d1463d42ad855a31ea17dc2fb18f10be617c8c788aeb15d463f484d98f221346444d339bd23222180c30118f10a8663c82a118f50a8e63d82a318f10a9e1538c78999b32246668c789093321c4248c789a4b34946434c9d98fe34dc643483d98f220f46434937990e32346388d3318f117362e68c808ba3174464041b3836631ca2a5c54b18fd06d60da8c728a9b153463f45538aa6320a0fec1fd18e907fe0ff8c768bff17fc641412998fa04a4638476599063274640412f98fa04bc6384131990604c4638412b990604ac63841439906050c63e413d98fa04f4641412798e2049c63b413998fa04e463b413f98fa04fc63b412d98e204b463b41419906050463b413b98ee04ec641425f84be31da099cc7718fa04cc638426384c631da377cc850eca31d2376cc89126e322a374cc7f0dda31ca25dcc890dde31ca195cc730dd23212104c209065612ea3d5cc85191a1eac64145439906150c63f45958b2a320a2c5cc830b1632022fec5fd190517ee2fd8c828c03180464146038c06320a302c605190517d62fa8c828be3320c2f88c808a8f31fc2a38c828aa315446414137990631f409b8c709bbf377c64648e79906321c4738c7c828b320c63e814518ed04d66418c71026a31da472cc8d18fa23946434387870e31f20aec15d18e10bfe17f8c78874f31f463c83a718e10ec663d8c710762321a1d2cc7b074a31f248bc917190d24464888c86875331f464383a918f10ece6438c79076631c21d5cc7d190e0eac63843af98f6321c1d78c788eb332143ac8c749997332c64045899902162464147b1991a1ec464147a399061e8c64245cf8b9e32022e4c5c91901172e2e58c80994731fc6388ca3190135666428c8d18e235646414d459912351464646f398fe1bcc64241db83b631ca2b9c57318fd07760ee8c728ad315a463f456f8ade31fa370cc730dc231fa371cc730dc6322236ecc850dba31ca36ccc850db231fa661cc7f1986321237acc89190a1bd463946eb99121bac63f456d8ada31fa372cc850dca31fa378cc7f190a1bc464446fb8f86070c2ae86fa8dff1f0c2ae897503861bfa37ec1c30f8625d437e46f98f8615744ba86f881eb31d464080f518f503ae63a8c8101d631c20adc15b18e10d1e1a38c7a869b0d3463d40dd98f6037463a40d998f6)))) (q (q (q (ReplayFast.packedGroup 6 0x361c17982f7121a1b347b18a4914ae294c11883c50962035c6888e550f16321472480e3990e246c1fc40d781ae038c0074f639ec62f9c5b88b6f09fe122424e8f679af60d427b1c7d10f9e1d1c3be878b026e3d862c5860e9ebb0b3c5248a5714a608c41e684c30992135426783c302662cec5ec826d14c22ecc6ec843f193a361c48688531af6221c24e8c8b0a06370c65e4231922618ec7ae86391a4a1b3431987470fa22f6c6338c650c4e08c46c3890f18f632044fe899b136a22143c58ee71dff233c77f4c8187d60fd41804c7b87ca0fb418042318c763d7431c8d250d9a18cc3a387d117ce2dc45b783c51ec2109c21f8f63046231ec24483ef09fe130c41e8d87121e0b944da8d55156e359c4b94c7b84623d8c692863b1eba18e436686330e8e1f445f38b7116de0f1463d800f1ece127427f84c3190220f41724c8191ca350442983251b0d31ee7b18d251ec210fc213863b1eba18e436686330e8e1f445f18be518860f14153818307f220f448d82e518f625f2118cf63046212d47b38c81001d08c67b084270c763d7431c8d250d9a18cc3a387d117ce2dc45b7849d09fe134c1184c819ec634947b0843f084e0f14153818307f220f41728c809ecf036472a4f639a4a3d8421f863b1eba18e436686330e8e1f445f38b7116de0b3c7b384891ec53d9e692843f0c763d7431c86cd0c661d1c3e88be716e22dbc0b18e551ecb12747b1cf0114c13d8631d8f5d0c72349436686330e8e1f445f38b7116de140c244849d02c639527afc78b09a6392a7aec6390c763494366862718fa057c724826d0f1a3c745f38be316e22f945b78c430a02130c26a8ccf09a23b2c17b898518f7252463d4e4b9c961f3a7adcdd91a4a3d6621f8e229eaf288c4fd4c8994a6295c21f86cd19113d563db86549ea7081c3d8872b0c253d463be8ede95a30c6c06c834e94db0b441804a63949212d41e38a630e621d1c076863306b20d5477683f5055e0ab46bd852d140619444e44a63896a298c076863306b20ab47a54a6394a610f43668a490fa22f745f38be318b62dc45f28ae1172e2b446218987130a253c4a5894d14c6246c529843d149212d4486891310be20bc7738a6d055a0d1c7a5cd4102cd29b6773831b078a0f1c1ac83f9015603940b4800f1a8208940198ecb1a8613d459a8c4d158606ac0e98a6094c7246c25a83cd0ffa0abc1ac8a5d07f202ac0728169001e08940198d4314c62ce42db85af181e21ac5364f499af62c1a7a3cd051e8b211c71b4f3f9af631fa601c5470c212eae398874714ae2812531c5070a1624cc6108c491756298c3264bed8fe6300c6198bec9e7718ec52b8d049e6b252c5104eaf9266001c7578c209e632f745f08c5b18362e5c60c8f1e9e5f093c2f182529e4321546a14a6394c62ccc0038d4303d2088a78fc88d120221c42d94f1795ca2e6660d8b9898d330f461f8c689e132ce46a14f039b3a0d42775c9b51b0d3b9e1e283c7072e3a9427a81329db7252c50c4ed9819609b276bc9fd140a1c7c4e44ed1989a2cd41e14ec9835235ae6b583c29bef0b3c0074d0196da32366e087ce9917183430786a50ab932263a38dcc990b0fcc0b48301193a244c16786cd190a059c055822d004a127400780db0e8e1f4466b8224990b04cc6a0818305060622118c8e10c6618ec6408d87190a0fbc4fe8a05137619e43ba8230990b32046458d25190a10fc6444c8b921e2382644c8e10c763494313878b1e3a2f8c5f28c4317ba316c5cb8ae10c721b3431983cd078a361c4c28865191a253c24484b101961d1c111822502de3402642c8e1121e3204470863b0c7218cc69283c51b0e323425883ed06020b3c644864f0ca632143ba888513f532261e28c8b0df219bc64489fa9a0325344a580cb1a02229c3f98cf717de07ac7754d018b6e16cc2848b56991b27f41fc888505e60a9c6a08ea49903238431c8d250c761b34313878b0c660f1448d83f107ee24fc4a083f51c6e361c6438c8106021be41678c8b83be07045304c81990e32045008c89910a3212643c43f1e3a29044c34c85878a0f1c530815f190713d44294c818ca61cc43ba87c717c62f94621898718fb10fc7244c7b878a29244728937193a21246c386330c4e18ec6aa89b50d9a13c466e878d0f9e2f8c5f28c4318f6246c1f8867f130e280421f871b1ace1efa63dc9fb13fa1c6c25887bf0c9e1dd2431c3ef13f91bae24489fc8dbf1b7c375865490c3218c3fa88608fb332143ec8c8291db320c4768c7c883f107c6464c759e9631d2639cc731e92321263ccdf71909290e6468c791916290c6444a079906322c7a38c8c91ff32046468f45190517565038f3e873b175447f8c7d140e0e7247bc8ff140e175447b4c7798f63cec63c42cd98e631e463e82cd18ed182e640860b190531fe6438d0118fd31c66388c811e6a31fa583cc7f1e2e31e2173c2e7160d3a8e1738f089c6f321c71b8c7c889f31cc2278c889b6b31d46da8c849d3b320c7978c7e91bf320c46f8c869b0f321c6c38c788b3b320c2ce8e9c91bb323446e8c869d3f3c8464644e589ca31da72ecc791cba31ea22cc45918f53a566438c7918f63a8c6414e93990e31ec63c8c831e0632122e9cc8118e2174c63d4ac198ee32145608c8c9233321c63d891918f10c766438c7b063a31f267acc811e62) (ReplayFast.packedGroup 6 0xd1c3a387d117ce2f845b88c1b16222dbc60c82ed0a02242415c83691d4908b60b08a6104ea058c118822d08763ddc368828b10220acc0768d050e8e29246f88f7f96222dbc176850105723d8a7bcc78b0a8e038a7bbca531a0908b61fa83ed02c2058c414890d102208b43fd4f758cfa063a7b9ca0304723dc639689c89bfb1b4c13e4b87846a1fdc3fa8f768a530f1425a852909612ace4cd8a028a5312743a38e22846b237c7af8e36846308d4486823514ae294c11886cd193908c641e82351492295c06b8231096a244c64e8d8700de112c6fe4231846a244c294883d046a292452b80d7078a0f1c64e8d8700de08c405580bf09621dcc0bf85cf199608e42c9820704d508c622583cd170e1e2c3e78be716e22dbc559815504623dbe088826a9dc703c40074b878b163b8c3e78be717c22dc460d8ab3170e05540808c8b0c1a154429886190ac614142e44ee3878a1df43c786090c1e0514025813b05ca003c15383009b43162c3044c838f162cd65578da10f9d14a641e80d7046a295c5248a531dc632744248d870d9a3dc41e683c5078e01bc2258dfd01862cd47b78c1b16422abc0aa81010a520a2c1798ea51d960c0c27a833515e71274135452981860f343668b3518362abc0aa81011ede01bc2258f71078a0f1c18082cf15e6322c2cb8887190614a2579c3cd1ede01bc2258301059e030c3668b3518362abc0aa81010f16044408387cf0a522d245f3832514de2dc44298c0f16de130c59c8af29bfb0f1415083511ece0c04181888709a60b9415c804900a2183459881130f9e37f41b74ee3922608d24a0ca8318dd08d611a8d2487ef130c26887bd1dbd08d67b982351e06035c64e8d87121e1b344da8ee30fba27f4398891b07d60fdc4a087d117c62f94621898712fa10fc4a48cdd0e36359c32a4ee38d9a0f341e28489096a12c41f880bf13f61cc43e88bdd17ce316c5b88ae116de2acc112822309fe140c0aa806f00b200542338087085a09047714f73846a3c0c7b983f11b0e26d43f089fa9ee708d43ee82350fc23c0e6828d5791ae361a3eeceeb140108d63ee82351ef2188c467862f0c6a134c7ba80d71b0e3dcc31181130c5e0a841a88a850606355c7814f7d9a0a212446f4f7981ae08d43ee84d31eea3dfc7c28f791b723df27c2c0ab01863e0e3b38f819a6a34127bfc2a106a224644408d869efb05540878c9d1ef701bc1394f7989fe140424e843f04f13dd606b83c5091212d425880bf09fe2dac60d8aaf10923c0c682885511bd3c0e3118855822605523eec23501ae0f1478183e5096a12c41f880bf11c2188c31a8d8700de215463987dd137627ea781cf7505423c0a7bacf751b0d3dde1e387fb127e3b5a7bac23501ae238431a862f0c463dce061806f0896215463987dd1376280242ac273022221547b6ce1702a921565778b6b09aa3ccc27f8197093a05fc0ef423581ae215464e88491b0e237c6828d7d1eda08d47b8c6cd079a0f1424484b509622cd4061874718361f445578bdd17ce055402c806f18b62dc40328ae116de089411184ff08ce090404384cf1dc739143248398846b1b341e68f67166a030c60d8aaf02aa0164080823505e60fd4752888513f908d67b380c3079a1b3459a8c1b155e01bc225815502020f141e38301059e08d442984f50a5201f47718b488a53112c007818307f22504294803101f609aa11ac325110a003c4fe8a0103062504294803101f608d27b3c2a11ecd3db642a883d1092237c6828d7d1b0e327406b83cd1ede12d47b64f6f89a61b3459a80c318362abc0aa8105169229bc6078b3917622bcc5b68be517c61f3c3e887870f021cfc3264f6d9a0a35f406b83c5054239541a88099110a27f45008c8105ca002407c82349ed71dc43af8654966b2dac5f087cf0fa21e1c3c0873f0c9a2ecc5ec8b3b15e6132426783c295e7140427f842d09160f0a42acc9d0f16035c36687cf17ce2dc45598855096a0a8472a8351015605540898d9c90ab035c3c586cd0f9e2f8c5f28c4317b6319c6328be716e22acc42a80c30c7e055408988e090ab0f3406b8b6f156608c442a8af30ee62814500891b13363dac2458f6d0a02287421f842d129a0f0c02c8b35189a2b0c0d48f3304d53db627b89869ed72dbc27f850309aa3da621f826a9dcf04044294231893a08c242ac3cd078a1224258823189fe02fc26484cf02aa0f0c086810700ca215206bc0d70462349463d8c81193a361c1168a57149224343668ee70e623d8c6e58f689ec7130c26984d502663b2a773cc8118f6280c44288831dce134c7b18be716e22dbc7b4c50109fe109c21f8301054212747244f63990a3d7636687ce990b1df43c5878f026a183a116c9fd10fa341206bc231078a035c49b8c9d1a4a212441e8d8705e6341447088df110221f426982e5001200340248167190a122425a84b107e213fc07e822d13f532161a88a01046a127407e84ff045b1d9c5b686cd0f163232071c78b0f1e04d459840d79492295c52982b904620f1406b84d3121a327441e8d8705e60bdc36682e500120034024805102ce038c11680ed093a13fc5b68be517c61f3c598c77d0f161842116c74701fa12d41a887d10606221c5f3860d16e2233c598837081c71b341e284b104da08b4724878f01c5035e7ae82cf1492295c5298231193a)) (q (ReplayFast.packedGroup 6 0x1d1c5f887d117ce2f845f18b7118362f945b78c191886140448588990ef626145f7477b992610245f9877b1a852fbe25a8bee97e312d43688bef92720d445cb8bf11212307c5b88b6f0a02134c5f74bf1917e2fbe6bd8d2c972f291c5c3c9fd167326d46964ae18e8e10ec2818b6716da316c5f28ae117c608940e68f9696432f6457d4b1d84ea298406b843b046a37e40b180ed01b61274281800f16d62db460d8be518322f8c58e8737167201cc48488af0f9e1df45908bef181e2ec465e8c0296731b3c7168bb317b22fc4590c90b1212223c44d88af19421fcc2a388b716412c7624e843b0a062d9c62d8ae1015608940e6849d14c710ec71142a981561d24250850316ce2dac62d8c1b15c22c7462c8c19044a088c0b58d8901da036c44f800f0676279c019846b011a1c5c6f7423594c2035c0e7816104ea058c1e682a90942298c79f8e8b09421d2421d80ab068e2ce4007807d01b22e1c4548503046a2d9c3fe8c5b15c22c7462c822504460cec4f489e702de11ac498899f03f238d46104b39806612843a487d117ba2f9c62d8b7115c22e5c62c8b6f044a088c0b5816f087632ec27e84cf07862ccc59c8c49181e2dcc5378007011e16bc7bc80730a293de6451880513d13cfe6cb84a11d171d2436887d117ce2dc45b78eee94c712843a4843b015603b425f850316ce2da462d8c3f15c230f4112816914c6365c22b86d107f2246c4c34d97949a365a531c749094210ec2818b6718b62b84112816916da2f945f18b69187e30f462c84bf14c60d1c65f4a638876115c36883f90f96246c294c98114122792154ca6101ae10ec0b0827502c602ac154852914a61b4453180ed01b61274007850316ce2da45b68c5b187e2f9458e8c3d17c601cc4868f790f9631fc66487370e8626144328ced19ed34263c087ca94c709d4530852914a61b4406b845702c605840e782a9087624345c384b50e8e0d443e88be716e22dbc28084d314c63cfa642c5470c192e1e3a3849d01fa140c04d8b6d190a2f945f187ca8a53058c530816101ae0aa421d83cd1a12341413a8a6108763a2c3688529170d3a2e21d8e8a9a130584530827502c602ac076849d1a0a140c5b38b6916da316c61f8be5163a30f45f18d091d1734dc42286cf046934263688985130e25346768cfb0f961e2c68488de855329246828d0911b9035e0e781611bf2058c7458be717c22dc460d8b6f18320aa424484a1093a035c06c80ed001e3e547c28f9d04ce098c3de8f9f059e3b2c30380529f3f22fc4844f85801e3e1475482ce9f0b242426088af11823e127ceca3f0c1d3e561e38351110e0ca42cc82cf0e521c747adcc8114053a2e13a8a611ec61f4413a8a6102c2073c7b18163079a1d1c07680db093a003c1548b6716d22dac62d8c3f18362c7461e8c191eb60b3c1808427089a261474589869eb737e47ca8f5b04621d246928f9b8da21f427cccddf0c213d6e1e683c51eb620bc699884d05ca1b3c3fd80511f2e1f3c484877d118233d27adc6d1087e3d6a7cbc7470fa13e561e68301084e11343688f5b930a261c3e88e8b81561d1c0768ced19f61a443e742a9839e0584530827505523e52730c99f13cd2c863de8610855302ac15480ed0a061d1c213843f1a661b3c3e88bdd17c2316c60d8ae1183208944858169113a3a0a154c50309fe109c21f83011a66210442686cf0ff62c841548df78e8e3a2c64b42a981b60aa46fb4b218e923982154c4d3127226d45238965045b18644fd41cf94c209d4055828b045a1d2425082a905423d6c44f833f163a2c8462d8c1b16ce2b942818225087e073c7304f5b84ea298411682a909421d247ad4f959a4a10fc2814f938f7a183a7c8c4d309fd3e162788eca855312843a4843b0552376471143478d9e34da154c43b0942140c5b58c1b1832242c44e889f01d908b61fa83ed14c209d41168347055210ec7c24f8f92122c2c61f8c169f0b22bc41488111212216c3fd82b3183e306443e80ed16e2306c4fe874716de2f8452385010f9a1e2c26988ec85530d1c1168df914c209d40b182a91ec71b443678d3285530a8424e82a9115e0fd41f6828b01560f1c7c280db001e2c443e887cf0e621df45028a03144a21f43c587fb1392154c3948e7a96232f841b1cc1b183224221a3c275045a0fd41f6828b02c237e4530816301560f1c1a382a10552127458886cf1f0a036c0078f6318b62c7419a83031f1e2f9c5f08b7118362dbc60c84ff0986214c1b189089f1f1b3c24e87d10f9e1cc43be8a0514063e345238a29136e10fc42982050a0609a45b5804f1836184460c8ea89f1b1e2c64280e31f17162c7c4c5530ff53d8e5b38bdd0a0613fc3e887cf087e1cc45028a4701c601447b14f87867e2c7462d8ad29f0b1d1c45087d1067e3dfe5ee8df398b62c72588c16304ea29846fc8161045a0d1c150849d1622140c6f8c43f1a652c46150828b02c237e40b180ab16ce2dac62d8c1b163a306419f833511420c0c06d800f05e62c1c7528b111d52151a588c05304c63aa467a434788760d1c36886cf162220441594b1187ea0fb414580d901da003c3a38d2d1622291c4da89fc96233dfc7bc8df2868f10ec14580ab068e127415985030ffa2d9c5b48c5b187e2c74585833f066a0bb4447830300ce0ae47528369860e3cda1a3c28b01da) (ReplayFast.packedGroup 6 0x3af2489c5870b8719347338b8e8a57311c55a436b8612161a1b4c37706120da2173c7a30ca909765b48259987e2c2a04cc25d06d61cc42e18747097214ac04c8c9d1a6e211c63f8851110a280450189131492246c33f84d31e262d945b48c67187e2bac61e8cc90d661b442ba825904720784135825b821e0e6a12cc0ab01ba3ea42a3409984ba170c3a384b906d61cc412c80ab01323cfc5008a03122624345298a4912361b342698fa900e2361c4438b330202043c307877d190e09aa12cc4b906b220445a482591b0e0ad417383c707e628147b98a4884b3204425c87f9110a0c7c1908a011406294c524867f07ea324c11c83cb128a0bf4179864f0ca225c4103825904b610925a4c4b906b22044005802b1c5a3cfc11c8a010902294c19487f910bd14ae25c880f169214ac077802f06b12d2640784b91a6e31fc4428a030cf6251429783f501de0d622e1c25d06d61cc42e1862b193a34dc4238c7f110a220419088871a0a173c2e48a49015603cc1a485670ae614647d4800f1406183403689450cfe011c1f581de8b8709741b587310b863e945a489130b92221c5d84fa588ea0d247d285d096932814500880d1e7e02645a445c384ba0dac398880f165a35f448985c31f5628141ac867b005e14b27d5c489096a2e7c7d589b517613eae407873113f619ec4a28cc0965b2cb423a83490b9e3e9644380a706512cb6407855501e602642968f3f0cf6280a2aac5cf06b2221c053802f1b0e3cfc6498a0284bb0dac39887450e923e8c2aa8b4904ba35f465885cf18fe2cb40538c8d88ea0ca212ec73106d61d147d187490aaa2d245f187f9110a220418f8321110e173c315891304ba109c660885f087e3e942448b9f19193e961ac8ca1054214b400783cb0ce206cc570425d8e623e8c3a2836b0e9215545a48be3110e173c489862b063e220444287f904ba33060388d2484bb1cc4366885f1ebe32341ac8ca1054214b41e5864f0ca219f420f87bf04ba08e2646c6cd0912360c7d8841f16da1df46464be398fe2ec60388d8696933bb42e88d7d0c56243c44380a71b2a361c3fd8f3f0652166c366843d105611ec3918f5f148915563fb8847101e3bb42e88d7d0fea029c194859b078e0f2424084750ca6194411c83590aaa00ac0c981d5054a003c13582df0296014a596c3591f4a00bc194852d090219f411c4817902e14b2557cc1b16590dae7d5836b193929be2f585770b9d0dae1b58fb309721d1c7d584890e623edc6be8e9514a6292436684d309fe2dac5b68c1b17ca2abc5f187cf0f0e33045d88c0f14de2d240558fb4969305540828b489f6f0dac7d984af096a0f2c25c87471f5612243988b9f1092292446e8d251b0e1b344da89fb1112107c48d89450cfe163c3be8c870c9e19cc22287bf1f4d3ece7d5836b0e621d143a48fa31f6a3ecc64e4fb59afa19927d9c4891a4a1b347d88b6d17ca2f8c3e7806f0f1a09aa7d8c50309fe10fc268826a973f044c26988cf0f1613fc5b28b6d18ce2f945cf8be30bda157c3e74fab86d61cc47d587450e923e8c25983531f5e00bc7d88eec9f573eac0388c7e9f573eac524836b09721d1c46b8d051f6301c43154fab86d612e43a387430e6e3a1424484d309fe2d946338c65173e01c44238c7f138a044c467878b0bda288402b8f3c938b35f44e249ef8b1622224e2cd0711be162c4f7888886d71cc41a883550516009c0558fa3138a324c5028a0314a629244cd8fa9087a134c2808b6516d22dac6338c3f183631945858aaf1f562434176807118fe220c0aa810106d6183c3be8a1e9f5f204415a4fab80e2187a4e2c35105420d547d187311b0e3eac1e589c5137a280a7d5cd25193a1b3417982fd107a361c7d180ab0e623eac5028a031492244c486888309a63ea45998101021e322c306860f037215444b8826708492cce055815516662abc60d8b6b17c213fc67487cf091a1df406e81410c1d3eae7d5891b054a0a840558d25193a0bf44a2867f0d9a19cc0aa8aaf183631044c3843f03be3e9c0d9828501b93eae0878fab1a493eb65038d869f570a9415089450cfe19cc64e82fd00de3e9e0d781de938b0d4415283551f4602ac22d8fa714a629244e284d31f563ea4599810f1b0e3274444858b0e8e2d56037826a96673e8c0558155155e306c5b58be109fe14041e7842d07862ccc59d8c4917b22d545d984ab19821adc3c387ce9f53134c08988cf1f513eae26988af11be044c7d4c78b02aa2abc60d8c6b16d62f84510850112f21f3a7d3c731140226f46c34fa58016029c05185cf0ba208e431588170cfa14b27d1c7450e9203d27d0c20704713e7607a83549f2f1c8c3064f958c22183439185989f0b3a94765847b064d3cfe442848306513a2e39682069cb335ec1aa4e359976003a719c4b906b1037606e80ef001d32ee06e8cba9c5b03bc72c4b6196c62d826f7c6511289350e6bd87fa997b038465dc31b06a932860798e58992720541734c599c6606a260ccd9d06a92fc63948a4497df1ac432a42d585a60b5400783210ff52dbe18f8d86963b04442f54ae18302077a3bdc89d120d0aa6278839e846b005432f8e44839f3ca448440fd93fe33746628cb281af09d45308161039e035c21d823505522c7421d80fd001e036424e85031b76325a07ec43b0156003407e8ae100e6))) (q (q (ReplayFast.packedGroup 6 0x3f8e3d386011fc52ee64818bb9182d025e41885470ff6003c43e80970e5d402e43f8b06a00f21fc6965001a00e400480486090a8629d42e785c9012a00a40075009a00216242ff8cc3195615d2800c04b008e4002803c7a70c0640163d18a750caa400e28c85c8a00318242c4858b198615d44078519187f1fec61f86549fbf3f7c2a385450a8629d4800809b0b12162c2df800f198619543fd8025101a1a02800ca750c1e3f8e2e487a31fc53f7e308860d0f4616fc7ef4fff923a27827fec84d10821fea7fdc6bf1ff325344c2429397663c3467f82931c853fae2e7860f0f4e29d27eaca750caa14947764f679cc6184430785470a8616340078a751cf314747764e638f4e1e8c53a8655197714647764c878eee319e337857498b71834626c5890b7e1ba42ba4c4b81c203cc0074817805e205a374c6e90dc21952624cc490b9a173c28e851b0a321ddc38d871f0c12012c2a2800f0ff6027c4f74c498b12162c2ff860318621ddc32a8eed0dc2146c65587fb008e30fe41586b09867162c5834c318a321ba42ba4c258b9a173c307851918371c6c3bb4c0f8d9e3832602c1310a8e2ffe3068bfd8b1634b25fdc6110c1e1544027858903be061c32a4bf982863b2c028861097ef2ac460e890a97eb16345f54bf38b1627bc51c860e97d7173c307860d0d4a3fd25f4c6051fa92f964268e7897b31b446434bd78ff23d9a4e5ca4f13952d8e25c8cba96b32d8c5ac4b4f96c62d3a550cb6315412a365b18a8c957f2d8c55f4afd96c62bf258dcb6316352b2e5b18aca97672f645d94bcf97b22f5a5c9cbd917252dfe5ec8b7e96ef2f645bb4aa797b22a9a54fcbd9153d2a2e5ec8a8a95932f645644bcd981e30125c8cc0f17212df66078b7c95f3303c57c4b17981e2c5a581cc0f160529a66198a68968730cc5a143c398660f0a5e1cc331cc52f066198c30977f30cc6124af798662bda5dbcc4d176d2d066268b40800f31340034bb5989a312a56acc4d15a92dc66248bb495ff312457f43e396e20f8a049cb7101252ba65b88ae88d372f9434d4a9397ca2a4a5cdcbe517352e9e5f28ba695cf2f945734bbb98362eea548cc1b15212ee661f8bb896a730fc5a94411987e104254acc3f152921ee62d887a9017316c405471998b61c62336cc5b0cd911c662d8470952f316c54b4a8f98b62a3a5d7cc67175d2d466338b50967f319c59f4b3798ce2cda533cc6714cd21ee5fe887a977b2ffc43d482797f6209a405cbf510152eee5fc880a97732fdc40547f397e61fca5dbcbeb0fe52ed65f487f28e332f3c38c4baf979a1c6234dcbc10d352eb65e1869a96a72efc34d4b5197761a6a5a3cbbd0d3519b65db866c968b2ee4336464d976a19325a1cbaf0c992d065d6864c88e32d4c2384b3f96a211c2208cb4708212cde5a2841087c72d0c1f14a97967e0f8a54acb4107c50f0e59b83c281272a5c0494a93952a024a548ca9301252a3e548809294cf2a3c049400794ce001a0a6c3af0461052e0a6800d029534f62708d3c9bdb228c6f64a43948e290a694c0131a513f562c58fd4963f229458f4e79948e39e27e1ca4713f503f652380fc9ecf194c7f54d75948e35d26b0ca471ac13d5e5238a00945728ac7ab49cb8ca6272a6aeca471ab9397e4608e5e9a7f34fc0994f038c3a3f0a5a4c08b16912cce3508b3287ef134c1fb4ed981863b62375c4a10dd531c61d08f668b8b17146384e838d9a37f265dc3a519752eae3a88baa99f3189c67c4a6d874e29b2657c10f195d36d63c58db499a31b446684d6387ae358a11ac43d130d07360e682349a0f292478144eb8c3e341a166c4eb059935ce3158d048db71b6c6b94d5b9496356a665c75b19950c761d2831c8ba718cc2e948e18752238249bca49126d2b461d18ad0889b11347414d6d949e35b252ec3a314b93d0e00f8f429eeb00b47ba4ff78c1a183c3dc85589dc704fc00740df81be3b8a7fac76f0eba19527f9cf23130d3fc628e800e827704ec0074f7f9efe0cea7f7c58d0c193fb61af82ec9fd71ea44b589c69f9f3f3c6774fe38a321952720ce411fc530f62488c3c9fd306743c482569fcf25345104fe5936e3372535c00714d6313a589cc4d16253f8e30487b10ca93f8667b89849fbf330c2ba4fdd844609547398ade9bdb142446d8ded0b6d31966338c649fb705ac112469f8d3e1562346c5b30d1a16da7ecc64f0f7d3f5e4a7898498cb31945104fd58b12180c4e34fcb82221e347e54ac598662b127e9c475064d3f4636687d09f9f38646744fcd827a003a7e5c7451f931f347e3ce1902a92c7e48e8291067e202c58f8c3f17ed2506184899d118a287c4a083749d9b1fcc29f8ecd17d53f1615f82bb1d8d3f0e661856d0f4618227e0c7450fa12dd66078b74969304440848b490b0d3efe072800e97672ecc3264fbd924227a27ddc7ab0c213ee62d9857d0af6315a7dbcf2313d13ed618c835496431f343e8878d0d9a187a55ecb2115793ece2d985b70af615f4284850b18ad3ec666a8aaa95b707e418b8adb17b22c627d5cb9d164b2dc45924fa586763dce6f98aaa9d7b002c296436986d20dd2733c669004205ea6eec7150e1a0942249c493187b0c1419d44a5851a129259dcb3b07852d2653b8b949667194c34e89c799ba3b7c23f89c6961705b40b7893095d731246ee49719892) (ReplayFast.packedGroup 6 0x3b43198c070c6622ac5308d970e621b4c3e8909d17ce38446828a49153609b2857c2a306a530b68578352915718cc15388ab210a29445248c2d01da365c64e8c7f107621940b39099215204bc6a08d7b06aa0d4c11b82ad097a37a41e482e2a13304043c680ed0e622d945b68e731bf637043e586b30d6e1b443618e49213242de268825504ae079c0f181e51e1a2c5c18a90b59cca0dbc15d8c58915730b415380ed0c6622ac603c8dd11ae203c40885cd06a6029c83a48ab985a0a9c07687310c66365c6828a5114921e3436687cb17ba2f9c5f08bdf1b4e38447678ec51476059c08090b11b0e21943b788ab0986134473f48ab915609523b7c48909420d541ac876f110e205c2e648ab89fa373c21b842d1c92079c0f28cd318aa301c4d989e713ca247445550b1887a34848548985130e3504490891f002242c427e84a1216701cc72450b1898e13346698b790a2e158c29a8533215942be4439074a15b131c2668cd318722582854c4d11e2530b615380ed0e6218cc6cb8cf92126294452486cd215240b40988137002230b441e82a319420d4c11b8475097a0f141728c7a985b134421e8f1316d22db412c8a3b1b8234844c289870f961a44490891f0f0619345a08afd185e0a7c17682bb185942ae1a98c8d06b142a61538633214f03b40b350a3826a3e4a153c633054e426c39890a3210a29447cdc6331b2e32747778b6d1b823e6c53050a58c66377c09a90930b823e4a851d09b054e1cc413a90a18c66365c84e86cd1c45427e7088502a13b10fc530509b893e12743b950898c66377c09a8f930b8239b2153c2a7193a18cc153908514a24224849878d1492127c3988d971dde2db46e087cb0da2059c7248101093e3bbc5b68dc10e621e343e586c30d6e1acc3198c7f1076219484b90999a8204bc28e85cd0aea1c742ad864f0eed425e24f8eef16ca37ec7398b671b4e134412a81e703ca3c345a18c4f1366279c4f288a51e4629c415d9095919a0dda849c63302ce31fc816855d8a3a386a153d0890e6218cc6cb82a71bbe34145288a490d9a127c2ae8ff50ede1a0c8478d8710923924432858b1c3610fc5f5852d1a2204040088f0116ce2d945b48b6d1b4e37ec51d8dc1130a261c3e5805d123a247c3c1864d16823c3453b8c0914e20c1c468882306e5423e24f86331b2e1b3421e8eef16ce2d945b48b6d1b4e37ec51d8dc11a4226144c387cb123e1e0c5a08c0911a2423c848c13702cd157631982a71bbe34145288d970d9a2924844873102ce04048168131026e0044268907d16ce2d945b48b6d1b4e37ec51d8dc10f961df43c18789170a361c2c58e1b0c1219d42ae86530eed2e1624f843d1a4226144c38369123e23445c28f0ca11f13440b38101205a00441b448d190362344449886f90de279a83cc58d191530b615f8960854f1cc43198d9720f2294452486cd1fa21e3424f8be717c238447628eef054e39246c38dcf17b2219426384cd123a248448f8cd316f21fcc29a856300d2145a153c6331b2e41e4524849f14a21cc47e88be71c223bbc5ef8a3b17c23b14366908920fa361c432828302ce350400882a70a0a158c29a85330a6e01d45448a87176e30b4846c91d19210a9e6c385cd0e3a221c3bb867900620a9c1798de8a0f342243198d0511ba235c4079078a117127483d50898e6218cc6cb80ab01d6039c81d85c10066420c8428a51210e1df43c68ddf205a183a843d08514a2327424e8eef16ce2db466a8dc1044608943e581e703c61adc361864d002a29da842cd0511ae31fa841d07f1bbe40b4682860f0c1a29443be8a2f00a21b343e58ecb17ce4206708907ca0ff00cc24e907b14a21e3436687cb17ba2f9c66a8e11044608940f181e51dde41f4472812f059e3b2c66384c3079a13f42168ee9002a390a83ec49d1e0141ee68288af11ca333c46e88d71b0e04843fe843d09f22d946fd806b06d141e62e6871d193e059a83bcb751dd141d638e859aa0e7227c48350718fd641be3d4906d8f4a1952835cb93163141a6675906719fe267c76d506794ee2e542c25065963629dc0f18a8f04aa1194189453d94d214f45e150639552385c75a8be10bce1f3c29886b30ae9418628c8cc30caa417e3d487eaa0bb01240238424a0b7166c3fd87290e463a7a82cc06f00da2c1a82bc853014e214c443859b0e521c8c55b50558c2e3f7a829c6ed126a14b2828c7670c2e16242c585d4a09f150c74e869d0ae92a4e08a830703c62a4c5978372a09b22ec45a8cfea09726e450050498e861cdc32650478c2a146c2e4504590220c02821c143208318542a38c5aa07f002400680f6a07b2c4478e503b81ce036c007503982860b3c7655037936a3ff2477c8ef11d21fea81ac7cb17ce3b3c819c25504ae078c0f2903183363b72817c61b1dda147481681669773226c1488bb8a05b04c4095800ea0572c443e650298c2e173c2c48e6319861faa2eac6e70fd61e9c3d586550dda27ec50284790ba9235646a8a691815409e3c787cca04b199c28b50238c2e40262e78d351cc640247b350218c2a30cc304501f8c2a32ec30c901d971a195265dc76d1975406e66287b719b940664479017916a241a80ac7a30b1239ea809c71b1cf540463678e90a01f19d429640978bfa150c2e480290a36146404b8654a01b15d4414880f10b5)) (q (ReplayFast.packedGroup 6 0x261c4c2894f14123ce479181e5061e2cfa865d0bf025a1e543cd818d0c66432c055827d21a2434e52b87671e76236446f8f5d901e20347ae50d1a0fa2da451d8b6719aa127421f90c7219f224c4528fe102de43363a78224a197063431990cb1f07295c7c150cba17e04b483e8b69031a09f421f8a3b0f2a1e6c86388932193261c79c8984a18f41f45b38da71be6127486090c30c9a4316034805d14ed430e18380b30675430648f874f13d142fe0c6827aa143428468250bd9266145c85dcb77185142c60f18d4aa0ff0674299894d16a53d764fd85c9140a1ca4717c479139106360c680eb01da04b43c7863309aa12748588e2f21461b346e887ce9c5f42c40c680eb01da127409686331eba41fc0908e2e9ebb063407580ed025a41f45b68dc10f1e3d7285cc869067542c60c680eb025a424e26a878f212542960b481dea1473ddc850ca371b29424e3a487cd211f2f9c841ce111b013e6e1aa8d7b1b293bce29a85e4831b18cc0c6816692830f1427a45d388de07da0c6c941031a0404096878f0c6613547cd8be7210638440948d411de6174a846ce6f0601174e319835506b235ec01785cd20ea174a7cdc6330f9a1f3c39886cd0d9e3e047cd8a52a1072f9c5f08bdb1d9e2e94596cdad21052506319818d205a04dc0808b2d20f641fc398812d00221e3c8468b6516da39cc6fd8dad1b821f2c3678940a11b13848468e3d1c91423614182371c5a422e21d8500a0f732c46ca4b2d825a18cc0c6902d026e1e3c366907b165a1cc43e58be71c2242a474a89f719412cb67768525102e2cb41a9507b825a18cc0c681370f1e23cc83d8e9517ce422670890a8a10f203c2965083919e13842f685eb143e095429a85370aee023c38a88750b9a173c2c290670cea2e3c0088a690ffa14b20c6c18d020204b43199083210e294c7bb8f81213621147178e36a10f1354080878f0d9a1f3c5f38e111d9e0e6c0f090871a8213fc244849d213608e40168eeca10f1e3c3e78be71c223d7c83e8c7ca10704b426a878f093e13fc5b68dc10f9e1f343678f9b8e923922717c4d50f1e3e6a380ce2f1a090636319818d0e0241fe7bb8e2f908a237a380c1370c6604b4270902d002204043c786cd0e02392483e8b6516da39cc6e0839b0f96078c3988eed0b9e32c429285270b121fec32a8683107a412461fc05f14ed1c063668101087e14045b28b6d1ce6370412b87cb032e1cc477685cf1962149429385890c0617fc3808c3e831b04dc096902d002204043c7849f1e022d9c5b28b6d1be639cc6fd8dad1b820e6c83d818d1283392409684e10f1e095c1cd874903ce078c3e586b50d822d047868c2f1c8638fc0208d9306de0ddc4cd8303115e27bc6ca418d89c21e3c4a086cf1fd238bc3e581ed060e06343a08f0d06ea22944658a70a0f718cc09686cd11e61f2c3988f809f37233c7808b6516da39cc6fd8eb51b5a37041cd825706ee17b42f58a210f9e103402085330e2a1b3c3608c589c9f10ec7254e2f84ae1b3c7f481990f9622ae72187410e6a3c320c6c30701020cea096c633031a42145288a49115604b407580ed093a1d247cd412d8c6606348428a51115604b4776851d1bf2059a455c18d0c66365c45580ab01d603b481d8033210a29243a48157050638bc3c690869c5f377c82048ab831a04b431988ab0ba6146c28e85cf193a31fc4438c8d86aa0d4c1f682b4915718cc455816698170a3c19f48ab8c66365c0c6812d020222ac3c690851dda173c52485190a3a350464e8c7f10ca163c32a868318121b443618e490e92425a604c4d10f1a127c7808b651ce6095c12a8b6d1b822da451d8dfb10a2332469089850f96247c20787490e6a3c8c7248c0708d623341ba4c0789a23fa47868a7111a70c2446383749157063484946ff82f6074a0c6c12d0c6606342e980ed0b9e1bfc0b38df90266049c017835306b2221c64646ff8c66365c096818d01da3e0452886cd1492173c2e986ff0f1a1f3c5f38be117be059c7088ec5147602848588d87110e0d541a9848905460bf440b800f1a8219c433e804709a238bc0ef46ff8c6604b40c680ed0b9e174c658858d0dfe40b409b885f805e42aa37fc633214e063646982750c6604b445580db031a1bfc46980eb093a1d2485046ff9492341446e88d7101e20342e489fb136e166a0c6c8ab01ce234c6fc903b01d604b43198d971bbe1ef468290a30c2229442df85890b1620b42a88d8710be19544068a6101ae1bfc0c6868091a722ac075849d207602ac3198d9711a641fc83d8a510e922922469c8ab01d640ec019849d01ce02ac3198d971bbe34145288a490d9a1d24841858b1b0e10f47778b6716d22db466a8a3b1b82088c4c387cb03ce078c48f87891e1a01ac72148ab825a18cc4558f8114a2292424f90a10e9209b2455c6331b2e22ac6038633025a173c6cb85771156059c080878d0d9a1f3c5f38be117be38445d28ec5147617ac72785e71a0a14d42998a492162127c6c38f0110ca234c6048c0b176e2f048464c0794a2422c13d48ab8c6604b42e78eed1bbe32c42c48d051b0e29445248167205a149432a8683211e1d2485942a796fe30da096c633054e03b44558c07210a429413682751492059c6fc812d024e14742e6871d20ea1ddc3fc864f0cde156c2ba4c07915609d445582a72112) (q (ReplayFast.packedGroup 6 0x327286bcb6d1b8218cc0c68a610da204b42aa81671cda37e43c5851d0f9643563988eec8aab06342aa8274a1a71da477650d196062b1a867c78b0f9d3f6e0628fda8aab063453080730aa93e361e284bc8aab1554692432789020c9a2aac18d14c215547c68073031a04cc81d80e701d60b3c06b84e51d963f8651b8d869f1b01cc2aa80ab01d603b424e812d1f222d9c66a90c70d9a063484e8b6916da37046848a3b16ca37ec6f98f5f09a640ec0198f8d115e237c3fe89851ff6253c4a58fe09a131cdc68450c782de1d0c1124fe19fc22ecc1848b0505920dc27c6c12d0c6621246c38985130e3fec7c68865129633b43e58cff0e861cdc5d945558c6606342aa8f838266059a2aac18d025a1b3484e8f5f1cd906360c685551a6d2f1e5e386d69cc31cd47304b3f9342287253dc76720fd15562aa818d025a135453d8f4514ae2cfc05580eb01ce03b481d8f8309423504019879d04fa10fc27e8b6716ca2da464e8c7f121a37cc7398dad04b22194863828f051a0a448198117219733ac84cccff205f232479a4b3f8aaa063453d8f450fc6426253dc12d09aa15540c68b3f01d603b481d849d20fa00cc5b28b691ce637ec75a8dad1f061e7409088cf04ae09545108f3506ee0dd453d869903ce078c18485ed0a7e3cf47668b7b1702248c0038acb052e40bc85cc40b035140be21f819b02de2a547684f838c66039c185902d121a3f7a59fc55504fa18cc2aa8f830c66059c080843f031a155413d812d09aa128427e8b651ce63ad46d68b3f0d9640bc3ce88cf04ae0954510819903ce3cf42f64b3f887e04b4319818d0aaa09ec26a84a109fa2da451d8b651b5a39cc0b38101205e1e7446782551dfe28840f3899d1e722cfa817c30b20021f8c69a4d3f9342287a2aac18d0aaa3d14096878f09aa23cc69f80ab01d6039c076903b1a8212740198283205e42e435b86c3193a31fc428890d10ca13f45b38b6516d233546f98e731b5a09648628117218e0a3c1468a771c8a412411250c7866a0bb418182b91d49431626a878f0736095c0f281e718b22ecc4a78c53217f26c450e50b9893a04b463f885110ca13f45b38b6916da37cc51d8dc1130a33243e5866319da1cdc67b50a199ee21dc85c4d3f825a18cc0c685551e8a23cc26a878f21321cc43b986190d06059c0808d41002221442808b6516da39cc6e08d3f04ae1f2c0f381e30d863c3401b8e42a13318cc848ceed1e9714747a54f459e8a35ca83fc9fb1402172433d8c0987e225122aac18d0aaa03ac076812d050640bc6048f5ca05f18cc81d80e7061640b42a3890d18b53f9e18489b0967f32742208cc88aab04b4270878f031a18cc59f8121119e15541418c091eba32748548b651fce39cc6fd8dad0d6e1b0c1ba8eff10ee42da7f3c8cf09c21e3c5b2902f1b5a3f9a817c8cf024213843c78b6516da39cc75a8dad1b820e6c12b8eff14421f2c38b894f0e621d0c2e78c590aee010c2f74f5d919e0484270878f20fa2d947398dfb1b5a0e6c12b837506ee29ec77f8a210e2e1a640208309081626c40d48f3b95963152604c8cf024213843c78749193a42a45b28b6d1ce637ec6d68dc10736095c1bb8a7d1dfe28843e587170d3201043618c588aab39243198b3f18121dcc2e78577031a3bb40968f3b097215541aa4f3b887e233c09084e10f1e14045b28e731bf63ad46d6839b04ae3fa41ba837714f617bc77f8f350e2e01041838dfd83ee14fc5be8ad898132cfc0908633025a06344798f81193a31fc41d8ff5215221940b386831c9242643688c08967f06340968633205e0c2c479901f0ee6150c14186e102ce15d4187c51d20590c2e6b988d918fd0636319818d061e0c2c286ca5921410c2e187818d025a18cc28680ab01d603b413e830b167e295c3b38f3b146e3d7471b4b3f893a135421f84fd16d21b4c51d8b6719aa37f478390ce8617143407580ed093a04b426a818d061e09f421f84fd16d228ec5b38cd516ca1b4c05588e71e763c1c4c289871ff6253c7918f3903ca26841858b3e8a1b04b426a818d0c6609ec286879d04fa10fc3698f83094213f45b28b691ce628ec83f909104aa095c0f381e503363fca848c10102cd37f63ce84d5087e1b4c27e8b6716ca2da46d38e7320fe4304504864d218a374e08b8b2d83c60952286c30f0c664242187c18d061e348c13e430f831a37f4096830f119e04843ce84e1165a02ac07580ed2076127483e803316ce2d945b58df31ce637ec6d6825504ae0dd453d83771dfe3cd4510871703c61a64184840b1ba631640d48ac3176a001c5db89b10a1a0a5c67688a51775374e868806914d626c2596c30f031a04b4319827b1f0609f421f81210f3a138425084fd16ca39cc75a8b2c861f063413e86d3025a13840c68633061e431c076827d217e3e0c21f84a109fa2da46118a3b00d2261c4c28ffb123e24744a58dd3118a432a863c12d031a18cc86380ab01d641f45b4827d147610fc7fd90d321a341f45b38cd5093a3c1c86850c7831a18cc7c1812d09c2063413e843f0a022da485f80691476308c8638893114a261c4c28ffb123e252c865ccff16ee2dfc28b8c8ea18f138421f850116d2127451d8b671b4e28247fd90c694131cf4730430f831a04b431990bf219603b413e843f1f061e543cd84e1094213f45b28b691476) (ReplayFast.packedGroup 6 0x19488480af02a629dc7218b79225a1f445ee8be717c2369c7088ec509fe140c21b842d1dd211a44f289e7123a224c81287f30a6a158a896ca770e6a22ac83487850f9e2f845d2912ca213442424f8bdd17ce37cc7088ebb09fe140c0aa8437085a041c7218ceb1dd22bec232833b066a229414e51358c9a195c32a5133825a2bcc6be86cd224e09aa898c6cd093e016403291310fa22f9c708910d221643ba898c49f226202bc53b8ceb20d243bc3c28d00a2631cd424f811302aa443470b8be716d61f3c3c29130a24f02fc24e9126a263127c3a08bb321dd44be1458303066944b62f685e710e2419a895c2f71d9522ae2998537115544a63c58a491dd5449e08981551c2e2dac5f0850309fe1f3c3e88437085a13143c2912599a64122891c78d02223f1c3e74eeb8efa1e2c4728eeb156d44861848a70a23f37047e8511d8a4e003a3d9c7b30f72195288dc5770b99446649089a1133a3b1a88bcdf3067d43ce3fb87f511f941a63a087350c9939863a087350f0e19325f9cbc3171e1e2c46785eb0b0a41a44528e6095e704b4038812d17e61b3487980ab15e603d46258033222a02643e88be700ca384475d910d02aa128424c848d020a341c67584d3167610b42805115859e04fc7fbc31d1b0d2bce09690f301562fcc7fb8af31a0e127c037805900ca44345f39108a21b384475d90ef02aa04146754af39fee04b48798bf300de016403290fb15e63e4287dc0ab0d9a2dac5b68e171b8205547e887cf020a1e1c53b904904d53fde09690f301562fcc36688e1121a20f46c38ff71a0e13c424f90f901be1d243e8805900ca2f745f38cd51c223aec111822509fe140c886846707a610b476e50f9859e04fc7654ff797e643cc486812d01561b34479823109ca3fdc3c587cf17ce3aec0aa805900ca040487c8ecb093a0b3c06f4ff7828a3fda87cce111d76444c8868e42a1e704b487c90fb21e5444e27f85030992133c21b8ee8a22311fc134510b815e33aa87dc8491b0e34d446e8e37213643ea87cd0f921e5441e2138502a1f304b44248d8711ba38dc46f910709122e7a879cbf321f2246487990e11cfe23cc11884e4a1e743e44248d87220e122409686cd01321f445f38e1109fe134c8798d06a20f32841aa8887201f173480785cea1e704b436690f901321f445f38d870ede3aec02c8bf300de0194879810502aa43fe056826a8edf12243b78355110e173a87cc12d17e6341441e88491b0e43e487f8a49046213948858be71d76443427286cd00de01640328af3220d443e441867f1405443605781550202041c7fbc58b20723fda885c6cd1fa21f3c398878b1961441e6758e43220e1cc43b987d1017e2f745f38cd51c22088c11284ff0a06119c1e984cf1dd1441e2e78cb1110e1e2c1cb87cf1cde2f9c1e58e1108b613fc28184cf21d943fe479806f220e040487f80af02aa385c5f091099fa21d24135510789e2214c76583250646221c17b82f3059e39bc00785cd079600b4292894307f212fc13550ff80ca016403786cd21fe1f445f391059d76440e0aa9101817e09aa87fce4310ca1cc439a87411962419c78687850a661f3c87eceb70bcd43e609690f9149208c487d84892136173c7768883140619ec4a250fb9f222e7c5b68cb11b821cc47e850f9893e016403290f3015e04141838fa502aa22945558e171be62dac19a84ff0a06132c262843721ef3ba487acaf9053943ce3668ceb1c8643bc5b68dc11fa21f3c39887350e8243c46584fa5820a3e92878c7851e193e9605783071f4a0552877c4ff0a060ff426290ed886e2cea875c81d0a8143a60038b00a1cf14cc5a550e5914a430286fc593001d436638d87c09f47341446e8071109133ce39885c897e704b45f98cf30d9a33a45f38e1109aa42742808f13079e10b42448ca1025a33a45f38ebb1b0e01647d18cbd1af6003c1aa82cf01560c7408081549f4733a45f38ebb1d9e043c12d815500ca02042308edc99e71b346748be71c22135484e8501092e122c21690d91dd12fce0968cf311ca341452490df1f462f9c75d80711b0e43846bd80ab18963d0481c814317e543866c38e7f1af6353c15083529f473f447d190e11761438e40c8c8ea1bf1b3424f90df09fe140c26384cd086e3ba459d90d91fa21f3c39a87410f122eca86ccbe71d76016486c50e18d9a3f443e787310f1a32c286fc6cd16d62db470b8dc100b23f443e787350e821e2478690d980ca390c86bc103015e0552679c6cd021e134486b818d01321f445f3807100b22a0c7088ebb09fe14040aa84890936123c21680ab06aa3b441818cf2a1af01c4683418d8d9a127c7808b6b16da385c6e08cef031a3f4284ecce909aa37427c1c58d0c1d155668d8b6a831b1f3c39a8741015e02ec02c878919c504b60c682750aaa34dc0c6855504da04b40998f451f06039c81d80d709ca243484e50a1943e4284510509d9d96214c63f82d906460f2a7c1c18d0c6604b47c14dc59b8a140a096c12d031a427426990d901da435c28050d9825a134c0c6909d14c21b442808b6716ca2db466a8df31b5a370486b80ab01d6039c81d849d1a1237e486390d921be1e2c46787cb1dfe3cd45108749129e253478a8bb310d2314c4d88cf7060a0a4419a50df8aaa0c2c2a3890d0aaa18cc86ec60d21b7162c63f50d98aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211c63f8c9d14a604b40d18d7b138a3dbc1aa835313ee12d477691b78a3a0ad27b7c78b015603d462580330092018c2618f1316d646dc5b649c59af627141aa89eda086312a0d1c12d15e618ac5f98f45235e3274428890d107631fc52990c50f1646fc4f685190a3a471466585cf0caa15dc2c988870d06003c024803309863c4c5b28b6b16da3ad470b8dc10f9a1f3c36191c71ede05542f585e700c602bc46481a30a7d471e01980bf0e6e05547868063020e390a8e2c78b01560c948dc91c39ede055470b8b6b1e2613541354325801a0c9404a91c19d4a214c831c41b05c527b68df89ed20c63bb28dfc731213646f671087cca0c746e43b980df20c61724080858f110e1ba48ddcea500a215d28dcc0ab093a03dc281801116d62db402b91b79c2e37040aa87cd0f9e041c3a187370d6e338a4f6c3250b2622244f685c8a18b31fc4328c9d10a218ac2ae858b093a46a476d85030c1218345b28b6d0202050c09e8e731b5a370400790c50a3a33cc3e5404990a601241cb51b58a3a3f360a18fcca35f2bcc8d78d36a3672f745f38cd51c2208948d8c1cb0a0546be5798bf311e63d12831c5c91dda15dc055906302a946ae2e685770b1e179c37491a38a6215d22aecc7f0b16239c315919d0c1a050c09e80df0aba003a76dc77d0f1e05143074bf395e634dc63f8865025a32745f9809923461e2c08988cf0f9a2f9c5f08bdb00c6015c75d8ba51b5a05542f685eb010a29dc8338b810c961c4c76d853ea3472bcc69b8c7f10ca04b464e884723462fcc04c862b11be162c8d491ab09a63c4c306860916ca2db43be8e731bf637043e586b70da21b0c8d790b701ea1dcc65851af82821ecc6258cbaa3472fcc8d1878b119e04b4089809915e618ac64e8c7f10ca1f345f38be100c6015c0368ebb174a05542f685eb0156021475885310aee173c8338c310e061dda8d6c8cf02261e2c26987cd17ce2f845418e111d762e941bb83751b0205542f680450106467e0098eb09b632e0429f4d6b89b226842384c878b1618ac70d85c901ea312c2a386090e36321a5f9caf30c5604b464e8d371ad61e2c08988cf17e6467c05580bf0ee6173c2bb84d30bd636c4789519f825a35ac57991939f5234da5f9cd6b025a2bcc0898d3718fe219464e849f1f5202bc05d805717e5456e2708a209ad72bcc69b8c7f108e3274096862b11be162c8d184d310a23c4c5b28b6916da39cc51d8dc1235646a430686090efa464c6b587cb199226143988663129e25342e4851900da1ecc02b8caf22b6095a6b5c8cb0efa134c7898b6904b22d946d68e7316ce37cc43286b70da21b0c8628773196202ac06f80330282018c6578257233e0a44176835f05760cd40d48497091635aa862c6c30da21adc02b8c31218a1eca8d4c543235146ae080810f0c1a45fc8d4c567234f18642e451a595060dba8c9cdfb2325468e5798d3711e60c2a8d0caf118d9467e5388cff1e1a07b4675519d98fe151c2b380df1c35466e4cf81e913ca24840e6519995d62ad40bc51978d6e46563618f0c998f1b0c35b8cd10c9a0a346638a76a32736b41ba8a1f0606266c444519198fe219469b89851e7233228c7c28f051a3b728c6c91d114a27a28c5c101021e1ecc3085189968605c45e151878a8617f430c9046955f0ddc5578aee97e71e2c53b918317ba2f845ed8da7174a36b45f951858d861f2a8c1c7cd0f9e1adc8345181817e1d247e4517f8f723a72805d00b208d45f626284fea2f7139442b517988e639fa8bbc42922eb133c2805173817233aa579c12d00e22bca8b8c939131245be6a78d54a2db140c27f8433085245ae2648b3aa2b31dcc8ac516989fe140c26784c90866334a8b3c58d1f0945963da87bb0c32195437689faa2c7331430c51619402457e4da8d94a2bb2b0c0d4515b8e1631628acc4b11409455e0fb8add17292bce5798d24a297132c8a551559b6213fa8a4c4c92291453e26584c5229708943e687d10cbe0f4c342877f1679452621a8b3aa27b14d42f450e194ee390c73086b50d8241a478687810f9939863e78e610fa1170e2e18584998f0c1c19a4af3825a01c489e8cc715e635f43669149229e12248a5909d21c1452e096914b1af9453e0968c19229702ac8915149a292452c8a7515389ca39fa8a8c35308ea0e2c63d84bca29f39fc272914d854236741a9514b98960d24167813f121e3a928a4d1151979451e22c83caa28b12241ac5143800e33ac5618b3b035226844a68a1c997b328465e800ea27b04b46638af31afa02640898fd100de01640328be71c223b3c75d8155228244f40568ceb1c863c24877513d825a3ac489e826aa28310b489fc4cb0a0144f6040878d195d13be27484ef079544ee1508300a2730214758ceb101a5434616490d1035144de57e8b78998f2bcc6be86cd025a331c3c691230f9e02bc05d805917ce390c7089133a04a125c245912d9dd244a62169103899a1402812c50309fe10dc2168eeb898e3ba2663c12d00de331a74bc49709163ba2663c12d15e635f43669133204a3bac038805900ca08c427291290f9e2f9c7089103046204b408081071c8609ac24e8503222610dc2168cc71dd239bc74b4eeb8d9a2ab470b8a3b17c21f3c3be878b09e229244728eeb1dbe10f4884c949130940960968af31afa1b3424f807100b2) (ReplayFast.packedGroup 6 0x3ad403891c1235631fa562c1110f3a13544678d8116ca39cc6fd8dad1e6609541ba83771dfe2884020840b03ca078c4ce894d062a2c545628bc300c206a23e9c7d3025a01bc57947d38fa6002457980f3025a01c40d1862f1b0e21246588e1b0ec214b23e9c1a304f21f4c579812d00e2217e0798da10346295c5288029183239fc8bc8f8d09e91f4e0798029034618bc3e987691dda173c658858d10be003a3e9c12d1b42043c0d18af301e6294426a8a57005236043e98071034618bc57980f31b4204b46c388490b1632c470d8feb0ec23af40a347d396ca37ec45788df06ea0c0c1a98071054903ce09681a31b42294452b8a59005218bc05580f501e6312c0199055238a1f4c03882cf1b0e212418e804700de2194088879d0942135403287e323aa450c27e8b6716ca2da466a8e731d6a36b451d8f0704aa40bc0f1906720ca179c3f9855f1a41450e2508427086e10b40ef816922862b7c8eccf0f0439450e216843702221e7426a8e731b5a3ccc12a81e322854756639832b0b1e2ec629685c88fa7471482a81a30052312c096862f11ce050c3e991d50b162ec28eac14311ce00a40d1862f0c1a17242a98051101e0c743fd47d394ea1f4c2a88610a38b068c52b802901ea1284055812d1b42294426a90cd821e38aa7b6cf6d16d541560148c4b0066068c52b80f5094202ac0968da114a2135482a879d0222214464e84fd16ce2d945b48cd51ce628ec7838f3304aa46440f180630d1629dc326865f219941568e280291896068c473814320a947160d18a57005203d42508c4b015604b46d08a5109aa043c27f8b6716ca33547398dfb1d6a36b47838af3119e1e740a58f3306ee0dd412a8eff032e0ae40f281e3133a014c18a8531163217bc5c9858495e7068c57951c18052147428d8c7f193a35ec6464ff7859e3fda8dbc58f18fd36860968e7d1b410c36003830d1da1467615a8c9ca19726747d1c86d13cd36860d182728617421c2e440f78a86368463f409b8136166a014c1a300522944317812d1f460c2a014c1a30c5e432c01488e1025a00a486581a30c5e3df46828d25064a127c07b40298346295c24f812d061600a4037919d017e09e28cec27322cf044426a8e2b9c560552486cf411b7238f207bc113119e3e445b28b6b1d6a385c0aa80ab017e1da42e785771b6a17aa014c1a3219604b4185862f121a361c2c5806f0fc6173c2e4802904f240fc07b8095191543a6080810f0f5a183a869c3091126267443d50cb861641e6038812c9ecf172c304852505cd35ce7c2800d20f12eee8b3860e864b18bc6c3884906492c7e4ce89e68617068c3178c7f1a6e211c1858a571ae60c9643e887f14f50c2e63f886510a234dc64e830b034618bc0968325210a434c7a24325993a34dc096849f1dde2d946d68b6b18fe219418581a30c5e294419280ab017e02bc05d8f670ed236d4282851d0b9e09bc2c984d5001e00cc675902f19fe2474452829117750c960d188511a6e32740968a51061631fc43290d3121a20ec317806d00ae018c3f190e904f2127c7778b651b5a39cc43283250a0a2c7c139879d09aa09540f190ca864b3bb42e48325207e221c1398149238143a6036811104e5434e24f8eef16d228ec5b28dfb16ce369c2698113119e0dd41bb8307057a01b40318f371c8624748c68d21179225fc32c894d0da940065e18e3f07853f7e87482c89ecf02ac05f90d28617068c1858af38c5e2434190d0011fbe3d9a173c7a705cd068e0968af30c56068c6cb908514920c848ce91d5193a31fc4288d7b1f3a3bbc5b48b6b16da096470b8dc1236e1adc36191c500ae018c53b810702aa02ac1aa835307da0a2c6f491d785720bb27cec48909423e728dbd1d506422bcc0d1862b18fe35ec4238c9d210a292465f87d101ea1cc41aa83531dda0fb48db51d5825a46740d18af30c5642145248d97093e32748e9ceef16d62db470b8dc1239e460c3c291d1a0d246bc8e251cfa38e473602b91cb80c629da8e3c0af020e05528e2d1830efe19328cec1a315e618ac096832111ca31fc2ae8cc78b160a14643c1451f250c8609681a315e618ac8428a491b2e327463f8847121a321c6638099233a14742b9806d198e471424484a101ea0d541ac8321110e3a8c15a800f0b9e0fcc7fa81b503bd47160898eef16d62db402b80631c2e37040aa87d10f9a1adc361878d0efe3c3487f8e42a33b04b4579862b0346365c8428a49193a24346438cc718fe467424484a101ea17344438354a33b04b4579862b0346365c8428a49193a24346438cc70132044c63f8eef16d62db402b80631c2e37040aa87d10f9a02ac35b86c30efe3bb42e68f0d110e390c1aa80ad046d331e089849f1dde47145b580af1ed9321e63f8e41190e214464e849f1dde2d9c5b48b6d19aa37cc6d38a3b1b8201b46634e4198fe162c31585190ace3902663cc7f0b1632743158e1b0b9202ac39891c700ae018c35986c30aea46741118225198e1c5c0f489e5124239128e4c101021e3e4a8e3cc7f0b1618ac66489850f96248448f86910efa18248ce8223044a1c4400a8ea0a38b127c7778b6d00ae018c6e08e4314ee460c3c2877f20d23c348d7c6c30fa13dbe3d08bd596862f525f9c0ab02a9068e579812d193a01b40d149c580da32720d1caf30c562fcc7a291af121a)) (q (ReplayFast.packedGroup 6 0x47fe014816103f602ac8ff920180e20eba8ffc49f22ce3dea8fec06519d547ee24f8f0123f3140c8fbc43f04e547ce6758c5319fe26cc8f8c91d13c547b64cd891b13f547861d783a50696134c5008f1313362d946d68eff0efa470e63c87eaa3371e74870c06d04e543160fd8029218a0e9407a8ac510bd4316019903f093e09e4862806d21c20ea28c9d03f0fa54556055802900e20ea408990d389a638aa862c79d0f221e5c139843f0a062d946fd90c500da0ea2862c11309a60ed41ba8377060e00e403090d314ee1b2c3264fcf9aa6287c5108f350e9e26844a787f3044a05cc6694ebd82163a160828e4283f700a40fd8160945736544da802912222adc66e8cc5131218645154da1936a162c80d861923e9331e4cb89fa8eb71d6c4db89fa95e70f141044a7b8376014a2aec73119f627ec50283cd23e50d0e4da917113f507ee01481fb14f600a40fd83a900e2157487d8af306861dcc63f89b5046628022aec343005207ec1d480ab00e215744e291c295e700a40fd8343074a0ea48a180710ab90d0e1a1802903f629ee74283a886870d0c01481fb074a0ea487d807122aa450c3be878d0f1613c447288d9a3c22ada1a1c34303f6239c6be8029075201c46638c7e868707ec01483a906861f76742802911ce0e941d4807121890d0e01481fb07523a143a4802903f6239c6be83a5093a0ea4055843d1dde01c45b38b6916da33546d38a3b1b82088c112918d18fe162c76d87cb0d6e1b4436183431242018c750805723350d0e4f2897f12962e220fdd0fb00520d0c6d080f5076a07ec46c8a7b0ee63494055811302aa385c5b586cd22462bcc24487dc95e73da42814a7b868600a40fd8da101ea0ed48988d24927712ec32a48df998a259c32a893b0795236605581fb0226055470b8b6b155236b46d080f521f6233c8c941fb8052368407a83b51a4a07ec6be80291b4203d41da834321f629ec3b98d871092162c4da907e83f700a46d080f5076a34946d08029015603d41a18af30ee635f41da80df21f61b347e781411d7a12245028a0103f6361c2c5860f0b9219ec3d941fb82821dcc6be88d911be204c49e85c90f66162432a89c9037607ea75ec0df00663af26d0c343005236848f683af23e234928fac9fb126a24e450082091bb611d44b188890ff547ce4dc8208a3e31b34893514f8226055470b8be116d62aac66a87491c56453c2814da1868643ec0558d7d23da3a5424e903f1b42377c6928d870b1629ec8e491d51c561ef48f7c4c3140d368687d8d7d23da3a5424e83430156134c7158da11a4947b60388342a3d7414c502434380520d0c8f380f4a327134c3c58f91143e122424f909b2083266c50043438052479c8208113005202ac0aa8e1716d643ec1a1834b232624444288c7f0a0612844da8a010b8222228f4c9b7140141064e29040a067095c0cc9032a1bb18ac86e8028a3cf0ed464e5041993a00a41da8c4b050a41028f2ca01140a26e44db89390dda0f2c32a89670f763b7a8efcd7d0052244463f91db0b16477a8f1c485040947864da8c7ea3bf1ee43d98619200547764888028a3b735f463f858b235218228eacc8b23a702540a351c58f761952820c1412081470660d8608a1bb244486e50418052244482051b9947626128d5cb03059546764ce88c3143d45e66dc8f12a2ab10f424e91b90a0601f45b6805700c6370453b87cd0f9e1adc8245143893e474a888c6bb1ff1443648f86c7130d43ee48a8028a1e714cc4a685ed14422e9c63650e18226233c26984ff16ca37ec6d6837706ea40bc5108307129e01847ef40f381e62cea869c49f09a610fc27f8b6516d237ec51d837706ea0c1c0308ceb1c862c14786891f1302252c4a782c8a0f3354c832c8cb19fd41560ef8197049d3e365d98c5313610d7619a835d05d93e06148880a9e8b019472141fb83f6444275ec0ab0d9a3f3c7c8806f00ca43ea6d0c10502161b3424e8f9114b22db43a1873700ca370472187cf0f0e3c32579c49f1f222dac5b6805900ca385c6e08155020a438253fc9ef0ff529ee24f818d0d9a02ac53d81551c2e2dac5f08503197e3da253dc0ab021629643a48b5494b31b343e88065221a2f9a47ec9b313c9235e184889306750c9646290d283931ff43fd41a3923e19b2096c291067d03ce1838cea8053068c31780f30052238483c8f448053068c317802901e6341441481c9025a3e043b0832511fa43cc440887f06a60d542e6802f07da14b48ce4325825a00a40d1862f01e6341446e88d7101e20442e68353014e42aa096c12d064a1dbe6608d36864b04b407981a30c5e00a407a80ab0392044c682876f064a361c46b815509a629fa3b7c12d01e6068c317802901ea072468288291b421dbc47e90f310fa21fc5628a7a90bf39f4139476f80e242120e4c1a3005203cc275812d00e23a4a079c1a30c5e04b407981c90ed23bb43b791c10fa701bc13c476f805203cc0d1862f03921da42e78577025a36843e9811114a21e7426a8a5714b2233c42f8c9d1b0e1dbc8aa85ea90bf3c4c5b28eb5163907260968da10fa604440d18a510f3a135452b8a590942217c21f84fd16ca39cc7998255033a066c0f281e71e4610fc27e8b69147607244c3485f825a00a40d18a5914a2295c6d087d3158a04443ce80f309aa18bc42f8f1316ca) (ReplayFast.packedGroup 6 0x3bb428d8c7f11062e7a3eec293005207bc1d587dd07510a4e01481ef07560ea403882928a2702ec675430f9afa07ec83d42939a6e00a40f783ab075201c401481ef07520eac1d2914303de239c6be81fb21b646d20f7c29300520c3c1d983b103de144c40586cf17d710ec7af480b90163922319c11f057a0dda149c029061e0ec41d9863303de07ec289878b093e46b439885cf1dda15dc28282928a27144c69b48a5824209b2289c029061e0ecc0f7843d0a261b347af451380520c3c1d98633076207bc87d81fb0a2632ec269878b1e262d946d68eff133622946518b9f93f6302450048a58f16144c21e87731b8a1b44405cf5d14c1144e21e84d3119e1e2c24f84fb16ce2d945b48dad14763bfc510899f133a3ce4510894d130e1b0c7868d5316ea2294148880b0032144a187c1ef119e1e2c87d802902260c3c2698beb173e122403883af17c628044cd8eff18de2a0c75d8375065a05525f5cd3703de00a45f586cd1f52462c5cf80711ebe02141e783af085a019402c8ceb1c5f122c59d4beb861e07bc089878b03f600a431584d3231615dc2e7873117c61f341d78be71c223c4a5f1c7310ee61f3405f8fc6861f07bc014830f173e127c90049d78e623ad4537430f8c5607bc0fd89d6847714c42f641ef83de35f40fd8cb11b2a07bc0fd8d7d0b9e15dc87d8be3061e08ec01483b1093e134c1d9843d0d9a13ec5b38b6916da0c9451d8dc121921e0439a87ca97c735f40fd8eed0b9e32c42c4876d102619ec53f89451b2929fe3b683c707e22724500476d93f638bc502430f83de35f40fd8cb117c507be6be81fb005207bc1878a7f17d61db44888d95108a386c2c5852d001205746454beb94fe07bc18780291afa07ec8ee8d95108a20e470d858b0cea14b45f580090eee194c8e04a7f83de0c3c01483b1076610f43668dc50f1e481a187c1fb23ba08ec8ed861918fe1a9470d830f21b908ee6be81fb23ba31fc70d858b0a3a40b453f41ef8ede07bc30c87730eda1cc411d86831afa00a464e854323ba476c8628c7f23be1df443284e110a20ed42808b6516da39cc6fd8dc10f961b4436190b683df07bc3b749ef817e3fd2256d0070b9907be0f7823b8d9a134c8ea41ef8e6235f40fd802909a632741da8f1316ce2d945b68da71ce637ec6d68dc123ba31fc4238e1b0b16159c33a851d218a18243be8c1b0e361ecc3e58caf04ae1adc36886c304760c0c1b78e65057631640d4899f03de2b0c50e8ed112ee126c4f2423b93de08ec1e384ad056a0d5a7c4d1fb0caa14942918f89001d48463678a62a41f1ecc30751b58b9a46d453f49d38286003a149c49f119e1e2c7c891ad16ce2d943a08735064a3ad46d685eb0bca3bfc08c811f0a6614d44e789d317120a4c40551ad9bea3e424ebc8cf0f16134c08991ad0e62173c2bb85eb17522e947088c6b09fe275c77f51ad8f1646b43e6849f17ce38447c84beb82ba2faa5fac12b17e948364cf920b83ce1c62904c675183547067fa855923813096095858d14ff30945f5471f8b1a173428d86751fea195460d8c250e3e182404f854514fd3716398909b1b892cc63c7814516613fbe09e8fee992b1ecc09a8c94a40f01cc5305203893a47fe05f8e2aa3f7153c2a8911da23a1fea8eac0290e621f445f38e1109fe3c4c84d83aea1bf15242a590df0ff5462e467878b09a63ea408985eb17522a0c708837509fe3c4c19683aea18b044c8c54d3f9476432226cc9a1133e2cf21a5c4d91a7d08ce376865483f700a41a58161198200a40b0834b218a24440fd862f21f647fc1d483af1b0e20f442491d51c2e2dac8fd8767136a28044fd823307e22514104864f079225cc6ed51d5815621543d5858b0c1e182402591d4a3ff01c40b051e18d6644228cdc1e509ae09528c9ca750faa46266628edea2ab12a446b8f0716950d2e8628029122207ec87d8d3718fe20ec4238c9d02c245543b389b5140227ec119834b07e20ed46a78945041228f432783c912e54556428802921f607ec31790c502c231fc4329203193a20ec69b891122aa0e9407a8c4b022612847778b6516d239cc6fd8a3b1cfa31e413984d123121fac3be87a90f4a095c32a8657216e1a2c34c8984a31329d42e3854b0ae945560b083b5240a219481f9155231209fc37987eb0f521e942ad90610ae946263d784f10fd62b044df8cc2a2ab127c7778b671b4e3354055873114ea0894111868322aa3c1c0f281e300ae018c8c48a77189e19344d9891f13c945563ea87df0b8e29d42788edf0d5615d2862c029218a05826c5c1a90b0a362a862c76f232600a40fd862f21f643143b3919b22aa478424e87d2a33707ec8628767232600a431790fb015631fc64e886510a247841da920521cb12742818b6716ca37cc7398dad00ae31e403680630fd609cc3be811109aa095481781e503c629dc5e187f3162a0a4418b8334a18b464c8ff90c5232607ec05590e4a18b464c01483a51896233c86250e5993a466c872920580da09e2872cc9d093e3bbc5b48a3b16ca36b47398b671b4e33544288c7f10ca015c036806304e6044479984d51e0e0954817919103c61a2c53b87f321ca193234fc82d0d3d464e9018029240200a4901919300e20ea28c9c02903f618bc9018911076a464c6c3858b23ab47547bd5203805224440fd862f0641))) (q (q (ReplayFast.packedGroup 6 0x3da0f7c3b51589065e39e8795241906360fd90288297052c0cb818d1a4a42cc0c690971a49063601481970296063485983b2831b065c0c687730052245c0a581fb212e0ea41d78d87170a32c20c6c029122e052c0fd818d07620eac3ee83b2831b052c36681970052245c488891503de07ec84b83a9075e361c898818d0f7a32c42c58ff523aa182435583f6832f00a448b8911122a052c0f781fb11560ec41d583b3093a065c6ca8865042228ac4da8ccb1b421df48b2812109a21efc3418cc5061e0d7439887c90d82157427c8b651ce609540f381e30c9a01ac61f455d89a2127421484330aba079c12a8fdd15da05d466a82208abb2ecc6298b3b13560c140f28e1d23350d7650089fb1bb624e4104430f89a204845f38be11c223b3c5d284f904ae466c12a8429086610ec7748ed103ce078c5c88ac31b1508460cb802911560ec424e83b3075624540a587490422484418786b50d820d742818b6d1b823ea43e6435d8e921274214843306ba2ecc3bf87cd17ce38447b2435d8e9230a459d84c509fe2d9c66a8da71b1a11bc110817504450c3e3a4849d0fa22f745f38df31c22140c27f84290866131459d806b00be0bac675830701660cd2108c197107221146ca8029122e24440a581fb061e386c2c586750eee14b432980092381065e01488ab076212741d983ab122e244448a814b03de07ec366843d0a062d9c5b48b6d1be628ec6e0898711a2065c2ae8c110f9e1ffc67689230f0a430c0628f0d00be390a0cbc43d0d9a12742818b691476261c48d875b216a173c77689fb140a16344dc8209078a0f341f283ef00e610f4366849d0a062da451d898512920fdc4c38b6d1b8209645b28e7316ce37cc53084f31dbe1df43db87cb0caa19c429281df001e065c019825704a604540f2821119da0d7467d8955231d42d621e86cd093a140c5b48a3b130a252439886191b8a1a0c3db8edf19ba26e4039843d0d9a12742818b691476261c5b38cd514c21e0c27983fb00d6017c4a18225044202cc7878e43124a3c324a1c66b07c23a82468c02911560ecc1d583b1122e052c0fd87dd8fba2342455c029122a07bc4558943145636544da828522c9250e0a58029122e07ec366909707520ebc6c39127093a02fc65887311285425e038814a9157052c0148cc109421b3465f8be71c223bbc1d488ab075d41ee0108e44a00f05ac721455d8d9a12742818b6916da28ec6e089870f9e3f4448d87850ab93dd61e682089d0f12245024d0192c61fea608c77f0e6e1f225dec4cb05760dda5c2cb550d9a1e3489187cf017602bc02c8be719d6390c70890ef22823a5a52cc4971dd1273e4cd8e869157127c52c48a5898629123eec43d0d9a127c77788a50fba2da470887850efe1cc43a08c2314762ecc2e78eed130e34842bb850513b2273c2b1806b0a6a17744558cff060e2ef2468c0290766052c039802902960ecc21e83b1093e3bbc5b48a3b221a1b341d581ef14c2392421e849f1dde2da451d898516da37043a487cb0d2234845b28dfb16ce369c6f98cd509a21e0c5d98f0d182223446808b8506ee031415f91549a03045408d82431c8603141114cc98f0a1dfc3704c07815e29da5cfcea103d2391252cc749017e250e02c8a58914b127c405cd011ddd1f7624f8eef1b863f42370c6c1176518ae3718cc508a50ace48f8c90829707bc0fd80290c56052c1d483a50756239448a8d3718fe1f748a18cbb136a332c32a86a7098613c427681110f1a480c5f184b11401052e31581ef03f600a4405814b07620ecc1598a491976244469b8c7f108e21444da8b9f136a32ec665865508ae1a9c3b9909b0a062da451d86e10da237144c2877d19bd1b8684d850316ca37ec73984c30d061b8453081210f1a095412b8dc503ce1b0c2ba85bd11120c0c85a44578d4a1aac66e42b38052052c1d983b1101618ac0f781fb093e24544888d3718fe211c4288865200e173c77685771106163c28c851d0caa250c15986830d4e130c27d8b6516d22db47398dfb1d6a28ec6e084571c921b444528cc91a42261448f894919ba1df43dd87cb0e6a301c46688210bdd115e25f907b14c213bc22b8f7507f141ee3a481210f1a461484b500790ca127c39890071c4a3922803c731093e38943988fa91b8a1adc3618a610242425a7d4c78d14c130263918c089ebf2334538414b901618ac0f781fb0052044c0a58a491976244464e8d3718fe0ed44da8ccb0caa1a0c35384c31e262dac5b68e171b82055402b80631e7212e43b98a009e7302b453b90490f9a1f443bf86c30c9935f621f8e211e3930263948cdc8297202c089862b03de07ec01489151222327469b8c7f076a30246be85cf1dda164c441858f0a3214742b3800f0caa00cc353806d098606d47898b6516d637ec70b815500c63ac4041836f0572014c0a5826a9afb00a44058d37181232743988d7d00da1f345f38e11215209aa604c11318121adc3c28cbf1b8612848c08eef075d35f640580290f1a1e146048d7d075e3906036826a9afb1cc424f8e2504d53026250914f017e02b405c83af1dde2db402b8dc114ee4742353cab70d4e28f2405c1ef0fbb377c0fd8e411c3631fa149c4290866364c2648ee883df00a40f783ab075201c469b829303f618ac65d802903de1f743c583a5075243ec21e91bf0b9e) (ReplayFast.packedGroup 6 0x412a8e1c46b011a3b72670c4d50f1e1f345ee8be717b6344c7678e111b5a13fc2308b3b19a62b246758c550102021c0f6808f04ae16cc0d486991442287443389d513612f36268812104a91a5e3be878d0c4e3e622eecd1b18bd01ae219843d085201c402f806b00e63924530827d0bba00a43a38697179a2f745f38cd51a263b3c7088ce1042a05d427f84d5149933867878223091a13dc59d8ac9042e33ac0bc86470cd206a42d7808b049d1a5e13e8e4914c21774014874719c21d1c34b49ab90d226aa875cac9176606a43c182529c271e2435a87c88d2f3c3c70945dd9e1e1a5c2ee8ce11c27384c26384f71676088466a8bdd21d5384e78791c1091a2cec6758e1317ce43ae3e887cd0d0a1e0c5d94e1395d23b3c10f807f04aa093c3c1878918b1338678786470c921b048e181a91c621f4459d8bdd17ce33ac66a8ecf043e338411045dd8d2e3c3c5e68bdd17ce2f8466a8da71d9e38446f18ec51212242c43385dd098e135427b8b3b19a6088c10b8c5502ea05e452386490cd623f22eecf0f09fe123459d8ac9042e2dfc0bc86470d8219a40d4856304a617748754bcd8fa21f3434286c10f063a8234bc7430e6e1a5c10c8ea102f21e2435a8ab50f9e2bac5f384c71c251a5e39b87430e921d1c78791d5098e13dc59d8ee919d62ecc5e687890d6a1f3c5ee8be717c233547678de31d8a0874484890b016601fc43388ad04a2200434b8562a3ab1cdc3a187490e8e3c3c8ea849d091a2cec7748bb3179a1e2435a87cf17ce2f847678de31d8a094c484890b0d2e219c45688010ac5475639b874309fe2d9c5b28b6d19aa39cc6e0821d23aa31648edc7890d6a1f3a8eac253049e1e2403f8ce2a3872b0c5658ed12092470a8e2cae716d9470e24684c7238308846d9ccd51b6546de3c7878d1bbd38c624684c709fe2d9c5b68cd51b82088471887d08cc31c14330864ca31721e42c3906b062d46160818111021247f427551818f1e33a435b87cd0e6619328b5cebb1c220554812805900ca45560818e42a29f29246aa51319212427c60f5127947a1a9c4b950fb82020304795cf2b121543961a990dd9af63ff286dc8bf117a0512862c06d1a6542de09c800ea16b25244bf50b3a12e1fca84ccae9183d425e44d890aa12b1d0c36287d0a05322844824fa991623e8e44789049ec32ac460e89049dc71ed48e24ec9926a27f2742c05514ed2a960aa8035024a01845e18aa49ca7151c0074e1d95fa0a7270dcbe11e3919de33b89449bfb1e2c45e903c9b431d1c2e84d8b909e23b267dc05500c233aa193c0bf1e590b660518326855f0c6c18c82af05620f2c16c800e99830a941a84c3f80de2c1a5ddc8f50f562e167b08bba958b13547894a7f8f1e043c12d825708c23b2248bc0590182123448b4a2b80b2030c245891782aa01947428ee8922b1e043c38bb29223130c42948dd80c63b72468c06300ae2d9c5b58b6d19aa385c6e0822302aa1f343e880870f021e1c455c6c319c5211609c8ee28dfb1b4421f8e508c5f015c675442f923e2eca0fdc66f0df9052e21782bb129e104207bc7a50fd500a601480f7029609f41d9807303f503de0fd80f7198107ee07b8d3683df01cc13e418d8f3a09d207bc02903de0ecc07b8073029609f207bc1ef029609ec01481ef029618bc87d80f7076212741d9843d075607ec2e78eed0aee09d426884f916ca3ad442290fb01ee063401481ef0756048446788938f3a17aa07bc02903de0ecc1d583b102961cc43b38769213603dc13a84d120fa04845b38b6519aa369c6fd918d04fa3f6c1b488cd118e1fcc02d8a77076b02cc0f18222861f14c42f741ef829607bc3e9830f029600a41da83a9075e044c42fc0bf02aa385c5b587dd893a41f48fc43b580e207be0f78c9c8423235c249833b060e47ca0f7c14b240a43ec0a5862f03de08441da90610f4a470a0f7c02903de0e9405f843d21f60c3c108814b0c5e31fc43290e4876b052c317821103f63bb20f7c14b0c5e43ec187821103f600a41da8eed0b9e146428d857710be134c0f78f1304de1f745b2879d107236b44cd8efe90bf07ec0a5862f1dda173c422d1b720c107be28d8519076a07bc41c88830e521db453f8944907327ec50084b512891f7608984d3119e09bc854879d16ca39cc6fd8eb51b5a32bc31983750bde288477f834b205e023434a899f1bf90fde67584cf22d507be0f790e0861f084418783f68ccb1fac63985890b9d0fde0a5862f03f619920c6c14b03190c3e10881fb029643ec03890288423052c0148769061e084408883f707520ebc268920287ef0c3c108814b14ea1a0c3b4876709421cc40148eef16ce2d9466a8da71b5a0fdc1d280bf231a01b47838223044a015c03181e31286157467589e909aa1e74449909887ef01c40a58a7500521d9c3b4830f042207bc3d484d109423bbc5b48a3b16ca37ec5b38da7087a044487d86830e6209fc02b80630aba02b467583f718fe21943ee891d13ca25fc4cd8cde8fbb3cdc84a8cfe8abb369c66a8f07044608940f281e3128633ac4f489e518a6394a1fbc8af11ba0ddc1ba87fd1e6e0d7643b8fa284230c3c0a587690ece1284014821107520ebc08784d123fd03de0a58a750f4e03da108c14b14ea1e9c108430f8296217a108c07101ed04ee0a0813a81ef052c31780291222)) (q (ReplayFast.packedGroup 6 0xd1e0f68be71c22422a0f6c34703d939c615e82ec83db01dc0f68ff316ca39cc01487cf0f9a1cfc39987471c9200448b08e7122aa1adc7865161805209548c082569fe700a427f8f1309121f34398874522c107b60f68e7316ca422c03b878f03da39cc5b28bdb249e2bbc70b8011001600a40be8e491e26140427f8f1b0f9a3fcc214843309121cc40aa8e5701563ba411c845b1d162802930c49d09fd49561d884eaa36f10cc24c84fc83db00a4008878f03da0e6c12b918100ee46dc28084ff1e2610a4219843b091239243a3849d1e1e1f341d880e500822f9c7cd8a83245a0dda8dbc78f00522db46e087cf0f9a1d1c6ec8e48a30346045f38ebb1c22395c28084ff085210cc2308ee8a3031f3c3e6868b0e7e1ccc5d98f0d1cae385c5b5850109fe10a421984611675395e0aa80b100ae390a5f8c0290f1e3c4c5b58b6d1c2e37040aa87cf0162015c3618a77230107b63c7801100522fc472b81ed1e2604240818b6d14ee37048c0873f0f9907b63c780291e262db46e081ed0f99395e5f8878f1cae3fca7dac4af1f693fce3c780290f9e1f3439f87330e8e3924738c01122aa3c3435a8d369caf00445f38bdb1c2236b428084ff085210cc6708e4922aa30d4774846108c6094c50e86991b2533860808011093a123459d8ee922aa0ec407281670c4e047408b8cea97e310ec03b8bf10a022db46e08b651b5a1e3c6708d7d1a6d33863c78029091233841298461010e1f3c3e687330e8e395a6d2c11514ed33860ce819b0f1e00a478e87cf0f9a1b1492a4bf188761e3c3678e4a9643066c0ce8ed11ce125061e3894094a712f472c46ff81d20d5201fc5e50bd600fc29f469792662ecc40287ff0af216b2160c7f71af639641a880e5056901de5298077149213547898b6d1b821e3c67080290f9a3c740f6c7471c9101de5298ce1005201dc93086d103da2db46e08fc083db33840f6878d0c4e46dc3be8077093e0ec452988f3005242a4789813709861a5c76588530c1e2fe441b82e3014e35ec2118bf10b3107b667080770942392416080770942123c24d8a5300521d1421e86d10f962f745f38bdf1e22384451d8f131a42133459d81ed16ee344c32480290e8a01cc033805b0a2a33ac2bf871913aa16b20f6c1ed047a074c0338da4858301dc247849b0942294c0148745087a0b0436887cb17ce2f7c7888e1114763c4c2668b3b042e3fcc323819d00ce1bfa160cce124c201de014874514a610f42818b6d1b821f34670802914a610f42818b671b4e1d1459089e711222794490891f16da370446d8b6904b233543c187891766193467f8a8d1c4a392493686cd12ee49bc79184cd05821044176803700ed49be0f282230442006c718526d9f8200a2590c02914a610f42818b6d1b822c847e0526b85da019c14f4b21a4d646dc3c687890f061df4014874514a610f42818b6d1b822c845b38da711b62d947398d1319aa23cc67086d10d862ecc7058c5316e649c4936926f13660f0401b8c58a4e300a43a2889113660efc2378e490446031c718526f8d9a1b0c014926d1366131c237824f0202183c2bb85ad0b66007600e8514a4db1b344328c7ea4d700a43a28a53087a46f203bc01700ed497e5d98df598a626ca529c02914a629343a2878f1bea497a934c4a519da24c2933c0cb1c91499659d918f19d6032419f52618942392292fca4d09aa294c6708e3d0a02473621d8e4899c300a48e68a53149a1d1426a878f0f9a2f9c7678e1100c6140427f8429086610ec2478ee922aa0e6c02b8ce0a39b00a421e91cd149213543c7850116ca2dac5b68e731c2e370403187cd19d21cfc39986b71e1a19348aa825702aa00dc0588a76a39b10f4014925f0f061e248e6824d0a022db46e080631f8245548ca51cd805249845f38fc10d862ecc326926516d6385c0aa80b1239949967898eef099a131c931c49b167549860148ebb1c22018c0aa8f131dde02c402b84cd098e126c76e525f80521d143e68be71d7638447898eef099a131c24d8b3b1dd2018c8aa815500ae49760588cea868f3c741a387cea4b71ff462b525992ce33147b58d46a4af0a444538338a4ab1cc43a2873314022d044cd8c2f1b25494e04c87cc9f931d1c7e45155821245525e3cb41178d4946111821f07b23912927c0290e8e1f32926cb17062d492e91c8c7ea4930fcc0ca5247863e121a922c67706a1490e75a85eca4831c6c3ba518b8122462a91fc78d0f9948f63c187cca4530794914523b87a63a8291ccd7b10a548de0b7866ca46b120c44289c89bdf0fd440a8dee8cef27f450083f5102a19da919c05d24313fe67fc864c9417282c4c052319242261a917c8c51aa5446646d89e7223227a2916c8af119e189c682522b8c7242127a6c6d11e9a3c72451c8a311221fca914c4910445486611192190449489e44d8cfea44b23bc30292238a4e1732910c6191409447e484911f1839487e6098908a43b2abc12b521b87aa0f3c4f4521987a63c3a90bcda9121548561bb820b84162422909c41d0795483635d8533129a2d42900c555067d426684c890aa3ff1d4444e890b0b6647ee5cd8c1ca3f33c3c11051f3849e39d46c051df8d6a1e143e74fbf81b23efa664c7cd19921f428eeccd51a2608942d7850702f147563c5904b9ba21f32079c30501e5351e5238d470962) (ReplayFast.packedGroup 6 0x35ec72c835309120bcc98a84ff16d601bc6f184c10db94c5626184d511d60e5a989c489220d4c3e2508d81255e140c26384cd14e210cc7744c8d8fee1fe442e4c57865603040148285017202fc05680ab1a6634b44258865191a3c84987876726222dac6f18909255e015c45c8c56a61f18a40148eed0b9e4c3c2c78eb51826242445e8a4f20c14c463b38a751b0238f43d48cc50986293c4758ede9e4304442688ea91182307c90a8e11057a0aec79084fe991b18a4014858b0b9a147419088ed11020ee4646530f8de218a40148eed0b9e15dc7848a4f01ee4182784c8bd1e1141463b38a5520a2173a981c4350a054b866c0925b9b76241a195c0ab018202b405f80b9050a4b845b58de3005228fc05580c1017e0a1401480ad01720cac13f86f325c22dac6f1930316ca3ad40a9930f0a624a3c01486f3261e4c0c754890b1212219c45c925aa61b25c4543807aa4b720b4986805724b6216a987d3030c5200a42ba880f09823aa448589091a56219c45c930d00ae216c53b882b0fe64abc3b38a4b0b9e3024830530d960e0e84985cd7b06a60a8417993079a9e0e5a970c32b0c5211d47218033260e140c2808489094213543b38a4b1dda173c9708a00a60f10f4983930b1b0238f426184d107424c2c65e8b0711d635ec429835302920a842c984bd13832704444530b8c521d9c984ceed0b9e14740078593160d4c1e3149301160e23a46588e3d0ecd4c164848028a60700a451f93018c520c8297fc4c7099a3ba2784c79d16390cae037832a8ccb0a8c9794475a2523c24812432b88ea01646758e430656307c708902522524aea195c0710ece00a4484866507424bcc95b8fb50dba0a8c1e584c1088a185c77685cf102e1634195867d001e06cc0ef46658ece00a475488bf0c2e1eac5258664a5e70e8495b8fb5079639bc222830088eb00a425092f725fa4bcc03883a100b229dc721902516d6378c485889711160d641a987f308ea0c6c6bd8819097a1fec63d83ef059e203c68b52f380e21b7615282a105464bcc97c86dd065631cc0078a75102e16442e852fd9c7a2dac6f1890912164b2c45b889719fe016467552f387420a8c15082a51a9e34ac97c800f06364bcc1cb88171cde0bc4327867d25f707040ef52f99a9e34ac42b83a1009235ec18c87fb079625b4222905ca5ef13446c08b6b00b2378c67592f59212242c44b904ca5e70a841528d4f1a56215c05087e08e7b1cf43a78bb2a5e3015467552ef95ce31844f24439886210e459d47e18b9a1f842e852ed8332095a975cde3120d4ba60378d32a52f22fc270810f0f3a3aa490a8039183e304c5e18ecf15063ad458a919b252d4b9e1ba8377062a2c5453482c517854b9658d864ca5c7033412752e18e52418296fc79b033a4b7651091a104ad4b6e02a8e429e17430478552d991022c1a96bc1991fbd4b565588c1d1d514b4e4b38d9f1dbe21f422952d18fe6016c53b52cf8a3a172a804c6170a8629d480452cd8c5200a48068320a597222c4588902a5931fcc963c8b712114b1628e8574839300a445788b71162183c3088cff0b16153c0e44aaf955e093a961d02314ea150c960d021257f213c47752bd86de0ddc4398314a52f043c4608b1d252e0dd2253c495094e2cea95dc48d09322cea95ccead195d4ade15084b506b14ad63a48de6a567173428d88ee963f222c58f52b191162402437c86710dd4abe44b890aa55b4a0421252ab8866140a954c7cf0f9a1ad482449d38c1a3fbc4e952a799b234b2952c74920554a8e25783caa543122494fc4ff253b0d8c5b5529b8222043c47a529980ae29da94bc87906294a5643590670c9625c40038c0116f622b43f6853ea52726e41e545418a8220744845291891232f28e1c0591c8545761e98502a26b00cc2a88a772269051e3c7878d0efa1c7c2c4858d0b16470c3748b07028e4a442a385430a8a003c32a915d0ff54a4630a86110aea050c65551c38f1a1df438f858b238601b481051c38f1a15143fd806d109d1c7e30a86090a8e150c2e6901f0b9e147438f800e828f00a42c4858d0b1634b40a385470a861514007865510b645760c28520828f16342c486e90b1618543088c310aea051c32a851b036a1fec4b586b09893185430786090b9e31242a18618861b0ddc1ba82bb057a470c186915d049d4a3e45e879d0bd94a361d78d06a51723941d28d04a51319a40108ea0a50f088c127821d0e9a31640008ea0a50b1e640d45283911e22cc482412d913604b2940c82f10b949fe52383431ff947d652391f495e70f2457950e78a6a439a93ecb110f9d49ee07385cf0aee059c08085eaa4f3039c3168e7882cb05840b28eeca4ef1a4440d8b4aa4eb1e3c3c688f49ca71adc3e345978c1e18442cb8e529f2b00342a38f94a4e70cec2aa8502a4e31d1445485b6a4df25343498a208a4314841588030a4db0ebc716524f8876140a717c4971c5d460621f85009b97372c78951179e1a2dd428a436186c213fa866c4d121993fce8618c3d03f13e6e5b3828b222d11e64fd847904113e5e6c889e69ccb1ca4604841f12e533867cb8610868f151430841ed802207b45f38ecf150638441a3850109fe3c4c2148433091239948b09155021e3384774848b01de0e947cd4e6589120044724849d19c20ec407282551f360d5478783031cc9)))) (q (q (q (ReplayFast.packedGroup 6 0x242c28085ab0f9a1e0c3c4824d1cae3c321bdc32b05b60d0425c80ab18ed0be616d834103fa0cac25c864f05f20a9415082870b220f2c50281b705dd0be61458c93140a297c5138a25145210f41dc839f05720bb458782591b82305c48585ab0f9a3f443c685430c250bbe17c82ef14be27cc514842485b707f419584b901562a141ab837b0902238c0518a01140616e410386530ca21c0c393891b03fa02f4195837f14be0fac1d0838106fa10f4522894912fe311416d8ebb0d6e1b0c78691551cad0fae19487f70ff222044a283c512e613cc522437f860609e43f48a4b087e13542808b6516d637ec6f1837f021e15ba1bfc38106fe1304307437b865612e4055823906f617d4502437b81560cac25c823906ae0c0c0fe8a8507d6280c24185490bee0a1c52f817f03b2076c0ea8181144e27cc51489b70796109432a82b906f61ac408784d106de14c42a18b2f0f1a23045d385ec8bef0cac13c8a4b087e13542808b651bf6054c03683a10adf22fc1ba45498fa6120c1438a5f0c8a05fc0ec81db03aa060451389f3144a28a44db83cb084a19541bd86b11e7e20dc02880a7013e155c30743eb865612e405585f504710b6e6208c431bc6370448585ab0fa107f619584b901561dcc16d83eb0a9215bc50181fd06ae0c0c18c8481021e08e433f84d10a363bb42e886290c2a15dc3c688c1163a0dd423eca83175107f63b984b90ade280c50083c9102a17cc2c882390c9e194428c8cbb08fa07f480f85d10c52166c3df87f910fe297c4b98a448adf0f1c3b984b91372120c2428357047200ac2b785f314be28122f9c8150cfd15be31482791976064a2a4c3eb06561dcc05585490ade081c05293188b230fd44a2456f87d60cac3b980ab0e564c622a4c3eb05b60cac3b984b9015608e42c885190a3619fc5028a030a92173c31485650ade17dc2f98a5f136d17ce2f986548bef297c4da45f38ff627244b58a27050e17ca2a4c67f140628142f887290ff619544e4896b0a92289c52582870dd217ce0ea86b08b2302ac1958773097208e41f582db1dda174431486150aee1e3408885f10be61644053835506ae0a2c2fb83f3140a280c1e589c9050e289c4f98a2903b21ba40ea8181084a195415c82ef0d6210f429882ed0bce2e9c58745f3865612e43b982db015608e42e885f107d63bb430a859b0e5217d450145f18fee443a1f5c2db06561dcc25c80ab0be60fac77685d10df217dc5028a0311061ca44e48a2713e6292c51286430eca17c42c68f5304720a1c0ed81d503022fba37cc0ab06561dcc1f585d10be612e41ab8359014e221c1948071074119f6029800e8bef0fd440a89450cfe194411c80a5040d16e6395820687d717cc16d832b0ee612e405585b9102619ec4a2867f102e14b41e283eb04720d5c004800b11c6081c50086530e5607042e787e9050e1be40ef45b98be60cac3b984b90156280c2dc8357102e19f411c8e8b00fa01640328eb08b730cac3b984b91406281428285f305b602ac47182390cfa205c1ac85b90bee173a471c0a31d1517de18187e90d9a0a1c52f817f03b2076c0ea8a2713e628a44db83cb084a195415c837b0d62043c268853106de158c5408b2e8b7322142dc8729014e27242cd8f891936289c51286108be70cac3b984b9015617cc11c85f7005a19f440b852d06ae204c41ac483140517de055832b0ee612e42f9823907920b6c77685f522b2280c3f48a5f137117d6406867e8be70f1c16d832b0ee612e405581e1090a11f42408a0114060d541ab891b102a251433f867b0ce63bb42e887e90c8617dc2c585f514be1b3414385f30ff6291441a8949073e25f408784d10772311417c8ecf20a90b6e1958773097202ac94a82db11c6414c4c98a02a0a702ac195929505b6238c52a87730972414c84387f9110626ec43e931b0b9e1744327867d0c861f0411c8e8b001a02742ac8612a10f0cac0558f71139208e43288729050e17440be9086a0a70b6c055832b252a238c52a87730972120c242835506ae08e401582870302075440b8eed0ba2190c2fb858d0be2003c029807105dd238e3b984b911c635345008a050dda4c6c82992fd1ff94c6e44188850ba2205c1ab52fd890612141ab92fd0471414e3b98a0514023dc44e482390e521744016905285b70cac3b984b90156351c92c8a47078a35345008a05136a26dc37687fb0caa40dc98d8d4f1a560b6c76f89970d52109298dc3b906b20d5415a800b1e7d4bde1b18c6aa52b0cac97b80ab0ee634e445e931b14aa1e3c94a921f1e12021443a87130b0a2e54550931d8026034a90fceb5243d4a5626a8111117a287c6378c6b1d9e2e946f1825504ae4a3c78489070026020401b9294a6370cac05587730972280469688832633173c2b885d0a5fb00ac15a52f78ee612e45238b3914014a5e3f5906d9dda1e948304c579ada41b46cf46dd909a34aa195c32b01820a1405c80bf015a02ac36e8c569e43259c9514c8d86a60d6418c84bc9397242445c930e8dbb00a436e89cb191a414497b92fd1e41414630b90509e43185c52787ab11ea09fc37a87eb0ece29d43aa8cc5138d272e36e861700523ff48288cb125ee4bf453a83a11396396236ec0290dba134497b8ea9252e3c843b38a55183e3ff470889b509fe4c5e2448a008dbb00a403883a11ffa) (ReplayFast.packedGroup 6 0x1b0c990931f02aa378c01a8fa9264614045b28e731b5a43ac5d99227144222dc84b8cfea44f3ea484b8cf6a1d73ea4361878f0e121c2c50f8a1d116e253c48590eb244d4c8e98f8de31f52135421689791216242444d88b719fe2b245d981a90e121c2c50e91a104a54c7e26a8c6b263d4c8626a8aa91c2e36b498fcb6b225213fc280848b092e25e459d8bb30e1228720c0c181143d4c6e3c78f1d26332f9c26a92fd9c22460296fd0210c1e151c06f92dea5f71c1c38a821ea5d305540309154a5bf185409e85ff259e003a96ec33906760f5c14e52959a3a0cfa929c89f17ed48d65d992f4a2c3225c7a951598e861cdc7b8510f8fe6253c66950d3862e42e658d87f2a10f1f3c3e686c30e6e3c32832c9b7156e1c6c50050558012003407c505398e23ff26bcc90b1212226c6bc50098e921f3249dc6e31275184e4b38d9e8383184c66281c08c27013c02386129f930a7455ecabd02f13dc65d9890b11363d4e82689089dbb1adc3c487ce9d331cd491e4e8b98e22c1a71dc38906a137be66c8ffc9b6b46a43064d79916e33fa649c61d0f4e150c806897519311d6645e89068ddf1d64377865498ef3a7432a4c439c4e3c4a5f8c501087609e25f7c6670a291f4e55784f908522cea000c00100e21f4a557c43309f127ce1e082bb25791f4e000805900ca027401484e1021e1f4c3c789f3155e2f9c75d8ecf1c22055412a82570a0202c423083cf08023b72557c7d30f1e027400087cf14531b3469249f3805213fc7158b6d018637041d792528fa727cc3e9800093e7000402c8065013a1384087832b04b605545558aa91c2e33546898e731bf63ad45b582e113e6095412b81e319d62c145f78aaf14512fbe46785ed06ee14d420582c89453043c19590d293e700a43cd879d14522abc11181e31dee29dc2db85af172a27ca557ce3d093a295c7494a99918a419253fc74d02de087a514c0290ea2295c9308e92944f2e4c5d9874d0a0e16dc2d789f390d6161a4e4c509114e16c2311c6231ef9264e21a849709f1238e38b8a1e90ff33ac58c47e997863cdc58a92bc8ecb352c00a930c8e5b1d4445489e68df31d4411246af89460cfa2fac6670cb625f22b7c2bb06be463c19a42f998aa26c2000c10f00020cac0aa84e11c2e2dac04e88510a01096e195809d0052043c3c78fc880030274270810f04b61e3c17c806d0ade05547158aa91c2e39cc5b58be122c2095c2808ce900021004345843314fd15be17c825b013a00a4270810f017a2fc469b430d8e662cf217cc09d1939096e13c809d1389064e4a6879b14410276270810f117e02742b740d39136240a04ec193013a096c45f810f05f20c141868059121225c460f8a991d76055419580d2861b0be422f846b077e17d40c9825b117e138408786af1d3213847398dfb04aa1e6c18646af821e4c3401c8037155d0be645f84e1021e48542fa81930702096c45f84e1021e00e45e1800715ae2b0c4848c1f18263aec7678dad02aa0cac17c926f21710be612782f904ad19ce3658bb28c8b2dac6f18f9e8c8710e467f82c310462cec490897e8bef151c62590088327043c04188bf1e59027645f810f1e5a0e0412d8193117e1384087832b0162030c2fa809d120e307c6098ecf150636b41bb803919d62f0c0038b1915ae2b0c1ba85f7078211b42358a1b143e093c34881a88bef0c5443b8a1b143e1a442068795035207dc127409d81860cac44e876b013917d61c088bf09c217ce94e91808adf082c1ba43818702152603692e8890714542d7445582de05b459e43f38fd60b9c28c8d2d07d7162c2e4438187020cac45f810f1e590e060c9827886ff227c24f925b1e010df648391fb0b6d0be63ca81f685df4bac63542e183ce1e5412a42db929a4b7a12dc8bf05b5064e45f825b03260b6e0e782af821e004c0aa425b8f1e22fc270810f055e0dd45978ab115e20554040825a855f020c0468e3b02a9064e08784e1117e1e3c157820703260af40038ac3121249f460f8ecf00da095c16ac68b03510abe45f84e1021e48520c9c78f117e13840878193040e00e47ef42279af2095a103c40d08164b720c9c823121228840c0cdad1825028e1ab82b518ed027619584b901560b6c0c08279013a08e41f985f30056064c5028a030ca2292c91a8206813b0cac0c08279087e0b6c25c80ab03c2028c5028a030fd21f6c52584851d163dc426a80a5013a21f4280860f16ca04446da86ae814720542c886510146081e0368c7681471204051820683030b6c19584b90156089c1aa81810472120447180a3140637bc103418181560cac25c822706aa0b6c1f985f300562814501848307960a1c52f818103b207544f98a29054a0b54212418187e600ac15a87f509060f2c1438a5f03b2076c0ea8181144e27cc51489b7084a195415786b100a20b82113c2db065612e4055822704720fcc2f9802b140a280c52f8287137207541e58faf05dd089e16d832b097202ac11382f9078e0f242428a03102a0a1c2c8864f0ce60df4649845500124bea1bec34118ed0dee485889920990be619582db068212e405582f9140620542c88651040e002c6498c7685f30b6c1a0828b03fa02f419584b91d161cb400580a5013a0be432a865706f6324c5028a5f087a0ee45128a29073e0ae41768b0f04b22ac46e08c1716d2)) (q (ReplayFast.packedGroup 6 0xf3c214934e9f3f3e7c72453518f1e135445e9329120e307c6098c1d1c2236b46e084ff0a023b0450f9027079e100c9a7c6890e12118c9a74f9f9f3e4d449ac861aa6a3081c7cf81370f1e13549ad935d26a222bc9b0935926bd4d864858c1f183a38446e091b725514d7e6968bfd0c1a183c2a190d919614d7626a935901da12746e4535b9f3e081c26a84511a223e6c9acc74726af37948134f9f917a4d427cdc3a7015640ec07682cf093a0c047cd84fe840f3e7c7248207117e1e3c99987310e921d1c9ab8f5d024203b490f8a6ea6af392445f8f9f040e4ccc3a3873126ae0eb407685cf02ce32c42c6902d054642aa9abc8bf26ab4a7483e5353875a059a999c78f2055081e45f878f205622fc3c784d50e861cdc3a3862d0c36048490f85ed266614d429b8f0d1606485410382c8a6a31e3c26a9329120e307c6098c1d1c2236b46e084ff0a02288450f90270d12100c38487431de94d3e32c8b3ca68b0d8c57751b7a2d214048db848d26894d3620781a8a6970afc15d895ea693123c24d9344a68f2194696425d88520aec280825d05d94d0e2a385432076407a7cfc8bf0f1e13549a18f9f183e304c7088dad22d2140450f83cf08c64d162148cd2a68722fc26a8909179622fc3c78c13183a36b46e08a1f204e1f3c9a18a210cb21a2436b5343a05649f432c87090d6a19329a0d0690c9a1b043e342bd82360af490a51bd9d1e3c6a87bc78f208322fc93e4f8da082287a4adc3c112b63e3284cc8bf20553f763598dcc9f571d247064f87913e227407683549ea31e3c93e4ead824217aa6e1c33f1f5616da68dc93311a72ecc6144873893e1d148de47d381961f4c84c82248fa7032c46983c1099a1f4c27f8b6716d633546f98d131bc6088c19f833b0b6e16cc48381e703c621cc404918b0b0e2e4c82648d391a62abe6898ad291a7032c2db86690042389c27f8503098e0f4c8cc843b0ade3e1a3e9c0cb077a133427f8b6716ca2dac66a8df31a2639cc6f18223067e16dc2d9890703c6007c33485d70bb640cc71f8e448adf00841ee880921ed11f62688ead0e8e032c3c681211fba079c0f2856f0fa6234c3a380cb0ade4d0c3c681211fba078c0f2847d057a463c15f81e71ea2370a2b7c47d057a0afc9a1874701961e340908fdd03c607943239345044a2b7c5728cd51d6a346c5ee88c71e2a15bc3e488a70bda1b04766447da6861d1c065878d02423f740f381e508fa4d049a2822515be2b9466a8dfb1a362d9c1bb8aaf119a3ba478a88a714e14d160b98171006e3c3a9a1c74701961e340908fdd03ce079415d933508fa2d9c5b28b6d19aa39cc6e0822504ae1f2432f93409d5b04843c687471d5a095a9a0c1210f1a032c3a3823d0fa60ddc4668dc305223d464538f51067d370e53887f31e1a06943458cd30f92370c55747d38e8e2cbc6fd8dc116ca1f243458bb30fa54cfe39985790b6511f618488c708fa0dba463c57b118e17aa99dc50721cd4ce626584f907fe0dda99ac429099613e2996c55b0096013c134514b844a452c11151bf904a3b328a5c1f907322b5c0b98b429ea32c8c6f98ae71b822d9c27f914b0a053a1e4fe8e5b2545372671384fe9abf1d1c70a422d948e37246af8cc5144608b26afce871abe26dc99a8d5f13723a1c5238999089e4ce46664d5f9b92291c6af89991b1e27f26afce871a5a291c3ad89fb0dce24ec6af86189d0f372452389b5265a27f43ad86190ece33146c789990dbe357c49d4dc98052291c6e48d6526763a1c69689b5265a355499e8d9f0e6223043be902a9d0f291c6e48d65133246fc227933b084e00a46af86cf0c323a1c7a8533d936a23a451e533b948e37246b28999237e113c6668767265a4ce2070c31b01c20d4a99cc0731a594cae6dd84f8a4431b3c6e651bf948e37246b28999084e26e46cf877d1372291c4fe89fb095e46fc3b34d65948e331430c932d0eb628144fd89b91ac937264c78a47265637244db86e70dbe24ec6af9220a657291c995932d09121acc0148fc3136e1b9c49d93391ea3140c5b58b6d1bc6370448487cf115e3d4299cc43b1ff94cde3d286e6a66b24ec69680731ff94cce46085330f0a17b2998c61b1dd94cbe4cd89faa65718644fa869d1b3d37264ff8dc91b3d02ce18380b303c62a44572821e9e33230478c4dcd9216368c3e74dc98d3a18626afccc50d9e291c9978dc9133201cc6668ffd1372357c996877d13fa37142574dc98d9e4cbc0398dcc9abf331452389b91abe367c4b284730a0227fc5b687311b913736523932b1ffa130c4da932d13fa1cc42448dcca65f33145238427087626649958ffd098626d499689fd0e62122470a532d936a27ea995ca470d3a331476f8d9f10fa3ff2994ce8f0f9d4c9e1f68208a64b20bc18046458c8a1402991c6170b95245e24c8916a64324246dd8500a22710b48ba4f4582aa00d47a2510b8d9a22dc458849d22163f443e78743122a285c67f84ff1b76425a885c8b711622f9c5f08e111bc6444c84b8a70a1d71e3c5f38be11bc63ea4963909719fe43ac26a931ea1d743ac05d910aa63f3b3c084803704ad4c6e01a8103244f018c67550eb800213548758bdd17ce2f846f98ebb1c22378c0aa912909fe3ea4081848b092e3ba46698b1722aa0c5c00b833911364b22875c4d526361e3c67490271dba) (ReplayFast.packedGroup 6 0x180c2ff8bfd160e1fec2ba86d1103220ac0fd868301c6223c44d8c7514e233fc1c38f0d02de02ca071c1850c361b4401487310456038c51940b38166312602d8cea914b2d9c5b48b6b1be609646f188a49467312401449f78456061430d80ed13ee28b4816851d24f217345fe8a33064131261418c258ee621644e340e381c622fc74787ca959f0c0c1948f3f08f63a7c07184e1117e37fc3e54a338e623892516c61b02cd27de076822b030a186c1d6843b145a27dc2818b6916da28ec6e08a33159e2ff4571c60d15bf159c2e64acf8456061430d802910b61b444c38545105e1834308858d0efa1f2c39889d924f2407c00786a900a528ce0c2861b205a147493c85cd0e6238945fe4a2d8c360c824fbc185075a10ec7148028914b0cdc7f689028e330a3c06292951fb519be129820d03a5181653a8f030c03150c2ba44859766413223bc44103a62b345b490a8870f1e0c39b81e70f960e1c5f384e11d9e0b821dbc16d03a50e1e39b87cb17ba2f9c38c8ecf1336229412a422b8c3608ac816860501ce08de28e85cc845720a40c2861b005208ac3fb880f1022212c406884f184a110480a904f0b9a404c2c6860102ce15d43ef86b30cde07ec35086a3070e23e423b8485046e1dcc1db835710b20ca479f847b1b3d121614187de831f0f341fc8169031e004419887cb17ba2f9c5f08cd51e22378c0e98903033606647878c48866312041248c490442240c2488c15183e36bc10f832d066221ec7e282ec84932b7c5718dfb159a09240e944818486091411f8acf06d111de30d8167005209b43bb83b708ee27dc516835704d21204194447788ee13bc51984b513f911de13491e31b3d0e1e01488f5070e0e8c52f8dc50f1e09a4136820508ee12143bb89fca09f061430d85c1209e15d40fd8a74a02b0614115884f1096186c69a802901d603b422088af1fc712748984cd799ae088a124c24904960da2567c1d3159e2cba731ccd318a931a60f38737044508ae476822b01da03ac47788af00520b7e24e929d1f2108ae41487fb0b16186c6128e7b110223b40c280290b9e17348098e630a3a14640b386550f661aa4115800f00a60bd416f83c5050608dc1db80a2845702a4141822a98930884199821e984b186c2a385670ada40ec9a1467f9686255c53441b59362313c0338bc2830b19fc0c281b5171915ce6348a20836b061461285890c3640ec2a38e7b0f6219443d9901519c219fc01481b511f640342b985c8836b061461285890c3640ec2a38e7b0f621c9432887b30efa3384457901501d603b4055867f1a66213c58388ed10ca1384014849d20fa297c5b38b6520fe33546d38dad0e9246347e741858cfe309430d80290dd2312428d85190caa150c0c280ab207603b407585bf18b606d48bf8e9d1fc623b4477882900a623ec3fd900d10fa0bdc0ef849d20fa297c0b48b6720fe33543a48224830b1ba430d8c490a3219542a1851b0a3a30940148167030a4d7400781b500a60bd41db88ed26b54d7630d867f0b1a173a624c67f0c3615d42a3903b1dd919fe30d8c490dd219fc81d85c710c7151c2ba467f98921ba4612861b0cfe218c2e685750b1616342a385430a8a003c32a87fb0cf2204401848638a3216f432a85430c1919fe612861b02ce0614724827d14c2312437480292686147428d851918ee23b447786550eee1aa41db88fb14be0bfc58381df10fa065433f8862a68717342fe857498ef14642de8c769893309430d85890eaa1d7438d87210c1e39ec2a3903b0b9a147428d800f11da31240544c258c3640b4073851d184a4b149ae86e8984b40b428e80e70c3617fc2e642b399fe29c45d98c35056506161d183ad01da186c13e8e49030a4d7c2a39343001e163461285cd0b9e181c28c877718921c84054535f8c3609f4530802926b6404c3748575201a146c47d88eea02716248098b8ca6b730c4308860d19c21ba432a86a900522ff42c6800f0a8e014c2ba882f0a36216a624c5cd0a3600a46248e7b11de220441888f8830b14749ad81db030a4b142a1865526bb16242e6535b8a3a14842e685890b161ba43fd882d25894d26280934909fd4d66460901aa69f1df43c688ef19b94d164dc844ea55334ac51e527b8f1a40aa7cfc9f1147923ee72482079f3e1e3c26a8207113a223444c87472666409c72688b717ce2f6c53887f31d9e38446d68c51169a13fc8db83cf091a110c2018401143a094c0f389b0840f081c5a781371f3e186c47d89411a5a33649af8c05207525063c784d51282429e0358e4c9283186c09b89410746429a4a0c7370e861274447889b09fe2dac5b68de31b8224243e788b70d6a2d2a47dc61b026e11441d38d1111f640ec07682cf1ffa21341808cd902a225047654b4f9f3e1e3c26a88bd26b249ec72493330e8e18b49a7934517523ad45d28e1117b631ac27f850125523b041e78403169e110a9accf9f26b203ac45080e8a6b322f426a93330e8e03b424e929ea68b22f43c787430e6e4d6c2f5935903c64d141cd535b917a1e3c26a811726b217942998bb31212307c6098e111b5a13fc2808ec108064aea9acc86b0b0a2e3c5a186b524f949ee45e82070f1e4d3c1d381671c9235049998747243e1cc493d534f917a242445e878f09aa307c6098c1d1c2236b46e084ff0a023b0450f90270f9e))) (q (q (ReplayFast.packedGroup 6 0x124447d46a384021a8c01488af0c36216c47c8cb10e624cca42dc4d107ca1a8c01488af11de0c2c4848c1f1c2213fc19085010912127c724843b054a0eb41ac46a3805222bc07680eb253a127483e84ff09aa23d21f2c201016600a445786cd07ca03b4075927d121249d48408c1e87cb02cc01482010d9a22bc30d83e51026134493e89090f1e307c4778e11215213fc1d682a522890f96059802904021b34457927d121249d460f84d11c2241f48c08e48840302cc30d802904020f943b386a30b9e162c47c81ef1a211a8e13d8201115e00a4076849d09aa4a7a338c66b044917560f3870904450f9613d8201115e00a42ea83e501d9175610085d50d4619c2409c1370eef0e8c0b346a383de02ca338c61b005234441d688f902ce2204857902c8bab0804457802907cb227c2404201915e186c47a827d04f60f941908b6b1bc61754338820102cd19c605980291206227c03983ac8bab22bc014907301d90f9613d827d11ea134401487ab11d223bc0c788af0166186c3b38a4b0fd617543599181087e2d945b48b6b1bf628ec6f18069130e2614481891b13f628144dc87770ce240ec06d80ed02c200cc447932704120f341f286a31cf63e242e446a381561ff4014857710c20c0415c8371152603cc675895319fd19c63fe88af0b9e3bb42c685fd0ce2149c32a800f0d4600cc02982b906e20ddc436808912e233ac6008cff115a254c7ba80f28eef186c816815724490b2e1658a790fe51a865ea879e89231b3c93e4481920636ec71e4477861623ba100d2252059063e0c780eb01da080423b849d0902307c70884ff09aa2982240c8af260911de07580ed115e23d4014929d1ec90c2e49a822c8403063c10086510c3602cc2c480e70ca629d41854201831e039c07685890ca2194c45780b30c361b3c0c284810402124423b88ec8c07242430185628403162430d86510f6622bc32980ed016600a436780eb030a23bc2e48813070e03ac07680e7136e1cbc501820101ae0822240c8af0ca6063c07680b30d9e039c0c285890ca2186c240849108ee23ba301ca811839124601488af11f206143fb8bb0890300a4457927524f911de40785c8870f1d2444f9010831f1624329861b0b9e063c7fa433184562422190c4d11b01063e30d80290ca616242e78a750c321cc4457818f14c20926457902b121249d4115cc1f09a2420a0c7c0b300521b3c746418580521cc430c87d102b3227c74740a998ee1c8428e851b001e1fec44080a881c721dc4d940cf92523be2059c61b04560c84059884f1096204440787f70456061430d80290da2033c0768ca30b9a038c39885890b1a003c01886790caa150c2ba8c950d3a184409b90a916da37043e5878f10b61dcc0c883c7096a326a067c0b31022203c3fb822b0c36056419885cd0b121634071800f006219e432a8543192a186c059880f0456056419885cd0b1220442c680e3001e00c433c86550a8615d434e8611026e1a0c0b480110e62213c014818510961b4422087fd0c06016c6758bc3209a2a740c7877318ea033c4818c15182e30746f98a3b1b82124c4c384770f95063e30d80b3101e08ac0ac83310b9a1624408858d01c6003c01886790caa150c2ba869d0c2204dc3fe80290c0600440c2884f10961104368805b19d6413462981010d4215dc398880d049206443bb8387079a0fbc1f49035031e138426b89ae81c702cc407861b0b9a162411581310a8e038c2ba8d990c210cc630d80e7207617048168c8484931df4059880f0456186c2e6858d049240b4601800e849302cc407861b0b9a16242bb8603030a1e0c3c4884f005227dc6a5878f0efa0564398884b0da2110440887fd045600440188ceb0cf2314c32a87770322150c1e68611026e41341988481049226bc248822093ef0614059805b109d180e11580b30fee212c0c2884f08821b4430181588ebb22d445d8ec688ef1b443c184771e45180e398802921363714281877d0f1e2d9c5b48cd5147626144a483b50eba30920acc0b3030a08ac93c902d194640ec07585470c3618440ac82830f790ede60a890283f7427c62241598c3602cc40785c90b1249e4816822b194640ec2a386110aea1a7432a86570efa06140758033109e00a442586d108821ff43e081590f962f9c5f08bdf1e2238446f18a3b130e26147fd894f129607ec4818a130a0107ee44f888f14e22b1c61381ab076e24ca0acc61b0166328c40785c90b1203ac4258029101a1fdc3a48a5f0ed902ce059815901da1274075415982b202cc244822b030a186c01481fb020204d4816812b026e147493c83210b9a1cc4368858b0c0617fc3fd815d159e426c1aa485b90b22cca23bc19b08ed165e5488aef049d07ee115861b02ce2b8c2c581fb0ff50566115861b02b102ce115861b016605665fe8c052076173428e8567205a1832059c22b0c3602cc19089f7030a1b4442d8b070b1610fc2cb903b02b232122cbc58b0c3632c42e68dc50a3a1df4816859690b700a411580b310b607ee2a2882f0c3605740b08ce10c1a18442c680e30caa1a74354857500a63fc2071c51918ce3bb2059c22b030a186c05980e7207603ac816854706421834308858b0ff620bc029828304c502ce4fb822b030a186c0148a2d020204d481681370022147493c83210b9a1cc42bb85890b16) (ReplayFast.packedGroup 6 0x3c0a883a7117e06fa16bc04d0c3610e430786111f16003a0dfc2ab005205940ec827509aa186c108826304f6127427f8b651b5a09f402680b304021d9c20b903b02c205443fd858b07d6183c296877d0fb619ec9978a1e82a3154c99282d70c22014c0a887a7078a06fa20bc7671fd63bb465885890b1a14b47c4867b0c220b7e3ed876c8557076430d8211009a02cc00480e7191616242c58fd50ff61e9c2a786108423076413a816509aa00a413d827d0166186c080902d026e04c40ab815d117e084415582a3005e08043b38eec855700a4180932505720adc1bb8dfb16ca360482842118fea149c155904500620b941e2821082cb076413d827d04ea013430d87ab05be059481681370262055c0ae841708ae18242c4858b092214943fa904505ca108c21086b11fa9149602687fb264a00bc9988a750ece1f8c5eb44918b121eac35987df0fce1b9c21f87dd16d228ec4c389851236252476f8cdd17d211fc24884f288af05940ab8131205a02cc30d85ff24461a7c20b816502ba055c09b902d03b209ec16f849d04ea013430d85250ece115c6c883208a4b02cc30d80290b9635640178a4f264a0ada20bc1d904ea059409b84d102ae04c4816827b05be127413e804d0166186c21384f916ce2da46d38a3b07d2115c0de84270f56173c65885890bfe1fec7ea896b0db61ac436989870fce2ccc48d8524837b105c0de44578f5600a43988a750ece1f8c44f8bd713ce1fec4cd858b08ae18221f4c527055600c41f4821183221d84776416583b21eac13d82df093a00a413e8275009a02cc30d8fbb0c1e16242c58165015640ec0b085c10066154c0288bbb0ff641f45b38b6919aa37cc6d38a3b208a109c426880d0da6261403489490a4a227c78382112186254489a4525949628146c78ede89232bcc502416583b21eac21c861b009a183c2c58fbb0b123e240598167092220b42ac86ab02ca1d9c3f189c68923186c0ec87ab02ce10e4026860f0b163eec2c48f890aa229d40b24439809a186c0958f8285bf0eb407681d90f5609f413a804d0166186c688826309a240b409581310546124416f8ccd06a60c7c85542df884e1b4c8c08b69147626144a482a306a6328479f8d8f1489076602680b30c3600a416f81d90d9e149407683ad1cda0a0c688826309a240b40958131054610e43be87890f061244213850116d22dac5b68a3b1bc637043e88541130e242c3ff8663090a24222a0c4471b060d62292c0b303b21b3c16f804d0c3614941418135093a00a442d854110c3227c7d5485b887e35f471285030e861cdc5b48f6f147620d634889848a8308b452389390dda13bc47f45258a8200a40ec861b01d609b426885251216307c70884ff2302426c351ccb11ff9149605982df03b2150413684d10d4603ac01486cf009a186c44d888f04c231d45fa85cf196214142c48f890c2240b40ae85250a4e00bc32a87fb0d0620649928cff084e2dfc2808b691846323a351c0290d9e1df43d887b71c96195421f9221113e160e376822c8a83076416f861b0a820a0c0758d108a830e9c026861b0f7a13c45fc903b1a21076616f8029009a02cc30d8a611c9207641c38d11026e0e9c81d9039059e130c6a78b85089631ec6408a35145e3e6c44f89fc870f41f45b58b6d1bc637048ed91590fa21f3436087831ee1076653082df005202cc026861b01da204c1d6826309a240b4095813105460e1c21c877d0f121244213845103b214040188b6916d614146118a3b1bc6158c4c289871212242c01d854110421ffc45a8b7f19fd1246992830105ca0d4c211841b1e7e291221cc7cf17ce38448a284fe870f0a8c35986cd08a24c941808ffd05ca162c21085cd005a077a16fc0290166186c16f8a610f1e10e40768813117e0e1c192443994c21e3c724832522160e1e366927c85bf0134059861b005210e4248861104c60b7c68883a7170a014481d42df917e0e1c3c782df04d9124605986cf005204d487b8136887302cc36780290efa10e4820813688731df4059804d0c3600a41c38d11074e40ec1678ecb01d60a0c13343878d9e4102026c82900990c9647d8a6085b3245467f426381da4d4a130c02918ea3bb2100c89f093e36f448141bb8052134c24e84ff16d6378c481888f11361fcc53c8b6914762d946fd86d3087e01a44c2894f00e601741648a77060e0dc20c7c0290952227c4818c151826305c6f98dad1476430c0c784a90052227c6d38a0909c21b4c0c990c11e1a2ecc5c884390b060c94864418f895207941828d6a830b134c6c0404d915e02cc0148201026a09b42488a610d9e01340dd80e7207603b40b080d7093a01cc1c38909183e061470888ed0a0610fc3fb818f059e139402983950c0e0b6413441bb892202cc1008a610d9e09b401488af0c3639b403981ba809b02cc1008a6100e608040268e6d092202cc53086cf04da00a4457861b03770eb468881851211063e01487f711f20c2a0c2c49d183e30747088dc11f22140c3e888ef087e1d24185404d84020984131849101662984367826d005204d40c788af0c36039c81d80db01da058406b804f009a06e40dd8387079633d432a81850ff624f4351830b11f20e547e988348d47127421f91308923080413a43e586ee0dd415f9120840308041f280b3005222bc35188f524ea)) (q (ReplayFast.packedGroup 6 0x115e7b584568d3f291c59c8cdc8c37291c49c89350dda23bc2ff84ef087249642918cdd136e1b7a2ffc8ef148e3b7c5038d008923124402687471142303c21c8a608aff130c6df45598f0612122a7cc3d1a3a48a2248c30d148e124449c89350dda23bc92c8edf09de2654291c8ef1dbe33746a889b5136e26e427987fb0caa10742a744bb948e262c7f2893a89230c34523804d092212ec2918489192e307c70891071332156449d875f136e3f0a2acca4713321bec2bf91ef09fd148e52385230e622812291c04d061a124445084bb0a4626dc32a89b9136a15642bfca471ffa266403986e28ab3303c2274523948e337476488ee8977291c66289670caa3dac25889b713fd124692c8a470ee228143b88fc3136a291c2448c97183e384488389991ffa01cc25d430d809a22843be87bd0f6e1ec432a86570dda10e47b584911fba291c4508999192e307c60e8523084e37347088dc11a5a140428187cd0d6a133426384970619148e4da933d1b1e27fa248ca471462259c22bc4b113fd10e64508747093a1f4a1f4c84b11dd0ca625182df82da089216bc28d0d5d04ae6698ee90c9a4bec2bf9006809b0b7c19480eb07d204ac01480ed01ce40b481d80b3009a186c2a8838705ae1b3420b861100a205845c2441780521df43db87b10caa160c44f92b485af04ac059806b065203b4075849d005202cc09582df07d21544073902d0156140c5b38b6916d62db466a8df31476378c6e08c69025a242c48487d10f9e227c44787430efa49dc16b898506150fa6095920701650ca6059812b240e02cc095807306520fa47244329882e0ca416f80290166186c36086cf08722dac5b68de31b824abc2918e48882f0ca416f812b082e00440598433087610a4248874908ae0fa474c8e130d822ecc59d81e51c6112468e6812a87d30ca416f874908ae1f42194c12b07d2124421e83288923105c30d80b3009a0b7c0048029025615442ac85ff07d21e2434f843916d22dac5b68a3b1bc6370448589090fa2219c3988329092226144c38b7b10361ffc5db44398a02140c26884388d3f17fc3be861b0166013416f8417001200a409585510ab2002c5c58c231c222f7c28087d1026a1cc430786111dda32c42c48f888bff02cc0958073016600a416f861b009a105c004812b0aa215643e78be71c220ca421e90a90a0610e6724849d10250ca601480b302560b7c2a8841700160024026861b148e08b42c185411c9210e432a87b7198a406c6a889b5137227ac4f88329070e3bb42e0c02f06ad156635986cd0d9e291c2c1830b0a8210e432a87b7198a406c76f8d51136a26e427987fb036e153e2a786b08aa313543c785511c961b3436788fa8aa310f421d88fa8a8324e411645258f6e4622248ceed1962141429390e30ff510e63d886530b1226dc3048cdd10661562210ceed0cf6281220bc417205a013430d8421001a10e416b860f0c221ff43fb85890aa23e2432a86570922148c30c8eec8a4700a416f812b0166186c3a484a11fa21f4490886b514c23a645d98c290a46204c44f890b182a307c6d38e1113d2140c21989308a47413419844918c363bb439884570c3110e601482df082e02cc3be84390f9e402436686cf064a11d63db87b1046608b221cc02905be105c095902d0166013430d8be717c238446f1890b1212219c21c85890b16124477685250caa19ec29187fb1032481c01487c1261e08b48548c0d08e9149632787b90f6e14b426a88b70ffa46dc3f94491816600a409582df17c2378c484890b0e62115c30c87b90f6e22fc4a04457825600a405982df17c2378c4858be71c22186c44f84a1242229841908812887318342e685cf0d4a482430c4421a05a02cc026861b001e163421c860d0d4a15643fa900e882f39241f4c0b300e604aa17fc8b525610bde499829f15fa30aa16fc0b303de04aa155d1f30e7a1a4c12a41d9986a323c64886671e1906f63fb87f9056d06ee48e918d031f278c0b2c709136505467ef836e826b04d4268813682570134059861b0052076413a827d04f6059426a8151084e063c080902d025604dc098815702ba0fa445f81bd0a022d9c5b28b691b4e39cc6fd8a3b05c20dd418181bb0bfe20b43fd8cb10052135445f87670fc200a4017820106a506ee0dd87fb0b163d9c3ea8608837700a445f842710321fe41558eed005e42ac0dd884085571cc453a87670fbe1f5425086b1219625a4108c6d3219106fe2c487a30c1d063e0a8842703b209d40b284d5005209ec13e804d0166186c17f82f702ce098c05580e701b614045b38b6516d633546f98dad1bc6063c16b877d05ce1e8c3ea87db0cae06fc2df867b0c1a3e2441682b7199a084445f8201137a27ea108c3231d4906fe01481bf117e0fac7c241bf893a00a426a8903143e0fac44d85d521423ff20c7c02909aa14045b48a3b0fee21346b986d3130a22fc4a581ba82a300a40b281d904f609f413a804d0166186c108826302a21fdc426880f101a06fc81d8161208a014416787d90c22338445f818f0b820b7a0dfc0b30c3600a46888eed117e063c3b34151809a186c10881510c1a00a40b281d904ea1354131827b093a13fc5b38df30166322c0df8051117e0e9c6888ea5060202ac897415183b20844155861b04c6059413e8275009a00a42c5858d0ff6) (q (ReplayFast.packedGroup 6 0x1e2c0c64ab38f163b6a54ec11323912a4e08990e895030e8465e4a39948e45c2519c49f1f3928be26a90ac945b127c77749ff86563d020dfc617037d07f60fe802893ef23d464340d781ae09b24e5cbab005116e605285b8805700ac9244591902a16424decd230059263624d8dd692d313941f6c3ed06a921be6dd876c907f22bc46087758636214a3b6c90b12122274460804c8e4f2dac36dc8c106c50fb61f683528c8b22fc36d45c18e8e4352224c48906a9109617f92af121222ec538402d805a29820f6c4d31c9900b613e802d03d90c9626a8e4c805b00b413e4207816a15f42f585e90b5e1e4c99d41dd89aa013e45e9320805b00b4027820701b203a422784af0892109c53081dd064a291c4dc84251372291c25784c309a2170418c84870e4e080a103c04f005a39241038a608b833d5c6cf898d09223592211c4d30c89081e22784af0892109c1038a471372108c212c50116da370421289351d0d10965238a0113fa1cc44c6934f0f99108e26883a31f690af64469016809f013c724424989a21402027c02d009e109c3a484a10a062d9c5b58da71bc606540db8a60845729c46284195911621bc483402d809e3924530827d0456081c0168a470e92128415e8195036e307c60e8e111b8236042818e990fa2402426384cd0866197412441b7836e25a448542bd9c922984115827d009e081c01682bd148d0c7e7df8812857b222c25087491c1a242c60a8c1f183a369c7088dc113d2279c6c085031d32402432e89a5099a10cc124c789167900b613e822b1c9229840278207005a1d24250831f1116242c1248c15183e30746d38e111b82279c6c090091336130c15e431f89421d240db804d113a242c60a8c1f183a369c7088dc113ce360419090091336130c47a82bd8efa2ada0cac749032a227402681b78f1a40245f38be11c22378c4e54195894202ce90b89e8814722e4484402d809e3924530827d0456081c4de8939126a1bb44c48995138e4d3c01680a310ba1fec8b880b30e8e40ac45788c10f623372059c0ed0c5a332a051c703105220fc66e8a3d0f62130c6a788c10846242481582bd24fa0aec60f87430d6a3b3c62c89ae805b09f47248a610456013c10389bd126a26243768939132a271c9a78655005a0f2c25780a31052337451e8d6708f60654072802b06ad028e2578939126a1bb442e87fb140245c418f877501da02cc2e080a2805b013c7248a6104fa08ac10389bd0dda195449a8989127226544e3934f036e077c0ca800b01ca00b4212885d0ff645c40598747205622bc9ac40b3816618b4460876c884b1fe44178829084a406c276859b118240ac3988da0938f26d44db89b91a5a1fec32a83cb250220b40db8d45147210924dec22d0e8e26f44da89b7137234b449d8999105633144b3885d0caa0f2c4088187096a0fe24dec2f913321acc49d87d117c2378c4fd89090e3626ee4578cdc85f308b44b3849113f508ae13e8a6103db013c03b87010f1a09f40278a6100ee1c041d88e4900521d1c3e68be717b63b3c7088dad0456365448782f91af626ec0f68d41063a214c4de841b09ea0f1c23982c0937b35ec6a789bd02c60d4a4dec3ed02c639624ddcd7b0986057c42942f98c7200a43a384d1214d08ae6cb84d51a0a36544578865146e287c5e6822b030a0be2380c3b10c4e1c024d7c4d10242095a4b4c89d00990be60f381e505f125064068998927b4a746c04841948e27fa3eec4d3117e4a7a309c7490e8e12bc25a8a47045a13bc1e589f122ca184a3b6d0d520551a7e6f192f485cb0894110808103f108ae26991b6809f349422883ad0fba0b9442080ed01b203a40078a6104fa0c940ab81630e8e24f43b6904506020a841a68ffd0456291c4da8a0113fa2624376934f0eea1a7c815871d0e36013c45788c10c1108ae44e822b12151db600780ab08a20ae402884231ffa0bcc474860d0aee221c8ff8351096a1db249ec4d10d66357c24484a117c921065308e49108209f242dd215121236ec47c48418fba13447fe88651a660b941d6884111f22dac6f1890911820134816885b02cd23e628084ff079e0ffc2468e38908334cc19287dd09a23ff443282e508a20eb4420842302ce013442d8d8109fe291c95b89b509121bac1aa835917ca2624376831f05e64cf4909869e90b71d1c5b58b6d1bc63704484890b19ce1f3470988bb11321b043c18b4a88471344090842290831344080902d084723043c68377165e37ec5788dc116ca2f343e6821309fd0b963ee8451075a0024151932506020b941e483c50846106c4208325864a09f2420c3ad05463ff40728e4906a622044428a3d06b212f452347dd9082039415187dc90830eb4228827d064a21046a0800f01b20c6c42d8d4f10a634ac152835290b70eb4228827d064a210400780d905421f72420c2cf208a0c043f0c2a125f11f761d690e48fa70eb41808395054635023dcc2250446023c6a54779940228144dd82328edb12bc1a683cb05a60c023afc8991df51bee28386c902de2d1236dc8af117a3f3475246af88360bcc1a88473096a0f2a34fc1df060200ac0ca461b9212307c6098e111b5a13fc50f8489156512464fe8e5b0ef20f2a177c78f117e0bbc8ad430d8922212c026830d0922186c52388ef0bfe130c34f8cc512ce288c22b86eb1b7d) (ReplayFast.packedGroup 6 0x1f343a28747148e03a42698812972f1b3c3688d370da21b3c0e88d3308763efc31090ab10263fbc1368b97183e384485384890942430a5cbc90b20c21b4436781d11a663efc3108813172e134c261843b2156438c44e90ac989312d47904b97a1562e5c83086d10d9e07446998fbf0c42204c7f7826d016a031c21d850116d6378c87b9321189241327f7c43b20c213441248e4d16d61e0c6f18fef21ef226448550e988764c82871c77d1c9a07b426887bca15742ac0e890610e8a1d1c25c86cf1f7e1b44699843b0c42204c4858c1f1c22430e280824921d2134c3de50aba0c21ccc7cf81d10e8a1d1c25c86cf1f7e1b44699843b0c422264409904d2642134426987bd21852e5e85590611132227487186cf03a23efc3688d330c42204c5cb84890972493c5b38b6b19aa378c11187111fdd2e5e0e88fbf0d9e1884409877d0da234cc21d90e916d6378c7f787810f062e5c879c939126a13bc2ff50e98a02430e26184d32185438e36781d11f7e1b44699843b0c421f347268be7098638448538489102607b426887bd21872e5c49a85fea15b212c2ff50ab9bce1b3c0e88fbf0da234cc21d90610d8a1ae455785b30e1a1884409890b183e3844124850109a63dba853c621249e13fc1d6813502cd42069278d32a0a310ac8ba4c0b8192302a186cb6716d6344c70b85b70b620554399808b19c5074636786d120a234dc36781d120c21b446999081061a325c60f8e110a06140424e908389aa09b2840c8a1093e389c927507f89a622fc92d8500a0f7022c3868ce2a02b150c80a5079809a00a4477838111d941463679050a0cb1ecc73d50618d9e0134828c6d12189218e30a8d2d0b1617344318c4aa09f0f6c4985041909634aa81acab718021a9c3df5017998a367a0acc159201138263a38e08a02b3fd469c4aa3917a2a8a809c967198a262422b5011917a403e3c5902aa00f02142c24ff1917222cc67f4fef9f3e3d4a20bc41720113fb63bf87350f993fae7f280af01764b6a7f2c15500c23af27eec78b1e353f4e99f91170b6d3f3e02c806519cd3f3602c91fc9f7b10dc7d7cf451dd13eae06480b719d53e7e36286b9176522a645f878f11513e761bb846506e5046635c86c5118210ec7ce8b411e1a2ecc5bd890900b6019c60f8c1319ce390c5418e111d6a046428085030bd22ef4262853f16760afc1eb82ec9f3b2304399877f205531d65d28de30bd6241c2bb8c750b9d29be3e7932917c231d45374f9b97c229be5d28a6e974f2e9c60e4cfd89ae33f27c5c5790f2617aa236cda71a2637cc254889f0ea2032c19d85b319161cb4048846d0af23e0e4d98f619ec20c5a7bac6c7056529963cc8a649ecf25544c24bc381220c525dcc8971201248e361873f0f8d14464d88c4f178629a45a189230a222ee2091c25304ae078c0914f65862a3d8658d8c549e83230493e4f2b8f1a49f220bcbe11bc636245f08de306562f9c75d8155121222bc038810113fe18545fe860d0c1e151c7958213082d3cae30a8c4b23693c0e60f8c1d1d7637046b384de9df70c2445a83749db70c2c11689671a563e7a6b9cedd1e19359e0aa806322a9137e76e87cd0fa21e0c8ca44db8a86151c6b94213a12e3ea49638cff26364b1c84b8fa914d22c54538878f065605545558aa91c2e37cc7398be1204e33a439b87431e1a1a2c12b825109b6137c0f18213062e359c7744ec98212040c6754e9f933226d417c4e918e6231d47064e878d9a3832703c78d1182381a736c615258a4034735c6151fde003c0a1935a9ccb2d0c7354c0780ae301a04fcecb013e0e5a2e5c5190b95395e45e8f6113fd38c65ca858695471e2c9524125800e29dc6758aa30fe6413445c81249c4b02b48b94dd78046375a6ffc91f13d1375e05d833e9b8b33546898da7044a16dc86089e907c241ea6ded22f20f136860aa80631d79366666993408e271e043898a1e9b2b21d44d84d91926625f2641cc8310a91ed64b387b51b3d319e3a380c1117e241c60a8c1f183a344c75d8dc10b6e05543e887cd0032196c3c38c669ae7312c80f4d6b8e8e228474844a78ea222742d9857d1c8633ac77484a71f7908ee11d85749acf0a3419a4d65822623047964d1d87d62c1a2eec5dd13d1340635b86c3176533d645087471bcd339e2bc857d19c53386060889d1e5522a644e91bc913f22a444f8028997b1cc43a48a0090ff21fc18b4ca3853a2bdc5c74bc58daa382c5e24c9b9d76215222ad229044608940f38454992b18743f54c9199ba2104119c7b1046506ae0e980370355322e44a857b0b65322666d8c878f3215563c98bb28947128c21985030aaa0b5a642c77f0f9931de24d8e2098cf3af47864c5b919e3b0207fce6f079503ee3b789bc804f35ec72c8351004e3eba005c0fb001603fa62bc4a11f9d081e08b8206882f105c3d540a98152183a612d3110ed10a4e21e829297c72f8c3b34a2b892e28aa607c61525bd30363cb90f2980b018c72b45f9948e479204bc5f9012d300e30a8c5a9803291c8324bf58ca63992160c3a305812fa61d0929097af15ac8d44bd5949e464a5ddca4722c92ec631490609757322401446fb8e9a1bea5c2c78f269d1cb6254872c968b04449474b338186499a598c4d126292bc65278c5695c722fc91644dd8f2e48320a5c4dd02952b3e3c58b30831b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dce19f8f7302a940a688980d11f3f13fc28184c91f1f10dc6694f63860e2a3a062c0c509452eee66a8d13044616bc38a81f8937b287c40d8a1c8f7710a428046d18e8a227c24f80c302aa00d41fb8b9d17ce49c42d98f1b1f82196c00c868520f50fde01a8b251c220cfc19d850309fe0f4400b808907ed1b3e0808155026d186e3578ea48a9315240264119820e17ac0428f2c80131b4436790c50011007666284c312ca4aa2004c0090f76186c00e86cf0da234cc69b8989023208b2004c9bd0f761b4400e861b148e00243678d331a6e10ec08c88c12642130c2688bbb1b3d26f6368801d0c361b3c59c47bb8da2007430d86cf16721eec36886cf003a34dc30d8a471a66212c6968a39087634ac1168c97183e3844280924f0986122424e86a71ed628123ddc6d1003a186c52386cf0f760e8c7b1884b1a5a34ac4da8d7b1cb6353c51e8049072e258c4b382e28f771b443678d370f76046469947b589de291c4db8f570f6a4a8a08cc00911821b3c7c781188f771b44367801d1a6e186c52380090c5a150411680ed1ec610ec4de84ef1f3e18644f587bb202d3e7e00e86d10c36150400486cf1a6e18b40768f63087626f4277822d148e3e7c3be8d3513123b7a7cfc0ed0d9e18b400e86d10c363d8c0048d37087626f4460902b01da18b42a084ef04da184c69a85f893af03b4053826d0c260d5a4dec8c10f1a048426882491c9a275c5b2461b8d9e1b4430d89bd1a66134c0148009117a43a24dec61b137a03b40048029117a1b3c316878b1f3e04046a0921f0bd6147488d4f9f874603b46ddc62d02cd26f6004861b005222f436786d1137a13548748d32937b186c0148009117a1b3c3688d3304da1b1624e929d249d186e004878b137a1f343a3826d0c360024467878b137a1f3436786d1024234dc35cc78b26a2487c2d085ea8c371ae436280090f1626f43e687331e1a3e7c3a38731003a1b3c3688d37117a36ec1d184b901d2420c1369351111a226472c8a7110321fec49a861a9b773c846dd8dd89e4341447179060937b1b3c3688be71c223c84281850109aa26f424e826c9bb322f481449bd8da200245f08de3098226f24d2c0bd24b900766ec801d0d7241a436786d1134a36a489f89df1216307c70890c5225d440e45992b09b5310d42158cd2934b1b1400e87351f3e30a400486cf0da2123c88183bf0fde22cc44589a51262241c6d489e2a29323041ba514589b24c0c669513f8d9e1b449a3801d0e6a3e7c00486cf0da2440e699924f16d6378c9579144a10339bc6c1401d80121b3c368801d0f1a1f345f38e1121020074004878d0f9a2f846f1914889b310ac881448397ce3844840401d8012120c460801d09b2242400486c50d72307c60e8e111b82140c27f8fed086a10ac2348b3c89b30024460801d091e126c4ea8907183e30747088dc11fda3e7c59d842b227d120e00e80090d9e1b4426c89d113aa452460a8c1d1b4e37043e6878b268e120a8a4c01d13aa242a26cc01d00121b1435c84d916ce2dac5b68da71bc6370448581951fda225c7cf9145814633fa26cc50309fe10d4215846909b244d67688b5b09c519d66a78856803b002436786c50d721b4400e80d51fda19348628d3308764abc6dd912e81ab225c6f2401d80121b1435c86d10cea222c00e80d516e229c467f87f318423c347f68bdd17ce369c75d8e11224244bc21a842b01a23632897c5030a02128406884cd04d9448602a815500c2441e0838cea81ab1b4435c86c5001219d444f86cf117224248158c1f0efe36bc7088f9f0c9a2bec699843b249e4d2424d80d1080a49aa068c48f0936334a00ec6751116227c00e80d117ce2f847088de31ec6002492784a11d0a2a84009806d01a93a1605187f281a3002436286b91fda3e7c3268b4315f633fc5c788b9200e242460f8c131b5e384475a8e8500fe0342742c0090bd2209474280d180260342742c6cf0da2000c699843b249e0bb424d829e81a32a8474280d08ceb002436286d11bca3fb47cf8c29242e19d200ec0090d9e1b1435c889d22422ddc5d985791fda2f7468991070b5a007499f5121913a002436286b90da230a46f28fed0f9a3c343c691210ffa44bc4f089e707b6201c244849f0942123c59d890b0856307c6d78e110a02130c265840505da44d47ee8d2aa26b0e84898d0f91c6942de15190b6a25f227490b5121913a19d462f8de30ef6445e45c88b314e1438e68985b30b5a438c883cd131b4e16b440289e0a1c702f428a50c3891e498a855cc710ff5429e4d88a1aa0c3414427f91490a0538d61d08e2d1c69413e1d08ca511d93fbe6a785fe9cd32bac7344f3f878a0b8c6384f21887634ca6fac8ef148e406a5cbcfe5017a02c496d47c1814e3cfa0c5c18b006119ee09e8ea48ceb278482789e680131b3c36880091a6516764768ea489071f144f089e90e1e118c7cf8df4801301b40044267a58e33fa0e8c81f121104c65388b711e1a2dcc3868482801b22ec484400983a21acc36886cf20c218845cb8009001a151c09885751a6634dc4258d2d0a5e10ec32786510cea19ec2ce877d04ce1f0460f8c1d1c22370492787cd09121d1450247c19216242444e88af13f6220c30642678efa1884790890b121222744578a470c1a22fc3e088870746099c4294f21983e30747088dc10a02) (ReplayFast.packedGroup 6 0x1ad402687a112521a1423d4929894233546d3892a91fb12843a48c15183e30746d38e111b8227a44f29175030a1f34445870f136522968b089e88d0b22940e58684914b2294324864b018200a405680b90e921a141e9817502f2391442c8abf179630ac6c68c611b823ae43e84685819a0cac3a482c703a21a1472648a58e921c3c3e68be71c2245743a4870f0f9a2f9c70889a70c9202e44348be71c2246c2434d1991b020ff428146858c921d243c0870f1c2a0304014832b01721d240048d8116ce2dac6d38de313ca279c0ca87ff07c205e455a8abf16e230ac6c6897b121222ec40f84f110d107463a4850316da37043e887cd0d0a00245b58de31c2e2d9c6d38cd50986229411082230cbe02e40608029032a23f43c0870f13ca279c3ff83e102f2466455a84c516e2074443448fd96863a844a18c4f077e279450789b2914b1a14122871108ce23f406680ad114a0b941cc8a0f15ae27944948b4291fb0554043914a858f1d242818b6d1b821f443e6868516d6378c70b8b671b4e33541de83c1058e130c26584cf080a21a438888a502aa089404380350399229606080cd00520b940ca8ad715ba2d0c62a865d11f921a63a4850316da37043e887cd0d0a1df40048b6b1bc62da412c8b671b4e335411082230cbe02ac05c80c1017e05e4750802915762afc3bf870f15f230ac47a88a51b1a21647e88ab70c2a46d41768883160d0b1e1e083bd0e92140c5b68dc10fa21f34342800916d6378c5b38da719aa2d9443482210446197c05c80c1015a05e475080291c8a2aec55f870f032a30ac4f289e71b1a1ffc4bb8a71058e00dc59b486996d6385c43480ad13e7021c0aa48698e922db46e087cd0e221f443428b671b4e33540fc8ad715ba2d0c62a865f0cba08944f489e5018221a44d98029112e27ca495c749044a0304014822112560f041fe8d8116d62db46f18dc1032a32fc3e686850e220b9456b8add1686315432e89e913ca225c4d989f393e629a2495c749044a03040148221015a25041df921b07aa24ac445889713ca29c438b82e515ba31544d988b713e6283c81549f3805222dc49e49418e9224d423381eb08de36044f28b6d1b8232fc3e6897b0cba1a147058c211b1924d649a892b07322d6c38887170f9a279c06a8be717c2222c5388e111bc6242496384ff1176138a49dc0d50fe524ae56c892b1dd124d656a8ed1125707e41ea871713c92296957829e90db11d418585fe8e9f2264450829e8e0b399c3348d3085d3134472842bd89a2016c67582bd03ce0954127870503364aec27c8b6719aa071411042bd89a228ec02d8ceb057a0954127877d033a066c77c8d4b257613e45b38cd5044201b4398874f0e861d343318659009a18c411a879d148e32dc3f542bd89a2016c675892b09f22d946fd82bd209a0ddc1ba8f3710da3a6a15ec4d1125613e40368b651bf6079402d8ceb163224d415d82e91e1e05b415e889b114924d61768291257924ae268805b19d62c6424e92bb13e637ec5b28500857b10ec26884f916d207940f1805b19d629dc58c89f3257a3c3c1748a951256193477c82bd04ad1e7e12a824f033a1e7a46eca4b136a325466e841f12e61bc224ac495111307941114681a09a22d47648105021604922cad2af001a1fcc2bfc8b512110fe670892ab07f111ee0aa81050216489a1fccebb1c22055499a9175020a042c46e4187887a10ec2138a4708f626dc4dc882b128224d4408880f198a259c32a83cb030e1a044fa83f888f710f45238427203608cc4b189670afe24d437689390ff619541e587b10b2a2adc23d88888aff10f4213823312ce291c80d822d08ae324449d849d0afe2ada64accb31929324652382f9138f32cc4fd493b948e1ef43d5843905f108ce523901b133208cc66e482b936a1fec4158a47133225043768939138d2106523901b0dc7404c7b58c9089771b8c49d8f6b0f6226dc25d88409d3710ec744d32b120926564ca8fc2857b1a1434982451b6e07943cc804d0f121e6c3be864b0d0607846698c55057a32cc7cb8e9b1d113e5e21d843f149e356437389b70e5e16547fe42bd9b0236145b589b31bc60af2744c1d3002a00e47874db7893205b421a81d31b6e13e26c2c4a10ea2360444e8f9698bf1e642f54c5b913e032c3a88cd51be6369c1128223067e1cb44f487170cd63fcc6c28f4297332cec1cc82170afa4772514c46b011a0e622eec4d318b50d867448361005221443e88be71c2234940618155020a3f342168a2b21dd0d86428807114510bae01480c3113e1d1424f80b31fca3e948be8155006a0d843e891890bba27a400b82eb18be4c345cc91938ac216da8c4c97b1d1234928bec49f113e2aac70b8df31b4e2dac5f0849313d2279c27f87d10f9a197438783fd0d0a2cf21b0cbdd17ce37cc708836106753f960048745016610ac3e88be71d7638448ba8b3b1dd23f9402a89a48edf1dbc21680b322fa3f045f38ebb1c2245d459d917110a145f63668850a2eb123c8be517180b2269488dc155020a3f32059c0b3086a446c13e4ead8f3a3ab288dd11b086a45c413c517389aa37228b8c89d079e0f4c3a880c10df2343c90d51659f6227fa89fc43504e602ce1ea83cf0e8a446c44e80b2a23710cc21b8d24a1d302ac11280dca1070a8c00745dd8e8a227c06185dd067d)) (q (ReplayFast.packedGroup 6 0x10825f6c6cd0f1a1f3c7258dcd24fa2f7c26684c710ce22e451d898707b61ffc7634b3d8d9a2304990927d22823f448ef84c50efe294e3318b3c93f31b342818b6916d62db451d8de31b82261c4c2890912161f3c7e887ff0cc622cc3bf927691bf0a2c1a7480b80e207bc46f8071009a1aa436687610f1a202a46fc071009a1aa401484a113f2237c13d4a4189a2230499048df8d9a1e3446f8dcc93f300a435484a104de1b3446f890b1c1a305c4ee8a3b0469237e36689db13be08d45208fd0915b1e2c45e927c902f2fb44564357809a122424e80ed14023bb42e789b5136e205c2cd80a706ad1aa6038804d0ec200a435484d111824c8421d802d04fa0e1c72446a98d5212245298071009a1d840148d75148e0c2c11685411a5627c44fc80cf1a9e28f455b86a700e649643df802d0e4647d2354ca5300e21d843548c1f1c22237c54ac27d211613544cbc30b045a150406748df8d5230746e08a5300e201343b080290aa21e34523830b0a821f3c6958d4f0d66002481a882ba68a20aa354ca5300e201343b08029121222bc45e8a470b060c2c1168541019e353c81a8c011372237c32a83cb1dbe1aa44cb92ac94a7294c038804d0ec200a454a81ee9b3335ec2cd4d7589aa2f5645e929e952b01cc3c6802d113e242c6e68c1f183a1ad47088dc10a0613fc3dd8e990866131c6cc4a5380e2127c039802c819f353c69580ce939b11843858b3c8f7713343dd4333866607f24a3cec919fd20562808e4d16d6277c6d5476180e61d82408c54109de21b22fcca470b060c2c11684f10bf23b8c69589f1156d17e65238583061608b42788ee31a562adc4f585f88ec301c453043f587ce17ac03fc08900fe0cea1f3c08501220cea17ec0a322064abc67f41c3a17624ca0b9c53514e1033e6ad8d5d137235d2017c7670ec2033c1fa87690e6200a40b9804d04fa00bc26a879d1c7a0e4c45e8b6716ca2da45b58da71b5a378c3ef87e3143e26842508b1f12920a2c481889f112e27341d181c3087e354c79a894f02de29c454a8ee8838726641f382fd00e6070c5298d2c87eb0fd440a8946805f1d9c53a80cf02e609f43aa87a90fc600bc40887e314ea1ea43b4876709421cc40148d2b17aa130c6c08b671b4e279c4cd8cdd18ca3312017c89f0746059c0268d4105620ab40178d2b1a9e173455b8883193d3f968b58fc3983e242a733c8af117a436c3074e15894210fc54d8b6716d6369c6f189e91412430448e8f0d15ce240a61fd25b249d033e06787690ece12847338c3f1d3629d43aa8e1504e530fe0678273187e399a70ac06f1986385261fc06d07420d4c6bd8c3e9f2f0e848724e9b80521d9c53a86830ed21cc444f80bf04e601b474d85031b0210ac21a84c314522aac60a9121120e41844578bd49453227c66a8df31b4e088c19d89e70e2e28a274dc0bf113e2d9c5b58cd51b4e385c111822513ce471c02a806f0e2e1d92733c275019f05cc3b487670942033c733827d249e2dac6f18e9a9d7325d464f4e9b805206c43b34e67809a18c43aa83a314ba09f41a98d7b0b3617340398f4a9bd722f46c6c4d50401309671e88bd24b526ee3ea87e300521d9c53a8731198a26ec6128ffc93772d9c5b58da71bc6279c483899b1375319621f8e28872738f426a879d117a31945b240cf82e618c41d3827d0ece01343b484a10e62059c0808d41002223fc44f8d8d07260e445ea8e3d09aa1e745b38b6519aa369c73983b513d2282412b80cf20652f563f1876714ea1cc43538bd5133610fc6f54d8d874e00a418084271c5123fe8a8835882e71da43b384a102e22b9470b8cd516ce05ca0e4c9ff1c2905ce3b4832b0ec21d9c6c08e3d098605544ff86cf02064a6c30b88ff2602293c7a2902482e31da41958767094229d43418731092a089478381711e1a2ecc0b9801522a905ce0aa8e2b1c2e13345b5915d167505c63b487670e620cac1118d8d1b4e00a47838225092a29d4341817302de19ac0b889e913ca222c0e4855d1366042462783c3099a38aa0e4c7670e621da41958223044a1d540b78c7303c61d8453a8e3d22ce2dac1738e171bc6185c0148e151f9a242436781c89c2b185c2a193010aea146c4764d8d86562aac5b38d8104820552698c8f5260132de11182251e0e42c2630c615115e00a44848c1d1b821f44359934297ff18542e743818c2a01346998d2d0b16173428e85671cd618341c0813a966f3ea496390b295cf22c445b8a7087e318545ff41c191ea19d415083a1005a283c7fe8d7b15ce214c278828511ea0e84228867505423ff46bd885309e2283c5739325060234943d58a4f0dea0fb46258f3f005a0cac1e284b507e20fbc8ff899903be15dc0e04ae781ba2ad62598358941f0b3c86e8ea493eb226470649a78a0608941e981cc92ef3b445ad8ae718c22cec66a8bdd0fa21f344bb84e319a62b946f1859492ef2454507865d13c924d611282210102119c495c71107311a161fe874909423354342846704411a163a484a119aa369c1128221010224d2212c3210942140c1398749084a0f541e986851b4e24a44f4889f00591a163a4802909422f7460a87d10f9a1b0435a92350e1e1c444f28d0f0441109601484a10a0645d40c283211b02132c139874916763ba471c8bcf084a305460f8c1d1d7637043e887cd1992) (ReplayFast.packedGroup 6 0x1941ee8517121249f47968c1d0f0a177c0838dc10c0629dc3308fd08a2f27e421b842d017e1b344f98fd10f9e30448ef87430bae178c786864d240605547218cd31556119c2328a8e87bb019401481ad16aa414c05f86cd097e0f74484927d182a307c60b8c1d1be6384451d8dc10a063f4421b87370e863dbc348868f12fa145c30143dd80ca016401481ad16aa414c05f86cd097e07bc4f98fd10f9e1cdc3a18f6f0d221a3c1ee8c15183e305c6f98e11184628ec2818ca712fa10dc28bcced21790f765aa802903de06b4366805900ca27cc7e88743017e12fc84b890b111e070c75d8155024a022404383dc83871b345c58c45194e26144be8517086e070a1eecae9164a087419a83dd1f9127ce05f8bdd17ce2f8466a8df31d7638446f181550a06425c4858437111e04944f98089010e1d0c19a8fc90439414e8859052a24b2d3425f8b55224a13c40f783a10052452c62582cf027e43e422c8d2b1d8e41128a5c3a1256e3ed497983cb054a0b344b682b6a24b07bc1d086cd005206b452f88ad028a414c457917b078e12d46388a811dae0b3c64050538d9a242493e8c1f183a1e1c7088dc109fe140c8898fd1099210dc8924b4d80de2d3266bc4b520a52d3625f85f900522d540d681ef22c2110e02c806519ae02fc5a68443229546268728c1e969b242493e87872311110e447889b017e22dc57387f319fe2d3453b89f30e8624543e78bdd17ce33546f98ebb1c22055428184ff010e02241fe821d066a0f7422149f38fa22f745f38cd51d7627cc1114cd780ca016405f86b50d8246247d489091216226c66b5189817e305460f8cd51be63aec70881550a0613fc1fe84c91c720f441e98335044a02246724cd7916e2b9c3f98cff1e1a29dc48a873703d2335c3e6516183de45841d084510bf200a48b18c4b256e4bcc27282f32165458e1d082cf027e0c041ce82a109c912fe0148b55035a458c25f918900de10928c4cb6b22fb385c6f1806512164bd448488971f9a1a040568154a2c71d243668cbf10b238345ee8be717c2225c445805900ca335475d8e111bc636042818909086e1a140ba81550446436e0438124897f12fc5aa8029035a07bc86d9151874213c44268d2b21f2312c1d09151216f0e848bd90b71919436e02c89a7913e02fc3a488611216305460f8cd51d7638441118155010e269a25fcb55005206b486d87dd097d436e3a486cd197e38345f38be1112e38446f19029258e0d5a25fc02916aa2a8c86d84bf22c307bc426814511da45ec8aec84d11da0e845078c4b22a33ff46bd83eca1b72d543a48029202200a45aa81ad03de436c05f889f22973f0c872cebb07ee055286dc14507422134476917b141e312c29650b387420c0485b839c86af0d5c3f950618d9a2da45b58b6d1476378c6e0890912160bfc7e887cf112e276439a8741193749dc4be4b3d9b521fca418c4ff0a0613246d446a99bde45ea296c3a11ca906b60d68275035a013424481ef0052326c2508499093a0eb40768ca5256e32841aa8df91cbe20c453080090ec213bc296843f1212307c60b8c1d1c2228ec6e08b3c8a5b291c2c1822d1dc614b435487c194021f042e84831893a0eb424484a1194237e407692b7194a2fa47da8e5922f60b3c1e587fb106206e40294c9b835a09b259ecb3d130d1aa630c89eb202d108681b8f56835b3dec0378b550d521b34014842103de06b445690611182326c99084cb2575418624e8be920c20e8427882cf027e3fce22c8ec6835b2d5424c848d0d521b340148421035a42cc95d8cd31dd22dfc7f98bd1121249f460b8c1d147637044c28fd10d224122859c4232282132c5b48e4b1ca228ec39b8743216326143488f6e835b12740f7814517d206b41d082cf08963b1c27284589d8f111422583ca8d532d5425086a9084200a476385f9118242c464d92baa16300a426593209d8f07bc24e8029117a3b1c5f483a1059e04fc1ce8f6989864c82354c42103de2d5425088111d8e01bc3544ec7884600a2210c02903de109c21086cd085a3b1c4568f692576418464dcea91f9a307c0568c9aa0c312742788be907420b3c87c9035a08a34aa7b4cf6908413b1e210842d087e00a41e7842704d6123495d81ad19a63ba45bf8ff317a2242460f8c1d1d7637047e8821b1d8d2f4645d8bd110153fce366890b1c1a307c10d8ebb1d8f3d14082815497a31b3440087ff1d8e3f443e790490d221a3c4be8bd1194d3b1e3668be117be3b1451d8ca7191e1a544be41ad893a07bc014814517d20e840d682cf208a014c41682b6901722d445d87f2884301bc2104761801222b2210c4210ec213dc1e78029091207bc135848d1c720fec201880b148e160c2a08ee309de0f2c4dc8a0122c6367a405c8bd25ee3b023b0c06f0842204401481ef0d5222fc27b8909183e307475d8dc10ec249f43e887810f0e09ac42d8743043604147a28f0c8ec300a4210881103de1aa445f8909182636b460f8e11150613dc1e786c104d6123424e885b11f238e408283710806286c5108877122a2c6418a46a9828a09ac24e884d07422fa44768a0e884312845aa4357911639844588e8e83df00a4354843d06ae01c402689f903dd0d5e3b086a9087a00a4038804d03ba01c401486a9087a1d840268bed0c62202c3b38489149609ec24e835701da))) (q (q (ReplayFast.packedGroup 6 0x22e444b80d10fe50d5e25080f5091207bc1ab842591ea0e84540835902860a8433a43578942033c01481ad04f213543c786cd102a49f46e6842d116e225c0688356865b2804117c4730411033e0d680cf09a200a4117832d219a13fc05d80af16d6016453b8de31216242444d880a865b01bc2448029035a033c04e822f084a1344087920308ee23047968029118206b40878333065a3c644834477948e1504185858308ea11dc25d8523a4b2148a212c4d1093e13fc5b58bd10d3d08be0d680cf0052109411781fd25aa33ba212c1ad019e00a404e81ef045e160c1858541148e07f423a886d219a12242128be50a4510965238cc514461864500422f80de06b406784d1021e00a40f7822f084a433427f827916ca01640328e731bf63ac4041808106ea0dbc657824f11761e2420590d0845f128413c849b091e128406780290cf6307c117890a8cf7019402c81ad019e134408781ef1d762a0c708815504923ac471c83ff01060dba117c9df005206b41178cef1c2e2f8474c87d11c261b0491a422f93be019402c84a1035a00a4758808301024ae43c1878909a2043c2ca92f501a22ecc36087d105d22f9c1ff91a4819f06b486e81110cf608bc0f78fc9061608b42a080cf0f1a2f8c93f510b948e26dc55b8a3d0e4647d492c50dd845e3fbc7e4c06f1f913fbe18585411fdd3f2633d8029035a13547e4907989fe45cc5b5889b111e378c5e882669f9319ec24e8279035a1e3c33d848b092e13540f780651f92307c6098c1d1d9e38446d68dc10a0233a48138e390806100435a86c1143a095c38491551e193f26014890b005219ec7d48065035a1e3c2458497045e07bc199889b044e2ac4636c1551d92099a113c4d518da2db42808e390806100451088b719fe3b2411381548cf707bc1178cd7035a07f4014867b022205545588c1d21ba41e47e4911b2216033c116510b8222055470b8b6b155236b475a8e732216459a88dc0092245442e26a879d117a3ccc5a28501143e288429a83cf08c62c8283cc1ef0052213483c50dd835a08bc0fe867b0222055470b8b6b03de335c1d08c4b15023ed424483cb09fe459c2618a471db541e626092f88cf708bc33d4fef88ea3fba7e4c1ef109919ee0f78cd7074206b442690790d46312c5408fb5079639bc7cb82a3068a19ec00746a38742050c507422f80de08bc01486a3113e1bd47e48bf7035a27fc13c4fc9845e00a40d686a3093e227c8b98a4f03de185c3d589bb0fd52f460328fcd1d9202bc71546a380de1a8a519d14513ab131c27f491187422752351c1ef074200a40d686a3122235d44ead0dd146524460d686a3022207bc228884d074224444e082a101c20c041678148938334ac1d08d4f25f2052418d80a1013e0b4473787fb13820f2a488c1ef109a34ac1d081ad0cea14b419584a11ffa38ac6bd8910830313543ce88bd1aea24244ea81808d4708bc0f783a10d46050c09e8bd11f911a8e0f7884d035a41e430b83a1141e312c01786a2845f01bc01481ad045e27c444f81ef12163d8644f849f182a307c60e8df31b4e38446e0850309fe3a6426684c71c720f441ea8337067e278c07180af1c3321dc7b049f1913e127c8b9422f80de08ba296c0f5096614b2117c0291c3208bc07a81ef074206b47fe89f111d64c2a117c1ef1f9208bc0e04fc981ea050c09e800f05463e5a117c1ef08a221340d690790742457450788571c6a12246c1822f213a107435981de9c3306b40f790931bfe1e344ff8e19201137fe1d081c1028604f45e8cc4b001e27e615188fe93e31e349a88d75117a277c81543dda0d237fc32641ad87ba09d41ee804d035a00a47e489f91f922f441ee804d035a07bc01487610bf2160c116854122151f064f889eb0f820d52210c54109de160c7718a47045a1dcc92c8d9f13e21082885c4ef1dc623045238009121249f460f8c1d0f0a38446e084ff0a061f4426287311b52108482489f124b2367a5e8c3dd17a209d285ec03906ed2f460148bd107ba01340d68fc913f310fc4fc4b5b88123ba47688a7116b6252c2714ce5924210dc4c34bd187ba09d41ee804d00522f4446081ad217a227c4838c1f183a38446e08fc900121f448ba850323be339285ec02917a20f7402681ad005a414e00488c10eda49f460f8c1d0f0a38446e091750a061f44672cda920d12f461ee827507ba07bc5e88ce51f9200241ee802910c209b27e4c3dd14c1339627883a702661b7486e885297a300a41ee804d169b1d8453049f39d7638442ef90ee92cb14cc2b1485b912e47c2212c02922fa2dac8ba84ff0a06109426584351b522cec2ef8ab1183a16522efc0591c4a446a28bcae71dd10f761ee8f7a897f46244834443820a29da1eecb55035a00a41ee84430d9a01640328661097e02b40828e2b02aa132c2628e1715622dac60e90ef0a0624244858b7f086e334c5e844bf80b21b3403286611f9a29dc8778b8116d6378c4848bd11215110e0378b550a2e02fc1ee84bf005206b40f784431aca204228bc3dd097e00a45aa81ad00b2019428b88110226177c330c8c11d5249f460f8c1d0f0a3aec6e088550fa202b467245df8a8213bc2c18ee3005220444608a4703de114435992d310b60f2c25789b90842259430c45178fba00a21eec06f169a44945aa80bf0d9a00a40d681ef00b2) (ReplayFast.packedGroup 6 0x2994008873d10ce0ed45394867835a17b42f4879307ce1612400c7f112ba200439e819d0f3214cc35e8b5090031fbc44f8fdb13ce0a7443b83368c2f00a40f781ad019e01340b2889f04ee0a9c318859d0986127c4dd8a4f115e22cc45c8a710ffa185c6a08129005207bc0d680cf009a059444f8277054e18c42ce84c3093e26ec52785cf20b6163c441801d1fa9185e1d3804d20ae173a2cec89f093e3722276c1e513650a9e0b2889f0052033c02681ad0f1a4884067804d035a1e340b2889f093e07bc15390090e920d265ee8be71b4e38444f484ff0a060f5426684c71c710a9e0678e4884ef033c02681ad005222f49a8848104f50596067804d0052059446081ad09a209dc95081ad009a048401680ed03de0eb4014835519420c0c8a48b2f1b8206fc318876714aa47ac7764277819e00a40b281ad09a200b413b886f09fd09de067804d005223040d684a104f6099e0048f2a82cb06b406780ed03de0eb4026802902ca335c7da83cb1cde3e5c1518d4104ce12241a283951aea13b2133c3ad03b339647fe4165835a033c01681ef009a059460e8dc1037e070e318827b01da0eb40e141658052033c026910302ca06b401680ed03de0eb4484890b1172225c3f98a3316da37040df863104f6070e13189f91a8106fe3c680090f9d05960f78910819f06b40678165021e13440df920303b201bc0e141d99c22160478041c3805206b404e8b8b17ce307c622909720323aa4484904d04f222ec5bf86cd1dba1f3c538878303b106fe03781ad02ca134401480cf0386433427f832b037e07f20e1c029035a059404e80cf0912070c0fe8cef155a385c5588c2314762f8460e8ea91212242c45a88bb102e20043ff82670ece292c30b87ab0fd628044db8c7284cf1b3476e8c8f054e09da0e1c1ad02ca13440878029019e07bc250848f0936070c60f8ebb1506384402c8cef055e44a47588ee901062c0c1ba836f11760b220e1c4a100520594067859501a245040dfd06104f105960378349019e06b41338165183e38448b59025017602bc8e1416584ce0d2401480cf035a425c484890b10ce059445c8ff114e240945b58e17238e3f320b2c029019e242c4848867115e0d2484b81ad04ce20540b288d5103a206c2ce8b6916d62db47088c231476385c6e0887b0d9e01940df8ca70bea070a0dfc7671496185c3d581bf11a521ee0d680cf0692059419580bb04f2070c7e886631959167601480cf12120d2484b890b10ce06b4133881511aa206c4578165225213fc28184c3098e10dc6698b3b185621ec8b58be7188a16743b38a4b0c2e1eac6ad88d398e61faa43dc0af1f99205626a907884cf0d240b28029019e06b424e8497091616045c58be7183e311484b89091216219c1998267102a044445c815514e2385c436cee916d644a240ac1ad11aa207440d82790d9a3b743e78ca70b3a1e0c2fa88d28b3b3f4465a8cac8b03122c24b8ebb1c2244a459d90d71f99099e1a4848b092e059401480cf035a0ccc44d888f04ce307c75d8e1102aa44a40818fae84cf122c24b8b3704ce334c8948b6b1c2e01942a9cec902a90d260378165035a07f40f783a10052033c2a98489096a12bc8b583cb1d8e307c7378909115e157c6a78397068a0d24979455f89120e8426a8e2b02020c041a28ea48aa706b40fe81ef074200a454082cf030604440aa8ab1183a242426088b906ae242c43392f90ffa205a1abc44b2275060e16783a1028605dc7638319198216720bbc143059e0e848228301037a23b43fd82a120723a942a983192426014a0b2c029019e06b40378165093e227c7f2890b017602bc60f8e11238640920b2c029019e06b41ab81830222059419589ff1fca38ac70b8897111613342638b6b0b0105960d681110052033c0bb8fe51216305460f8c13182e384475a8a3b00b244a427f850300ca131c21b8eb1010a020c0b287f1116621ec53285e9134628bc2af8f2312f905960d68029019e242c60f8e11225213fc2638503086e334c62a8c151b4e35d42c0891d10b605944f44177835a00a406781ef112e222c40a84cd098e16045b38b6916d628ec6f1890905fa019445c821714e21fcc7748afd124210dc14d8a97221a05da2c0c1ad022200a406790250a062e445388437117214d459d8909183e304c8b58eb50bd23f342c09006902b00a44458897019e06b46ba811109fe38ac5b28b6916d601640328e731476378c758890905fa020445c82550f261e647ba8bb2884b1e34366886d24fa373481288b31172225c538418386ae07bc1d08029019e06b440a88f5084a185c0c184ff098640e4625802f04f20cac8b58fe5183e225c445890919623bb42e788d50b1a206488e41838f56185c47a81ad03de2dac70b827906561b3c33a8fbb037e183c22582a118e6162c2c68bfb001e3e246258183006110961ab881511ea07bc1d08029019e06b4366886d09fe140c26184272072312c2128a23065632fc8b58be6944723d41d08d831cde0e5c1a2830090db1b345b48b6b16da28ec6f18dc11212242c7e88e990f9e225c445874113b2326a40ac029019e06b426a84ff16d6378c48592cb112e099c34f8279065638ac0818fcc8d3f1b3484e4357819e00a40d684a106ae11dc13c467b87422a041ac82a525f111de3c686cd17da49f46e6842d1166)) (q (ReplayFast.packedGroup 6 0xcce44588970f1a277c247849b0f9a2f9c5f08e111bc61eec6698e8484cf00a402988bd26a2487c7848b4524f61c1c109909d2246277c19942138d0e19645e341ad805203540298615035a099c195849d042623d47f78749113e19f45fe8469082e015c3be87890c1e157455586ce8427035413381ad093a014c01484d509fe2dac6f182131a65099e02992a700a6099c196d04301bd099e02986f708d240540f7c0530c2a4b1473541ad80a606b40f78fee835b06b406a80530052424c47a8dff082e27b40a341ad81ea06b447a83451fdd06b602981ad11da146c21240d581aa099c13a42e58f5e293c3f54267865a09cc06ac0d500a64104133880105ca11dc13542e580a60b9431680ed070f04cc3bb42e581aa0e1c172806d0db9149e5f38be11d76378c8e7863081ab149c13380d500121f4c418849d10ce2db46e08cbf219e17e2433c13300a618b492784ff074e130c87c903b02cd20c63e9826c9003002445680288fa700a413385130bf2227c5fb8761913e00248e3805500c229dc70690690f0a37323a9cd0d0fa1144e00490cf17ce3aec70891c700aa3c84289912081ab149c1358a6108d211dc2fc8749113e127405f80d509462d9c5148429058d1a168e38155021a4c3233ec015002e4a54112447784ce298401488bd0f16056423b467b99aa37cc112821d066a1cdc2358ada8c63425c8818e848b3b19640298bcb17a61b5c32587528b0b2f9c5f08ebb1bc6473c84b8fa91d09149e1c3852702660cb4172c2e504d5149e1c385f90a4e12841728009197e2f9c708924f08d3014c69942e58bf212843a4802904ce454406a8b6716d62db466a8da71bc637040ca80a3255e3a147f68cbf201229c456e87851e1a197c32e82211c8e0b9206ac0290bf212843a482671b02140c95583fd226a119c234858517ba2f8406a8cd51b4e1a146f18223032a279400d8e850cd62afc0bc4585997e1d240298fed20121e145e3865f0cba4bbc49a452784d609b403685268a5b241c4ef87d0870f0e1c0048029115a099a293c52d22f50e1e1c385268a934a94135452784ce12b6135802d08ef00a43c588bd00a640ac484927d0e6e1d0c6098eb51b5a2f1c34486871d8228642f685e5099236540838c53172621d42c2438784d600a4551826784ce1eb40a280530c2a0e1c5fe860e870f014c953426784ce0e1a224c009093e227c4838c1f183a38446e088311cc11096029861509590e1e029861517fa27da133c54904cd0d16029861501ea2ff48da432d80a64312133c32d068a099c0268029028a014c30a8bfd22fe0dfc30c90470b9223b428c920e86ff127c44f84be868b099c880804c865b099c014814500a622bc1c0904301be12740148053115e0e040268bfd180634cc02b89a717ad099e02981efa54e06b6029802913da0e020b2c3e1130504a68758ce881ef33ac7f840cfa07238d2040c0811d61014e02980cf009a00a40d680f7025205943b3827b025212746ba8a4b1d0609f421f8c650a06226c5b38b6916d6335451d8de300d201744c389851212246c4a488af1fe2445c5028ceb184e376c1da8209079a32d2094c78d0d9a1f3c6e6927d17ce226c70891172265014e01480cf009a06b40f783ad01da014c09084d11182242460f8a831c22452427f83030891014e0d680cf01da07bc1d68165256e00a407b804d1f6a0f2c73781b300a618c43b38eed0b9e082c5f4812909fa130c26a82671a560a9429380e1001d099e1cb809f1ab63662094c0f700a6033c07681ef075a18c40b287670b9e15dc77692b71f6a0f2c7378029009a06b45b28eb504c604046a081290546149c18081bd0826416c45e8892841704bc1314053805207bc06780f702ca03b40d981ad041601343c686cd0f9e2f9c708805309fa130c26a828301da0eb495b8fb5079639bc76392f30cf60d143e941b3875a4adc7da83cb1cde109c21f92f3208a0a8c15b88291a8220b47528ecb0636107433e405383de033c07683ad02ca4adc7da83cb1cde082c0d6848917d2329472c812f0ff60a0c0d9882d00a5082e0b280cf01da07bc1d68029009a06b425c83550606099c09084d11182082c8a44267819e07bc1d68165097232843b980ed256e00a407b804d035a09ec6a0878d1c922f6448d8a051406297c512867482cb00a407b80cf009a06b40b2849f113e1094632827c82cb00a406781ad04ce0594437832082cb033c0b281ef0385099e067827b02cb033c07b804d035a00a40b2842482eb079424a81750441059601480f7019e013423b81ac81ef033c0f7816506fe16742c1822d0a82291c13386310ece09ec81b832d01ed09de92d907c81ef2bc46b6898b01ee1952133c277005206b40b28387019e013446082671c91185e24e827a86ff033c026802904ee23040b2837f035909de0f782770b3a0c2c1168541148e34ac6a7927f0c3227ac353459d819e06b40148165009a0a9c13d849d1ae90a9e3b088fa84ef07bc06783a70052059424f889f04ee0a9c055903b02ae0b3c2ce84ff0a06130c21390351d9516765b38b6b1be6378c19d8907060622bc75242a78052059444f8e27035a00a40f780cf009a059444f8277054e18c413d827d0b3a131c266849f074e140c5198435172a30e47748b3b15f2185c4838c15182633546f98da71d6a20040b381011a82) (ReplayFast.packedGroup 6 0x9d2153c02902e201341538171009a2d3401441b580a634e20b8c0d5000205c40c0d0e108d105c601480d509a606d400088bf00a6120c089878b0c2e00240b88181095a161490187cd07e2196463585dd1dfe1a243848bc68c2f1e2c0898029117e320c86780ab1f3505c606a8113000205c41354483805203540da800100a611a40368d39090608bc06f8527893a1f72117c053045d120e0da80d50002014c19bcd39189608be0a0854717fa30c48324209a11e32fa0dac0d50002014c31486150226134c0da8513240609aa0dac0530c5218543c580d509a611a40da81c98012393a0dac0d500a618540898629000212b40c0c0d50f1600a445f8053243e2c442f690cf1fda17e20b8c0d509a61e2c01488bf00a605c45d48be718de17b42f590cf0f9a1c4c10941719506384447c837682b335ec02440d580a605643788181036a05c406a81c90b8a29d20e4c209030206d40ac817104f6128444f80530c5209f4234924f16ce37cc06a80ab06760c0c0b081572076293c37887eb0f4a34b45d888eb237503560c08159149e014c378862903920352104c181036a05640b880530c52293c37880d501da07260179296836b05644cb417180520564029862903021bc406a81b508d208241178a7502e23ec40e4422f913e0cac2518a4f0fd61eac08889ff24062ac426684c7183a334c318420988d2056490241b79d6a179a0dac02902b2060406a81b708d206d44ff84a11c2e2ac45b58c1d068a440c05192af14e106d652780530de218a43b480f5252d060602981590c52035401484d5030201343ce88bd066e09f43b38a5504f6120c2348617152a10ec5b38b6516d22dac66a8e731b5a09646f18dd3143e28844cd8d2d1206219444d927913f628046a08939041208bc22d8527015640ec2ea80330369149e43285cf1a6a164c443800f073e00cc15c82ed00ce463c53b89590fe5120e0ac84818ece0fce029862901da0e8c848433783020cdc014804d117a363406a43378302014c0ac862901aa03b41d1802f04f634b46bd8e5924f234d41f684bd08e6350442941818052035426a805302b218a40c0833702221e7445e920304f20fc45b5908b1a650fc60148e1717e631d219bc05302b21bc431483370ece29541f94337830200a406a8469066e02ac1f880df0557227c26a849f09fe2d9c6f9833f051e04b45b58de316ca39cc66a8201259622dc3f98cff1d92015c53b81e305560ed21f8c0530a8e050c95383f0866f035402981590c5200bc69c41818052035426a8159036e04443ce88bd03021d9c52a81fd02aa459c55484891b5a3e320c0c029036e22f406a805302b218a490f8f090aee0604240876901ea173a0dbc05302b234b466c9300834b014c3168f4b0b99056606a8053034a01342938687093a056424181be82b300a43438527034a013406a80530dee23ec2348159148e0c2c2a08d2b1056353c55b86a70c320cda0acc78d201205645f088b31bc606da343c527034a0354141802c8a4f03540d2804d005239240df8be717c238446f1852709b211a492790970146125c2458ee9222e3e8c5384527834a3924234843b0746035402681bf17ce384400480eb00a618b4927908b035a122426183d50ee6291c18585411a56173c1608c01193e415a1eacbe11bc62f9c708804d0052440c957912f1d090d260048749094246cc65f41a580a643140d24267801237320d6c4d50f1e392a0d2c0d500a606b43c68267034a0cac4ff91231c2e2f8480487cd148e160c18585410e621cdc3a18d2b1a9e2f1c34186552216300476d92a2834b03540d6826700a61bdc0148687034a1dcc523830b0a8249fc695882b1a9e2adc3538337a2161efa0d2c68701aa06b4088878d0052014c24f889f066e149c0d28e990f9e1f3448382132486304a19bc68701aa06b413381110f1a00a40298f6122060d2439a833716ca2dac5b68e731d6a385c6e091c702aa1f3c05d930d042600dc2f3825704a2401c2639156866f00a406a81ad0f1a1a1c1a4873504ce3d84881889f093e044428184ff099a131c71c83d507a23dcc05786dd066e2e8236ec0290d0e035424f850309fe13342638e3907a20f540d6878d06921cd41338f612206044402980bb015e0cdc5768bdd0f9e4c3410980370bce09448ab9006866f227c6f98da7066e3e0c4f14349913e127c1a487cc8d0f03540d6826700a61bdc014846908ee1dcc25c8a47061620ac500447782221e34014805308ee1a1c0d289072652304c60e8eb51b8217b474c85f984261f320d2c1110f1a00a402981a516ca2dac5b68eb51c2e378c6e08155255e3a643e787cd0026015c7f8821319d602142f341a58052014c3c68111034a11dc27f92ab068a131c88b8b3b255e018c02b85f88d0f014c3c681110d0e069626684290f76392c7268b650e6a1d047398bc7034a095a343c0290936123c23b81110f1a014c59d806300ae242c2fccdcd19d6307c6098c1d1d763ad46e081551d321f34042841688ef04443c68029112e222c19984770bf229c467f834517262d945b58b6d1d6a385c6e08b1d02aa3a6480345f98052014c0518c13205649f475a8735042617b223bc0290666222c44b81110f1a014c7f8911717260d145b28b6b16da3ad470b8dc102aa3a643e787cd200e105e10985e6868b1eec27f92ab1dd5)))) (q (q (q (ReplayFast.packedGroup 6 0x97e06a8081015a0314527827509a20134090805304fa09ec378802911820c842508b6716ca2da41728cd51ce637ec12c8469087618cc0da8dd300ce0af20dac4a100a618b4026877d0f321fac3988cb70106004c75940ad81aa00a4040804d118202b40048f2b015a002401480d5010201340da825f093a11a49278b6b16da378c6e090190146425c3e79095182229c48784277913e3a3c65f425f836a02b4004802901aa020402688c104be3a3423480c50a820c2c52380ed00a618b402687310c2632f493c85cf0f6a26d415a89d70b35097e014804d0942414a0dac08104d902b601480d5010201344608053005a02b424e81b5024213443c6907d04ee0b945b38b6516da0cbc66a8eb51b8231a42f685f90f9d06d60408a60815b3924040c0ad036a09fc062802901aa020405681b5045a293c02986f10c52134446087690fd61ea43d286551762160c10080f51dd908b6268878d001206fc7258be7038e3b3c4d741b5815a020406a8029045a06d211bc76720e108b696a89fe836b014c37b80d5015a13440408113005223040628279036a291c1858773045a34cc415823714021224866832f05c908de11682790f1a035401488c11c0e241c994859d183e3aec8e7422d8ee603141858a4700a61bdc01484b9140220ac69941b58052035405684d101022304089878d08ee08b486682e50026020c0da422d89a2123c24d8181049239345b589df25d5060671c83ff08024872056c0d50102044c0c080ad046e00241169203093a02fc26288551556385c66a8b6b17c2431c28187cf182236a41a4422d846e0314116806d084108de1168181015a00a406a80810226230419380530dee03142a084ef0b063b8c1858a470052108492c882b1b3d08b60c080ad0052035404088c1113e241c60f8ebb10aa1d8488040ad818a08b411b80ad01aa0cdc12f422d815a0a2411643378012128465f820917ba132c0e881cb125108b606280d500a600a407a825f148e160c185822d0a8212e42108ee309de1ed46a38a0107721b7c96987c106b21474751425f815a01b4056800901aa0204089825f066e21547158e17098a2dac5f085031fda1f443e78da90e820d263c2864c866f00a406a808100aa018408988c100a6075c041808505ca131419b8c1f18262a0c7088eb506e6140c2f485eb1b521a3c4128db0866f0354754802885cb2c9c27f425f801200a4460825f10aa385c5588be1183a14b212fc0291182002412f849b091e044c03081d7000a020c042914906e6132c7688b0105922094153cea9174e17a212fcb2f1bf63704609852c83af015475840ad818a075c13580ad046f291c2c1822d0a82186477189eb09de405a0ebc0530dee0314014826b015a291c2c1830b0a823b8c27787b50caa33146cf8edf105626d42288452815b014c69984a10e9200a406a80810226230495287850efe02b442a8e2b07f22aac26581d103ae318c66a84330006250411140ad8102035401488c1254a1dfc3c284a10e92014c05c80ad03ae13fc1048b6716d6015c5e38da71bc633ac32e88a483af12843a484cb098a0744219897719a624d462a8595128623f20dac05309fe2d949868dfb2179020602990c501aa06d408784d103ae020490180c500a61bdc11b8a470b060c2c2a084750a4508de0eb8081005203540da849f113e3c048668fa516d602ec6f18469253216520ebc1b500a6185406286f1149e1eac3f58a750ed22ff42a18d4504fe18240eb88e90c55020606a81b5021e134411b873104be002472887d1085610d45f3806100aa071c75d8ecf049e33bc787808084bf08dc06280530dee34b443188e90b1614642e3871f0e363d52117c32b045d08de02990c5036a014c30a80c501aa1bdc696886311d2162c2b38d390c1211d405580f5045f128486641b580a6185406287bd036a1bc41728a75198a2ff42a186b104be45fa0dac0c5102208bc44f81b5213611a401487bd00a6185406a8d2d121623a42c58c1f0c120fe42a189ee845f11a403680c50f7a014c30a86f7045e34b443188e90ace32aa0dac0c5102208dc44f849f08d200a406a81b501560fe47e14237818a204411b81b501560d2407a423780a6185419b4171a5661c7a062c0c50e62035401488bf09a605c4026823702421e741538a750ed21d9c34184a1072638f45b38b6519aa369c7398dfb163e26bc6e9919b22920ddc20780411046257c6178c371626001c56483151fb606a2153c171009a08dc3ce80d5005203143989098846f05c413a8171009a03542348a6100122faa0b8c0d50002060406a81710052031439888bf201d05c606a800109a600a406288bf00a618540b88a750ece1eb45fe8e9d028204ec1008c4b046d05c606a8001005203140b8909b0fb905c606a84d3018a1cc42348171001210ec728417180a618540628029045e312c1c084250a3214742de87b30276003c3058545015103160b8804d07e21e7406a812109c200a445f82a7090611a48458b651ce637ec6d68bcd135e33f4319914906ee3bec8ad8eff011a1c5c0ce82bf26962c846178bb515aa001c5db89b103ee225c062448387e20a9c01480d502e201343ce812109c222fc234908b16ca39cc6fd8dad179a26bc8a4837722b63bfc235808d033a4d2c43b8c2f16260c52153c2a702e209f21f8c2a702e2) (ReplayFast.packedGroup 6 0xa446081d5a07a0202056c081087e05c401488c1001207543bf83f9059a1f440568907183e3aec708805510aa140c042821b233d02b6014817110d64b5442a808501590b3601488c117c20af66f1930483ab0c2c75b87ce82fb11a409cc13900f705c40898029118202040298ea9183e304c75d8a831c223ad442a9141002601ec1fc85ed0e1a0214986803906e63e7443c8bc320d6401a03dc01300764c3403d8083150e0dcc57f8e0082730e8402980a522f604e409f800f0a3a0a8c01892f311fe05f2052c3a11e920fb2015c171005202040298531057a15dc166802b0c5a02943c681d51e3a2f845d285e50bce2304080877683ab05c43c68081005210f452081d4840b134499041d580a618b42bb8171074639240b38101084a179a052c02b010200a416682bd0aee14c40b88a610012110405288c11212307c6098c17183a384475a8a3b1b8217940d7c9870f0a1dfc053c0091e26493c8a087d1098a0f6c52940a58056012e029862d070d00ae0158029059a020415e85770a6205c402981470222179c5d48eb5087a3aec7088c1302aa140c485833303f900ae01481710a620af42bb82cd054e01b404082cd087a00a415e817100a6038401580a7014a06bc02580a1001e1474776897520e906be029856703a9029e02981af014e3b2c1cb804b110e003c83a8e78835f02040148051106e0b8c2ad83c9035e194c352826b1d72214c134831b040900ae014808102e20b3421e80e1057a14c402985bb0aca00ac05281d500960d042ad87f90fea20cc64f83b90ca21c8c3948414868315dc2988171010200a432786530d561a946b787f71106291452f8421107107561cf831b110e0d042cd86530e461cac99682690a9a075468b40a58706014441b82e30ab60f240d786530d4a09ac13480a5040900ae15e85bb005202040b882cd087a0384298802b1d960e5c0258887193e194c32887230e52156c3fa8833077210565228a5f10710386261804f09e1029e05381391d4900ae029856900a220dc171855b082a3e9c327865304d600ac0708353110e166a166c2bd02e2014c166862d075a098c02580a1001e0a8c23ac053185a49e21dcc577010200a442c842107710b3615e85770a6205c401482a70599114e7a48396859b0b34229846980120e840b8802900a62c1c4568d7b09e20e5c179835288a70af42bb853102e2014c0a3811121fa06fa166c2bd0aee14c40b88053059a18b41d6826314c2040402580a10f1a39242f3814f084b3d2c2e083ff9d6a3aaa1dcc4f1181235ba166c3ff0a620af42bb83f90742014c0b8842525e63ed495b82a505460f2c8bd90df059a012c1dc4425857a14c42bb83f907fe0e840b880810052216421084f104d6415c87c88ff054242da210c02901021e2c45e85e517523ad47088bdb2052460a1ffc2bd0aee14c40b8808100a6051c08885e717523ad475d8bdb13fe055476e801303fa47445468aa100f6001498e43f9805205c4153c8c102260a9a1f8c4370a050ee6419855a8703020421e802917ce2f8475d8daf1c22378c0aa8f130a06242448580571c4a3fc495d8803080a0bb219bc3a1260d0c2e46081130bd90af60298adf00a615aa0b8c0290102014c026861502e20af40558c4b0a8e0e041dc830b115e403448486b3183e49f475d877d02aa040473d430b80a6151c18583368773014c30a8c4c87030e040b84337809a014c30a86090f621edc32a806d18610c2e0298547009a097c0368c02857b05c40298615057a0c2c477851b21aa3182185c029010201340298615015216242fe83b920190af60b88053057a162418583810dd10c2e15e83370b1a16242c5830b07e2014c30a85190a3a146c32a800f0ff61edc4b58611008e1ac21f8c2bd066e014c30a85748693206c46a42bd8616014c30a82bc861705c41858589066e01340298349077301b4374438180da01321a4c029009a0d2404e806d03dd0d2602986150aea014c30a85190a3a1ecc09d8610866f16342c4858b00a618542a185450a8e3e2432a87fb001e3bb433c8520861700a402680530c2a1c7c2e685190a3a1ecc04e89d30f66014c2a190d9203905c60298171061602ac62580c5065f4afc193c0530a8e013430a8081204218343be87bd0f621edc0a18cef0caa385c70d8c30861705c402992bf02e2014c30a80c5057b1c7c3d887b70caa096e28c85cc82e305c40298615009a00a4040825b1896151c12f80c50c1a39ec15a86b31b361a7415e87b30caa1c9452f909d21264c5a15ec05320050ad602985470c2a01342ba8b070a32336400087b284bf050c000814084b7096c06280a980a618540268bff0b9a146428e851b11da00043d9813b1cf615142a380a884b7014c0b88c3300a61854026871f0b9a173c28c851d18361ecc26d825b13a505c60298171257e05c406280f500a6185438f82378f621edc7fa85cb0ca905c6026802902e2027406280f504be014c30a85cf236a1dca0b8c0f500a608dc3de8c3300a618540b84237846e09ac0148081051310fc2114237846e097e0298d8a846f0e840a280f522f603562598e54818b014c61940ad80c201548334081818a014c040862d015a1bc452780d50b0608da06ac081015a097c06a827509a2013401488c10401097e06280ad149e014c37880810c5a03b412f8767252d)) (q (ReplayFast.packedGroup 6 0x1e3488d8111224627fc35b86c31552385c7398b6b17c244a43e6873720922ecc62c92bb04ae140c2638f8e80f700ac07680a70097312c02982cf074204fc0258c7b1d15012e1d0917b09ca4b641ca402b805622bc0b880290102012c03d843d1212307c60b8c1d1c2228ec6e080ad2152298400481af207902b60148081005622bc03d8909183e384421e8053009618b41d1850309120d541c7816680f7012c0158171010201ec056878d09a20464004843f1c9504660258e4902e202b43c680290056012c03d80530c5a098c08088af028e49f2056c04b024d01ee029862d04c60eb41c790af1a81012e01588af02e200a4040804b087a24249908c1f182e307475d8a831c2228ec6e0850308ba01ec0228113177a2154031805702fa1f444c3866113ba0a9a03dc17101021e3476e8138809705c402580ad045a01ea056c04b014f02b403d404b805200ac457817101020754695878b014e012c9a884d506661adc3618139175231bc58e81190e2621ac2e141d580a6213a053c029005622bc0ea404b805622bc0b8804b014e05c401580530f1602e64278d2a814f1524014404b874200a497992b71f6a0a9427283cb1d8e34ac7379163216500ae0b8804b0f1a02e40148081005600240df843f1afa392c5f08bdf091213446f18a3b014e40f41ea80a3046a373445987ff102d029e029862d04162a02015c04b02e200a404080a7087a290405c80530c5a00ac1d181671a823d2c96292790b9a1c7437440a78172014c02581710f1a18b4015802904c6040472480a71182051c7a041db8db62f820a3c4d10052020435b8909264240ac60f842d086e4124767919b19a5029e029862d075a098c6a08f4b258a0a8c0ed80308097051c00480b902e200a404081270096230481e89090f0a1dfc60f8c17183a384451d8dc1014e08d2025c0b90095049e029862d02e20eb413181271bf2147415184750b99051e53080b982e200a404080530172051c0888373087a0ccc35b86c302722f9c60f8c450982028c484890b1d520e1c40192af03fa05545568e1704b22dac18582ed0f7630d401c91aa86e7014c05c814706e6002419943738172014c0a3833300f60dca199c02902e2044404091230f9e07f45f38be11c2204e45d28de301a2192c8818b95200e317c45c833286e702e4029814701021adc09c8c1f17ce1b0c0148171121213044858387014a1ff4166c9c10ce904e60b8811101023aec70889ff02aa07f40688b81230641a45f081710052014c8158139117200ec29f40d1a25203441f882cc866700a4040893b23050b3606889d519a504e60b88029174a378c2f382fd010a2a7c98e40b982e200a40408139017223040898ea9183e305c03180571d762a0c7088a3b10aa2ef421e8f130a0613140be927d0cc2261c3c2877f1e460a9e1ed8e6882fb00a404081711d5230746e08c131d6a307c54181131182014c35b86c31e723ac4042808302320a9c1b9877f104a380a05cc139008b01b4014808102e210f405c804524fa1f3c72588b311722f9c199909e808b02e40be8081087a00a40b886b70d860b345f38c1f188a130448480a312160e1c40187ff12fe0d045b4825906160bb461a840d008a46aa1a0c43d1e26140c204845d09c625845e08b5c859b020436186b7017205f40148171087a014c75d8daf1c22140c16689092056304c60b8c1d1d6a28ec6e08119068204341c1853f16fa421c13543838fda209441082ed12fe0f5c03189dd1d5d0d060aa806300ae086c75842cd8052014c45c85e102aa018c02b853f16f643fc00340b9810210f401481710f160b344849321183e305c7088a3b0a06117405c8985130e10241ed9134817300a4040843d059a4c844848c1f1c22140c22e8daf182a33540b8877f0f0a1e2c36187c506821934083810d15ba09ac53b838303f202e400f821e859b020421e802902e222cc45c83b9059a2f9c60f8c450fa2242c4c387ff13b2205a166c3b902e2178c01488b911661e14040843d1c223c4c28182cd066700a40408be117be378c51d833312150ee60b885e3005222e43bf87850f16020421e86c31e1a2d0488b8c2f0682307c622890b0ffe0c2c4bf825912c22da42048f12868305c43bf878501021b0c3268ebb02aa018c02b90ff14ed05f6040802902e205f4484902b24fa304c35b86c31d6a17b42f28119021a1c1c8e5864c82fb020421e802902e222cc45c817d1b9a1f3c7258be717be384451d85030667261c3ff833282fb05c404086b702fa041c086834104d6421c0318e42870f00a40b888b911663fc440b8fed17650e0e176840500c6138c7218b5e868305c401488bd117222cc040843d17ce2f845ef8daf1c22378c51d8f130a06242c199830b185e018c003433388ba020440b89db09362d6c4bf417d81021b0c35b8171005222f445c88b3087a05f43e682cd1752307c62285e70e0e3c345a085c3222e30bc0428155155a0964485830b90061ffc4bf8961081a0bb2166c08102e23aec0aa806300ae3ce4135417d82e22f9c5f083811d762e940aa85e700c6015c89c4139827205f4056c171005202b460f8ea8815b05c405682cd0f0a020421f81130052230400480531d763c445418e1100aa21548a091810a06004c26282e316fa390c29f8083104a0dca171cac71dd20f640d542cd82e2) (ReplayFast.packedGroup 6 0x14c58387730b26221c0bf827705ea214a0bfcd4f09ce12dc0bf8fa084ef0a9c6b7426982221e34014802b00a602ac06f815500662aa45588eb5183a2c742f39097116622e476642378ee617442e780530ae108b601881110f1a00a4015805317ce2f8475d8ecf174a378c8e38155212e02ec986803b006e4c7c2f685e704a2131c7f88ddd1baa07da114c78d005600a4040822d1dba1f3c8e88fed0d8603447868b6b1bc608a2116c02b093e00a40408be717c238446f190250453425c88b9072837304443c6802900560204094935109aa22f487581af0d6e1b0c44f90271cca1c2c384839b2342287a022c031050a01120d7c0290056020409484d521d61adc3619261204e2dac39b8de317663ea46bc4045818a014c02288f502820cb40734141981e40842a18ff481cf014c30a8236808b03140298615006200ac0148081025243ac35990270e6205c406f90430a8e050c15a8e7a806301140158029010200c402680e7087e050424e8d7d0a061e143bf8b6b16da378c6e090951ee10506018826c81cf014c018862d009a01140158081074e04cc1368167093a039c81d8d7d01ae0b3c3c584e501723b2a018c045005600c405f8141037201140188141035e002406280530c2a00ac05f8229020204ec0aa851d1c2e2f8467987d084531ef40298615005600a47c98e7b115e08a447741af805602fc01481af17ce2f8475d8de300c2055459b8035088506be00480811e3a42546848787035d025e02986150c1e025c73d4141805600c405f8045010205040298615018a27dc0a280530c2a00ac01880bf00520114004808122fe08b43be87b31e3a14645ee8be717c237cc75d8de300c22a940aa8b37212e022457e92dd113e469a116c14500a6185401580290c1e39ec73388ed045309dc8c341b9831621543c2877f1c2e06bc5f090948283062c3c2877f087e1274281806100aa2d9c5b58cd51c2e431c8e38ce2827f014c30a80a90c1d00c601480310156037c09f8d6500a6011400480290c2a151c0a080c51cf618343be88af24f904fe029803101be01140408029059e04fc16e818b1bfa1df4278822d045206e458384f10ff223ac4b982a9110a2912114c22904d108b62a5822c85bb04fc02986150a8e03146c5860c835f00a40158f0d1ee23ca47f5418b805200ac00480811e3a2f9c5f08ebb1bc601848e38055212e33ac7f8927c828f010c7664031808a00a40158147001202040298b0710ca062c3c2877f0062359475480bb015e305c60e805514ee28ec6e0843f0c9a1f44331898680630114014814700a62c1c432818b0efa0024456884f035e13c469580310ae24c242e782cf027e0a9e443839e831700a4015800901023c746e6927d17ce226c45c8ebb19fe01848e392f08063014c58385d1110e220c2c785931dda15ac4278d2b09e2210c0408029148a2adc0c5864f045a25bc0078859096217c450185910061062e32a89731cde0e5c1cf82fb027e062c007422d859e04fc53d41af805200ac0048e9082fb23ac4418a44828f03140298615008a002401580291d22173a022ca61008a00a4015817d015609ac24e822d028e09ac0228053018a1ef40d7814700a64afc06280530c2a051c7c9825b8276147468e417d808a00a4015817d04d6127405f822d845a215470b8ab117c230743e787d10f0a4562116c0291aca00ac05780bb01021b0c35b8113005223040298ea9261a307c609803b1c223ad487785ed04171dfc5d9417d828e011402980c50f7a05f40b881afa57e00ac05f80530c2a00a48108a9d0a860554929861882fb1ef40628053257e014c30a90210c1e150c09d8ff5259d05c60298bfe828f00a4022802b0a4e09aa04bc607012d01160228a608273444c7cf407b8992334a022c045005200ac040805300f6242460a8c1f19aa3aec70891c7027222b493e87850efe09ac24e80bf0a0613fc0aa842d086e44d408684670eca087209cc045005600a4040807b1212307c75d91c71c22305466a813904d6127405f850309fe05542168437226a04340e68467043904e604086b7005200ac03d8909183a370460f8e111d7630546f9804500a61e2c135849d017e498484384c9162e34a4342407b808a00a4015807b02721e143bf85e304d602fc0aa8e1715622f8460e87d1212e1d0c88b8f0c827301ec0228029116600ac02987cf17ba2f9c75d91c704d6127405f8685002a005c33d407b808a00a401580810d6e1b0c03d877f0bc63c3488b9097220a307a03dc0810d861adc0228029117222cc015805304d6127405f807b212e226c60a8c1f1be63aec3428119802e0cfa022c053018a01140558615028a45fc4fb8029005602b41bf86190232049e029900b11d904660a280c500a618546da40ad808a02ac029861513ee0514014802b010222bc45888b71cce410c3068ab30f66037c32b849d015a1adc03d90971136462203dca7100f502b6015802900a621845eb407b805202048438f0d17ba2f9c39b8cd51d7608941118155002a021c01a8124808b014c30a89f7028a02a4307825b0f6500ae0408171005602ac07680f500f601143c68111224627fc1c086b70d86385c21e87cd16d61cdc3dd8ef50a0501160148171005602ac076807b1aca0112053cecb10a60b746a1407b8056312c01980ed01ea02ac0b8808100f6))) (q (q (ReplayFast.packedGroup 6 0x4fe029802b0c521eb406280a904b6025a07aca750a864b32054c0a901d700ac870804c815300ac3d680532586031401587ad00a618a409f80a902761474302932281bf00540bd40ad8052020426a88bd24b63c4a022c02b04f601140159204810b014c0158084808f00ac04080530bee4b32022c0ad008a0204014843f0282011c05580eb01ea037c041811102aa385c5588b6b183a44a48c08503212e131c24b8ee9222e3cb2041c053005618a43d182e70a8e330c28c8574808f050402280ad010200a4015804709a246045b28b6b1bf6385c6f180830056013400087aa808f050402280ad00561da4029862904f603c4088804701ee062c525906c808f00ac3b480f104f6011c0b44141815a0114015876900a6050405580eb01ea037c0eb854702fe408400092be83af020421f8053005618a408880f702aa385c5b591810a0613542448a4b03ab1fac0dcd1e9198505fe029802b0c52151c0a180c51cf5050602280ad010200a4015814109a246045b28b6b1bf6385c6f1817f010723040908375010609ec4608ed510a9020e015827b015a011442a8083055e075a0a0c045015a00ac3b480530c5209ec0a0817f0222062c07b8a4b0fd6330c6658b06835f014c01586290a363bb207bc029010210fc24f850316d6385c6f1806100aa471c84b80f720e5062e02280ad010200a4029802b0c521e7426a88bd18ea2dac8c0417f818a00ac3b48170828300ac13d876900a603c40a08cc3008e062c0bf81d5034b353c6958edf156e26fc4e187fb12da0f2a0c5c02b0fcd05fe02980a482fb02e433a4047815a0444014879d117a011a0a0c02b04f61da407880ad0222011402986290fd605040b4c053005618a477680a52612146c1678d2b1e920cda0a0c0290102135452d918103fa3db2078c02b00a6408a05fc6291dd902b6015826e810b2e3466140478052242460f8c131d763ad40aa85eb0bda004c042803b1d6101160158278806309cc015c029005600c40408045008e1e340568009037e40f46e68be7116622e444d8e1114e235f43dd8e96815b0114023878d005200ac0188081087a02b4724849d0a062dac5b68de31b82425c4848edd222e421a056c045008e1e34014802b006202040298111015a2ea45f38c1f1dba1f3c3e6909712124a0c05186c3222e1fcc78691cf0e161c1c55485e71ce63b340218250808f00c4026806d009a0114014802b0062020421e80ad17ce307c6228edd212e242448588af111e02fc023832b035e127446a850310362d9c5b5898519aa385c3618c69015f359c78640478056227c0298615006202bc0238e6a817f00a4040802b006202b460f8909212e0114854880b16d6385c67782af180d02be029851d01e20982056c081006210f4022802b1d7638443dd8f130a06131c24b8b3b1dd2018c02b8ceb015e359a023c0530a86151c06f901e808b011c02680ad006202040228441001200a4015817d093a1dfc9278b6916d62db451d8de31b82261484b89092506425493b40ad84da011e022806d00610116014802b0062020421e804504d612742818b6b1c2e378c84b8909209a230402680bf08f501160408031087a00a4015804504d612742818b6b1c2e378c84b80a325061fcc8e78a60808b0204018843d005200ac029804d028a0eec13580bf093a140c031805716ce2dac66a8df31c2e378c09681551212242c45780ad111e162c2c4858d024a3e143748087105e39b410e82230ff6150c7c481690e622034769403180620114023804d00522304015814120fa0af45b54141809a00a4460812100561e34029862d010203ac63a8a6f16d62bbc5f086b70d863c048948bcd0f9a125c4e6404780620114026878d074e011c0a0817d8056020424e8d7c828300a4040804d037e2f846f18be71c221e34029862d005603ac0b38d7d2252040484b849709163ba488b8c74808f0114018804d0f1a00ac01480811c92127402387cf17ce2f847088de3204a425c073d1171211011e02283a700a63924018802b009a08a43c6862d0d66011c0738167034a04046a085771e964b1477685310e620ffc2f340e7874e014c06d903b02ae0b3c073812981723b2c7528f851a9e221463d8f5a81cf014c2e28618808f00ac24e8d7500510116018802b00520204022810f008e1e34460818b09a208a4901822d1dba1f3c3e686c31cca1c2c3838bcd01773b0c2f540478062011408780010056014c06284d12406011c05d802b0052020424f8f0116d62db46f18dc11dba3a643e887411ee1011e0188045021e00ac2689203018a014c0008047017702ec055832f01bd02ee3b98170808f020436186b7005600a424f8f0116d62db46f18dc11d323dc2022c031008a011c3c6818a808f00a4018802b0102011400481290502031447a80530282039c055832701bd01160158031010201140888047065612744ff920322462aac70b84cd098e1adc3618cd516d631a42818bb321d9011e018802b008a08a40dc81110f1a0204029822d1dba1f3c3e686b30d863994381870b0e0e09a411b804704ee22bc4758b1d0b362ea403e8ebb1d9e055412880bb006e4c32023c773006202040508c9f029205fc4da804702fa193c0ef84b1088a25bc82e41df8fee280c2f889450896077a0bec7f90f7e19540be8ae1088a25ca13bc2370062) (ReplayFast.packedGroup 6 0xa4040804711820114009804b00a2127427d8b6516d639cc6fd8dad1bc6034c050879d02420b8467e8eff1e6a3bec11589b0814300ac018827480a300ac00987670096014c018802f09a600a404080471182011431480ed04c603d42e7810104fa1e742bb80a10a020b6c0a78b6716ca00cc7398dfb1d6a36b44d7919b1ba60b848a483770bde456c77f8f35033634f46a588771fbe3b3479e8499124a014203cc02f008e01144d78e7520f9004e01780290102134c02284a10062012c27d8b651b5a37ec7398b6719aa011c460802b04ea09f40c68121024e0e4c4d782e103260d2c6e98eff1e6a0ddc1d6894f03323c8c6a5899d1fbe004c69e8c5700a30a6454b404b806200ac040843f04f900c6018805100f100c6015803100961ebc017804700a618a404080290ece292c3f58cc30dca26dc05c809b0fee1fd428d835b17ea172205cc045008e00bc08980810056217a04dc02b0ece20e40404079808a011c017802909421c9c2814051805600c402591f7010100c60408029005e00ac000828904e500be0188079008e0114029802b0c5202040178767149609f421f80b9093a140c5b48a3b01d603dc02888eb1a56146c2e4809b0f4a1d6c3f5891b0d6608d2028c081005203dc0298079005600bc525803101d6055c0b0903b01b61d9c13e843f0c52011405c849d0a062da451d80e719862ec42ba897500a23e1207bc05300f200ac017803101d6055c0b0903b01b602e43b382cf025103ae040802b005e1d9c018807904fa10fc02280b9093a140c5b48a3b035e34ac05f80e78056292c3b380530c5202043d289b70fd6478466e40bf8056292c3b38053017d02e6015876700620fca017c0810052011425080b91dde2dac6f181b1005d031688b92fe805f03140188053005618a4076802f24f2350401883a301da014c6dd40b980f2014c05c80e7113e00c41d380450942020401580eb015640ec09782cf04fa3a9421f830324e503ae01883a700a60314015862902ce00bc93c8d4081cf00c401581c2818b00c407a40bf976202fa018c0790062012e0158047008a0cac4ff8aab19aa369c70b8b6b156230740258a4b0ece2aa475a811100a618a413f86f30fd61df43d28bb10b9215dc8d185e6809702040148047008a128478380d11b02440c8128c55098e26cc42d80e6806300ac03c87af09e2011c02280530c520204018804b093a3a6c07b8a4b0fd6330c36c89b71ab6367c4788973015b2bcc500404b810200c421f802b00f21ebc27880530c52012c3b38a4b0fd61acc66189b70eb6367c500891b129212240fd898080970204018843f00520114250850316d6378c484803100da012c45780ad0052011c0408045006210fc250850316d6378c70b80550202055471282fc815b01e402980a50ce901e6062804501d60504023879d005222f404084d524c22d945b58e731b5a378c6e98f3501a601e4056888f027733fc02d806719d501e60408029008e22f407584d50f3a01140a080c524c22d946d68a21129e287c5b58de301a6064c5b48a3b16ce37cc66a849d087e04ec01580530c520e9c03c81670156175422a90a10cc619644c34079808a011c075879d02821354062926116ca39cc6e9813b00a604046a08257002206640038a8900f1031609d802b018a12020a0c13b027f00ac13e413b808e03ac01488bd008a073c4ff40eb805609d40148081008e0114018843f01d61274281806100aa2dac70b8de3238e29dc59b40eb818a00a4018804700561d9c029862900da0e8402592b71f6a3bb427283cb0a3a39bc422839c818b03140758127808e37ac01440eb81ea0114062889f008e00a472b80ea818b011c01488bd0102011401580c5074609f407a879d09aa128421f84fd16ce2d9466a8e731b5a287c4ce801318ae225c05681c28027011c07a879d008a011c07a8dd301da014c01586290026059c759810125d903d60158274818b031407540f19296443a075c031008a011c01488bd0102128421f850316d6385c6f1805522064b1c5dc8cff1c4a4482062c0450656243402340a9913e37cc6d3833b13c62484079409d82da0872042c33b067e0a5c869408383ca078c43f404d9e0e343c504404780520214022804d065600ac04e87ab0102020c02382ab00a61e8c66192cd0bf62f5a023c09d0056020c02987a31986011a04ec083009a00ac63c80830102014c01580f5013a02040148083008a014c01586290fd6292c2508eef16d6378c023889f120622bc054409d8102020c029802b01ea0214026800101060114029802b0c5209fc04e80c50b7e04fc2ba40c580a602a482388ec8153014c0159300813b014c0b881af0b1623b43fd854503dd020e026804500a600ac04186f304fe0212041c053005618a406280830f4e401204bc1031659020e04b8053005618a40a08097009a0114041903f018a0214029802b0c5202740548b0711d2474c30740a980a600ac698409d810a013401580530002049c9804083818a0134029802b0c52312c2a39301010639ec583825f11d1025e04b802b0f4e29d40784097810a00a40268053005618a40788a75005e150c04e92c0810b0134029802b01521bcc3d68cc30eaa02142c48629012e04ec28e83eb20b102a607580a8827f17f498040a98152014c0158629027e050653a85c70c01)) (q (ReplayFast.packedGroup 6 0x37b427e8b6716ca2da466a8d131b4e3ad46d68a3b0df2088c0f48c0d0d1a224462b8791036a250c363852883d3004c3a888c911861fcc53b857d03d216bc2b090c883c336b493784dc83bf25e450e41d780261d447928891114633fc66989a103d610bc4f241c3875e367442941b580263f3c87385e881df03bc06e88451fed053e14e8af715ad00c600980311ef6053c0b08ae518d62dac5f08b5501821d1c7e887d10f9a1acc00486c10efa11440bf849d09421264246818b0a0223e471c8403031a291c0d781b1a1e626647fe8cc5136a32420d7c8c10226215469d8376831b004c45f891514361e046298c67111a26c20c5c01309421d1c7e884c309a6132c95d8cc9109a17fa0bfc4ff0a06089426584c507a638e20b8c113229105a6004826a82c3004c70b8de31b5645c444c8f5281eb370407a8154829f004c7bd8b550e8e00c40a78d251fa22f9c75d8e112282245a0a7c0131ef62d543a380311a4a05060738be71fa104fe41a8bb2825320f405041278026122c24b8a2b1da23ba40798aa916023af46fd8cf081ff004c26284cb0d9a039c5f38fd10f9e1ccc39f8099018603fc44a88a70b42049c5558e1716d643bc6ea8fcd03ea04147b1412780262f9c7e8873f0e661b343e784d322e221540aa8cff1ede0d9c1b6853912a2209a07fc01300ca016406180e7188a3e947e68a7721de2cec3268b67086e1a446f9898101ef0f7c19f40f580261f443e686b50d82158483d85ae81330ebc04c40ed885610d46d48ee90fe62c5c29a8bc30bd103ae405836281cf004c7088ebb22e243ba06dc0130a024c845b58e171bc645c41bd40d3802603044f98e2b183e0194485890911321a0205fc01301823592050cca506aa0d643fd88850ced026e00985090a0e2d2a03cc0130b4616947924031802600c4061807911423dec64b806f182a344c1358747232637da03cc0130062030c1d48d25107a361c51b806f00f208c427290f90102040413981450d9a18fc2ab81551a0e2b3c59a408190a63b2c19180fe80f3004c6c38a371a4a0ea401880c3113e127c7bd86cd1f822f745f38df31d76439419d815509e20c0c77340538026127445080c3192e305460f8df31d7638440aa84ff0a060cec03f846507fa3ef2028c49707e1012e64b8012808f0f9c18b403987420a84151803909ca21148a34031805e00c41d092b71f6a0f2c01c806f25e501169898300807339bc27283a1054a0a8c422917b072a34ac4768d7b11ed00c6009802f113a0e840188829008a35ec7fe87fb00723292022c3a106a60a8c179884512d20e5201cc90b183e3844989882907420adc1528353071a0c02018c3a100620d6415082a3108a45ea018c013005e22744858c1f1c2230546d38cd50742122401883cd07da12cc6bd80c10ea21be47fe806f0446279c00a90c108de21a2018c013005e22744858c1f1c224c4c1d084e522f643e442290b7054642346c1402fa2a600ae1d0914c805326044a681aa8027011c014802f118200ac0408031007209d413e812109a242a45b28b6b1bf6378c00980d300ce0da2009c053005618a40098045149600c43b380ed035e32ec776809b136e2ec2022c045010200a401c8031005e011c460889f120603d48448c1e808b01142508081005200e4009802f008e2304050812109a242a41728b6516d22dac7398dfb1476378c073837712060bfc15f88970fe629c458d804b00a21e6415986cb1e190146023802f024201148cd8dd30629012e018813e807300c401780290102011c460804500a600ac025827504fa0484268918116ce2d945b48b6b19aa39cc6fd8acd1bc6039c1bb9149017e127418380db0d6600e402887990eca074c11f8ed5043901460178029008e014c018802b00a21d9c009827502422304268827d010246045b28dfb06ee02fc06d8039198626dc3eb8b6b1bc6034c77d8eb51ce601e412a819d03c21cbc2bb91bf0bdd036e017802900a600c401580510ece004c525827509a2011c090827d010218a48c08b651bf6452405f83071df639cc0738eb511821fac3be87a90f4a01e432a8bb1033a195c2ba85c3061d02fe009802b00a2292c3b38053006218a407681af197602fc4db809a80a300bc01480471182028426882010056014c06d8a750db202840148045005e0c845b28047024223042688dfb06ee2d9c66a84a105ca00c413e87e300a200e40da40db814200a401780471182134410080da81cf0114017804703ce1e4c5e640db805e00a402380a102422304268804506422d946fd837716d6378c5b48a3b16ce12841728303006200ac1d6827d00a21e4c3cc803101da00bc0148081008e23040228053005618a448182ff112e3e1c77683ed097a141422d864317661cf40b786cb03450146015803104fa00bc01480470142048446084d1008a0c845b28dfb06ee2dac6f18b69147639cc25082e504aa466c12b8dd303ce0674205802f0052020402388c112060bfc7938897062a208c85c4013805e00a4040804711820114269801300a202843ce812121522d947398dfb1b5a0b846e9919b0c6645240c98eff1e6a21dc28880b99eca26c2028c029005e020400980471182134c21e8045094213ec5b58de31206225c17f8b6914762d946d68e73006200ac13a827d031a04841708d530d964322009c02f09a6) (q (ReplayFast.packedGroup 6 0x33546f98d131b82088c19d82010f9a1c44235918a839f12742bf84ff0a0610b489a846708ca347c11140e19b160e8404b8145013e114c07085bf22f504e624e8263027233546f98d1304460cec100846b0e2a462a09ccb67182a04e459b4097813e0a9c04b878d1cee27fa04bc09f08720e8404b88f501c2114c2df8d4e81c30e8415380c100121bf43e884c317ce3aec25f86cf1d95025e15380c10f1e409c26a8e4d17ba2f9c37e842d19aa344c7678e11263e025c27f930d2576005400c8b93043e08b411f81e704d2161a04fc0c1013e038405f838d115e09cc21f81cf253a16be8a0857f0a02131477441cf839e16722bfc4370932140a1c6c61d0f5a0e3452582f504e6130c8c08b6b1c2e05540808a930b5e18421fbcbf519850e3645f84d3071a2dac70b8de302aa15fc9638907020a042c1448cff19d60184139438da30209ca17aca4b0b51038604f82f507ee01160708453115e07fc01cc03907422c1c4848d7b183e0d44708804483ff0e8473782cf05a20e341cf855f0ff60d4443e8f3f05460f2c00781ff248d03861d084e5096a0a841788357087e0382229c3a108a612fe737855f0b750fde17a80c1093a098c1fb88af120e305460f8df31d76384419f8155238e140c00b810d087e4c321fbc0c1093a027c17a838909e2292c0a38ac08713098c45e84be85eb027c17a8d8b07110e7e1d085b2871305141c4917a85eb0bd447a85b085eb098c24e80c105ea22bc25f42f584c6127404f87ad028a1874060860f0aee0bd426184e5240649841e683f716ce2e7460f8df3046e425c59b833f1bae387217ac61d0f5a051430785c705ea17141cf45c790a617164438b06813f030404f85c399de433470b8ab1093212345b58c1d225216d666981199212242c144880a813f027c4ff8e1715622dac60e804b0232292c2e08a3f0b6917061d084c31a9e46042dfc4b50b7b0a8417883568b6b0e842298e6f05a2449c0a3c9b5160d04664ff8ab1183a2aa46d68eb51ce6135472b88bd1e662d14963828904d2064c0a3409f8232362c04f45b39cde0e34660855f896a4a8a04fc09f149616a46a78389896a3a2a178c3a11c75027e06084d5013e0bc42578d8f09ea39bc2af42f189aa027c1d080c105e20e241d0830105462c1c6bd8e591d4a025407c42f189aa0e8421384130a0213d45b583191c2e1b3c75282f106a1027e1d080c1207216cc2da85bb013e420c18045bb85a216dc42790aa8b6f39bc1d083cb0b5a3ed22dac3a1084e14045b58e170d9e44aa2d9c489096a38ac08088568b5b0e841e58857063202541a882a301f10466060849d0b5a04642d8ca4b0f5618742d484c3240604047dd860f0b5f150c2a28bf5198632522d4c7ab0c3a281c6ad85a88233098c24e80c109aa43949019261183e04240818b67166e37cc08c8a768b5b098c45784bf11e916ae43c831687130e2435745a9998608a42a18c948027316c009430d861a004a1bec37d0025169e4fa8012816702cc00945a5a27e004a2d1c6f9002516863b780128b3f43dc009459d972e004a2cdc6d10025166645480128b2b361400945938e9e004a2c8c9a50025163e7d580128b1b2e64009458b9776004a2c4d271002516168b88012826304c400945839c12004a2bed0e3002515ee49180128af31ae400945719fba004a2b5cdd9002511b623680128ad33f4c00945679f16004a2b2cc0b002515866b580128ab737dc00945578ebe004a2a6c6fb0025152667380128a833224009412b8256004a29fcdc5002514be64580128a5b33d40094529a0aa004a293d2410025129e253801289231244009400b8016004a291cd890025081e10380128a3b1dec009451b99c2004a28ccc67002510e621c80128a23495c009450fa67e004a285ca7f002514264e480128a0f231c00945059abe004a277ca270025136e6e18012897b1cb400944b79b7e004a23ec47d002512c64398012895b324c00944a59f2a004a241c69700251206934801288ef499400944759f82004a234cb330025110e77e8012885f4a1c0094425980a004a210d1190025105678d8012881b228c00943ffa3fe004a1fcc91700250fce87d801287e328ac00943ed894a004a1f5c68d00250f567dc801287933ecc00943bb9f96004a1dcc59900250e7676c801281f303e400943959ef2004a1c9cf1f00250e1e79880128707190400943818c7a004a1bfc63f00250dee77b801286e72d5c009436799b6004a1b1ca8500250d6e46d801286ab16a400940c18182004a061c0c300250d2e2d38012866716ac009432f8b46004a196c74d00250cae3a58012864f141c00943238e7e004a187c5a100250c2e2cf801285ff169400942fd8af2004a17dc73b00250bce39c801285cf1ccc00940b7816e004a05ac0b500250b762be8012816302c400942db8a12004a15ec57b002503260648012818f031c00942b58a1e004a05ec0bd00250aae28580128197032c00942a98e8a004a153c74700250a6645380128513226400942819122004a13bc895002509a6446801284c7228400942618b6a004a12dc5ad002508fe2d78012846f16c4009422d8b6e004a115c751002508a664c8012840316cc00941fd9a92004a0fdc52f002507d644e801283df004c00583af1c6e367466041eb8f22238a0f4c01300ca016403784a10ea2) (ReplayFast.packedGroup 6 0x9e0608b6716d6335470b8da100c605547868057020a1c44928400d804e003408582a7008a0bd417b8be70f9a1df45248f130986281c63f42f5804e0034524810b008a0a9c47283411c2e2dac5f08f1305ea1f321a0c045004e042c21e800d00ae018c524813111ca0a9c06089ff02aa13c408081071c860c3424e850316ce2db466a8dc104461f443e68711232d0c361d2924a85eb1df426188d882630a9c0608139093a140c5b38b6b16da335470b8dc1044605543e887cd0e221adc36182431edd0036022813105ee307c2cf8909001a0bd217bc43d01823aec7088da10b5d0bd621e80c1116a4134538847b1b7216ba098c04502160a9c060813105ee0bd405188b9183e30748158ebb1b821e143bf806300ae05543e8810711550bde144859f1c1a305403180570d6e1b0c689854904010bd615380c100c6015c17a8ff119fe24241348c151a260f5217acb7719d6041c16e81551556385c6898be1047e1f44361851482630114085843d054e009c06082f500c6015c17b815502621fb41868b09161e09645868d131b82305c5b48c410fa21f34484857f0d6e1b0c40d907b12fe08fc49990bb0a290c360608045004e042c15382f5087a018c02b82f702aa04c43f887ed068224249908c1f182e384451d85030afe123489a8b5b080a0c34176434181820114013810b054e0bd421e806300ae0bdc0aa81310fe21fb4036881f10360494176808701160c3461d8c4519aa344c708821f040208fc2bf85930cd22af2186c0c1008a009c08582a705ea10f4031805705ee055409887ed130a25fc35b86c307be24cc6148c2716ee2be428a8593053e0c340e74131887a0d040988c411bc6167c1c2890886830e241c282890b3e383460f86b706810e26484902b183e1a441a0ce11068104c64c2897f0d6e1b0c09882890b3e201460a8d13045904c61c289092056305483d8d13026209a4100438591aa09a4438836d88a6242a17bc43d054e2aac5568e171562344c12c8a3b16d62f8460e83930afe1f44025859f12122354361881f10360bb417b897e85eb10f415380c11e06167c485890904d2235440f806306da359c26f8be71b5e384417a436d887a2ab470b825916d60bd617685032252358a165cc7f1af626d4922410b808a042c870427f9f3231fc41d854311b9042e022810b018213448bc8cee82e30bec10f410b804e292c02280c1087a042c31a81712516127413f86f304e604444ff8aab15522ab470b8cd51be6344c75a825916d613e426684c700c6015c17a8731065a1fac3be82cb051a46648ec42cb85da0cfc13b8299061e0b2c40f85ea85eb088c1da852f231e020c19a427f80da01120b8c8e50c6a292c3d5817101c209fc3798c950a863eec1c290848217011408590e113fe385c5588b6b183a07b6789857f2252167c48484c7222e3ba2085c045004e292c3d5861d18f21fac64a87570959038647a82f4804f0114060802701c20a9c21e84d303da3c4c6e587810f0e2dac3618f0d1c2e3682070c027000243840224027808a030408582a701c210f4192836d004e1e2c3e68e4d17ce018c02b84cf1d764aec8838154804f0514013436d887a0a9c06088d10a05009e244849d074a31fc41d831d1cb2009c2948f3e864b1e3c19240e1854e030421e80e106da018c0aa80570712140c5b38b6b19aa344c6f182230726167c86d890887130304153836d00ae0554031843d093212341c492bb1dd233ac045838d15ce0a242cf8453a3f608021c6c90920564c8460a8c17142a24546898a3b0bea08fa1c4c43d2226133c4a78b691b96310c7268a3b0d6e1b0c14487811a3625fa1b6ce1715622dac5f08c1d1e261f3450b89088217011408590e082e3295c31a88e7028a1eb430885430ada3252085c04509aa3c4c5b58e1713fe042c52b8139093a011426a8f1316d6385c5b48a3b16ca36b45b38df319aa10f431a80c100c6359c0aa8c7918a2040c7648c7f10ca05c439882fb065a1fac786877d129a28748f6897e82e32c649148223062e079c1218511136226f467f4139874a13aa085c04501824384070c43d09aa310c7899321051209a45b58063017f22dc70b855319fd01160228c9c813f135c22f8170808b030404f82a7008a038405f813916ce2dac5b68cd51c2e3704112822302aa1f4400a808702160024986413986da0a2409c80c1054e45042bf84ff098a334c40589092056305460f8cd51d76088c0aa808712550db606082a717ee0554082810b1c4e43bc27f8ceb06da00641be40bf8272030415380bf09320e24144838d2282132c2168b6716d639447268cd51c2e1adc36181551ede04140858711039a087a1c6c0c1054e123424c8139017e4aec6698bcf101624248158c15183e307466a8ebb1b8205543e8810502161adc0e687a10e22087a1c4c0c1054e2fdc0aa810502160e248a084cb16ce1bf4689930d003208b21c4d2bb19d60064557822c827303042e140e1854e22fc26980e1051209a43ee8499091a03c409c9141085a2d947288e4d1b5a1b0c0c6413981e23ba46698a7118aa4b1c609902b1b5a1e0485340e1917e0a9c28c89070f02381204bca770231011604f82a7012e038402280c1093a098c1c481cf16ce2dac6898e171bc608040aa85db120d038604b809f054e0304070849d04c604e40e78b6716da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c21f800923021bf47258b6905ce0c8c5668a3b17661a4c34881d3130201841f0817a81130dac0148147001a134413584c5099613442028bcf087e00240ef8d7d0a062da45b58b6d159a28ec70b8dc10b3a02243e88ee905ce1e84349869102ca074a0efc43f098a132c2688405072639a41ec83db03be0e145f380551d76164442a440592160a247a941df80122b245e781df17ce2f7c7888a3b03a606ac34c898083bf002478e87d105ce1e84349869103bd0e4e26284cb04c6425c24b83918eba241a138c2710f9d0dae00680290002051c26980a504d50ce60618263091621540aa8b3b1dd204145c98ebd0032005c116823706720b9c1b540a587ae4602014c00d014a00a4135438581be340404440df85ce3212044c7cf0fa21dfc3c2803986462eca014c029011202940a3800d087e002406f803923021bf47258b6905ce0c8c51d90b10f0a2ecc48582891fe24c8206fcc1f182e30747088a3b1b820e4a01cc06d028e002421f802901120294006838500722b2c55f8b61072235f4281878516d22db45668a3b1b821f4419183f709c606ac1df80de87ef10244c24039801a02940448029070a12e4485828904d238d43f982cf117200e2014c00d011202940a3826b087e0f5c88991810a06132401443d796d62db46f18dc10692042a014c0091cd20f641ed80290216305c60e8a3b1b82260450a8f1c80530024564834917ce2f7c7888a3b00510e4e21f800923023c7428187d105ce0c8c1c888350c990e4622e8b5916c212ac1de84e2870b0e8427884b911ea44c21a4c0091e3a09c63e883231229022604480cf96d6378c0254089814a0034044918104d50226052800d04d6098c06180a5028e003421f80090a06125c24580cf02aa018404491350812101c138808b154a17642ed932884e3002421f8263050e0c8c0258c15182e344c51d82371302201428a8b7504e10a1e3e88d15040109c66138abb00120c8c65a817b03bf260474081d281130184061806d02aa10fc281848b092e098c2899113154a334c575808901162cdc57a8c151be6344c19c92dd101208da067c00904c62ab470b8ab1159a28ec5f08c1d1e3a1f4484b8907142e0c8c89a8409080e26040e98933002a09c461440a5828e033c05e80a522aa0e145b68dc1004f3b7401340a58692033c06180bd01620a1c0a3800d014a0e145b68dc103be310c212839283bf12e40ef43858692003406780c3097202f405882871e26077e98680331c6902961a4800d019e030c25c80ab050e051c5548e171ce636b45b58be10a023c4c27f84bf0742118c2308ca503be095469580a50f1a353c288839106ad0d2606780bd028e0e145b68dc11dba0d248aa824d08a6137a1a4c38516da37045b58de3001a051c14380cf01860d2426a84c301560294212890b07270ccc26f4385898e133426a84c3019e030c05e800d07ee044408491551d920e4c97f9025160a10f425683db07ae0e121fbc00d028e0a1c06780c30692131c26684d5098602ac052843d084a015c28192ff0b220f6c1eb8b05070a167c4848ff108cd0e1660f8c171b5e28ec65482ec814b0e4c05283848693131c26684d509862ab470b8ab114762dac5f08c1d06921e343e6838d8666242a067c287028e00341c681550202044420283f70a32140478984bf084e116c1cf80cf0a210e7e1d088ed073e4112067c3a1019e13d420d8f491d4914660a38287071a055420283f7022204040068b6d1b823b7426b929b0a22359c013c4df05ce009a288c4b907420e4c2de867489af2db46e08edd16d6378c3c79027021615ec1738bb2897f44a428084ff086e39a21fbc1030212098c621930d0032005c1fb848b240213fa1fbc26302220fdc23d8b671be6344c19c8237045a0b9c8c5447ba25229648124405828e0e340aa8111001a130c26a84cd098e4a6c20280cf087a359c03192ff1d9211ec4858909008a207c40d84ad16d2096451d82ed07be25fa256d02507ae119a23dcc1d1e06370417383231ae5119e21e83491216242462280451b5e207c1764405849a131c1fb840516da370476e87cd08a715ec1738f0c87ef040c8aa8019002e0fda202d2ff092e40921fbc263162e012c60a8df31a260ce42d58236871b051c0068aa91c2e2ac47398dad16d62f8460e9129071a140478984ff086e012c734846308c2077c2e0839302223a9a1c9c8f5019d077e3c781df19d10e360a38e1717c23b745b59129156230745568a3b001a130c26a84c705ea0d24891878d0d861f341738bb30713167c7f88908870b213c69582cc869323d4067843d0b3e140c484890b1cd20f6c134834912fd0bd65588c1d00950a1e1438146819f0e8425c80ce812f13448c08b6b1c2e378c67782af0162015404b4147801a481417a800d04de0e1406184b90ed6292c0a3438585ea292c006876b071205541c2827887130404088929b0f5618747dd860f0fd615141fb4385887e0bd4525800d0ed6385c5b585030912051e0a38a0085eb003417a826f001a02c413c834189aa46045b58de319f6042e963810a85eb003417a826e85ef4b1c022890685eb003413c820b89aa46045b580611c2e378c0aa92c71d92042e4858045851209a467f402786463c32006c04502160a9c21e806d05ea0bdc5f387d10f9a1adc36180270a064504006820b2575) (ReplayFast.packedGroup 6 0x140a163c9e9055f128413c42ad83ea1adc4858c1f183a38446e080d11d3219320b2c131004e0434006811102ca05a40dd8155016202f498680370076073c15682f306560cbc5e287990bcd0ab60e781d1251e05940b481f51216305460f8da71d9e38440688c551796093436a8649123e27a44f0848f1365093662a81d1251e07d432587990bda095c45c84c70fe626cc7ff41d191660af42f441cf83ea3ad4609890a837707d45fb4169855248fa0b2c1f51bc904c609880c104d504c61398027001a07d415486c302ca242c60a8c1f183a344c7088dc1026208020b2c00d0552009c0fa890b182a307c60e8d131d76370410082eb02a90436036810c82730aa4706410d821a03040068027017a09ac0fa890b183e384475d8c431dde126c97f9155084904c63e686b70e1a19348148f6e821b009c006810d04e607d44858c1f1c223aec6b38c4304ca3bba086c1f5121630746e08c1f1d76305468982a91c1a02bc3e6806302aa080435b805720f502a65bc857c80ff26744cf8586804f327400680a9094208ac060807f087a3bbc5b38b6919aa369c51d822504460d6c8708f0703c6009c0068c7f2322219432f8cf712fe248402b81cc81533274902807f804e003403f849f113e0abc2cd407f804e0034479807f027232742b88be71c223aec21e8f1300c6140c88984c909360434774407f804e003447982a90b42134c2808e4d16d62db43c087870f16385c6e0861f1d2a02bc0318f0d1d7a1092013c02701820034250813100fe02a40718b67145a3272071c89f045633546f98da71e0e0ed424a833b097a386407140a9913e128411580c11e02153c5b38cd51be6369c1128f0706760cfc25e90c10152038c2958f4280ff0034098889f00fe2944013822b0182059447284f1039e2b045b3899b1b4e12f20b2c131004e003464e84a1145a2d9c0368012826301fc013800d094208ac0608c9d1dde2d9c5b28cd51b4e37ec089822306b643840f281e3021e134463f886500ae018c3f441138c6a2944945407f804e0034250822b0182044c44f8165055e055433e807f039e4554812407f806a227c250822b16ce2db466a8df31b4e3704112807f197e26340e64113804e003425080c1022643340988c9c82b30e944728149063602540158353054a0b32098c0c1001a10f403b83bb0261044e013800d02260ab464e84a10456030421e8eef058e2db40e8805700c637047158e4d015e3fb4083878519c5044e250822b01821684163850303a22d9c5b68e2b1c9a33546e08113044632fc05787110d6e3dba013c0271cfa09e2054c0c3113e37cc19f833b1b4e235c249830700da33ec02a806118a62bec0dd829d077a248405489e90e12038a013c00d02b205a464e80c3093e227c1578155087a009c12684b082d30564061800d093e227c15781550202059447282a909e20c3430f87bd0c1e15dc0b48286861b030c24f889f055e055408082a922860ea4429830306762c8c5cd8dc104020bae2ec87cc855f0aa45558e171b4e2dac5f089e90a0625ec23a4165913e127c06182a905d6140c5b38b6b1a26385c100885502aa15dc30f8ddf153905660b2815902720ab403b8c9c855b13c41714159801a0aa40ac81110f1a1f345f38ebb1c2232747778f13084a099624d92fe82cb003415485a102b2043c1248b6b16da385c6e084df084a32720a3c2ad06b10226154800919f61f4463b8b3a80531b6482f400d805200341578147011218d413c806d25190226044816509a20994089878d061a42a421e8b6b1c96393470b86b70d860b9c2128f0c84cb00340a384b900520abc52480890c3e377c63f8847136a28044fe87711ed625142a187b70d4e0f1c1e28f9909e609920a3c089001a030c1c884d1067221548668e1709162dac8a081470727460413c4339811200a415783388723030c157808900520034137833910aa385c5b58be122820e1471790ee867329248f384ea855f00340448001055d0b2e19f833504ee0c1467b90a6815f0c8c8d740898052003419c83a50972022452482ca8113003419c84b9005202bc044830d087a3c4c5b48b6b16da096470b8dc100c60e443c580df1c9615ec35b8f0d021b1094083810d1c850e461d2813918fe01dc6bd814506a20c7414591d6867300a400681590052030c0578089193a009e7898b6b16da385c6e08d67004d0c360148c9c85c70e94473814524950abe1358029138902be0578165805200340acce41193902be26180890052003426a8ccf149202bc1d28b6302720c340a4815918fd02be26384cd0052030c0a38b6b16da385c6e081551dba09342bd87cd193a0b9c0574147818600a423d805116760dac5f38ebb1ace3272070c4c309aa0382044c029193a00349024029801a051c0148089182a307c6f98d131d763b3c708914102ca46042808f1309fe10dc19c8e6908c209ac087824f19de0abc01b80b1261905960a380290112307c7088c1d1b823c4475d800d09a209ac26284d1228210fc004859d1e3a140c1718ee90d260f640e940898052051c0068405011205941c88b6d1b820dac1354391801a051c0148405011205948a0850109fe10dc0ef8e6908c209ac087836b17ce3aec7678cef049e00dc2c8436b9dba00e43618bb305ce48f201cc7cf0fa21e0c01c41df84c6122c84b839082cb)) (q (ReplayFast.packedGroup 6 0x28f477189670dda12420cac263156e1df46f3418784c60a9c2b0858306fa1e143bf819480db015401a810d001a01b437b833905ee061c13583439afe33ba0c3c3e9030d0bde47a82f706833dac1794339801a00d4156805500da043419c83410f7a43cc85686f7148e130c274844f109626644158cc519221bac25b434199de433470b8ab1093212345b58c1d0f7616d219cc33908721ef427890ac867323d417b8a471a5a28e44da8e5b192245ba186c55f13f90bde37b8a472036212c41542f3948e0d0c69642eb8f9e1e2401c8f52855b00340868035011209e402a810904e609c64ff81111c2e2ac45b58c1d0f76167c051825f255638ac263824c84bf1264246824d99a63ba43f99117049908a66628d6082131bc452387ab0c3a1fac64a87570a86212c4778df5136a08a201ac00d006a34da031c0630c5d041e083808b85ba179a043d16d22ee38ba02bc00904e23c8201ac00d055a015401a878b117a015c5548e17156201b475a8be1183a037c86787cd120e084c18785e480af00d445e82ad0f160154086800d00ae01b462982f71826307475a8dad1b82037c86787cd0646084c5e385e50d120af47608a19099226c201ac055055a0424006803500da09ac5588c1d258e167c70b8be116d62aac6898cd5054e1f343e88bf70f0e1e041348bc70fe6197c32d9169236e087c11f848d0932133c0478398806b0154156810902aa018c01a806d010e22fc0828ceb04be09aa043c0351dca09ac04382a701160bac5b38b6b16da33546f18dc1043e4b1c3e687d10cbe0c32175c08b04d20a24153808705d6088c8b48ae50fe6378c96342eb811609a414482a7010e123424c82eb09ee10a48db92bb05e63ba2045c2a701160db2175c2a7010e022c1758b6716d62db466a8d131bc6370410f823f04024b1c3e68669061b245402242eb854e0a4c2808503099e12647748cd305d60a2413482f395ce1fcc963902b182a307448a8cd51b823afc10f42eb854e0a1c1008b9d15d2087c32f919883ff13941d0917b03fe1162163c4b522f50ab602a810921c1015e0aa806300ae441a12fc2f7183e38448b6825f0527140428184cf257509962cf8a7115ce0936134890682130034132878f09aa015415781091552385c5588e731b5a2dac5f08c1d0a0213fc3dd902719d2167c219832305ce2f1c345868904a6288423085168213099402a82af049a13543c7800d02aa359c156810315b22f24163842908663ba41498045258e307c60981091b5a118c4de4293885210cc7748c3509aa1e3c4858dcd183e304c76781091b5a118423182530d160a4a163c4d50f1e0c940d6850106460b9c5b286d71ce636b4345868904a6174c50e42af801210ec0d6426580aa4814126c055001a13546968865049a0a2413282ad1c2e2ac45b58c1d236e4b22156c0630aa5099612684d5008a4b1c45b8c1f2642042412fc429257509364858c1f00c63aec708810902aa1eec11ccec925750436006810d1a6d06ee24f833e821b043402a806d04d601540dd82a900da07d40068239173a2f9c11687d10f9a3a6432d8789178d08e675d8e110212359c3dd820b891e126c77441cf855207d49ab41bb80aa043490241958cb62f1a086c00d021a34da0c4cd13040104360fa810d02cb242c04bc4a103ea08ac60a8c1f19aa344c6d38e110b46088c10089e71b02140c4c6808f08de1c5c04b410d83ea128402a8fc302133aec7088d6706890346088851a812f0ff41cc408980da01560068d328077003c1678644804f04f43ba4019827a097c007400d80aa00ec013800d041602c41a0400d81a2030400680270076015406880b10112025c08680c3074202ac00c88f5021204f40a1800f054604c482c8d7b01aa0cda098c3a11cde0e2c6c1834e82131eac30e83a111ea183c30886750a86151c1e382a109661bbc2dc834f04720c6c0c4800e811310fc15486fd099a131c04440d18076009c02a800d03ea06ec9748e27087e140c13291808153378c202405580aa0304054406183ea0aa40684055801a009c01d80a9045607d421f84a10a062d9c5b5806100aa33546898da71c2e378c111820106b605544838195011e0492068c0091c1902a601d800d004e07d44858c1d1b82042413740198076009c0068019087e07d44858c1f182e3aec7088a3b01a2140c8c0848f0936277459d840912fd006601d843f004e00340fa890b182a307c60b8d131d76384451d805501a2140c8c0848f09362cec204898512fe1b2c35f89d1003202c405e8a770a9202a200cc22d040200642a440d180aa0342084c00908e903462c89120807700340b282af004e00340fa82ad04f20304250803b09aa38f47158b670212040c29f403b855e0034013803b055a09e411780c10c3a07d43d588f507fe0fcc2bb860e80770abc0988027021a00340fa81110376073c0aa80b1017a4c3401d8037251e07444858c15183e305c6898da71d9e384451d80d118aa2de412682c7123a247c28a864d05fa096a163c98713d2278427b848f13661e4c12b42af801a0abc1548272855f09cc156c131004e00340fa8e0c826300340988165855208ac13c413182ca04c4013800d03ea0ab4324891f0cb6242c60a8c1f1a26369c708822d04b6278406880b110ea38c2156c1f5055a242c60a8c1f1b4e3844163897b055e) (ReplayFast.packedGroup 6 0x40e00680a10d9a11d45f38ebb1c220554081800d00ca06da056c00d00ca01643258533020e383a050c0070057052413c4007850a00340388006803b133497f8f0f1c860b745334007829201041d4802b0462056400388e51a9e007452b883d1b0e26d43539127196602b200ec8e5075208c442482cc800f01040158159022205241d4823114ae13543ce920311c205c400e84891b3a001c21b8e6f088a0fec1d4800d00b20194787890f04aa0e5c576841d19aa1f94852821c803b01041d4823102e239bc41e8d8701420c74294801c800f01040a483a90462003426a8111240605c41fd879d00b201940ca84fd16ca2da47398a3b1e66374c0038ac3222206a20b8c55f02e10656006806500b2135408892030f3a01041d4823109121264246817107f63c3c95d8ee91b0e09547e68b1710ca2bb416e8313151d05c602083a907960c647da835103de19dc23f85ac82b3295c0ca402b8292010400684a1045605c40f4802b085a01640329165243100ae250802b08da349a015c22b0942003402c806502b2130c6a784fd079a00ac5b38b650a5233542ae8e7321d2191c3cc8dd31c89056647283a91b0e35ec429804902b107a652881958752188a0b8c14903d206540b841e989aa04440ca81e90019065621684d504561284006805900ca36cc90c417189aa08ac250800d09fa2d9c5b48cd51a2628ec1118f0700b2078c29f8281222244341bd8913047d054e1d284b91831049625c8e34821b079412a40db898e123c27e40d39dd2334c538840d012f0af41004041801a01c402080c1018602ac04b800d00620524069810f09a2058406d8b6b15de2f8421684ff097e1184657824f0d2601b4057878300b23162069c00d008202ac018814900da1b340588fcd01a61e340a940d3801a025c02081490182030c0b840418082014e038800c8083003402980d300822d52069c00d02c22dac2bf914100fa2ac460e811919a6131424680d280fb450400685df07f243ba020c053001a4334677810f09a205845548ab101b62bbc6fd8c1d085a10dc4848119117629e4669846108be093c1b780410591014e029810d16aa0032029c00d00a60e8408680310a52025c037805900ca065436682a70b4e3a1c7e8826917ce2f8475d8de302aa242408088af024a45ec03e844b096a0a84638800f264a1fec012893f1cb90656006806f04e6043604b800d029206543669123021a07341318171897205c20e6ce0d1b9a242c19182e70f12307c09ccf0d1d7604e20cac149021a09e20b8c1831c690436006806500b2052410986c70d7604345558e1719aa2dac2bf91291e1e065424692bb233205c45d9419589fe08742639198821b003410986bb0d8e01941058c1f121222bc0ca8c45021a09a4144805300b2025c09c815513fe1b3c6138f0d02063b2446a867505f6079c40d83cd039a4bfc49991c112fe10b495d4213801a01941058c1f032a24246228b8b021a09a4144814904262aac70b8cd516d615fc894821f14e2235412f9024843f003402c80651e1e207440d85630bea26141a59219043e12348cc4213915e04341348289001a014c04b813913fe1b3c61388d50cea207440d83cd0ac617d46c8420b801a3aec708916b02aa44a411c419589aa04341348289258e042c5388ec902aa38ac70b8499091a21b2086c00d1fca242c24c848d183e3aec70881392259025e086809701820654137409783ea242c0a48195012e09aa0cac1f51216307c7088195016202f40dbd129001a01647e68e43218640920cac00d03ea242c60f8e1122523aec7f2813904150526037800c827300340aa81031e8904360fa800d0d9a04e204acd130b16022616e823e810b0a7457e880a80c70cec18b90d3010a2c5414a900080ab08942b7822c806b0ac4695401d812a0522006c00d1a6e015401a80c10186065425c800d021a022413c8b3910960074031826b118213441284063948e37d447786e2803b00340ca810d006a0304044827900aa030c05e80b105ee0ce4088878d003a018c0db842908660ab45d48be701be1f341978416836f14047268b65065e0b9c10981b684a302c4031878d0182030c05e8271085210cc1568ba9183e094458e42718a0209c472640638f1a018c0a9d27d1b9a0a247f8401d948e2ce4425801d0681043601a80c1011209ac0868055032a00d406080c3017a02c43c784d505b210a42198153055a2f9c60f838d204d0ab67678e11263e13fc7218e69158e118416a825282a7030406182ad213a054c7678e6908c20e6a16cc4d5021a1e3c01a80bd001a06b4192850106460ccc1738b6516d62f1c7398de30d164b1c2cf890704ae22c44a342ad97ce307c15687d10f9e4b1c2cf88b106460b62156cbe7183e1f44199890684e32dac19992ea84a30bfc4834195832a003469b419580aa00d40608e41006a01540fa80bd016206541288bf70f7610941a28063218509463dd8ec922aa430c1a2419583ea389a086c03500db030413c4035801a34dc0368d65011200d4135808900da0154156800d02221e3489181551552385c5588e731d6a2dac5f08c1d01be1f342cf80a30646084c5e381d1020e1a2c67f8a7104a237541a2846103ed00d6006810d006a022459c806d00aa0ab452382a704e213c419c8187115e065219cc4f11672291c82082f3156e))) (q (q (ReplayFast.packedGroup 6 0x27c0c040bf9ffa23a405f4105801a33bc5548dfb1556344c0b08be116d613440878007054e23e43e887cd1c26155c1bb86c10ab1040e00c800701fe291c0a484510082040c89186b31ffa28e474f41038742001c52384510382050c09e800f1ffa28e415189b51af60be418086af1aa903fe0a48041003207d41dd80ff17ee33ba07fc00703822fdc36740d191de02fe7fe89b51081010600c800701a2010400c814901a202fc6778ab1183a001c7fe80f315720a24432800d19de2aa475a810f118229942b38dfb1556344c2688065036a0cb410392e707820efc04f815881e726d452788e90f56107c80d855f19661de205fc007149e02fc7fe884d136a23ac72d82cc81a3052413c8149003208bc06881f5000e0fcc0e040e794d229c458a8ee9062a066c0f1824e817f02b466b8d4e815b1eac47a8a42808312e43b58a4f206e280200cc00d00e2010406080ab0002001c1d0806f039e0062020c00d00e200643c7804102920004006806500fa0a9c0568111117a15e2056c4b9000e11441cf86a31c6901f6006902717ba2f9c5f083871a263aec6f1855718d901060fa8de5082900660298001000e0e84020801901560304037c4b903b100660a48279000e0524228804100021354006806500de0a24134807d0032459c3ce89ff091a2ac41e782268033001c7fe8d7b07420e7c04c8101003238ac151848906a102661d08ea50d5e214a03ec4d50a024c8405f8b6a80df00040a4800708a201041d084d51216395c1f98c1f073e384427f84891ffa31c46bd861b0101010601581f509aa0034060822b1b0216542508b67133a267c71580651a262d24100402f9a4a001e01780ad000e01040068071006201bc005807d1c2e2dac04c80ff09fd02660068099085a01bc032805900e200bc27b812680fb00bc0068099085a01940378059086e03cc03e800700e200c400580ab015a1b3402083610b0a05541f8832305ce314c59d81051d7a03fc07390ef15b23c345f38b6703e61f3c6f984710f0e26ac19d409980de00bc00680ad0d9a02645568e1714762dac5f091410a063f443e780af1c5e0b9c09f4099800e0034038803100de002c055802f015a0194366804102aa3af408180ff01ce05047258c4506460262081c00d00ca00bc0038071006202ac05681551d7a01bc36683f12282132c5b48b6d1c9628ec6e08fd1015e026617388351e1901f603780ad001a00bc154849f028101be003800d00e200bc03780ad0d9a010404c87d117ce3aec708807d04d500be0068071001a01bc017800d000e00c4005826a81df13940408d86805f0034003804101de02ac038802e81df003403880ef000e01041d2823109ca0034018806f0252049408184af0abe0d34763908c82070e940f785b71b3a0e5a077c007001a00c4020810301dd04a602080072229040e05682a9001a1b3423a8bdd19aa128411282231a26110c5f08ba51b4e001c020806f00b2019409485a5085a05442788103032a2e7c324891f1c8e16320cac00d0c8e14cc3c281071c8905460208007001a1284094842d0b4a019402c806f015a1b3423a8bdf14762f6c6d68bdd1b4e23cc470837f0206130c0a881d7173e252c48f897c82a3191c4a68787167e4662094c00d015a1b3471084748207239c0a281c2817b41444a791b916d102b6003806d9ef60032003c00d00e2001c020800d00da02b40a090cd01860262056c06d000e02b406190cc815b001c000804114a23a4c0ca80ab018202b425c8102815b01b40a480c1017a02c400384d1021e003407384ff17522d9c5b28e731bf601647218a77158e04a40d18caf135e06a453280ad119a11ac0a841a38f261e6432681fd03521b1c19592e3034504a61de83c102510656003806d2199056626888551c2e2dac27c8aa91ce62aac66a810f001a016403292191e1e0bec6578799085d01b6003800100820034244806d015602c405e80c302b202647e88be71c2206dc0b8ca490205056603680c3015612240038001008229447498103091e126c094c00709a2030406180bd0162043c0068059036e3f347218b6516322cec56c8e731bf64af420589af049e1e4c0fb4103875e04a2036c007021e0104006806d0d9a055470b8b6b17c245041b587d11c5e0262036c14900da127413c406d800e043c0a48155155239cc000804114a23a4c13c8041094212240038001029a1264268810f001a0164032806d07960fec95d8f0f159232bc942824e80db0ebc4dc867716de0d42003c00d00e2010400380c3074a03040a4806d0206360c2598e6f1b3a37a2081c0c3074a028606080c306c638d415287e080db010400380c3015603040a9800d00da1b3484e800d0d9a33a45f38e1111e6010400380c3074a123c24d80a1230a444c59d40a18936123c00686cd19d22f6c6d68be71d9e1e3c26a8007018202f4058839b20022b5c0fb899f143a253c7e68b3a80db05240368007801a01c40038041001a0ea40818231014229246838d4f02b200ac366837f22d62f9c3e7877d1f59056602083a90462353c68388e51492003401586cd06fe40e4092858117ce0dac3e78e2f1bc20fec94940a1801a028434f80a1020601048b381588143040c0038041001a02843668ce917ce05c4080811111ce16041d48125059e36747524171801a02843668fc719d1) (ReplayFast.packedGroup 6 0x4fe00083b2827b00046a040d78002035a09cc0011ab104de0008e48826700041d54131800233e2097c001076104a60008936824f00045684125800229b2088c001026d043e0008132821b00041364075800201d2083c00102b5036600080d8820700040af40e58002039207ec00102cd03ce0008a5c801b0004006827a808326744d08b3c801b0004018802d09aa1284020800d01e610ac21a88bd0f3a08ac0fa8901182a307c6d38ecf13ce374c4d080f9967603d6034805d19d503ce45e84a109aa07d4744400d800201040068625102500360008031005a07d426a84a101e608ac06e879d117a240460a8c1319aa344c6d68027001a255c51040f38876389c27e40dd80023efc09783a300fb37bc5074041800218dc0fa8041184a01e600088128083000401881f501563efc0ab8c250a8e34b41ff8cd90aee1f62018c001008200c4136407180022982018c07111e60aa402084a100f201f47e88be71c22061400080710552010425080311b9e2982018c0010082298403888f300f2132426784a10552010403e8fd117ba369c1ad8bdf14761b3421f8f4f00623fec5ad82811e4901f600083b109d629843c58d7c80f30004020807114c207d425082a9087e002465f875317be26744cf8d3e80e3000413a8041808201c40008e490552135437e4071a1260102036c43f0012371a020c001008209ea032c0010dfd0106000827d0942135421f84fd16ce2da451d804100a71b4c6d38cd504563fec0058987130a3c94490894b050210346698211092a01e40cb4041894208ac26a843f09fa2d9c6d3835b16d228ec12c8cd500a601b40328c9d18fe3fec02d8865008202d406392d11e6e25c44a582ed15ea25fc1ef829e80db128411584d5087e13f45b38da706b62da451d8b651b5a1e748178ffb1e160a0467f806d0ce64322036c2fd032d0196000863b24aa04dc47387db0c22151c18f405380a60166000827a80a7000413e81f5094208ac26a843f09fa2da451d8ffb1c2900c62d29230804f000411580ab1f7e00cc65b4025833a074a006c00101563efc01983c8801710c47eb4007816a33aa000c149000209ac003800d0002002c0388030800f014c000814904d601b4012800d000200c4055802710aa385c5f08b6b155633541bf8149000e0a9c0bf87cd09421df43c5818b251a23e40d740278292000413580071a4a01b41538025001a000401880ab000e0524228816115ca31ac5b58be102fe1f443e684a10932123435986c10efa062c2808e390806063452381b0804b0524000826b004e0e84003806d001a01f41bf8d97000200c405582a700b2148c03682a7004e0e84003800d00fa0dfc6cb800109e200c405580591216242414480251fe204047e38cc880b30034032805900da305460f8c1d1a263aec07a4025801a000401880071cbe20fc226802501f101f60a48001000e05140e04027800e34940a4800104d6037403e8001028a001c0a48451073e0b1c01340dd800e0524228800d000200c4079916301b903ce03682a72021009e00081450742001c0a48451001a00c41cf917b089a0a841ab802505e2009c07c40c3913e06ea060c0b3143e28844d084031c7102fe24f924e814302541558327233101f60068001006202ac0fa816480db0004036406381e63ff2017c4cb0b6900ae92c915f19b9006692c8ddf0976457c119400180a6001c69280010032030c015400180a600bc00680710292018c003807d148e114400080190872098c0618ffd039a26d451c86b32026266203ec14900c6000400c80071ec2012a031c0010032030c006806500c61ad4360804b00fa307c173813880c7000400c878f04c63732015c2f519dd0006029802b000e349400c80c300c633bc70b8b6b09a2127427c8aa91bf639cc5558df3021e000400380bf14aa098c7b98c3d07a2052471c83fb08024ce412b88af11821df47fe89b5140e0284279847301f9018e029800702921bd405f8a55003200342288d2504c609e424e81031ffa219451c812513320e0c08889ff198a2aa45588cb31ce630743f589050efa41bc45c865700c604340604063801a00644ff8aa91d6a39cc5558d131be63354061849d02223dcc26384cd00aa018c17d82dd020e14248734125800e02fc0a48d25003209e424e81031ffa28e44da8a5511ea406c4e341038032205400640c1822200640618aab1be6098c19d833f156230745548e73120a095445c88b3011a018a05fc0190186127c866800d00e202fa023c33b040214bc02340bf800e052400c849f018600346928815009630540718278816314bc4d94019801a01c400c40a193121bb48378cdc8033006401740418456128465b4019801a01c402080c10032003408180b10f1a052405f80a109a223040b0827116d62bbc78089af195e0f3c20084611cd1028606084b90742028205fc103016207d46f281688163040c02080c1016202ac00c80070292049409384b9017d049e006816116d609245f08aef09a2043c00381f505523724247849b0fa23a647098e390d8210045a181f1049d049622883a10382050c09e800f054604c4180410583364b5a081c041018200aa020c00d00e2010207fc9991462324204fc9b71329010600c80070082052407f81030686043c67784d1219a0f3c55484891bf6041405f878d1182)) (q (ReplayFast.packedGroup 6 0x2da45b58cd5184628ec6f192c700761b4c6328ffb009d00ee03c80d901ca00ea05fc94b167603c45bf82db191d013e134804516fe323c1aa834b1e0a026a023c167017e03dc02384890026050402780e903b1013e016879d117a02ec027842b023f03d495d40f7808e004c2608c1f1c2203068c0817e817f011c45e801303ae4c8205dc2dd1ba6045c05d4053891a1264078404d8ae62612023c01300b20584246849902fe01e406c80e501ba10fc8c08b6916d628ec6f1803b0da62424485898511620a24078403b82822c1c4848d7b007501060ad8a5711c1008e023822d04022c5419382fd1685004e26a8166801b0034009849f0082134c01182a923a9008e011822b00b1008e006804109a6004c467849f113e014c01180f71be6369c2b280b713ce27a44ce89a1023e2d945b48dfb04b218cc23b918f0166249c79b82ec8047014c0098023001a010426988cf093e227c1de8429266a0aec5b38b6516d237cc6898da71bf609642b280b713ce27a4319899f1c86309c1768073009a0a4432381e11261014e009804109a6003424f889f01ee369c05f811f16ca2dac6d68de30182014a08fc00d093e3e4402040bf801a227c24f80f71b4e279c4cf89e91a2637cc01183bd017e003444f849f008202dc00984d3119e0cfc221822d05560c9c14e8af515f2382c4b88c27023e303449840f7801a053c02040c19e4a10843cb902e8047003424f889f004603046f98d131b4e279c4f489a1033e02fc44f856507da41dc07b419f801a127c01180410026233c99a8b651bf629f4090816681ef08b46768bee8047003424f889f018237cc6898da713d202fc07b80228183003402084d3093e227c5b38c1509f6068442840bf81960162011c33f045a201c33380230399014e0d08d248083014c154800d093e07a40208071017e069c020801300a61e2c154819f001a127c44f841517ba2f9c5ed8d131b4e3b3c7088dad13ce13f44d080b3018238e4464840104ae047423483c8834f004c029878b0552067c006849f113e1b343e38bdd17b6344c6d38dad13ce27a48c6919d205e247c2108cff171213740d3858f079102fe02084d500e10106006889f093e004c02982a900121d4c4ce899f0f1610545ef8a3b017e010469240bf801210fc864405382fe014c05f805880f7133c03d405382fe073c6928059001a067c24f805302cd073e0b389f10019067e006849f033e0aa40e781e9812200c403841cf993a004c0cf878b0552003424f889f117a14749a88c15183a0e746f98d131b4e37042c48d330186394c2bd8395004615a20cfc1cf00b205fc05fc22b001a032c24f8013113e02fc38c84a316ce384466a8df31b4e088c11280c3067628244f4846b011a19ac14890cb062e2c545df853d07862d0c33f84810f2e067c35f8bac839f075c0e78c9c83af37c40bf41cf802622f4006851d183e38446bb40b7816e0c1c19d41cd853a44dc28a41c3822e17aa0bcc3b5044a088c8cc8e4502f2046c71f4179860604cc08888e70106434c4298ea500662064831414f893e2d9c7c8404d80be11a419d822d060e07f2018c78f09aa412a009c00d0062004c02682a9093e01fc03880918012298a03fc2af026d01f619d82010122434a026c05900270034254822b00fe01340098031001a013403e8b67017e01c203fc167009b08ac00684a9019600c444f8e3d09aa2d9c5b284a3009a33546f98d131b4e01f46d683b5044a159446b822d040227a41ca866b0b0e244c5c78b930f363b845df8dbd161605e203ec22b001a12a4065889f1be6344c6d3833b0402282425e89a1231500c603f80310219010600682a9113e00240e184490ea6169c72888b7008100c603e803109aa1e3c6e88414811f373c692407f80fa0aa4018800d00fe023c009cf9116ce2db40098dc100121f42047c07f00fa003406582a90062227c03880090fa20a1c3a98bdd133e268466a8df31a26369c8c5822504463f6c2c48395067a2634047814f03f1070e00682a9113e00242248a0d0ea501fe03e800d01960aa4018889f0f1e01348d6841517ba33546f98d131b4e08941da92290b12080425e898d00420e548c5807f19460cf203ec16700b21354018807d193a34940bf805389aa10fc27e8b6716d228ec029407d801a227c7138d808063127c006c031005a01f421d81c3001a002423a8be71c222a6c08641c3806200b400682af00fb00c4692800d03ea00c4016800908ea2f846f18759038604340068031005a0abc018802d001a002423a8be71c22135427f800d0b3204440b281c30062122403e8e34838700c4016800d055207d400484a10ea611d45f08de312022834104400d801a00c407d400d80b2003445f81f509a64b820e0c05b03c633aa0ddc18101f900360188163001a056c286400d801a059a000c00118f906ce00081b28247000409141b780023efa0dac0010e0100b6000802c836300043b641af800215420d1c001169d04d60008134832f000447d419580020b020c6c00124a9062e0008ae2830b00049154181800240b20bfc00104f9055e000815682cf000413a40e9800203a20b2c0010759058e00083a282c30004312415f800218da0aec0010c41056e000863a82b3000431c41558002189a0a8c00102c505260008d70828b00040ae4143800234420a0c001074d) (ReplayFast.packedGroup 6 0x3272026c9b112b6398a021c16f035500fe00580710016043400581670002134c00482a70a0a1f44728848d17c236a46f181188027059c005c0130016349200dc13f007d002e000801b001601340218136809b054c005801b002604fc000800d02aa3df452b86cd19d22f9c708907d026d010e0068f5d02fd002e000801b00261384006918116da37040a986d3001633a402c400b89c204fc24e80691756002c01fc1551ef9002e270918116ca36b46fd8e73119e1e7409089af205e002c077837703363f7a00dc03f026e00fc0bf878f005a000400d88cf0085006e01f817f0f1e054c01686cd0f9e2f7c51d8bdb1b5a2f847628be71c220004270801b118a02fc21b842d01f628744a6804d09fd03ee46588c509c2003427f848d25763ba41e18b7f14e2313c16d89b10c96323a05fc98509fa4444026401b80021384009803f02fe1e3c0a9802d0d9a1f3c5f38ecf01de0a9c5ed8dad17c23b147088bdd19aa064c8ad894f1b0e219402684fd086e02fc0f282210446006c01e404d929e123424c80be807f004c07d804d0f1e054c00487cf17ce38447678f11002604fc00084e1087e13f4244818301d238b401f88cf02aa06ea01fc4e10f1e00243e78be71e223b3c21f8e1109fa060c5ed8dad001a456c01f8a1e8307002c03480ef0cde123424c9030809b054c0068013027e00040ad8a571a0a3a4c0c58d251b0e220402684b900c90136270879d087e1b4c026894f0242003405d80f518a64aec27e8b651ce63ad46d6919b1d5a010450f415380263272021c12109c2003415387cd17ce2f845ed8ecf174a36b44d7919b05c23ab42f6819322b6287c207804303523cec6ca40f7904225f2037c263117e1e3c0cb932905de25e483f4013802604dc0098001117e01640048f508027004c037878f02fd01be0098001117e05fc153902a802701bc00088bf001a004c3ce879b0f2a34cc2118435085624243ee8c15182e123495d8c231b522dfc5d98c2b0d920cb40b783270cda323c3f6892c8027000403780131a6610ac21a88bf09c224243ee8c1f091a3b3c774800b01de01a472140ef822a2cb204cc0090359025607e808f8a8e06da037c43f0027108c000400b82364bb2000c06f00e201bc0868013001a0504000800b046201bc04c82a7093a023c3c580090f9e2f7468982a7019614bc24e8cd50446003c5f08ba5099e132403d8b3b1baa02540778d3705b61fcc46485350bca0b7417e839881df1e2c00487cf17ba3354153800f00f630ac26784c91676344c065852f093a431c5ef8a3b001a10fc7fc864b0a1e120c14c80f1130102660878fe122f501be0378137000234940058013263206fa037c06f0026000426a800b0f160a9c065849d0f9a2f745f38bdb19aa37cc6898e111b5a48a41da84fd1a4a1274065822507a614bc817842d19a63ba43f98b1705320c5c02a833c80df0034000806f01d2054a037c00d0002004c69284d500de361c51b8d7b0132055c332813c80df0a9c37e400b80020504006811111ce002c11880ee8017004c00681410002239c64e806f02aa3ddc3c784d501ee04dc004843f1e3a2f9c5f08bdf1c223b1451d84fd092e122c6c38f4d0016444443280be81ef004c00082a7028200340aa88e71eee1e3c26a806f093a032c3e68bdd17ce2f6c66a8d131c2236b49148c69076a089427e83d3085a334c59d8c55193a361c2778865129a42fa037c8e70222361c6bd8098800301bc000810c80af307c60e8e111b82015a06ec19903a503366698ff88003004c3c7806f0002098c0668267032d033626a84d7230204da037c013000201bc066800900e1033624e82a70196098c3e8850517ba133c2648cd51be6344c02a833e80df004c21c8000801f032c194400182820034000800f01d201ba01dc1d3019a094a007c013054e4044000800d0222003c01d84b50d5100ee06e814103b1003e009828300590006007810d0026003c006803b026e135400081bf01ee387a0bbc381160d03de00784d50026003401d878b117a06fc5ed8dad143e3b0401fc463129e39a41ed8bd8807712e40a080e91cb232943fd82d114be04448278ea50632043409b878f17b2246c76b400f80260a9c808800f002600fc366850500260a9c01f8fd117c2378c01d819f121100fe01d801300e200fc21f83d7052500ee0078013054e003426a902717ce2f847088de309fa00ec2138177036e06ca007c013054e40440078013054e03dc0cf8182834f1bf4038419f94263d3c03840f7801e004c07b8183814a01c207bc00f00260a9c26792bb223e00fe00980710076368c1a4400f893212342448013054e00343c784d5204e2f745f08bdb1a262e946d6800f117a011c760902f0326287c4a792bb19a62dfc62a80410bca00fc29b8ceb0556031c11f404185fa3652007cbdb1b5a2f847628de309aa004c3c78141022200ec3668041115e22c40278183036e329472c87fb05a23a9418d8319001e3b1c1518124809f1b345ef8a3b17c23b1421f800b1e9e3fec05f4041832628844a7890104d202fa01dc15d0075004e00680130081011e16e81c28027011c0098059093a12da023c00d0082059c023804f1aea03da0a7c5330d7a06745a940f782c2037403c404f808e004c5ea804e81b333ac022404f808e004c02c816102fe059c21f84fd16ce)))) (q (q (q (ReplayFast.packedGroup 6 0x68c00588c3119234dc026808716ce2d945b68dad1b82037c674809b0d822ecc6298c29186e33fc14c8f81125e0ef40274087800200c426a8099007e02f40d18d3700d61402026c6b500d6392a005c0cd013200c43ce84d5009a03c40058b6516da3ad46d68dc1008e287c06f8ce90d82193456e85d3009a00c404c800b16da370406f80f119d21b043268acb09aa2d946d68ec11ce602f43ce839b04a604749a6400b81e20134000803f017a00b404c8031010e002c5ed80df0dc233a2005c001007e02f401680990f76135427f848b092e334c61c8c5501e20134018879d001a3ad46d68ec10016287a078c0bd013200c401f81a31a6d013605e8099006200fc000802d03461e7426a800d0c8e192c69b91df0a661ad45f38be117b6392c7088ba51b5a10cc27f85e51d82287c24582bd0099033601f80bd005a033404c40bd81320abc000409982fe003401f80310f3a1354000809902b602f4090908b16ca39cc6fd8dad179a233c4d7837506ee288450f81eb08de067443b934b13622ed461740bd8266428a04cc00108760774018407b85f60bf41004031813200c4038406f819608941118f43066a0c1418381f8806302f4269803f013200b403d806f000200343c78031118a232c0788b6716ca2db46d68dc119d21f3435a86c105ce3c345a18e0b1682026c5388c4f184230bc14c82911f020974497804f809e364a018c07b0f1e02f42698001007e0264016806f001a048c780803116ca2db419182e71bf636b46e08a21143e33a435a8bb318a630dc9a58371060a3f9a091c07b0f1e02f42698001007e0264016806f001a125c24580f116ca2db46fd8dad1b82288450f8ce90f9a1ad436082e71766013461b830926960dc2078c0bd000201bc0358248819b0a9c24e8030817b000401f809900de01ec006808d035e01c204cc10b00dd02360aa813311ce3dda037c06f007e34da037c08d013201ec05e806f00e10236000809900f600fc69b8263017a065c1358469054e127406684ff16ce2dac66a8df31bc6088c096833b1f524b1c046846b21a5033601f807b1a6e000404c80bd032e09ac131846909460a9c26784c91676156c2968a17122a196c1be40bd80f6098c02b890a813301ec01f8001005a34dc21d8099021a01ec000800908760a9c3e880911ca22f842468499099e378c77492c704c901ee00080b900f501fe1848277067501ee01f816709aa00040bf908b16d6378c03d807f1a6e098c0d0407f801a00fc02c807b019612740b38a55000213540bf908b16d6378c5b28e7316ce37cc66a86f102c234dc131812d0676240c45888b715ce02f467f873105f60cb455387eb1e1a1df40ce807e80f7003401f8a55000205fc21d81b5084601ea053c49905bd01ee01f8d2d0222058c66c8d7b10a63a9420d807a814b1234444407f80b6048a03dc00d0abe058401f8167000204440b18079036e34b44258cd9032a029c1e384f4807f01fc086803f054e01ec269807f034d01ee03f8071021601fc038803f00fe0434153800100f61274048407b807e0024052807f021a0a9c3e88bdf14762f9c7088f1117ba344c5ed8001087a003437e8091052615fc82884c309922b2403d82e318561e2c07881ab02de0834066848305fa282c5d740f1800210f4323864b0199029603f810d00fe01c401f82a700120f5c0528f4f1c1a15fc264828904d203c203fc001007e01fc01f82a7007e000421e8324817f056405f403f807e0162085c073000103ee363832d0ce2261a01fc001007e02e6039817e807f059c01f815b001a295c00084d5158a2d947398dfb1b5a02e424e80cb16d228ec5b38df319aa02fc21e817f01f63fec02d845505f60cb43268bb31e1a042c3f682991e29042e6298a9909aa000400682cb07ca0a3c6d240fb8336052a05fc1331e8d02e6006812f031a3d1c467879d0242374c50f837505c2466c43b80b8807f00fc0b34041893a098c632403f807e000421e84d508464c8462188bd04c605840bf86d3008100fe01f817e812f09a404b40bd819648a41da90d2807f057c01f816680a705b4499403f800210f40068ac516ce2da45b58cd51be628ec6f18ffb098200fc065849d04c60b5c096890315ce22c461380530d9624cc786897f05f648a4078405380022b145b58de304c6240c0658b671be612740968ae7184e0b5c21e8b6914763fec66a800d017a08d465a8454807f000401f88af117e010a027c3bf1361010e0888079036e25d42524041800210f45628b691476261401f8a1111622dac6f18b651ce62d9c66a84d50216167c553805300b6010409182fb065a32e2020c05b00f2048c05581c5044900fe00084d5002710f49904001807e0004692400b80823bcc4af4001801604340058071001a002c00982a70002134c21f800900861e2c03687cb091a12645ee8be717b6344c7888dad0bba253c4a692bb19a62b2461581ab02de120c5ec404380260024006803f001610fc153800109a6006c02787870f0232747e88bab17ce2f7c24684991e2228ec7a7894f257603345648042809f00fc0098009054e0004269806d0f96123424c80bf118a013c64e40bf8026002401f800b054e1f2c5ef8a3b17b636b45f08ec517ce3844788800109a601b424c848d087e287c510894f129a4aec6698ac9035605bc7fc89a9017e) (ReplayFast.packedGroup 6 0x142497f83e7249900a60148023819612745748b25043a0cfc0b6816b21ea4bfa009c0cb093a098c05c8905182a307c6098cd51be6344c7088eb50446008c00984f88173032c24e84c72452471427c405583ae05fc21a842b00a902ce21584351b522cec3268799017603d202ac0010016023c04980cb093a098c4838c15183e304c60b8cd51be6344c7088eb5067e0cec9308a3308ca130c97f8c3900aa02b458b82fb065a1934043879912ba0fd43f883168127000452780270126111c666855f09ce0c644dc84871eae049c6b68d5d0e42080c22b40938002009c0a083011ffa39bc4da8a390619023e02c808f03ea00fc1db408f80b200040058d33005a07d452784a10456241c60a8c1f182633546898da71c223ad44f3850309fe28cc4cd80b30986131c62a92ff1ad2026406380b51c86047429b81d10ace26ca043c799029d013600280b5044a3c5c1e44029848a09041b3402780020a8c15282a1027a34ac33a401384822992005c00b0172059c013813f02ca098c4828c1f1c22050426880c08017059c00080270052292c0a2805902fe10fc0268013017e04bc268849d09f22d9c5b28cd51be637ec02781210c662ef467e837506ee0c1c005918f079a05b40078a970e62246c23c89ca809f00040af87ab1bbe09fa009c04d02fe009c00986c502c50136013813f02824d540b24035802e33ac14e81991b6d00a602c8029004e12847778b6b1bc614740978133113e021c0b3402980b2009c0b28141003e059a013c16700b200040148a5114960cc40008029149608ac52881f5004e240460a8c1f1a263844778804f0f56058408888f50c1e15dc10080ab0285009e0008029149612845288035004e05fc01f843f1a4d00d60008029009a292a014c16701a600a40ad817f000201cc842402981a610f4102802880271344009402980b205fc06986c500e6034c21e8029264100c65fa83b88053000426680d3006203844848c1f1c22493c95d84890afe304c75a8daf098610f4047810102ae04f40498035071e356c01487d5028e03e2014c0011986057c01486550fd6147c3be823a806b00041cb8035069d024e15c838b11be0bb2047c15f01fa06dc0498ecb011e1f7c659854b2019023e0008a01146a023a049c1b7006602ac6d782b905da0a2c033835119d63c3c181811705ba024a069c0010062034c0ad812881a701640698909182e28ec60f8e11182a3354018857f225205fc21f86d32302140c0348987130a131c95d805d19a63c3c6758c2b016a142c49987ed05b628bc34a860282274bf460f40d381a613442f9817e821700040db810b0abe0d341698301160e26d420c410b81ca06dc0af810b0fd61d8c659854b109e07ec2ba410b80021f7c0dc40d380b205fc21f8fe3006205fc21f932100022c1c42189b511d635ec06940f98002353c0af80f90fd61d8c0c885211a5635443e18ab681f300043728cc3032214840d240f1800205f2047c00102be0752018c167011e03c407c8031113e021c02c40318062023c07880f900b2134421e84a104563bc45b38b6516d2369c6fd8eb514760d6c886810b02420b941bb8a650ace0afc5d9835d19fd042e000813081f300040ad8d0281e3023c0fa8901183e38447788058811f023c078815b01f2007c02c40c393d2279c48f925e803f000424f889f045641f40658b670a9e33546f98da7044a3c1c46b80c3097a46344c6801f053a26cc6238af481f300046ab891881e3023c26881f5120e307c70883210725023e047815b11c1038e21f86d309fa2d9c5b48d1314760174071898481a700042618b311cde449a01fc001093e00fa047c1f50062240460b8a3b183e384460a8da71a26023a066c1f51202307c70880db182e28ec8868c131d6a3b3c7888c151a261b4c02e8ce500d226144c38d2101a6033427e895513ba00ec1f540cd9dd2390c08b80cc8077066c4aa89530076074c1b987930e0a096a071c3c912a20faa069c4cd25fe2cec7218217008e05ec12581d2809f07d44808c1f1c2230546d38d13009e05fa066ca65017b159c79140998002175404b89b2809f07d4250822b13d2248421f84fd01b6017403484cd009d023e00081f500b205fc250822b087e1b4c4f384fd01b6017467280691336130c2668d69009f03e405a84a6806300040af8031009a013c84240878002127c21e84d109f62d9c6f980b70aca2d946fd8da719aa08ac06584bd231a153c2ea88d706d226cc08d8a6a80af0004842404f89a2147460f8e1106422fc2026c00100b212847778b6716d6378c28e8113007f032c07140318062327419880588063000402c84a1193a05fc21f80270196140c0718b66804f05fc21f81f502be016411584a1001a240460a8c1f1826307466a8d131b4e384475a89e906b6279c27e80db1242133401387990f263c8a013c00119a6315401380fd0202159c2f582bd1365009e11580ab004e034c4a886bf033a14ec34d400d8002057c0a4808f0285002e1828309060e3f1414c8476800300fc018800d0f1600040e4800a807f00fc005c00b00e100fe085804d00620034005803f1a6e15ac02b8070809b00fc000802d00e60004006803f005a00c43c580090f9e2f9c708924f17c2378c267800b1a6e4b1c2cf825f021900360b3800b806200fc000800d09aa1e7404c80bd005a)) (q (ReplayFast.packedGroup 6 0xe009800b11662304029848d093201541448083099a4bfc08f890b162e000c00280b5022e304c189801c8107044c4854055917222cc4608ff1222e29a407a8ee925fe2c5405a81e3022e0b740cd83130b2d014e00986d3009a10fc00588b900aa0a2402291170a06309c5b38b6919aa28ec034805d130e33ac05a81e301f6014c10e405598ca004a026c001002610fc00588b903ea08ac250804d02be015448e835b1a32318c62e86bf0d962ba47088a3b09fa25fc2668a2f12c205b4617822103ce2d0202ac04d094208ac0fa843f1182050445c88b31fe2445c5b88b7718a22bd402a92ff09fa2d9c5b28cd51a26369c73990c113ce020c0528098810702ac06380fd0a2a040412d85d720650156250822b087e0f34490816d01e227a409e8c6300220a6c1f1404d894208ac0fa843f0da6346448e89211fe2445c97f80e3016a03d2009c059009a0154009808f0002293c00588af027232cc6628525203626e44f584f308262662009c001002501f60f382fb00f63c5c11140558002002c4608013809a004c3788d2d05e626d43ea82291965004e0398001009a293c00588af00fa1eac08480550106004c24e80cb04c6021c66a8df31a263f6c007833f0aae0212043c2630196153c268849d16ce13e42158da910160b6c2ab84db173a0a5c574923281070004026807d00aa05843d58a4f001622bc08880ad0c1e130c2bb808300271cc409c80130dcd020e24e80cb04c608045ce8ae91c2208940e584f880fb013400588c1116622e4049826301961274699807d19aa37cc689833b0106131c05c911721a64bfc0f1809c81071274065808716ca39cc034805d010608740e28f2e810f127406584f9132610ac034805d0396476203ec00100162304026809300fa34cc19682fb093a032c13188af1706021c26184c7099a290c3be806900ba02cc16d80bb0d7a259205dcbb30a922cec2848295173a2c9419f40b3800222e44598ff1222e439c5d98c350d7a06744ae8b46810f2d9c576849d09f2264c215806900ba071c7878f2e80fb013400588c1012622e44598d33093a098c56980cb04c633546f98d132452155c03e404d8002293c00588af009a1eac043404d8016013400088b3045607d4250924f16ce2dac66a8da71bc627a44f3859f222e31446138b0b0442079c276404d8942002c45c822b03ea34cc714805d00d210d421581cb1e1e01348e08e4325fd021e0fa890b0002128411581f5182a307c6d38e1113ce273c6c0401380023ff44c789bf19b9002e0bf800b010e004c04fc0731a6d026e0998d96810f021c0bf408f80021b9c3ef809e810f0164009843b1fc6004c21d8f690002004c043800b149e023c05987a91966026c66340b38002002c0098087011e26445278d9f013701cc59c408f8002002c0478a4f01361ea483786ed01fd026e000800b011e02ec52792d30136157c05940bb8002293c6598cc51ada27ac4cc40b38002004c0058a4f0fd6353442e815e813700044b188291dbd023e0008a4f0dce4cdc3ab89b71eae31246cf408783ea128461f40138026059a031c00102ca00a6278810f1ffa008e00088eb2471004e0058d2500b2008c9aa80128047002c699800b0026134449e8055004600a202ac00100c500a601684d1024200a4144826900aa0f041df848d09f22d9c5b28cd501823ad4069913c80ab00a41348289024200b4268809b093201545d48ba3174a3b3c541837506ee039c16188231dd22bac6698087162e308418a892d017615343c9864c80ab09a41448121005a299405980550a6a17a4185808f1656308c2b186c900d201742a4408f86ea023c1bb405594e20152059c12115da2ca41ba8377011e039a04dc12109a213e45b38b6519aa39cc6fd8eb506ea0ddc2b38a65013614d416285e9061e0bfc3dc409b84d20a240738bb7077a2c0402e82c880531344014848d1d1100a6090802d09a20edc6898ab9183e304c7678a831c223ad41ba837709f2159c53284990052023c04d80b3045a08dc19692e5178502ce06380b5041e0414127408f858614d477485e9162e2f0a014c2bd03a20c4429b81fd005101560598c27125900a612d821b046d008e000801309a224f40058063001600b400984d1127a008c144826900aa0484215843509a207940478cd5018214d406985e917523b3c01440d3861e0bfc05240c18002048467f8a71184e30d4496895d01662ea45d18ba51d9e021c2a68555233502ce67f856714ca150404d86c9065a48da047c12115da00a202ac001024200b421a84d11b52315461587f3135a24b429a8055011e0bec19680b2811f10d42158ee9162e2cec09084d1011e2ea45d28a830a9a0dd40598bc30f26482a047c56714ca17a45d9830b0d9248da02acb29174203b41ba402380260484005802d085610d42688023091a4aec4838ee9182a307c6098b171a262a0c75a83750ace29945d9832d064e096c15e8bc28047004c090800b005a10ac21a84d11572305460f8c1319aa3b3c75a8567004602cc0f28029838e093a011c32d02de017403491f880270164011801302fd008e0058d328027000402a800b011e024c24e8263002602b42618e88802712741318013065a241460a8c1f182637cc6898e111d6a13e405c80230052091412085350bd902e624e80cb0676119419f87ef052a) (ReplayFast.packedGroup 6 0x2f9c708824900f1003e0008003008201140ae800f006212e40748005148e00243e887cf0e621df46a688ef0bfe130c8458b6b1bc6167c17581631cb204441a387fa808b000c01880050876003c004878d037e07245f38be1098e13347888e11174a378c02d924f0b3e028c73483d903a606741238067008a241c02380d8808b22cc7f88ecd011633aa020c0730009003e0018005001e04bc03b8073003b056402b401b92a224cc3248003130a261c4108d1b064e329a002c003000a002400e84d1008210fc00d80e9097200ec37e91811c960c8c1738b6b0f122ecc054403b800205c200dc001003a001401d80451492006a01dc00300020a9c020843f003a134400280090f1a06fc01d8dcf17ce4a340ac8f111d9e060a020c001003a00140b28a470082006c02280e90972329406840458006134400482a70a0a1f44174848d17c2169c6d480ea80830594002801d008212e46928003024213440df8be715060194181914880830074692803b80061e3400482a703b61f2200ec00502ca009c01880e91c65002e000816511ca08c46c38d4f0102041c73f4005801e3274002800f003a00ec0aa8003000a003c00e803b055213446e7848900160594074926d037500ee001843f00120aa47e88bdf147634845f08ba517ce3b3c2688dcf0936123c090878d0a0e3fa44d7819b19a61fcc4c388cd0179002e00e800500060aa425084d11b9d00160008031000a23940058d86800b0004001803101d2009c1548165001207d43e88be11bc61ab40028111156a19d2002c003006207d415480090fa22f846f180050d5a002c0bb4005806203a400e804100162c1c0a18003087e0aa400487d117ce384406d8bdf14763b3c7888bdd1a2607d467280cd00d2001402e8d211e9e443488b88b907aa00ec774404180060aa400487d117c2378c0fa86ac80630a0c001401d9a4a003e030800280170004074802702ca35ec1ac80d521020cda001c16702fe0164000800302b6003c0948a51001601cc2758145009d002e000801d0196010424e800302b6003c094843b09a213e45b38df300fe2d94739800b119a04840188565067e3c54148819b19fe0704127403180020074020800302b6003c094843b09a2127427c8b6b0062002c46680cb16ce37cc03f8299027500c609080cb060e078c16e8a90801f016400e849f113e0104268800b019608ac022854f0e3210ec27c8b6716ca2da466a8df31ce63c1c0078225076a01fc19d833f02de3be41af83650522095c93b841100622cea022c0010006056c528800b115e04fc68240418002000c0ad8a51001622bc01ac1331a090076000800302b6294400588af025e341200bc2ed002e0a7a001c00302fd001e4599117000d004e2bf92ff0a01000e0b3800300b1004600b829c801b085c064858f02f60372003c001098e314497f8921031e27a2002cd2119ca0312001c0050002004c00184410016001c3d5801d001a42a45b48a3b006a016c5b38d1319aa2d9426888bb115e123424c84a1149616a40208b3b1da2334c0088c2f10160a24022864b0c922584095897f100a0982022c001179e39cc0338ceb038204543cf4041800213441fd819b057613cc20889b919bd00d600087ab001622bc398822b149604e43598cc3130a26dc66f4031844a088c0b581c0800b00040018013003a42a402d8b6b1bc62d947398b6719aa002c00384d1080a2f3c002806719d6070408a822305f61e7a00ec0010016004c001800702c21eac22088af003a130c01280cf1a5d00960b18bf9036e01e200ec00b0026000c003908b019e04440b180730061001e22088c1116622e40208035091a126400384cd25fe4aec58b911706260a242cf8c15183e304c6898f11002201ec00e832d04322ecc35f8024803b080411685db056a016c00e40079886422c0228b6716ca33547398006806b11049278b6716ca2da45b58cd51ce62b346f1859f0712445c00392ff02da0044053821d05f60cb411e8bb30d7e074a008c05b0009001e02d800500ce33ac0f18dd30a16321a002c0c7000d000e00080030026002c21f800509a246045b38b6516d237cc6898e731476004413180cb093a0cec19f8365006a33b44048295052e261c81986bf0d961a8438682fb04c100d60008013000a004400f8a4b09a246045b38df304c6032c24e833f016e3354001800b1016413457e80350d661afc365813917661cc478240118002000c3d58005001a01340fa84a10021013600081650062060415181570f56002c4578a4b160e26d41ac841f0abd004600080030f5600140068165006206040088101002613448c08b6914762d947398b671b4e002c45a843f04560d6c4f490c10b2a413449090330e1e2ecc93b86bf130900c60008161001622bc04a8fba801b000400984d123022dac6f18b6914762d94739800b116a22ec21f88af0da610140d8890b130a292c1448949176e3b7c66e8c2f137213cc07a83fb01de1a444b040058026000c02080010f56058400588af0222183c0a48531004e003400284c3009a12242508127149606f44168030809b0004369843f09fa2da46118a3b0ac6261416d881b11aa09a46324005828240e40db81428007004c020800b1182013400180011496050400281b70216055c16787d501e228d464089fa800b009c0a08f4906a5))) (q (q (ReplayFast.packedGroup 6 0x1274153801b1fa22f7466a82231b4e00a423784bd004500a600182a70016032c00d8fd117ba127466a822517be28ec3668029086e0f844c3402980060004153800b093a006c7e88bdd17be28ec5f38e110d9a00a427e803307ee44d2019c003000a006c1538fd117ce3844005849d09fa032c5ee8cd5044a2f7c51d84cd01f600548cc40298006000400580cb054e344c2978da7003610b46698c550046227c25e807b1365008e000800711ca04cc1188d071a9e361c08180808037001403880071a6e3494001800b093a0a9c0118be71c2201ac281400b800600a40028071000a04dc0028003000200b40118bdf14762f847628ba517ce3844767878d000e04bc005812109a22f344d790a9233600d40a68a49030a1b3400d84fd091200ec0db803300720fec20783cb130226e448d89fc8073000c00284990d9a4aec7878ac9055625940d4401b800600143668437085a3ba459d8ac900360b6c2b180370a6606a200dc5071ebe006a01ac00500061e34016802317ce3b3c00584d11ba62f845d281210a0e466c7088a8317ba369c250835b09fa10dc2168ee9162e29c418a88cd06f220942f6400b800a0004001802d00462f7c51d8be71c22001c472803514924a2c05f800b0d9a10f47898503130a261c26184891292246c5028edf0e363f642934035800a00b47788031800a0004472812f004e00c4763844b09ce0c646468049036d00c6013812f0602361c1678d7b036e0d4a014c2a70049001e0028003000e0a9c09b4011870a43ba003c00500e2001c1318de50045001e00281370012001c0118be717c238446f180111d5200a2008c1ed0021001e0028137001207d40118be11bc624040018011094207d40118bdd1b4e27a4490835b17ce384466a8859117222cc00387f309fa10b40ba8cd2805f1f440014029800200140b1802725e6055c0db82cf06ae0c046a78ff2804b001409b4023a47e000a008c005026e0014001802d04c60a9c0658011030e012c2968c150bae0622008c003000a032c24e82a704c6012c296855b182a1dfc3c286c119aa37cc3268225067e2afc7a1400980e20016002810d0022008c250849d001200360008a49026100260018001054e00bc00487d117c2378c5f38e1100461264246849d000a00443de800d00e600a40ae84f111ea0092017c001000a00443de800d004612242508a4721e601cc5c3402380060a9c048800c8023000c153800d00121f445f38e1100221274927401180020044006812f0046128452480308047000c15380091eb2348c008c003054e003421d80090fa202447288bdd17ce2f84039848d0932344c7888de30146167c126840703a6019c02d816f042a025c5b887f316e629dc28a8088801b000c0028009001a00440178023021a000c00082a7093a128424684990fa22f9c5f08e111bc600a40aa928c805345042da4023800a04340018001005e1224008800d00120a9c24e84a10fa22f846f18ea9251a054401d401b8bda141c0b94011800a0044017849d0219004600180010282001408784f100460044014802f0912006c1c088f521f23b2c0db82d1194a1fea00dc003000200bc0068011000a00a40a0810f09e210fc004810d01fa0a9c250848d093202ac0db80e501ae1f447a7838721f207fc5f08bdf1a560f2c7628a3b0ffa0fec4c38ee915d629c4610801a805f000c0068005087e002408682a71c4500a6000814109e2043c0118d86802300040a0800509e2043c0118b06801b000c0068d25006a0a9c014848d0932000c00487d117c2378c008802f1ca100d6002810c8053000c0068d2500120a9c28287d1098a2f9c5f08e111bc6140c008cda9023100360008003000a0024278810f02820434153800d11ea018c69288530196127413183031efe1f42006c005002204340068d250006098c00482a7019615842eb82868023000c004800d0f9e2f846f1800f80963492006c001028200a4002c003001200140078039087e003403b801121522d9c5b48df31b4e28ec02d80350f061e240208045093e000c44f83dd008f159405b8a76808b00040018c7f108e26144da894917090106039800c806b000c006801109a20722008c0030002003c0088ddf02aa003403b80348023000c007800d00ee00e421f80090f1a392c2688073017d00360078c9d0002000c00687890f060014007804102aa04a424f889f055200e47e88dcf17ba131c2668da71f6d00360008003000a003c02081550252127c44f82a91bbe04fc01c80090f9601b45ee8be70986131c26684d1026a37cc6d38f1110a60d6c4f483031242247c97f8b3b15f20034008833c8083000c01c843f037e2f9c5ef8e11147601141248040808b000c0008039037e2f9c7088f1117ba369c689843f000a0024154889f093e1d4c4f480db1b9e248448f84cd07862cec627800d0a1e02c2006c003007210fc002800901960032020c0030002003c09f8039087e00241188d4f1b0e44248a74039801e027c692800f800600141318009009638346e68c1f183a0c8c17387891c22370401c864d09b238bc51940058002000c002800f00ee04bc018c0730309003e0018005001e1104004803101d201040228047000613441748c431c964c8419182e705121e24242404782ba01e2007c005013e001421d803101d20104022815d001e) (ReplayFast.packedGroup 5 0x12840f28495001f0884063803c801b00042508bdd1b4e0d6c01c8bdf14762f847628cd5004600ac033800d064e247c07b8562801b00ac01184a10c9a334c0f284950442031c0204005a15201447809141093e077c02780468007000402d8005001a000c2028c1f1c2243bc8a092bb004900360978c9d00be0072002c00100b6014c0068025000a007c0234005804a032c24e907d16ce37cc03f8cd500ca08941da8b69147609645b28e731b4e0004006805b087a017c002884718fe00cc00a800f003600bc01a803b1e1a0a347388e42801f00ac031805d21690016065849d00ca48a4000889f06b643041f68565067600440158004801b000c2028c1f1c2243bc8a08e2e800300345ee8be71c222f846f18009000200940168069007e010a000c02d1e02092483e8489093e109c0258000801b00b4004800f093a0092003c0070019010e003808c8033001c0214005800a001c0bc400180020014003801880070dac00140738002001c46a4071800a0d5a037c589000501b60008674805b0014016406b8002342a034c4390005019e00082b280cb31a40014063970a000a030c0052511017e03b800280bb00144a1405b9fa2000a02cc0011a0d015e000800711e90156002844a80a7001c0ae404f800e0552026c0070285012600080070261011e0008128808b001c088403d800a00f2020c0051d4100ee668800280731b3400140358d6e000a019c001136900be361800280571e240014029800a01d2011c78300050086153800280371f1c001400f800a00b40078d37000610e4012400f800a001c0018001003600b47808b6b1bc6003c0178b6904b22d946fd8b671a2637cc66a86b50d82012c3e68ddf149a1df43c1864d0042017c023889f005500860018007000a1e0c3268abf1e1a134406583b5044a088c03f89131e86090c284823f066a0f94155835f24760bb2007c005001e00b200dc00500e2000c002802d0036001c00081550135006e21c813680230004061400b8006000432586cd13d2279c49089b3189e0f0c2168f66800f001409b8003000a002c153849d0036001c0088cd51be6008423e8eef16da370405787d101be1adc3268abf15ba01ba008c0030016001c00d849d16ce2f7400840078002008c00d800b093a001c0108eef16ce11b452480be8043000c0028001000e008c0ac801b0016032c24e82a70252002444f81690f1a01f45ee8be719aa344c6d38ecf044a0ed4052852f0b1212f44c6853f004226cc08e9001189d008e00180050036002c065849d054e3f445ee8be719aa38441128eef004641f48a0857f21de13fc6ea84c50141008e001800b0196)) (q (ReplayFast.packedGroup 3 0x13402982b7101e0d6407983ef1a2d00160018001009e04cc012800500b6327402f8f46800b2f9c7088bdd1b4e335400280030266013c000849d019648a47778065044a016444f84bd131a327444f8bdf14762f746d38d1300de08040308875001500160018007004a00c402f804880070004268800317ce2f847088de3000a450427f8501086e16d42468024800b00040018be71c2242a45f08de3000a3b147678bdd1b4e33545ed84d1193a001c01284a106b613f421684371b0e219400680ef00222cec6698a8b18aa1fcc00a800f1e4601aa007c4a103ce003c7834015807214e44a8856316a20aac01b80288023) (q (ReplayFast.packedGroup 1 0x2f846f1804b17c2378c5f380070b3e242c484826900e6207c012843d1c2236bc2bf801315f2005a003c16300ae0114013806d00aa01c409282cf036e) (ReplayFast.packedGroup 0 0x128021001200040018057000a002c02d8053004a01a400c80068017))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h4 h16 h24 h32 h40 h64 h80 h116 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2528 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z660,(R Z3208 u118 118),Z660,Z660⟩,⟨(R u25 Z1344 25),Z3810,(R u25 Z1344 25),(R u25 Z1344 25)⟩,Z2017⟩,⟨⟨(R u1 Z199 1),(R u113 Z2720 113),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z825 80),Z3337,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u89 Z1490 89),Z3908,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2169⟩,⟨⟨Z300,(R (R (R Z2861 u40 40) u52 52) u64 64),Z300,Z300⟩,⟨(R Z1036 u68 68),Z3500,(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z2275⟩,⟨⟨Z498,(R Z3075 u64 64),Z498,Z498⟩,⟨Z1178,Z3651,Z1178,Z1178⟩,Z1886,Z2385⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2589 49),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z694 u16 16),(R Z3236 u64 64),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u89 Z1381 89),Z3842,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z2063⟩,⟨⟨(R u65 Z233 65),Z2750,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z920,Z3380,Z920,Z920⟩,(R u32 Z1516 32),(R u105 Z2199 105)⟩,⟨⟨Z320,Z2959,Z320,Z320⟩,⟨Z1078,Z3531,Z1078,Z1078⟩,Z1754,(R u105 Z2309 105)⟩,⟨⟨Z529,Z3109,Z529,Z529⟩,⟨Z1228,Z3682,Z1228,Z1228⟩,Z1932,Z2408⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u116 Z2663 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z738,Z3261,Z738,Z738⟩,⟨Z1414,Z3862,Z1414,Z1414⟩,Z2079⟩,⟨⟨Z262,Z2797,Z262,Z262⟩,⟨Z945,Z3422,Z945,Z945⟩,(R Z1552 u96 96),Z2234⟩,⟨⟨Z344,Z2991,Z344,Z344⟩,⟨Z1122,Z3566,Z1122,Z1122⟩,(R Z1791 u33 33),Z2341⟩,⟨⟨(R Z564 u73 73),Z3146,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1261 25),Z3722,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1959,Z2431⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u116 Z2679 116),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u80 Z756 80),(R Z3316 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u25 Z1453 25),Z3878,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u41 Z2122 41)⟩,⟨⟨Z283,Z2820,Z283,Z283⟩,⟨(R Z985 u81 81),Z3452,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1573,Z2258⟩,⟨⟨(R u80 Z393 80),(R Z3025 u57 57),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1162,Z3612,Z1162,Z1162⟩,(R u4 Z1833 4),Z2366⟩,⟨⟨Z618,(R Z3179 u64 64),Z618,Z618⟩,⟨(R u25 Z1298 25),Z3761,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1996,(R u80 Z2476 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2532 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,Z3223,Z671,Z671⟩,⟨(R u25 Z1354 25),Z3820,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z2024⟩,⟨⟨(R u1 Z206 1),(R Z2731 u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u80 Z829 80) u96 96),Z3352,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,⟨Z1500,Z3914,Z1500,Z1500⟩,(R u41 Z2173 41)⟩,⟨⟨Z305,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z305,Z305⟩,⟨Z1046,Z3509,Z1046,Z1046⟩,Z1724,(R u41 Z2282 41)⟩,⟨⟨Z502,(R u116 Z3080 116),Z502,Z502⟩,⟨Z1185,Z3658,Z1185,Z1185⟩,Z1899,Z2389⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 (R u113 Z2602 113) 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u80 Z699 80),Z3241,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u32 Z1399 32),Z3848,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2067⟩,⟨⟨Z244,Z2754,Z244,Z244⟩,⟨Z924,Z3392,Z924,Z924⟩,Z1520,(R u105 Z2209 105)⟩,⟨⟨Z329,Z2965,Z329,Z329⟩,⟨(R Z1094 u81 81),Z3538,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1759 u97 97),(R u105 Z2319 105)⟩,⟨⟨(R Z536 u9 9),Z3119,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1234,Z3688,Z1234,Z1234⟩,Z1943,Z2414⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u116 Z2667 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z742,Z3292,Z742,Z742⟩,⟨Z1430,Z3866,Z1430,Z1430⟩,(R u41 Z2086 41)⟩,⟨⟨Z266,Z2804,Z266,Z266⟩,⟨(R Z960 u17 17),Z3428,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u32 Z1557 32),Z2238⟩,⟨⟨Z348,Z2999,Z348,Z348⟩,⟨Z1129,Z3581,Z1129,Z1129⟩,Z1799,Z2345⟩,⟨⟨(R u4 Z574 4),(R Z3157 u121 121),(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u89 Z1277 89),Z3729,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R Z1971 u118 118),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u49 Z2686 49),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z776,Z3320,Z776,Z776⟩,⟨(R u25 Z1460 25),Z3883,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u41 Z2126 41)⟩,⟨⟨Z287,Z2827,Z287,Z287⟩,⟨(R u4 Z992 4),Z3458,(R u4 Z992 4),(R u4 Z992 4)⟩,Z1595,Z2262⟩,⟨⟨Z459,Z3033,Z459,Z459⟩,⟨Z1166,Z3616,Z1166,Z1166⟩,Z1849,Z2370⟩,⟨⟨Z627,(R Z3184 u64 64),Z627,Z627⟩,⟨(R u89 Z1317 89),Z3765,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z2000 u40 40),(R u80 Z2481 80)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u116 (R u113 Z2552 113) 116),Z35,Z35⟩,⟨Z680,Z3228,Z680,Z680⟩,⟨Z1366,Z3824,Z1366,Z1366⟩,Z2028⟩,⟨⟨(R u1 Z213 1),Z2742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z896,Z3363,Z896,Z896⟩,Z1508,(R u41 Z2182 41)⟩,⟨⟨Z309,(R u116 Z2873 116),Z309,Z309⟩,⟨Z1058,Z3515,Z1058,Z1058⟩,Z1732,(R u41 Z2289 41)⟩,⟨⟨(R Z508 u73 73),(R u116 Z3087 116),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1191,Z3666,Z1191,Z1191⟩,Z1906,Z2396⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u113 Z2613 113),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u80 Z710 80),Z3249,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1404,Z3853,Z1404,Z1404⟩,Z2071⟩,⟨⟨Z251,Z2789,Z251,Z251⟩,⟨Z928,Z3397,Z928,Z928⟩,Z1536,Z2221⟩,⟨⟨Z333,(R Z2970 u57 57),Z333,Z333⟩,⟨Z1112,Z3543,Z1112,Z1112⟩,Z1765,Z2329⟩,⟨⟨Z545,(R Z3130 u57 57),Z545,Z545⟩,⟨Z1243,Z3703,Z1243,Z1243⟩,(R Z1947 u40 40),Z2422⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u116 Z2671 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z746 u16 16),Z3298,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,Z3870,Z1440,Z1440⟩,(R u105 Z2102 105)⟩,⟨⟨Z270,Z2808,Z270,Z270⟩,⟨Z969,Z3439,Z969,Z969⟩,(R u32 Z1561 32),Z2242⟩,⟨⟨Z353,Z3007,Z353,Z353⟩,⟨(R Z1143 u118 118),Z3589,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1809,Z2349⟩,⟨⟨(R u4 Z585 4),Z3165,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u25 Z1290 25),Z3745,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1975 u118 118),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R u49 Z2693 49),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u80 Z808 80),Z3324,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1471,Z3893,Z1471,Z1471⟩,(R u105 Z2145 105)⟩,⟨⟨Z291,Z2831,Z291,Z291⟩,⟨Z1017,Z3465,Z1017,Z1017⟩,Z1599,Z2266⟩,⟨⟨Z477,(R Z3046 u121 121),Z477,Z477⟩,⟨(R Z1170 u24 24),Z3620,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u116 Z1856 116),Z2374⟩,⟨⟨(R Z639 u9 9),Z3190,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u89 Z1321 89),Z3773,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z2004,(R u49 Z2495 49)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2575,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z690,(R Z3232 u64 64),Z690,Z690⟩,⟨(R u89 Z1371 89),Z3829,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2059⟩,⟨⟨(R u65 Z226 65),Z2746,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z903,Z3372,Z903,Z903⟩,(R u32 Z1512 32),(R u41 Z2186 41)⟩,⟨⟨Z316,(R Z2890 u118 118),Z316,Z316⟩,⟨Z1070,Z3524,Z1070,Z1070⟩,Z1749,Z2300⟩,⟨⟨Z517,Z3101,Z517,Z517⟩,⟨Z1197,Z3675,Z1197,Z1197⟩,(R Z1922 u97 97),Z2400⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u116 Z2659 116),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z722,Z3253,Z722,Z722⟩,⟨Z1410,Z3857,Z1410,Z1410⟩,Z2075⟩,⟨⟨Z258,Z2793,Z258,Z258⟩,⟨Z936,Z3415,Z936,Z936⟩,Z1546,Z2230⟩,⟨⟨Z340,Z2985,Z340,Z340⟩,⟨(R Z1118 u24 24),Z3559,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1773,Z2337⟩,⟨⟨Z555,Z3135,Z555,Z555⟩,⟨(R Z1252 u96 96),Z3712,(R Z1252 u96 96),(R Z1252 u96 96)⟩,Z1951,Z2426⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u116 Z2675 116),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u80 Z751 80),Z3307,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1446 u96 96),Z3874,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u41 Z2118 41)⟩,⟨⟨Z276,Z2816,Z276,Z276⟩,⟨Z979,Z3446,Z979,Z979⟩,Z1568,Z2254⟩,⟨⟨Z382,Z3017,Z382,Z382⟩,⟨(R Z1147 u118 118),Z3604,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1815 u97 97),Z2359⟩,⟨⟨(R u80 Z603 80),Z3175,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u25 Z1294 25),Z3756,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1992,(R u80 Z2470 80)⟩⟩,⟨⟨⟨(R u4 Z164 4),(R u49 Z2700 49),(R u4 Z164 4),(R u4 Z164 4)⟩,⟨(R u80 Z816 80),Z3328,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u89 Z1480 89),Z3901,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u105 Z2150 105)⟩,⟨⟨Z295,Z2835,Z295,Z295⟩,⟨Z1026,Z3493,Z1026,Z1026⟩,(R u32 (R (R Z1627 u16 16) u24 24) 32),Z2270⟩,⟨⟨(R Z483 u9 9),Z3062,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1174,Z3641,Z1174,Z1174⟩,Z1873,Z2379⟩,⟨⟨(R Z644 u9 9),Z3203,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1340,Z3780,Z1340,Z1340⟩,Z2009,(R u113 Z2511 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2529 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z666 u73 73),(R Z3209 u118 118),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u25 Z1345 25),Z3813,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z2018⟩,⟨⟨(R u1 Z200 1),(R u113 Z2724 113),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u80 Z826 80) u96 96),Z3339,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,⟨(R u89 Z1491 89),Z3909,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2170⟩,⟨⟨Z302,(R (R (R Z2862 u24 24) u52 52) u64 64),Z302,Z302⟩,⟨Z1042,Z3503,Z1042,Z1042⟩,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z2276⟩,⟨⟨Z499,(R Z3076 u52 52),Z499,Z499⟩,⟨Z1180,Z3653,Z1180,Z1180⟩,(R Z1893 u33 33),Z2386⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u49 Z2590 49),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z695 u16 16),Z3238,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u89 Z1382 89),Z3843,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z2064⟩,⟨⟨(R u65 Z237 65),Z2751,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z921,Z3384,Z921,Z921⟩,Z1517,(R u105 Z2200 105)⟩,⟨⟨Z323,Z2960,Z323,Z323⟩,⟨Z1083,Z3533,Z1083,Z1083⟩,Z1755,(R u105 Z2313 105)⟩,⟨⟨Z530,Z3113,Z530,Z530⟩,⟨Z1230,Z3683,Z1230,Z1230⟩,Z1933,Z2410⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u116 Z2664 116),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z739,Z3262,Z739,Z739⟩,⟨Z1418,Z3863,Z1418,Z1418⟩,Z2081⟩,⟨⟨Z263,Z2801,Z263,Z263⟩,⟨Z954,Z3424,Z954,Z954⟩,Z1553,Z2235⟩,⟨⟨Z345,(R Z2993 u121 121),Z345,Z345⟩,⟨Z1124,Z3570,Z1124,Z1124⟩,Z1796,Z2342⟩,⟨⟨Z565,Z3147,Z565,Z565⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3724,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1963,Z2435⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u116 Z2680 116),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u80 Z757 80),Z3317,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u25 Z1454 25),Z3879,(R u25 Z1454 25),(R u25 Z1454 25)⟩,(R u41 Z2123 41)⟩,⟨⟨Z284,Z2821,Z284,Z284⟩,⟨(R Z986 u81 81),Z3454,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1579,Z2259⟩,⟨⟨(R u80 Z394 80),Z3030,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1163,Z3613,Z1163,Z1163⟩,(R (R Z1839 u40 40) u52 52),Z2367⟩,⟨⟨Z620,(R Z3180 u64 64),Z620,Z620⟩,⟨Z1314,Z3762,Z1314,Z1314⟩,Z1997,(R u80 Z2477 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2548 u52 52),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z676,Z3224,Z676,Z676⟩,⟨(R u25 Z1355 25),Z3821,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2025⟩,⟨⟨(R u1 Z207 1),Z2736,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z883,Z3357,Z883,Z883⟩,⟨(R u32 Z1502 32),Z3915,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u41 Z2174 41)⟩,⟨⟨Z306,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z306,Z306⟩,⟨Z1051,Z3510,Z1051,Z1051⟩,Z1725,(R u41 Z2283 41)⟩,⟨⟨Z503,Z3081,Z503,Z503⟩,⟨Z1186,Z3660,Z1186,Z1186⟩,Z1900,Z2390⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 (R u113 Z2603 113) 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u80 Z701 80),Z3244,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u32 Z1400 32),Z3849,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2068⟩,⟨⟨Z247,Z2757,Z247,Z247⟩,⟨Z925,Z3393,Z925,Z925⟩,Z1525,(R u105 Z2210 105)⟩,⟨⟨Z330,Z2966,Z330,Z330⟩,⟨Z1095,Z3539,Z1095,Z1095⟩,(R Z1761 u97 97),(R u105 Z2320 105)⟩,⟨⟨(R Z538 u9 9),(R Z3126 u57 57),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1237,Z3697,Z1237,Z1237⟩,Z1944,Z2416⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u116 Z2668 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z743,Z3293,Z743,Z743⟩,⟨Z1434,Z3867,Z1434,Z1434⟩,(R u41 Z2090 41)⟩,⟨⟨Z267,Z2805,Z267,Z267⟩,⟨(R Z962 u17 17),Z3430,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u32 Z1558 32),Z2239⟩,⟨⟨Z350,Z3004,Z350,Z350⟩,⟨Z1135,Z3582,Z1135,Z1135⟩,Z1800,Z2346⟩,⟨⟨(R u4 Z579 4),Z3158,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3732,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1972,(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u49 Z2687 49),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u80 Z804 80),Z3321,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u25 Z1464 25),Z3884,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u41 Z2127 41)⟩,⟨⟨Z288,Z2828,Z288,Z288⟩,⟨(R u4 Z1003 4),Z3460,(R u4 Z1003 4),(R u4 Z1003 4)⟩,Z1596,Z2263⟩,⟨⟨Z470,Z3042,Z470,Z470⟩,⟨Z1167,Z3617,Z1167,Z1167⟩,(R u116 Z1850 116),Z2371⟩,⟨⟨Z628,Z3185,Z628,Z628⟩,⟨(R u89 Z1318 89),Z3767,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z2001 u40 40),Z2482⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u113 Z2556 113),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z681,Z3229,Z681,Z681⟩,⟨(R u89 Z1368 89),Z3826,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2029⟩,⟨⟨Z218,Z2743,Z218,Z218⟩,⟨Z899,Z3366,Z899,Z899⟩,Z1509,(R u41 Z2183 41)⟩,⟨⟨Z310,(R u116 Z2883 116),Z310,Z310⟩,⟨(R Z1064 u17 17),Z3519,(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R Z1734 u33 33),(R u41 Z2293 41)⟩,⟨⟨(R Z509 u73 73),(R u116 Z3089 116),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1193,Z3668,Z1193,Z1193⟩,Z1907,Z2397⟩⟩,⟨⟨⟨Z88,(R u113 Z2615 113),Z88,Z88⟩,⟨(R u80 Z711 80),Z3250,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u32 Z1405 32),Z3854,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2072⟩,⟨⟨Z255,Z2790,Z255,Z255⟩,⟨(R Z932 u81 81),Z3399,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1543,Z2223⟩,⟨⟨Z334,(R Z2971 u57 57),Z334,Z334⟩,⟨Z1115,Z3553,Z1115,Z1115⟩,Z1770,Z2331⟩,⟨⟨Z546,(R Z3131 u57 57),Z546,Z546⟩,⟨Z1246,Z3704,Z1246,Z1246⟩,(R Z1948 u40 40),Z2423⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u116 Z2672 116),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z747 u16 16),Z3301,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1441 u96 96),Z3871,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u105 Z2106 105)⟩,⟨⟨Z272,Z2809,Z272,Z272⟩,⟨Z970,Z3441,Z970,Z970⟩,(R u32 Z1562 32),Z2243⟩,⟨⟨(R u4 Z354 4),Z3008,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1144 u118 118),Z3591,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1810,Z2354⟩,⟨⟨(R Z588 u16 16),Z3166,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u25 Z1291 25),Z3749,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1976 u118 118),Z2464⟩⟩,⟨⟨⟨(R u4 Z161 4),(R u49 Z2694 49),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u80 Z810 80),Z3325,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u89 Z1474 89),Z3896,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R u105 Z2146 105)⟩,⟨⟨Z292,Z2832,Z292,Z292⟩,⟨(R u116 Z1019 116),Z3467,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z1600 u96 96),Z2267⟩,⟨⟨Z478,(R Z3049 u121 121),Z478,Z478⟩,⟨(R Z1171 u24 24),Z3632,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u116 Z1858 116),Z2375⟩,⟨⟨(R Z640 u9 9),Z3191,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u89 Z1322 89),Z3774,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2005,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2586 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z691,(R Z3233 u64 64),Z691,Z691⟩,⟨(R u89 Z1378 89),Z3830,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2060⟩,⟨⟨(R u65 Z227 65),Z2747,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z906 u17 17),Z3373,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u32 Z1513 32),Z2195⟩,⟨⟨Z317,Z2946,Z317,Z317⟩,⟨Z1071,Z3525,Z1071,Z1071⟩,Z1750,(R u105 Z2303 105)⟩,⟨⟨Z518,Z3105,Z518,Z518⟩,⟨Z1198,Z3677,Z1198,Z1198⟩,(R Z1923 u97 97),Z2401⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u116 Z2660 116),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z724,Z3258,Z724,Z724⟩,⟨(R u32 Z1411 32),Z3859,(R u32 Z1411 32),(R u32 Z1411 32)⟩,Z2076⟩,⟨⟨Z259,Z2794,Z259,Z259⟩,⟨Z941,Z3417,Z941,Z941⟩,(R Z1547 u96 96),Z2231⟩,⟨⟨Z341,Z2988,Z341,Z341⟩,⟨(R Z1119 u24 24),Z3560,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1782,Z2338⟩,⟨⟨Z556,Z3139,Z556,Z556⟩,⟨(R Z1253 u96 96),Z3716,(R Z1253 u96 96),(R Z1253 u96 96)⟩,Z1952,Z2427⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u116 Z2676 116),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u80 Z753 80),(R Z3312 u96 96),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1447,Z3875,Z1447,Z1447⟩,(R u41 Z2119 41)⟩,⟨⟨Z277,Z2817,Z277,Z277⟩,⟨Z980,Z3447,Z980,Z980⟩,Z1569,Z2255⟩,⟨⟨Z383,Z3018,Z383,Z383⟩,⟨Z1148,Z3608,Z1148,Z1148⟩,(R Z1817 u97 97),Z2363⟩,⟨⟨(R u80 Z604 80),Z3176,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u25 Z1295 25),Z3758,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1993,(R u80 Z2471 80)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z2705,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u80 Z818 80),Z3331,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u89 Z1484 89),Z3902,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u105 Z2151 105)⟩,⟨⟨Z297,Z2836,Z297,Z297⟩,⟨(R u116 Z1028 116),Z3495,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R u32 (R Z1628 u24 24) 32) u64 64),Z2271⟩,⟨⟨(R Z484 u9 9),Z3068,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1175,Z3644,Z1175,Z1175⟩,Z1874,Z2381⟩,⟨⟨Z647,(R Z3205 u118 118),Z647,Z647⟩,⟨Z1341,Z3792,Z1341,Z1341⟩,Z2014,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2530 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z669 u73 73),(R Z3210 u118 118),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u25 Z1352 25),Z3814,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z2019⟩,⟨⟨(R u1 Z201 1),(R u113 Z2725 113),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z3341,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u89 Z1492 89),Z3910,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2171 41)⟩,⟨⟨Z303,(R (R (R Z2863 u24 24) u40 40) u52 52),Z303,Z303⟩,⟨Z1044,Z3505,Z1044,Z1044⟩,Z1712,(R u41 Z2277 41)⟩,⟨⟨Z500,(R (R Z3077 u52 52) u64 64),Z500,Z500⟩,⟨Z1182,Z3654,Z1182,Z1182⟩,(R Z1896 u33 33),Z2387⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2591 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z697 u16 16),Z3239,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1392,Z3845,Z1392,Z1392⟩,Z2065⟩,⟨⟨(R u65 Z238 65),Z2752,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z922,Z3385,Z922,Z922⟩,Z1518,(R u105 Z2207 105)⟩,⟨⟨Z326,Z2962,Z326,Z326⟩,⟨Z1084,Z3534,Z1084,Z1084⟩,Z1756,(R u105 Z2314 105)⟩,⟨⟨Z531,Z3114,Z531,Z531⟩,⟨Z1231,Z3684,Z1231,Z1231⟩,Z1934,Z2411⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u116 Z2665 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z740,Z3263,Z740,Z740⟩,⟨Z1428,Z3864,Z1428,Z1428⟩,Z2082⟩,⟨⟨Z264,Z2802,Z264,Z264⟩,⟨Z955,Z3425,Z955,Z955⟩,(R u32 Z1555 32),Z2236⟩,⟨⟨Z346,(R Z2996 u121 121),Z346,Z346⟩,⟨Z1126,Z3572,Z1126,Z1126⟩,Z1797,Z2343⟩,⟨⟨(R u4 Z567 4),(R Z3154 u121 121),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u89 Z1272 89),Z3725,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1965,Z2436⟩⟩,⟨⟨⟨(R u4 Z154 4),Z2681,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u80 Z758 80),Z3318,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u25 Z1458 25),Z3880,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u41 Z2124 41)⟩,⟨⟨Z285,Z2822,Z285,Z285⟩,⟨(R Z988 u81 81),Z3455,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1593,Z2260⟩,⟨⟨(R u80 Z399 80),Z3031,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1164,Z3614,Z1164,Z1164⟩,Z1845,Z2368⟩,⟨⟨Z621,(R Z3181 u64 64),Z621,Z621⟩,⟨(R u89 Z1315 89),Z3763,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1998 u40 40),(R u80 Z2479 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u116 (R u113 Z2550 113) 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z677,Z3226,Z677,Z677⟩,⟨(R u25 Z1356 25),Z3822,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2026⟩,⟨⟨(R u1 Z211 1),Z2737,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z894,Z3359,Z894,Z894⟩,⟨(R u32 Z1503 32),Z3916,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2177⟩,⟨⟨Z307,(R u116 Z2871 116),Z307,Z307⟩,⟨Z1056,Z3512,Z1056,Z1056⟩,Z1727,(R u41 Z2287 41)⟩,⟨⟨(R Z506 u73 73),Z3082,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1187,Z3661,Z1187,Z1187⟩,Z1901,Z2391⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u80 Z708 80),Z3246,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u32 Z1401 32),Z3850,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2069⟩,⟨⟨Z249,Z2759,Z249,Z249⟩,⟨Z926,Z3394,Z926,Z926⟩,Z1534,(R u105 Z2211 105)⟩,⟨⟨Z331,(R Z2968 u57 57),Z331,Z331⟩,⟨Z1103,Z3540,Z1103,Z1103⟩,(R Z1762 u97 97),(R u105 Z2321 105)⟩,⟨⟨Z543,(R Z3127 u57 57),Z543,Z543⟩,⟨Z1239,Z3699,Z1239,Z1239⟩,(R Z1945 u40 40),Z2417⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u116 Z2669 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z744,Z3295,Z744,Z744⟩,⟨Z1435,Z3868,Z1435,Z1435⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z268,Z2806,Z268,Z268⟩,⟨Z967,Z3434,Z967,Z967⟩,(R u32 Z1559 32),Z2240⟩,⟨⟨Z351,Z3005,Z351,Z351⟩,⟨Z1138,Z3585,Z1138,Z1138⟩,Z1801,Z2347⟩,⟨⟨(R u4 Z580 4),Z3163,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1288,Z3733,Z1288,Z1288⟩,(R Z1973 u118 118),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u49 Z2688 49),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u80 Z805 80),Z3322,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u25 Z1465 25),Z3885,(R u25 Z1465 25),(R u25 Z1465 25)⟩,Z2143⟩,⟨⟨Z289,Z2829,Z289,Z289⟩,⟨(R (R Z1011 u24 24) u52 52),Z3462,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1597,Z2264⟩,⟨⟨Z471,Z3043,Z471,Z471⟩,⟨Z1168,Z3618,Z1168,Z1168⟩,(R u116 Z1852 116),Z2372⟩,⟨⟨Z633,Z3187,Z633,Z633⟩,⟨(R u89 Z1319 89),Z3769,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z2002 u40 40),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u113 Z2557 113),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z688,Z3230,Z688,Z688⟩,⟨(R u89 Z1369 89),Z3827,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2057⟩,⟨⟨(R u65 Z221 65),Z2744,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z901,Z3368,Z901,Z901⟩,Z1510,(R u41 Z2184 41)⟩,⟨⟨Z314,(R u116 Z2884 116),Z314,Z314⟩,⟨(R Z1067 u17 17),Z3521,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1736 u33 33),(R u41 Z2294 41)⟩,⟨⟨(R Z510 u73 73),(R u116 Z3092 116),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1195,Z3670,Z1195,Z1195⟩,Z1911,Z2398⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u113 Z2616 113),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u80 Z712 80),Z3251,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u32 Z1406 32),Z3855,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2073⟩,⟨⟨Z256,Z2791,Z256,Z256⟩,⟨(R Z933 u81 81),Z3412,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1544,Z2228⟩,⟨⟨Z335,Z2983,Z335,Z335⟩,⟨(R Z1116 u24 24),Z3555,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1771,Z2332⟩,⟨⟨Z547,Z3133,Z547,Z547⟩,⟨(R Z1248 u96 96),Z3706,(R Z1248 u96 96),(R Z1248 u96 96)⟩,Z1949,Z2424⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u116 Z2673 116),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z748 u16 16),Z3302,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1442 u96 96),Z3872,(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z273,Z2813,Z273,Z273⟩,⟨Z971,Z3443,Z971,Z971⟩,(R u32 Z1563 32),Z2245⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3009,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1145 u118 118),Z3598,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R Z1812 u97 97),Z2357⟩,⟨⟨(R u80 Z592 80),Z3167,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u25 Z1292 25),Z3753,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1977,(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u4 Z162 4),(R u49 Z2698 49),(R u4 Z162 4),(R u4 Z162 4)⟩,⟨(R u80 Z812 80),Z3326,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u89 Z1478 89),Z3897,(R u89 Z1478 89),(R u89 Z1478 89)⟩,(R u105 Z2148 105)⟩,⟨⟨Z293,Z2833,Z293,Z293⟩,⟨(R u116 Z1022 116),Z3488,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z1602 u96 96),Z2268⟩,⟨⟨(R Z480 u9 9),Z3052,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1172 u24 24),Z3637,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1866 u68 68),Z2377⟩,⟨⟨(R Z641 u9 9),Z3194,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u89 Z1323 89),Z3776,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z2006,(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u49 Z2587 49),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z692 u16 16),(R Z3234 u64 64),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u89 Z1379 89),Z3831,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2061⟩,⟨⟨(R u65 Z231 65),Z2748,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z907 u17 17),Z3375,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u32 Z1514 32),(R u105 Z2197 105)⟩,⟨⟨Z318,Z2957,Z318,Z318⟩,⟨Z1072,Z3528,Z1072,Z1072⟩,Z1751,(R u105 Z2307 105)⟩,⟨⟨Z519,Z3107,Z519,Z519⟩,⟨Z1199,Z3679,Z1199,Z1199⟩,Z1924,Z2402⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u116 Z2661 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z736,Z3259,Z736,Z736⟩,⟨(R u32 Z1412 32),Z3860,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2077⟩,⟨⟨Z260,Z2795,Z260,Z260⟩,⟨Z942,Z3418,Z942,Z942⟩,(R Z1549 u96 96),Z2232⟩,⟨⟨Z342,Z2989,Z342,Z342⟩,⟨Z1120,Z3561,Z1120,Z1120⟩,Z1784,Z2339⟩,⟨⟨(R Z559 u73 73),Z3140,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u25 Z1256 25),Z3718,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1955,Z2428⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u116 Z2677 116),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u80 Z754 80),(R Z3313 u96 96),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u25 Z1448 25),Z3876,(R u25 Z1448 25),(R u25 Z1448 25)⟩,(R u41 Z2120 41)⟩,⟨⟨Z281,Z2818,Z281,Z281⟩,⟨Z981,Z3449,Z981,Z981⟩,Z1571,Z2256⟩,⟨⟨(R u80 Z387 80),(R Z3021 u57 57),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1160,Z3609,Z1160,Z1160⟩,Z1818,Z2364⟩,⟨⟨(R u80 Z610 80),Z3177,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u25 Z1296 25),Z3759,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1994,Z2472⟩⟩,⟨⟨⟨Z194,(R u113 Z2718 113),Z194,Z194⟩,⟨(R u80 Z821 80),Z3333,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u89 Z1485 89),Z3903,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R u105 Z2152 105)⟩,⟨⟨Z298,Z2839,Z298,Z298⟩,⟨(R u116 Z1030 116),Z3496,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),Z2272⟩,⟨⟨Z496,(R (R Z3073 u52 52) u64 64),Z496,Z496⟩,⟨Z1176,Z3647,Z1176,Z1176⟩,Z1875,Z2382⟩,⟨⟨Z652,(R Z3206 u118 118),Z652,Z652⟩,⟨(R u25 Z1342 25),Z3803,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z2015,Z2522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2531 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z670 u73 73),Z3211,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1353 25),Z3817,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2020⟩,⟨⟨(R u1 Z205 1),(R u113 Z2726 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u80 Z828 80) u96 96),Z3351,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1497,Z3911,Z1497,Z1497⟩,(R u41 Z2172 41)⟩,⟨⟨Z304,(R (R (R Z2864 u24 24) u40 40) u64 64),Z304,Z304⟩,⟨Z1045,Z3506,Z1045,Z1045⟩,Z1723,(R u41 Z2281 41)⟩,⟨⟨Z501,(R (R Z3078 u52 52) u64 64),Z501,Z501⟩,⟨Z1183,Z3656,Z1183,Z1183⟩,(R Z1897 u33 33),Z2388⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2600 u52 52),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u80 Z698 80),Z3240,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1394,Z3847,Z1394,Z1394⟩,Z2066⟩,⟨⟨(R u65 Z239 65),Z2753,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z923,Z3388,Z923,Z923⟩,Z1519,(R u105 Z2208 105)⟩,⟨⟨Z328,Z2964,Z328,Z328⟩,⟨(R Z1093 u81 81),Z3536,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1757,(R u105 Z2315 105)⟩,⟨⟨Z532,Z3115,Z532,Z532⟩,⟨Z1233,Z3686,Z1233,Z1233⟩,Z1941,Z2413⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u116 Z2666 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z741,Z3291,Z741,Z741⟩,⟨Z1429,Z3865,Z1429,Z1429⟩,(R u41 Z2085 41)⟩,⟨⟨Z265,Z2803,Z265,Z265⟩,⟨Z956,Z3427,Z956,Z956⟩,(R u32 Z1556 32),Z2237⟩,⟨⟨Z347,(R Z2997 u121 121),Z347,Z347⟩,⟨Z1127,Z3575,Z1127,Z1127⟩,Z1798,Z2344⟩,⟨⟨(R u4 Z573 4),(R Z3156 u121 121),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u89 Z1273 89),Z3726,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1968,(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u49 Z2682 49),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u80 Z760 80),Z3319,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u25 Z1459 25),Z3881,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2125 41)⟩,⟨⟨Z286,Z2823,Z286,Z286⟩,⟨Z989,Z3456,Z989,Z989⟩,Z1594,Z2261⟩,⟨⟨(R Z402 u68 68),Z3032,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1165,Z3615,Z1165,Z1165⟩,(R u116 Z1847 116),Z2369⟩,⟨⟨Z622,(R Z3182 u64 64),Z622,Z622⟩,⟨(R u89 Z1316 89),Z3764,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1999 u40 40),(R u80 Z2480 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u116 (R u113 Z2551 113) 116),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z679,Z3227,Z679,Z679⟩,⟨(R u25 Z1357 25),Z3823,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2027⟩,⟨⟨(R u1 Z212 1),Z2738,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z895,Z3361,Z895,Z895⟩,(R u32 Z1504 32),(R u41 Z2181 41)⟩,⟨⟨Z308,(R u116 Z2872 116),Z308,Z308⟩,⟨Z1057,Z3514,Z1057,Z1057⟩,Z1731,(R u41 Z2288 41)⟩,⟨⟨(R Z507 u73 73),(R u116 Z3086 116),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1190,Z3665,Z1190,Z1190⟩,Z1905,Z2392⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 (R u113 Z2605 113) 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 Z709 80),Z3247,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1403,Z3852,Z1403,Z1403⟩,Z2070⟩,⟨⟨Z250,Z2787,Z250,Z250⟩,⟨Z927,Z3395,Z927,Z927⟩,Z1535,(R u105 Z2212 105)⟩,⟨⟨Z332,(R Z2969 u57 57),Z332,Z332⟩,⟨Z1105,Z3542,Z1105,Z1105⟩,(R Z1763 u97 97),Z2326⟩,⟨⟨Z544,(R Z3128 u57 57),Z544,Z544⟩,⟨Z1240,Z3701,Z1240,Z1240⟩,(R Z1946 u40 40),Z2418⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u116 Z2670 116),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z745 u16 16),Z3296,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1436,Z3869,Z1436,Z1436⟩,(R u105 Z2101 105)⟩,⟨⟨Z269,Z2807,Z269,Z269⟩,⟨Z968,Z3437,Z968,Z968⟩,(R u32 Z1560 32),Z2241⟩,⟨⟨Z352,Z3006,Z352,Z352⟩,⟨Z1142,Z3587,Z1142,Z1142⟩,Z1808,Z2348⟩,⟨⟨Z581,Z3164,Z581,Z581⟩,⟨(R u25 Z1289 25),Z3735,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1974 u118 118),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R u49 Z2692 49),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u80 Z807 80),Z3323,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u25 Z1466 25),Z3886,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u105 Z2144 105)⟩,⟨⟨Z290,Z2830,Z290,Z290⟩,⟨Z1016,Z3464,Z1016,Z1016⟩,Z1598,Z2265⟩,⟨⟨Z472,Z3044,Z472,Z472⟩,⟨(R Z1169 u24 24),Z3619,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1855,Z2373⟩,⟨⟨Z634,Z3188,Z634,Z634⟩,⟨(R u89 Z1320 89),Z3771,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z2003,(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u113 Z2558 113),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z689,Z3231,Z689,Z689⟩,⟨(R u89 Z1370 89),Z3828,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2058⟩,⟨⟨(R u65 Z225 65),Z2745,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z902,Z3370,Z902,Z902⟩,(R u32 Z1511 32),(R u41 Z2185 41)⟩,⟨⟨Z315,(R u116 Z2885 116),Z315,Z315⟩,⟨(R Z1068 u17 17),Z3522,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1737 u33 33),(R u41 Z2295 41)⟩,⟨⟨Z512,(R u116 Z3093 116),Z512,Z512⟩,⟨Z1196,Z3672,Z1196,Z1196⟩,Z1913,Z2399⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u113 Z2617 113),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u80 Z713 80),Z3252,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u32 Z1407 32),Z3856,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2074⟩,⟨⟨Z257,Z2792,Z257,Z257⟩,⟨(R Z934 u81 81),Z3413,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1545,Z2229⟩,⟨⟨Z336,Z2984,Z336,Z336⟩,⟨(R Z1117 u24 24),Z3557,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1772,Z2333⟩,⟨⟨Z548,Z3134,Z548,Z548⟩,⟨(R Z1249 u96 96),Z3708,(R Z1249 u96 96),(R Z1249 u96 96)⟩,(R Z1950 u40 40),Z2425⟩⟩,⟨⟨⟨(R u4 Z147 4),(R u116 Z2674 116),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z749 u16 16),Z3304,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1445 u96 96),Z3873,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2117⟩,⟨⟨Z275,Z2815,Z275,Z275⟩,⟨Z972,Z3445,Z972,Z972⟩,Z1567,Z2247⟩,⟨⟨(R u80 Z381 80),Z3016,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1146 u118 118),Z3601,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1814 u97 97),Z2358⟩,⟨⟨(R u80 Z597 80),Z3168,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u25 Z1293 25),Z3755,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1991,(R u80 Z2468 80)⟩⟩,⟨⟨⟨(R u4 Z163 4),(R u49 Z2699 49),(R u4 Z163 4),(R u4 Z163 4)⟩,⟨(R u80 Z814 80),Z3327,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u89 Z1479 89),Z3898,(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u105 Z2149 105)⟩,⟨⟨Z294,Z2834,Z294,Z294⟩,⟨(R u116 Z1024 116),Z3491,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u32 Z1607 32),Z2269⟩,⟨⟨(R Z481 u9 9),Z3055,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1173 u24 24),Z3639,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1871,Z2378⟩,⟨⟨(R Z643 u9 9),Z3200,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u89 Z1324 89),Z3778,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z2007,(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u49 Z2588 49),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z693 u16 16),(R Z3235 u64 64),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1380 89),Z3832,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2062⟩,⟨⟨(R u65 Z232 65),Z2749,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z908 u17 17),Z3378,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u32 Z1515 32),(R u105 Z2198 105)⟩,⟨⟨Z319,Z2958,Z319,Z319⟩,⟨Z1077,Z3530,Z1077,Z1077⟩,Z1753,(R u105 Z2308 105)⟩,⟨⟨Z522,Z3108,Z522,Z522⟩,⟨Z1200,Z3680,Z1200,Z1200⟩,Z1930,Z2403⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u116 Z2662 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z737,Z3260,Z737,Z737⟩,⟨(R u32 Z1413 32),Z3861,(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2078⟩,⟨⟨Z261,Z2796,Z261,Z261⟩,⟨Z943,Z3420,Z943,Z943⟩,(R Z1550 u96 96),Z2233⟩,⟨⟨Z343,Z2990,Z343,Z343⟩,⟨(R Z1121 u24 24),Z3564,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1789 u33 33),Z2340⟩,⟨⟨(R Z561 u73 73),Z3145,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u25 Z1257 25),Z3719,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1957,Z2430⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u116 Z2678 116),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u80 Z755 80),(R Z3315 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u25 Z1452 25),Z3877,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u41 Z2121 41)⟩,⟨⟨Z282,Z2819,Z282,Z282⟩,⟨(R Z984 u81 81),Z3451,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1572,Z2257⟩,⟨⟨(R u80 Z388 80),(R Z3023 u57 57),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1161,Z3610,Z1161,Z1161⟩,(R u4 Z1827 4),Z2365⟩,⟨⟨(R Z615 u68 68),Z3178,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u25 Z1297 25),Z3760,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1995,(R u80 Z2474 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u113 Z2719 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u80 Z824 80) u96 96),Z3335,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,⟨(R u89 Z1486 89),Z3907,(R u89 Z1486 89),(R u89 Z1486 89)⟩,(R u105 Z2153 105)⟩,⟨⟨Z299,Z2840,Z299,Z299⟩,⟨(R u116 Z1033 116),Z3498,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z2274⟩,⟨⟨Z497,(R (R Z3074 u52 52) u64 64),Z497,Z497⟩,⟨Z1177,Z3649,Z1177,Z1177⟩,Z1880,Z2384⟩,⟨⟨Z658,Z3207,Z658,Z658⟩,⟨(R u25 Z1343 25),Z3809,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z2016,(R u49 Z2527 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
