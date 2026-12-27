import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s700251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69825498701911) (lf 57349) (lf 57349)) (node (lf 31337759301653) (lf 69827377979499) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015240155279) (lf 3342661) (lf 105015240155279) (lf 105015240155279)) (lf 112713432342661)) (node (node (lf 40134926016521) (lf 16443547845) (lf 40134926016521) (lf 40134926016521)) (node (lf 85837127663781805736230924) (lf 9408965512754617893054) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9002857885867424645268) (lf 3457387) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1053962173263995018)) (node (node (lf 80999653353768227677749252) (lf 16980418765) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741763391493) (lf 3514795) (lf 24741763391493) (lf 24741763391493)) (node (lf 4094124059) (lf 1687630) (lf 4094124059) (lf 4094124059)) (lf 745557)) (node (node (lf 1187857) (lf 66528305913909) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 3227941) (lf 792726454291169416) (lf 792726454291169416)) (lf 69823216705583) (lf 6241869899))) (node (node (node (lf 4630814725) (lf 123710025195679) (lf 4630814725) (lf 4630814725)) (node (lf 84122774184073) (lf 1135045110511911098) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526737) (lf 3260753) (lf 97318524526737) (lf 97318524526737)) (lf 56630687883271)) (node (node (lf 110512261111941) (lf 15503777959) (lf 110512261111941) (lf 110512261111941)) (node (lf 52228882915351) (lf 70926889525313) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292327) (lf 3277173) (lf 12819292327) (lf 12819292327)) (lf 13758931085)) (node (node (lf 112710479093893) (lf 69826572574799) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905424130181) (lf 3244301) (lf 125905424130181) (lf 125905424130181)) (lf 9224227824150619963546) (lf 7852433429)) (node (node (lf 29139004497941) (lf 1135041811574325428) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082665643) (lf 3195179) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 14967070875))) (node (node (node (lf 4764803079) (lf 9371954918371161194654) (lf 4764803079) (lf 4764803079)) (node (lf 10404224882845128286218) (lf 141304224522429) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 132503030800529) (lf 3178841) (lf 132503030800529) (lf 132503030800529)) (lf 1035945575865442438)) (node (node (lf 1812062219) (lf 62129453998121) (lf 1812062219) (lf 1812062219)) (node (lf 105014031999119) (lf 141304224751857) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023605) (lf 3162491) (lf 66524816023605) (lf 66524816023605)) (lf 122609439662223)) (node (node (lf 25840603766799) (lf 140203907735783) (lf 25840603766799) (lf 25840603766799)) (node (lf 100617059377319) (lf 3211543) (lf 100617059377319) (lf 100617059377319)) (lf 68723570810909) (lf 6376054807)) (node (node (lf 117108257235077) (lf 136905775440087) (lf 117108257235077) (lf 117108257235077)) (node (lf 1351112876580225060) (lf 3522863) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 11806492703664705601568) (lf 53332555702301))) (node (node (node (lf 13356032135) (lf 194620672491620) (lf 13356032135) (lf 13356032135)) (node (lf 981886983952621706) (lf 69826438225983) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094107701) (lf 3162467) (lf 4094107701) (lf 4094107701)) (lf 13490487432)) (node (node (lf 7453250302387237781643) (lf 16040943787) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35736342749201) (lf 3195139) (lf 35736342749201) (lf 35736342749201)) (node (lf 136902151184565) (lf 3383707) (lf 136902151184565) (lf 136902151184565)) (lf 6510206993)) (node (node (lf 113809185431687) (lf 9372026984762097385646) (lf 113809185431687) (lf 113809185431687)) (node (lf 57728185999399) (lf 3375389) (lf 57728185999399) (lf 57728185999399)) (lf 9298023808194401697964) (lf 66526426882073)) (node (node (lf 47832447049751) (lf 66528305946681) (lf 47832447049751) (lf 47832447049751)) (node (lf 1433647) (lf 3359035) (lf 1433647) (lf 1433647)) (lf 1153027620231151792) (lf 123709890863261)))) (node (node (node (node (lf 1106053) (lf 69825498701855) (lf 1106053) (lf 1106053)) (node (lf 48932092846103) (lf 68727732002875) (lf 48932092846103) (lf 48932092846103)) (node (lf 131404458746027) (lf 3342663) (lf 131404458746027) (lf 131404458746027)) (lf 125908377247941)) (node (node (lf 79791760605869319544422404) (lf 7986815079) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121506572181645) (lf 70927023841377) (lf 121506572181645) (lf 121506572181645)) (node (lf 7986421815) (lf 3260783) (lf 7986421815) (lf 7986421815)) (lf 5167996941)) (node (node (lf 95117487743115) (lf 1135039063198040236) (lf 95117487743115) (lf 95117487743115)) (node (lf 55528088969221) (lf 3383707) (lf 55528088969221) (lf 55528088969221)) (node (lf 8254873643) (lf 2064508) (lf 8254873643) (lf 8254873643)) (lf 1794261)) (node (node (lf 10035172900632860393480) (lf 64328208916533) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1400875) (lf 3162407) (lf 1400875) (lf 1400875)) (lf 69823216672799) (lf 8255168603))) (node (node (node (lf 11074084997) (lf 140202833862863) (lf 11074084997) (lf 11074084997)) (node (lf 828746454143238280) (lf 68727731888189) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849705) (lf 3227987) (lf 132503030849705) (lf 132503030849705)) (lf 12027736550504854511622)) (node (node (lf 110512261243017) (lf 62129454243881) (lf 110512261243017) (lf 110512261243017)) (node (lf 34636696838159) (lf 70926620958785) (lf 34636696838159) (lf 34636696838159)) (node (lf 16577388711) (lf 3211639) (lf 16577388711) (lf 16577388711)) (lf 5302181903)) (node (node (lf 7526974222789667537028) (lf 69826438324271) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1368103) (lf 3375377) (lf 1368103) (lf 1368103)) (lf 68723839311931) (lf 14832803989)) (node (node (lf 46732801155093) (lf 69827109511223) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816082649227) (lf 3326251) (lf 102816082649227) (lf 102816082649227)) (lf 140200551833759) (lf 9224371956933029609626))) (node (node (node (lf 2617434119) (lf 6510338137) (lf 2617434119) (lf 2617434119)) (node (lf 87421711769739) (lf 9445872513900345000124) (lf 87421711769739) (lf 87421711769739)) (node (lf 8855234388183685070992) (lf 3391835) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933166964745)) (node (node (lf 5033517067) (lf 1925227) (lf 5033517067) (lf 5033517067)) (node (lf 855771350710796430) (lf 141304224686273) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953443865) (lf 3244411) (lf 35737953443865) (lf 35737953443865)) (lf 999912930287337614)) (node (node (lf 43432789794827) (lf 140203907735727) (lf 43432789794827) (lf 43432789794827)) (node (lf 127004935774343) (lf 3375385) (lf 127004935774343) (lf 127004935774343)) (lf 139101174472891) (lf 14967038151)) (node (node (lf 954862087519273109) (lf 140204310192311) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1351112876580175884) (lf 3277107) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 106115691421873) (lf 68725718556701))) (node (node (node (lf 22541129293831) (lf 15705358564) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237069845) (lf 115457138711704186097745982) (lf 51129237069845) (lf 51129237069845)) (node (lf 7852171301) (lf 3309923) (lf 7852171301) (lf 7852171301)) (lf 12175256455500821782538)) (node (node (lf 24740957888523) (lf 16980517099) (lf 24740957888523) (lf 24740957888523)) (node (lf 35736342732825) (lf 3260675) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288604825) (lf 3506559) (lf 106115288604825) (lf 106115288604825)) (lf 5167980561)) (node (node (lf 96217938911371) (lf 1657395039200723048) (lf 96217938911371) (lf 96217938911371)) (node (lf 10920940896786378440740) (lf 3490077) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 9298023808193998979228) (lf 66526426865737)) (node (node (lf 100615985504407) (lf 113643749955258445950812216) (lf 100615985504407) (lf 100615985504407)) (node (lf 61027123585067) (lf 3375425) (lf 61027123585067) (lf 61027123585067)) (lf 55530505183301) (lf 139103053717661)))) (node (node (node (node (lf 1089541) (lf 69825364418639) (lf 1089541) (lf 1089541)) (node (lf 31337759285257) (lf 69827243499579) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010555477762724118670) (lf 3260747) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1026937276696404100)) (node (node (lf 92919001325703) (lf 7449927719) (lf 92919001325703) (lf 92919001325703)) (node (lf 990895282651873428) (lf 70927023808577) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3691307031) (lf 3408241) (lf 3691307031) (lf 3691307031)) (lf 121509793849541)) (node (node (lf 112711552835723) (lf 1135039062795190444) (lf 112711552835723) (lf 112711552835723)) (node (lf 10773132750418941878276) (lf 3178761) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12685107371) (lf 6241853525)) (node (node (lf 97316510998665) (lf 139104933028069) (lf 97316510998665) (lf 97316510998665)) (node (lf 32438613270539) (lf 3309863) (lf 32438613270539) (lf 32438613270539)) (lf 140200686117051) (lf 8255135771))) (node (node (node (lf 13221601413) (lf 122610245034143) (lf 13221601413) (lf 13221601413)) (node (lf 101165338640520) (lf 14020102025499227422780) (lf 101165338640520) (lf 101165338640520)) (node (lf 106114751766697) (lf 3391829) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679)) (node (node (lf 7379454317793297612932) (lf 66528037642341) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 86441664369572614550798358) (lf 141304359002337) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558569) (lf 3309943) (lf 35737953558569) (lf 35737953558569)) (lf 100949364644899552838074382)) (node (node (lf 7527046286980976582788) (lf 61029808201775) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 30239321546759) (lf 3490065) (lf 30239321546759) (lf 30239321546759)) (lf 35738221977645) (lf 1098999269653250196)) (node (node (lf 10182836931263069331460) (lf 69826975031351) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1053944578930204810) (lf 3457325) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 9371810785588751548574) (lf 53332555816989))) (node (node (node (lf 10134560903) (lf 140752589668572) (lf 10134560903) (lf 10134560903)) (node (lf 120407060603019) (lf 69827243729007) (lf 120407060603019) (lf 120407060603019)) (node (lf 483381) (lf 3318163) (lf 483381) (lf 483381)) (lf 5973286921)) (node (node (lf 11476770955) (lf 7181262891) (lf 11476770955) (lf 11476770955)) (node (lf 999903581552427150) (lf 141303956119745) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115288719529) (lf 3375485) (lf 106115288719529) (lf 106115288719529)) (lf 5302231113)) (node (node (lf 43433863667727) (lf 131407411798191) (lf 43433863667727) (lf 43433863667727)) (node (lf 1035923583082487942) (lf 3490073) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557138589) (lf 14430036119)) (node (node (lf 17044108140551) (lf 2039929) (lf 17044108140551) (lf 17044108140551)) (node (lf 12684992683) (lf 3424565) (lf 12684992683) (lf 12684992683)) (lf 141300197744817) (lf 123709890977949))) (node (node (node (lf 40134925950983) (lf 7047258149) (lf 40134925950983) (lf 40134925950983)) (node (lf 33537050976269) (lf 141304358756543) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622757) (lf 3424613) (lf 12416622757) (lf 12416622757)) (lf 120410416455883)) (node (node (lf 24740152582149) (lf 16980467885) (lf 24740152582149) (lf 24740152582149)) (node (lf 53330676293661) (lf 3326211) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084382990303170461848) (lf 1277980) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7584096329)) (node (node (lf 113810124955783) (lf 17248952497) (lf 113810124955783) (lf 113810124955783)) (node (lf 92919941079177) (lf 3440927) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 118208171532423) (lf 141303956283577) (lf 118208171532423) (lf 118208171532423)) (node (lf 61026049777679) (lf 3506497) (lf 61026049777679) (lf 61026049777679)) (lf 55530505150469) (lf 9298167940976811278492)))) (node (node (node (node (lf 1409392645) (lf 105785658228184424664186958) (lf 1409392645) (lf 1409392645)) (node (lf 84628054144109948558278664) (lf 140204713140443) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8781505959783715618958) (lf 3359055) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 56630687899719)) (node (node (lf 92918464454789) (lf 16040911047) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636831121435) (lf 70926889590897) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819308727) (lf 3506545) (lf 12819308727) (lf 12819308727)) (lf 121509793849485)) (node (node (lf 95118293082253) (lf 62129856929839) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413531813) (lf 3358987) (lf 99517413531813) (lf 99517413531813)) (lf 12819325083) (lf 7852499029)) (node (node (lf 96766755192968) (lf 136905641074869) (lf 96766755192968) (lf 96766755192968)) (node (lf 58827026554891) (lf 3424553) (lf 58827026554891) (lf 58827026554891)) (lf 106115691307167) (lf 16846135515))) (node (node (node (lf 7231862348606289805445) (lf 140202699579551) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32437673631771) (lf 139105067049149) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 3424599) (lf 132504104607917) (lf 132504104607917)) (lf 118211393151111)) (node (node (lf 1006739467) (lf 66527500738601) (lf 1006739467) (lf 1006739467)) (node (lf 87421577519247) (lf 141304358969537) (lf 87421577519247) (lf 87421577519247)) (node (lf 66524279136297) (lf 3449251) (lf 66524279136297) (lf 66524279136297)) (lf 131406606491851)) (node (node (lf 43431850270731) (lf 110621361574202983892762670) (lf 43431850270731) (lf 43431850270731)) (node (lf 56628003266567) (lf 3227925) (lf 56628003266567) (lf 56628003266567)) (lf 68723839311917) (lf 7986683991)) (node (node (lf 86321931657349) (lf 13798732086115580952630) (lf 86321931657349) (lf 86321931657349)) (node (lf 24741897609229) (lf 3408175) (lf 24741897609229) (lf 24741897609229)) (lf 1581121) (lf 53332555767885))) (node (node (node (lf 11208351879) (lf 17181712604) (lf 11208351879) (lf 11208351879)) (node (lf 120409073901723) (lf 69827243532351) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532085) (lf 3473761) (lf 1532085) (lf 1532085)) (lf 13490503876)) (node (node (lf 13624270987) (lf 1925323) (lf 13624270987) (lf 13624270987)) (node (lf 53328528793629) (lf 9482770506747171569856) (lf 53328528793629) (lf 53328528793629)) (node (lf 136901614297257) (lf 3473789) (lf 136901614297257) (lf 136901614297257)) (lf 6510207049)) (node (node (lf 96216999387275) (lf 140203773255855) (lf 96216999387275) (lf 96216999387275)) (node (lf 31338833174565) (lf 3244315) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472861) (lf 66526963769431)) (node (node (lf 47830433718279) (lf 66528440295513) (lf 47830433718279) (lf 47830433718279)) (node (lf 12684992677) (lf 3424567) (lf 12684992677) (lf 12684992677)) (lf 141300197695665) (lf 123709890928845))) (node (node (node (lf 22541666164741) (lf 13134604255219358924836) (lf 22541666164741) (lf 22541666164741)) (node (lf 85837127537679366701088780) (lf 9445881521099734106302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16443220149) (lf 3424615) (lf 16443220149) (lf 16443220149)) (lf 129207314800843)) (node (node (lf 24740957888517) (lf 16175112365) (lf 24740957888517) (lf 24740957888517)) (node (lf 53330676293649) (lf 3424517) (lf 53330676293649) (lf 53330676293649)) (node (lf 9150449853405433495704) (lf 1425454) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 12396716463577138528272)) (node (node (lf 7600770206283894702214) (lf 68727597867093) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716168319113) (lf 3178785) (lf 101716168319113) (lf 101716168319113)) (lf 35738356146207) (lf 103971162662587912732344344)) (node (node (lf 963870386017198214) (lf 136905708437688) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11142328842320922066958) (lf 3195205) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 11953940565910847266820) (lf 53332690034767))))) (node (node (node (node (node (lf 90117) (lf 53332690001951) (lf 90117) (lf 90117)) (node (lf 48929945346069) (lf 69827377979483) (lf 48929945346069) (lf 48929945346069)) (node (lf 131404458762415) (lf 3211591) (lf 131404458762415) (lf 131404458762415)) (lf 125908377215173)) (node (node (lf 40134926082057) (lf 16443547813) (lf 40134926082057) (lf 40134926082057)) (node (lf 86322065875085) (lf 2105473) (lf 86322065875085) (lf 86322065875085)) (node (lf 1499191) (lf 3539307) (lf 1499191) (lf 1499191)) (lf 1053962173398212746)) (node (node (lf 81000833945388945089052676) (lf 16980418733) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528357437477) (lf 3522821) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341787) (lf 1835104) (lf 4228341787) (lf 4228341787)) (lf 745559)) (node (node (lf 9346855575561) (lf 68727329300565) (lf 9346855575561) (lf 9346855575561)) (node (lf 828755251310133384) (lf 3260709) (lf 828755251310133384) (lf 828755251310133384)) (lf 69823216705567) (lf 8255152219))) (node (node (node (lf 78582687194285503361908741) (lf 123710025162959) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101715094462613) (lf 2072701) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 3293521) (lf 132503030849709) (lf 132503030849709)) (lf 12027736550504854519879)) (node (node (lf 92919001391241) (lf 1108016365720617126) (lf 92919001391241) (lf 92919001391241)) (node (lf 34636696870927) (lf 70926889394241) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292311) (lf 3309941) (lf 12819292311) (lf 12819292311)) (lf 14832738445)) (node (node (lf 112711552835717) (lf 69826572574767) (lf 112711552835717) (lf 112711552835717)) (node (lf 1026915284316102788) (lf 3244303) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1548349) (lf 102762974726248130400518164)) (node (node (lf 46731190542357) (lf 2023543) (lf 46731190542357) (lf 46731190542357)) (node (lf 96218878664843) (lf 3244331) (lf 96218878664843) (lf 96218878664843)) (lf 140200551866527) (lf 16846119115))) (node (node (node (lf 1543626759) (lf 9371950412022486253726) (lf 1543626759) (lf 1543626759)) (node (lf 10404368998033204142090) (lf 16980549853) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 132504104607889) (lf 3211609) (lf 132504104607889) (lf 132504104607889)) (lf 1646665)) (node (node (lf 2885804043) (lf 66527500509225) (lf 2885804043) (lf 2885804043)) (node (lf 122606218043535) (lf 141304224751841) (lf 122606218043535) (lf 122606218043535)) (node (lf 31339638497305) (lf 3187075) (lf 31339638497305) (lf 31339638497305)) (lf 131405532684431)) (node (node (lf 43432789811215) (lf 132507192058063) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218610196615) (lf 3277079) (lf 96218610196615) (lf 96218610196615)) (lf 68723570745373) (lf 7986667591)) (node (node (lf 117110136316053) (lf 136905775440055) (lf 117110136316053) (lf 117110136316053)) (node (lf 1351104630041640972) (lf 3162419) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 11806492703664705568800) (lf 68725987057693))) (node (node (node (lf 7305658333200028598407) (lf 1892581) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1286173) (lf 115457138711704186634747998) (lf 1286173) (lf 1286173)) (node (lf 3825639461) (lf 3195235) (lf 3825639461) (lf 3825639461)) (lf 1663051)) (node (node (lf 1155085) (lf 16846250187) (lf 1155085) (lf 1155085)) (node (lf 53328528793617) (lf 3219847) (lf 53328528793617) (lf 53328528793617)) (node (lf 101716973658265) (lf 3408255) (lf 101716973658265) (lf 101716973658265)) (lf 7583948817)) (node (node (lf 96217938927759) (lf 9372022478413690945710) (lf 96217938927759) (lf 96217938927759)) (node (lf 57727112241161) (lf 3391773) (lf 57727112241161) (lf 57727112241161)) (lf 9298023808194401697948) (lf 53332287332425)) (node (node (lf 10256777044238889312262) (lf 66527500640313) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 25841409253391) (lf 3391803) (lf 25841409253391) (lf 25841409253391)) (lf 1153027620231119024) (lf 139103322218653)))) (node (node (node (node (lf 1138821) (lf 69825364451407) (lf 1138821) (lf 1138821)) (node (lf 18143619751945) (lf 68727731871803) (lf 18143619751945) (lf 18143619751945)) (node (lf 131404458746023) (lf 3424585) (lf 131404458746023) (lf 131404458746023)) (lf 117111747289221)) (node (node (lf 84122371432583) (lf 7047274567) (lf 84122371432583) (lf 84122371432583)) (node (lf 121508719730837) (lf 70927023841345) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228309031) (lf 3285391) (lf 4228309031) (lf 4228309031)) (lf 6241755205)) (node (node (lf 112709673787531) (lf 1080992568731861164) (lf 112709673787531) (lf 112709673787531)) (node (lf 29140078338053) (lf 3424519) (lf 29140078338053) (lf 29140078338053)) (node (lf 8254873627) (lf 2080894) (lf 8254873627) (lf 8254873627)) (lf 1794263)) (node (node (lf 79724190736521) (lf 13724936103172250566740) (lf 79724190736521) (lf 79724190736521)) (node (lf 32438747504683) (lf 3211559) (lf 32438747504683) (lf 32438747504683)) (lf 69823216607263) (lf 6376087579))) (node (node (node (lf 13221568645) (lf 123710025097375) (lf 13221568645) (lf 13221568645)) (node (lf 84122707067016) (lf 14020102025499227619420) (lf 84122707067016) (lf 84122707067016)) (node (lf 106114751783057) (lf 3277139) (lf 106114751783057) (lf 106114751783057)) (lf 118211393167559)) (node (node (lf 6198790635083801870468) (lf 66527500755017) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 52228882882575) (lf 70926084087873) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577388695) (lf 3228023) (lf 16577388695) (lf 16577388695)) (lf 7449862223)) (node (node (lf 7527046280383705464964) (lf 61030076637231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239724216359) (lf 3408145) (lf 30239724216359) (lf 30239724216359)) (lf 33539064438813) (lf 16443416773)) (node (node (lf 46731190509573) (lf 66528440148023) (lf 46731190509573) (lf 46731190509573)) (node (lf 129204361715851) (lf 3375405) (lf 129204361715851) (lf 129204361715851)) (lf 140200551768223) (lf 1810525))) (node (node (node (lf 4765048839) (lf 6510321753) (lf 4765048839) (lf 4765048839)) (node (lf 102815008792731) (lf 2089087) (lf 102815008792731) (lf 102815008792731)) (node (lf 8855301943827497320592) (lf 3490139) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57729259986953)) (node (node (lf 80396297311661228071944203) (lf 8255299691) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 999886538786652302) (lf 141304224555201) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 66524816023593) (lf 3277179) (lf 66524816023593) (lf 66524816023593)) (lf 1071970524325265550)) (node (node (lf 25840603750407) (lf 132507191861423) (lf 25840603750407) (lf 25840603750407)) (node (lf 127005875364007) (lf 3408153) (lf 127005875364007) (lf 127005875364007)) (lf 103916399599773) (lf 16577716439)) (node (node (lf 954862087250813060) (lf 1144050661371592886) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879686315) (lf 3309875) (lf 11879686315) (lf 11879686315)) (lf 141300197744829) (lf 68725718491165))) (node (node (node (lf 40133315338247) (lf 1876069) (lf 40133315338247) (lf 40133315338247)) (node (lf 33537051025421) (lf 115457138711701987074490430) (lf 33537051025421) (lf 33537051025421)) (node (lf 7852171285) (lf 3342691) (lf 7852171285) (lf 7852171285)) (lf 12175328513094859710474)) (node (node (lf 42333143932939) (lf 16175161549) (lf 42333143932939) (lf 42333143932939)) (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184553) (lf 3539327) (lf 136902151184553) (lf 136902151184553)) (lf 7584096333)) (node (node (lf 113810124955787) (lf 17248952559) (lf 113810124955787) (lf 113810124955787)) (node (lf 10920940888539839889416) (lf 3522845) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1564735) (lf 48933972287513)) (node (node (lf 118208171548823) (lf 113643749955258445145505848) (lf 118208171548823) (lf 118208171548823)) (node (lf 61026049810447) (lf 3408193) (lf 61026049810447) (lf 61026049810447)) (lf 55531042054213) (lf 139103053652125)))) (node (node (node (node (lf 1409359877) (lf 52232641437727) (lf 1409359877) (lf 1409359877)) (node (lf 48929945329673) (lf 13946297033705294348346) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959783715651750) (lf 3293515) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964839556)) (node (node (lf 110511187370119) (lf 7986798631) (lf 110511187370119) (lf 110511187370119)) (node (lf 990895282651873420) (lf 70927023743073) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7986405415) (lf 3441009) (lf 7986405415) (lf 7986405415)) (lf 13758980293)) (node (node (lf 86321394720901) (lf 1957999) (lf 86321394720901) (lf 86321394720901)) (node (lf 10773348923201055662084) (lf 3211529) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12685107355) (lf 5973385285)) (node (node (lf 79724123619464) (lf 139104933028053) (lf 79724123619464) (lf 79724123619464)) (node (lf 58827831877675) (lf 3326247) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 104576584825608357357895706))) (node (node (node (lf 11074183301) (lf 140202699612319) (lf 11074183301) (lf 11074183301)) (node (lf 101165338624136) (lf 14020102025498824769596) (lf 101165338624136) (lf 101165338624136)) (node (lf 97318390276241) (lf 3424597) (lf 97318390276241) (lf 97318390276241)) (lf 118210990497927)) (node (node (lf 7379454317793767399558) (lf 62129454227529) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 86441664369572614550798350) (lf 141304359002305) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35737953558553) (lf 3342711) (lf 35737953558553) (lf 35737953558553)) (lf 122609439695047)) (node (node (lf 1171471) (lf 69826438094895) (lf 1171471) (lf 1171471)) (node (lf 56627600613383) (lf 3522833) (lf 56627600613383) (lf 56627600613383)) (lf 35738221977629) (lf 1761367)) (node (node (lf 10182981046451145187332) (lf 65427854778423) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1053944579064422538) (lf 3506477) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 9371810785588751483038) (lf 68725718605901))) (node (node (node (lf 11208302727) (lf 15101313244) (lf 11208302727) (lf 11208302727)) (node (lf 120409073885339) (lf 69827243728991) (lf 120409073885339) (lf 120409073885339)) (node (lf 483383) (lf 3375457) (lf 483383) (lf 483383)) (lf 7047028745)) (node (node (lf 13624254603) (lf 13355992209000575352874) (lf 13624254603) (lf 13624254603)) (node (lf 18144022470681) (lf 141303419248833) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115288719513) (lf 3391869) (lf 106115288719513) (lf 106115288719513)) (lf 6510207053)) (node (node (lf 81605370651179753903570950) (lf 140203773452495) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1035927981128999046) (lf 3522841) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139101174472885) (lf 16577650839)) (node (node (lf 30238650343447) (lf 66528440393833) (lf 30238650343447) (lf 30238650343447)) (node (lf 11611234445) (lf 3506485) (lf 11611234445) (lf 11611234445)) (lf 106115557171377) (lf 139103053766861))) (node (node (node (lf 13745036271621) (lf 7852564549) (lf 13745036271621) (lf 13745036271621)) (node (lf 51129237020685) (lf 140204578889951) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622741) (lf 3457381) (lf 12416622741) (lf 12416622741)) (lf 129206509478091)) (node (node (lf 24740957921293) (lf 15772262573) (lf 24740957921293) (lf 24740957921293)) (node (lf 35736342700049) (lf 3350935) (lf 35736342700049) (lf 35736342700049)) (node (lf 9150449853405433594024) (lf 1294366) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6510157841)) (node (node (lf 113811198697607) (lf 140753663541424) (lf 113811198697607) (lf 113811198697607)) (node (lf 101716705222823) (lf 3473695) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 118209782210711) (lf 140754200477940) (lf 118209782210711) (lf 118209782210711)) (node (lf 61027123585039) (lf 3522881) (lf 61027123585039) (lf 61027123585039)) (lf 55531042021381) (lf 9298154428528259072156)))) (node (node (node (node (lf 2483134469) (lf 105785658223678075989245982) (lf 2483134469) (lf 2483134469)) (node (lf 84628054252200188107210772) (lf 140204713140411) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8781505959233624260750) (lf 3178833) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 47833655336967)) (node (node (lf 110510650499205) (lf 16040911015) (lf 110510650499205) (lf 110510650499205)) (node (lf 52229017165851) (lf 70926889590881) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416639143) (lf 3539313) (lf 12416639143) (lf 12416639143)) (lf 13758980237)) (node (node (lf 112710479126669) (lf 69826572574823) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119098552453) (lf 3391755) (lf 95119098552453) (lf 95119098552453)) (lf 16845889723) (lf 6241820693)) (node (node (lf 96766755176584) (lf 139104664461493) (lf 96766755176584) (lf 96766755176584)) (node (lf 10994736874783114616842) (lf 3457321) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 140200686117039) (lf 14832853147))) (node (node (node (lf 1105927) (lf 140202699514015) (lf 1105927) (lf 1105927)) (node (lf 50029859676187) (lf 17249050869) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030833297) (lf 3473751) (lf 132503030833297) (lf 132503030833297)) (lf 127007486173319)) (node (node (lf 1812045835) (lf 57731139051561) (lf 1812045835) (lf 1812045835)) (node (lf 105014032031895) (lf 141304358904033) (lf 105014032031895) (lf 105014032031895)) (node (lf 66524279136281) (lf 3473785) (lf 66524279136281) (lf 66524279136281)) (lf 122609439694991)) (node (node (lf 17043571204103) (lf 140203907735787) (lf 17043571204103) (lf 17043571204103)) (node (lf 56628540137479) (lf 3277077) (lf 56628540137479) (lf 56628540137479)) (lf 68723839311901) (lf 5973401623)) (node (node (lf 99516339658901) (lf 140204444672231) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538124898317) (lf 3440943) (lf 33538124898317) (lf 33538124898317)) (lf 11806208975238779568160) (lf 68725987057749))) (node (node (node (lf 13355835527) (lf 843877) (lf 13355835527) (lf 13355835527)) (node (lf 981871590655615114) (lf 69826975227999) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1532087) (lf 3490145) (lf 1532087) (lf 1532087)) (lf 110514207752328)) (node (node (lf 11476885643) (lf 1925291) (lf 11476885643) (lf 11476885643)) (node (lf 18144022437905) (lf 9482770506746634698944) (lf 18144022437905) (lf 18144022437905)) (node (lf 136901614297241) (lf 3506557) (lf 136901614297241) (lf 136901614297241)) (lf 7583948873)) (node (node (lf 113809185431691) (lf 9372026984762366017742) (lf 113809185431691) (lf 113809185431691)) (node (lf 22542605918217) (lf 3277083) (lf 22542605918217) (lf 22542605918217)) (lf 103915996946589) (lf 53332287348761)) (node (node (lf 47832447000599) (lf 66528440295481) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611185293) (lf 3473719) (lf 11611185293) (lf 11611185293)) (lf 869299194305118384) (lf 139103322218709))) (node (node (node (lf 40133852209157) (lf 2007269) (lf 40133852209157) (lf 40133852209157)) (node (lf 85837127663781805736280084) (lf 9445881521099733975230) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12148056213) (lf 3178857) (lf 12148056213) (lf 12148056213)) (lf 120410416439435)) (node (node (lf 42333143932933) (lf 16980517069) (lf 42333143932933) (lf 42333143932933)) (node (lf 87046200935750735069642768) (lf 3449251) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405299277976) (lf 1572928) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12396716473472877395984)) (node (node (lf 7600842271574581174410) (lf 68727597867061) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101716705222793) (lf 3211553) (lf 101716705222793) (lf 101716705222793)) (lf 69823350956079) (lf 103972048106303450790821912)) (node (node (lf 963870386419851398) (lf 140754200477880) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11142328850567594852366) (lf 3227973) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 11953940565911115702276) (lf 69825498701915))))) (node (node (node (node (node (lf 90119) (lf 69825498701903) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 69827377979451) (lf 31337759301641) (lf 31337759301641)) (node (lf 96218744414351) (lf 3260743) (lf 96218744414351) (lf 96218744414351)) (lf 117111478853765)) (node (node (lf 79791760533807327459983364) (lf 15369543845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103914386186389) (lf 70927023841401) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228325431) (lf 3211631) (lf 4228325431) (lf 4228325431)) (lf 1679437)) (node (node (lf 81000834017453136196747268) (lf 15369609389) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29139809902597) (lf 3547567) (lf 29139809902597) (lf 29139809902597)) (node (lf 8254906427) (lf 1966192) (lf 8254906427) (lf 8254906427)) (lf 185823505596500)) (node (node (lf 1140973581) (lf 68727329300533) (lf 1140973581) (lf 1140973581)) (node (lf 828759099802173576) (lf 3309861) (lf 828759099802173576) (lf 828759099802173576)) (lf 34638307647519) (lf 6241869851))) (node (node (node (lf 9463472261) (lf 140202833862871) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462601) (lf 68727732084829) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 3162451) (lf 106114751783081) (lf 106114751783081)) (lf 12027736546106405347334)) (node (node (lf 110511187435657) (lf 66528037642343) (lf 110511187435657) (lf 110511187435657)) (node (lf 52228882915343) (lf 70926621089889) (lf 52228882915343) (lf 52228882915343)) (node (lf 16577454263) (lf 3342709) (lf 16577454263) (lf 16577454263)) (lf 990904631520952460)) (node (node (lf 112711552966797) (lf 62129856700463) (lf 112711552966797) (lf 112711552966797)) (node (lf 1026919682362613892) (lf 3293455) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738222026797) (lf 14832804037)) (node (node (lf 29138736029701) (lf 69827109511271) (lf 29138736029701) (lf 29138736029701)) (node (lf 129204361732267) (lf 3260715) (lf 129204361732267) (lf 129204361732267)) (lf 105015642808479) (lf 14698504347))) (node (node (node (lf 2617368583) (lf 1843297) (lf 2617368583) (lf 2617368583)) (node (lf 10404369013426366930954) (lf 139104664395965) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 7084346957107568115856) (lf 3293529) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5973286983)) (node (node (lf 5033287691) (lf 108807456308923179341512744) (lf 5033287691) (lf 5033287691)) (node (lf 122608365592727) (lf 141304224751809) (lf 122608365592727) (lf 122608365592727)) (node (lf 66524279119913) (lf 3195259) (lf 66524279119913) (lf 66524279119913)) (lf 131406606491791)) (node (node (lf 43433863553039) (lf 132507192058031) (lf 43433863553039) (lf 43433863553039)) (node (lf 127005338443943) (lf 3293463) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187757) (lf 7986667543)) (node (node (lf 117108525670533) (lf 136905775308983) (lf 117108525670533) (lf 117108525670533)) (node (lf 1351112876580225036) (lf 3195187) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 11806492703664571351072) (lf 68725718556749))) (node (node (node (lf 1122313) (lf 1925349) (lf 1122313) (lf 1122313)) (node (lf 15944730714125) (lf 115457138711704186634747966) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639445) (lf 3228003) (lf 3825639445) (lf 3825639445)) (lf 58829979623499)) (node (node (lf 15944059559947) (lf 16846250155) (lf 15944059559947) (lf 15944059559947)) (node (lf 53330676293663) (lf 3227907) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280873) (lf 3441023) (lf 136901614280873) (lf 136901614280873)) (lf 6510190665)) (node (node (lf 113810124972175) (lf 1974385) (lf 113810124972175) (lf 113810124972175)) (node (lf 57727112224777) (lf 3440925) (lf 57727112224777) (lf 57727112224777)) (lf 9298023808194401632412) (lf 66526963769429)) (node (node (lf 10256777044239291965446) (lf 113643749955258445950943320) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 61026049810471) (lf 3506491) (lf 61026049810471) (lf 61026049810471)) (lf 1153027620096901296) (lf 139103053717709)))) (node (node (node (node (lf 1138823) (lf 52232909873183) (lf 1138823) (lf 1138823)) (node (lf 31338296188949) (lf 69827243630683) (lf 31338296188949) (lf 31338296188949)) (node (lf 131403384938639) (lf 3162443) (lf 131403384938639) (lf 131403384938639)) (lf 125907840311429)) (node (node (lf 92918464454791) (lf 7047274535) (lf 92918464454791) (lf 92918464454791)) (node (lf 846763051944411276) (lf 70927023808625) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309015) (lf 3309935) (lf 4228309015) (lf 4228309015)) (lf 6241755149)) (node (node (lf 95118293049483) (lf 1135039063197843628) (lf 95118293049483) (lf 95118293049483)) (node (lf 55528894341157) (lf 3457287) (lf 55528894341157) (lf 55528894341157)) (lf 94905178124558541550600218) (lf 14631485652)) (node (node (lf 97316511015053) (lf 13724918087123332661300) (lf 97316511015053) (lf 97316511015053)) (node (lf 25841543503883) (lf 3227943) (lf 25841543503883) (lf 25841543503883)) (lf 106115691405487) (lf 8255135819))) (node (node (node (lf 10000375941) (lf 140202833862815) (lf 10000375941) (lf 10000375941)) (node (lf 101165338640532) (lf 14020102025499227619388) (lf 101165338640532) (lf 101165338640532)) (node (lf 132504104607919) (lf 3293523) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767)) (node (node (lf 7379382255801213173892) (lf 66527500754985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 86440483642843358226989070) (lf 141304359002361) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9076653869361651826838) (lf 3252619) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6375989263)) (node (node (lf 7527046286980976582794) (lf 69826438291535) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841275035655) (lf 3440913) (lf 25841275035655) (lf 25841275035655)) (lf 68723570860077) (lf 14295802005)) (node (node (lf 46732801187861) (lf 69826975162455) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064430763) (lf 3391789) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7084410014100092207262) (lf 53332555817037))) (node (node (node (lf 79187223900077411688054791) (lf 106390194929471084095537184) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120407194837147) (lf 70927023726687) (lf 120407194837147) (lf 120407194837147)) (node (lf 8855301943827363070096) (lf 3244383) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 4899512329)) (node (node (lf 9597722763) (lf 7449960491) (lf 9597722763) (lf 9597722763)) (node (lf 999903581552459926) (lf 141303956250849) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524816023577) (lf 3309947) (lf 66524816023577) (lf 66524816023577)) (lf 1071978770998050958)) (node (node (lf 43432789794823) (lf 140203773485263) (lf 43432789794823) (lf 43432789794823)) (node (lf 819750800968704134) (lf 3424537) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100906021021) (lf 14967038103)) (node (node (lf 954862087519248516) (lf 1117028512710705334) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 95119232770189) (lf 3326259) (lf 95119232770189) (lf 95119232770189)) (lf 106115691389105) (lf 123709890977997))) (node (node (node (lf 22541666164743) (lf 7852597349) (lf 22541666164743) (lf 22541666164743)) (node (lf 51129237069837) (lf 141304358887647) (lf 51129237069837) (lf 51129237069837)) (node (lf 93091568025198314593222676) (lf 3375461) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12175328519691929477130)) (node (node (lf 42334217674763) (lf 16175161517) (lf 42334217674763) (lf 42334217674763)) (node (lf 35736342732817) (lf 3293443) (lf 35736342732817) (lf 35736342732817)) (node (lf 136902151184537) (lf 1179664) (lf 136902151184537) (lf 136902151184537)) (lf 6510190609)) (node (node (lf 113811198697611) (lf 16175194289) (lf 113811198697611) (lf 113811198697611)) (node (lf 10920940896786378440712) (lf 3359007) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 35738356244527) (lf 66526426865689)) (node (node (lf 118207768879239) (lf 113643749955257345633878072) (lf 118207768879239) (lf 118207768879239)) (node (lf 34637770711055) (lf 3440961) (lf 34637770711055) (lf 34637770711055)) (lf 46734143692805) (lf 9298167940976811344076)))) (node (node (node (node (lf 2483101701) (lf 69825364418591) (lf 2483101701) (lf 2483101701)) (node (lf 48932092846101) (lf 13946306040904549089338) (lf 48932092846101) (lf 48932092846101)) (node (lf 8781442908838841073806) (lf 3342667) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1630279)) (node (node (lf 110512261111943) (lf 108203214782563847118569510) (lf 110512261111943) (lf 110512261111943)) (node (lf 990895282651824268) (lf 70927023743041) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7986405399) (lf 3457393) (lf 7986405399) (lf 7986405399)) (lf 112713566560397)) (node (node (lf 95117487743109) (lf 69826572574827) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348927599102173188) (lf 3260681) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 16845873339) (lf 7852466261)) (node (node (lf 792713258540826760) (lf 139104933028021) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 32438747488267) (lf 3375401) (lf 32438747488267) (lf 32438747488267)) (lf 106115691372703) (lf 14967087323))) (node (node (node (lf 13221666949) (lf 140202699579599) (lf 13221666949) (lf 13221666949)) (node (lf 1269787) (lf 16980599029) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 3490133) (lf 132503030833321) (lf 132503030833321)) (lf 127007083520135)) (node (node (lf 7379454317793767399556) (lf 62129454227497) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 86441664369572614550765582) (lf 141304358969585) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 66524816023607) (lf 3408249) (lf 66524816023607) (lf 66524816023607)) (lf 131405532717255)) (node (node (lf 17043571204107) (lf 110621361578709332567834702) (lf 17043571204107) (lf 17043571204107)) (node (lf 30239724199943) (lf 3178773) (lf 30239724199943) (lf 30239724199943)) (lf 68723839311925) (lf 6376071255)) (node (node (lf 10182981059645284720644) (lf 13798732086666477748310) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1417261) (lf 3522861) (lf 1417261) (lf 1417261)) (lf 9371810785588483047582) (lf 51133398229021))) (node (node (node (lf 13355786375) (lf 140752589668572) (lf 13355786375) (lf 13355786375)) (node (lf 102815008776331) (lf 69827243663455) (lf 102815008776331) (lf 102815008776331)) (node (lf 168229171806260) (lf 3408225) (lf 168229171806260) (lf 168229171806260)) (lf 99135754527523827993837576)) (node (node (lf 10403045515) (lf 1958123) (lf 10403045515) (lf 10403045515)) (node (lf 18144022470673) (lf 9482770506747171700960) (lf 18144022470673) (lf 18144022470673)) (node (lf 136902151184567) (lf 3416479) (lf 136902151184567) (lf 136902151184567)) (lf 7583948877)) (node (node (lf 81605370723237347941498886) (lf 140203773452463) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1035927981531652230) (lf 3162395) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115557073053) (lf 1108007568553853078)) (node (node (lf 47830836387863) (lf 66528440393817) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686309) (lf 3522869) (lf 11879686309) (lf 11879686309)) (lf 141300197728441) (lf 121510733389981))) (node (node (node (lf 22541129293829) (lf 7852564517) (lf 22541129293829) (lf 22541129293829)) (node (lf 51131384569869) (lf 140204310257855) (lf 51131384569869) (lf 51131384569869)) (node (lf 16443187381) (lf 3506533) (lf 16443187381) (lf 16443187381)) (lf 113813212455051)) (node (node (lf 42333143965709) (lf 16980517093) (lf 42333143965709) (lf 42333143965709)) (node (lf 53328528744465) (lf 3391749) (lf 53328528744465) (lf 53328528744465)) (node (lf 9150449853405433594008) (lf 1376296) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 7583899665)) (node (node (lf 113811198828687) (lf 2007157) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716168335497) (lf 3490079) (lf 101716168335497) (lf 101716168335497)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 819742003801809030) (lf 1153058410315284664) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11142112669538808283150) (lf 3547567) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 11953868503918762827780) (lf 9298167940976408625308)))) (node (node (node (node (lf 2483200005) (lf 123710025195727) (lf 2483200005) (lf 2483200005)) (node (lf 84628054252200188107210760) (lf 1144052860663447770) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97318524526761) (lf 3211601) (lf 97318524526761) (lf 97318524526761)) (lf 47834057990151)) (node (node (lf 92919001325701) (lf 16577781959) (lf 92919001325701) (lf 92919001325701)) (node (lf 17044242358287) (lf 70926889590849) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416639127) (lf 3178869) (lf 12416639127) (lf 12416639127)) (lf 14832738501)) (node (node (lf 112711552868493) (lf 62129856897103) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692598437) (lf 3457291) (lf 125905692598437) (lf 125905692598437)) (lf 12550758555) (lf 7852433477)) (node (node (lf 1220629) (lf 1135043461982748852) (lf 1220629) (lf 1220629)) (node (lf 10994736881380184383498) (lf 3506473) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140200686117023) (lf 14967070923))) (node (node (node (lf 1543577607) (lf 9371954918371161194702) (lf 1543577607) (lf 1543577607)) (node (lf 50029859659787) (lf 17249050845) (lf 50029859659787) (lf 50029859659787)) (node (lf 106114751733905) (lf 3490135) (lf 106114751733905) (lf 106114751733905)) (lf 963883583378350214)) (node (node (lf 2885787659) (lf 66528037642313) (lf 2885787659) (lf 2885787659)) (node (lf 122606218076311) (lf 141304358904001) (lf 122606218076311) (lf 122606218076311)) (node (lf 35737953542185) (lf 3506553) (lf 35737953542185) (lf 35737953542185)) (lf 131405532717199)) (node (node (lf 25839664226311) (lf 132507192090831) (lf 25839664226311) (lf 25839664226311)) (node (lf 10847144912192706764806) (lf 3293461) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 33538661785629) (lf 6376054855)) (node (node (lf 117108525703317) (lf 140204444672215) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538124849165) (lf 3457327) (lf 33538124849165) (lf 33538124849165)) (lf 11806492703664705601592) (lf 53332555767837))) (node (node (node (lf 11208417415) (lf 876645) (lf 11208417415) (lf 11208417415)) (node (lf 981886983952629915) (lf 69826975227967) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12483739828) (lf 3514795) (lf 12483739828) (lf 12483739828)) (lf 110514207752328)) (node (node (lf 13624369291) (lf 16846282987) (lf 13624369291) (lf 13624369291)) (node (lf 35736342749209) (lf 3162371) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703145) (lf 3539325) (lf 106115288703145) (lf 106115288703145)) (lf 5302198289)) (node (node (lf 87420906365063) (lf 9372026984762366017710) (lf 87420906365063) (lf 87420906365063)) (node (lf 57727112241189) (lf 3293467) (lf 57727112241189) (lf 57727112241189)) (lf 139100905971869) (lf 66526426882121)) (node (node (lf 30238650327047) (lf 66528440164409) (lf 30238650327047) (lf 30238650327047)) (node (lf 12684992653) (lf 3506487) (lf 12684992653) (lf 12684992653)) (lf 9445602264933595545776) (lf 123709890928797))) (node (node (node (lf 22541666230281) (lf 1876165) (lf 22541666230281) (lf 22541666230281)) (node (lf 85837127663781805736280076) (lf 9445881521099197104318) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16443154597) (lf 3211625) (lf 16443154597) (lf 16443154597)) (lf 129206509461643)) (node (node (lf 42334217674757) (lf 16980517037) (lf 42334217674757) (lf 42334217674757)) (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (node (lf 1531963) (lf 1638472) (lf 1531963) (lf 1531963)) (lf 12396716473472743178256)) (node (node (lf 7600842271574581174406) (lf 66528306045013) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6789194545579406164104) (lf 3178789) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956063) (lf 1794139)) (node (node (lf 1253401) (lf 140754200461496) (lf 1253401) (lf 1253401)) (node (lf 11142328850567594819598) (lf 3260741) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 117111747322053) (lf 53332690034719))))) (node (node (node (node (node (lf 141837671120900) (lf 53332689936415) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346057) (lf 68727732002907) (lf 48929945346057) (lf 48929945346057)) (node (lf 131403384971431) (lf 3293511) (lf 131403384971431) (lf 131403384971431)) (lf 125907571875973)) (node (node (lf 79791760605864921497911300) (lf 1892455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 121506572230805) (lf 70927023841393) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825655847) (lf 3244399) (lf 3825655847) (lf 3825655847)) (lf 6241755211)) (node (node (lf 86321394720907) (lf 16980222125) (lf 86321394720907) (lf 86321394720907)) (node (lf 55528894308389) (lf 3358983) (lf 55528894308389) (lf 55528894308389)) (node (lf 3959775259) (lf 2031736) (lf 3959775259) (lf 3959775259)) (lf 1761493)) (node (node (lf 1140957193) (lf 68727329169461) (lf 1140957193) (lf 1140957193)) (node (lf 828759099802157192) (lf 3326245) (lf 828759099802157192) (lf 828759099802157192)) (lf 69823216672815) (lf 6376087627))) (node (node (node (lf 10000343173) (lf 123710025162911) (lf 10000343173) (lf 10000343173)) (node (lf 101715094446217) (lf 68727732084797) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318524493969) (lf 3195219) (lf 97318524493969) (lf 97318524493969)) (lf 12027736550504451858438)) (node (node (lf 110512261177481) (lf 62129454243913) (lf 110512261177481) (lf 110512261177481)) (node (lf 52231030431771) (lf 70926621089857) (lf 52231030431771) (lf 52231030431771)) (node (lf 12282290327) (lf 3162487) (lf 12282290327) (lf 12282290327)) (lf 1695823)) (node (node (lf 6346382602072256233604) (lf 69826438324303) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1026919682631049348) (lf 3326223) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738222026781) (lf 16443482325)) (node (node (lf 46730922074117) (lf 69827109511255) (lf 46730922074117) (lf 46730922074117)) (node (lf 102815948431499) (lf 3309867) (lf 102815948431499) (lf 102815948431499)) (lf 140200551833775) (lf 16846119067))) (node (node (node (lf 4764852231) (lf 6510338141) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426501148682) (lf 16980353213) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8855301943827497320616) (lf 3359067) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7047028807)) (node (node (lf 2885902347) (lf 108807751456828358694338600) (lf 2885902347) (lf 2885902347)) (node (lf 122608365592719) (lf 141304224686305) (lf 122608365592719) (lf 122608365592719)) (node (lf 66524279119897) (lf 3219847) (lf 66524279119897) (lf 66524279119897)) (lf 1071978770998051014)) (node (node (lf 25840603750411) (lf 140203907735759) (lf 25840603750411) (lf 25840603750411)) (node (lf 127005875314855) (lf 3326231) (lf 127005875314855) (lf 127005875314855)) (lf 106115557187741) (lf 103367511432038939215052822)) (node (node (lf 117110136348821) (lf 140204310323415) (lf 117110136348821) (lf 117110136348821)) (node (lf 11068316684945203691532) (lf 3227955) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106115691421881) (lf 51132995575837))) (node (node (node (lf 13745036271623) (lf 1925351) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537051025429) (lf 115457138711704186634616894) (lf 33537051025429) (lf 33537051025429)) (node (lf 3557072917) (lf 3260771) (lf 3557072917) (lf 3557072917)) (lf 50032947060747)) (node (node (lf 24740152582155) (lf 15772246187) (lf 24740152582155) (lf 24740152582155)) (node (lf 18143888220177) (lf 3252619) (lf 18143888220177) (lf 18143888220177)) (node (lf 136901614280857) (lf 3473791) (lf 136901614280857) (lf 136901614280857)) (lf 7583932489)) (node (node (lf 113811198713999) (lf 7584211049) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920724715757726105608) (lf 3473693) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9298010295745849426076) (lf 53332287332377)) (node (node (lf 87421443301511) (lf 113643749955258445950943288) (lf 87421443301511) (lf 87421443301511)) (node (lf 34637770743823) (lf 3350935) (lf 34637770743823) (lf 34637770743823)) (lf 1613893) (lf 121510330736797)))) (node (node (node (node (lf 9262121092) (lf 69825364451359) (lf 9262121092) (lf 9262121092)) (node (lf 48930482233365) (lf 69827243630651) (lf 48930482233365) (lf 48930482233365)) (node (lf 131404458745999) (lf 3244363) (lf 131404458745999) (lf 131404458745999)) (lf 1026932878649892996)) (node (node (lf 110510650499207) (lf 7986864231) (lf 110510650499207) (lf 110510650499207)) (node (lf 990878240020267148) (lf 70927023808609) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7986470967) (lf 3375473) (lf 7986470967) (lf 7986470967)) (lf 12249052438445024641036)) (node (node (lf 112710479093899) (lf 1135035764260307116) (lf 112710479093899) (lf 112710479093899)) (node (lf 55528357404677) (lf 3490055) (lf 55528357404677) (lf 55528357404677)) (lf 12819341499) (lf 1744981)) (node (node (lf 97316511015049) (lf 13724936101521842143284) (lf 97316511015049) (lf 97316511015049)) (node (lf 58827026571307) (lf 3260711) (lf 58827026571307) (lf 58827026571307)) (lf 106115691405471) (lf 6107521051))) (node (node (node (lf 11074117765) (lf 140202699612367) (lf 11074117765) (lf 11074117765)) (node (lf 828746454143238280) (lf 114852675792889672658288700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849681) (lf 3342675) (lf 132503030849681) (lf 132503030849681)) (lf 113812943986823)) (node (node (lf 7379454313395251101828) (lf 57731273269289) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 86441664234464075638292494) (lf 141304359002353) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515577) (lf 3277175) (lf 1515577) (lf 1515577)) (lf 7449731087)) (node (node (lf 7527046286980775231620) (lf 69826438291503) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628003282983) (lf 3457297) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860061) (lf 16443416725)) (node (node (lf 46732801122309) (lf 69826975162423) (lf 46732801122309) (lf 46732801122309)) (node (lf 1053937981860438154) (lf 3440941) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9371810785588751548590) (lf 68725987057755))) (node (node (node (lf 9597689991) (lf 141302345490653) (lf 9597689991) (lf 9597689991)) (node (lf 102814874558603) (lf 70927023595583) (lf 102814874558603) (lf 102814874558603)) (node (lf 450613) (lf 3293535) (lf 450613) (lf 450613)) (lf 7047159881)) (node (node (lf 10403029131) (lf 8255266859) (lf 10403029131) (lf 10403029131)) (node (lf 999903581552459918) (lf 141303956250817) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524279021593) (lf 3342715) (lf 66524279021593) (lf 66524279021593)) (lf 1071978770998018190)) (node (node (lf 43433863536647) (lf 140203773485231) (lf 43433863536647) (lf 43433863536647)) (node (lf 1035927981531660455) (lf 3473689) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115557138605) (lf 16577650887)) (node (node (lf 1237015) (lf 1144050110474928310) (lf 1237015) (lf 1237015)) (node (lf 11611234469) (lf 3391797) (lf 11611234469) (lf 11611234469)) (lf 141300197744825) (lf 139103322218715))) (node (node (node (lf 40133852209159) (lf 7047258181) (lf 40133852209159) (lf 40133852209159)) (node (lf 51131384569883) (lf 141304358887615) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685090997) (lf 3391845) (lf 12685090997) (lf 12685090997)) (lf 12175328519692063694858)) (node (node (lf 15944059559941) (lf 16980467917) (lf 15944059559941) (lf 15944059559941)) (node (lf 53328528777233) (lf 3318163) (lf 53328528777233) (lf 53328528777233)) (node (lf 136901614182553) (lf 1245208) (lf 136901614182553) (lf 136901614182553)) (lf 7583932433)) (node (node (lf 96217938911367) (lf 141303419363505) (lf 96217938911367) (lf 96217938911367)) (node (lf 10920940896786378424328) (lf 3408159) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 118209782161559) (lf 136905775554745) (lf 118209782161559) (lf 118209782161559)) (node (lf 61027123585063) (lf 3473729) (lf 61027123585063) (lf 61027123585063)) (lf 55530236715013) (lf 9298167940976811344028)))) (node (node (node (node (lf 4630585349) (lf 69825364353055) (lf 4630585349) (lf 4630585349)) (node (lf 84626873552489231146975240) (lf 140204713140459) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8781505959783715651726) (lf 3391821) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 47834058006599)) (node (node (lf 84122371432581) (lf 16577847527) (lf 84122371432581) (lf 84122371432581)) (node (lf 1302559) (lf 70927023611969) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 3482023) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832738507)) (node (node (lf 112709673787525) (lf 62129856929871) (lf 112709673787525) (lf 112709673787525)) (node (lf 10773348927599370608644) (lf 3326217) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 12819325099) (lf 5973385237)) (node (node (lf 96766755192972) (lf 136905641205973) (lf 96766755192972) (lf 96766755192972)) (node (lf 58827831894059) (lf 3408169) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117047) (lf 14832853195))) (node (node (node (lf 13221798021) (lf 122609976598687) (lf 13221798021) (lf 13221798021)) (node (lf 17044376608779) (lf 16980599005) (lf 17044376608779) (lf 17044376608779)) (node (lf 106114751766673) (lf 3359063) (lf 106114751766673) (lf 106114751766673)) (lf 127008023109831)) (node (node (lf 1138699) (lf 66527500738633) (lf 1138699) (lf 1138699)) (node (lf 86441664369572064459407374) (lf 141304358969569) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339772715033) (lf 3424633) (lf 31339772715033) (lf 31339772715033)) (lf 113813078204559)) (node (node (lf 25839664226315) (lf 110620845065368920025317422) (lf 25839664226315) (lf 25839664226315)) (node (lf 56628540203047) (lf 3195157) (lf 56628540203047) (lf 56628540203047)) (lf 35738221912093) (lf 5973401671)) (node (node (lf 10182981059645553156100) (lf 13798705064517816729654) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33538124898341) (lf 3359023) (lf 33538124898341) (lf 33538124898341)) (lf 9371806279240076607646) (lf 68725718605853))) (node (node (node (lf 10134610055) (lf 17181712606) (lf 10134610055) (lf 10134610055)) (node (lf 120407194820747) (lf 69827243663423) (lf 120407194820747) (lf 120407194820747)) (node (lf 1499317) (lf 3440993) (lf 1499317) (lf 1499317)) (lf 110514274869385)) (node (node (lf 11476787339) (lf 2056427) (lf 11476787339) (lf 11476787339)) (node (lf 35736342749213) (lf 9482770506747171700928) (lf 35736342749213) (lf 35736342749213)) (node (lf 101717107875993) (lf 3441021) (lf 101717107875993) (lf 101717107875993)) (lf 5302231057)) (node (node (lf 87420906365067) (lf 131407143362735) (lf 87420906365067) (lf 87420906365067)) (node (lf 1384489) (lf 3195163) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 53332287348809)) (node (node (lf 30238247673863) (lf 66528440393785) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685025453) (lf 3359031) (lf 12685025453) (lf 12685025453)) (lf 141300197728433) (lf 139103053766813))) (node (node (node (lf 40133315338245) (lf 6778560549) (lf 40133315338245) (lf 40133315338245)) (node (lf 85835946946058649289785356) (lf 9445881521099734106334) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058197) (lf 3539301) (lf 12685058197) (lf 12685058197)) (lf 120410282221707)) (node (node (lf 42334217707533) (lf 16175112397) (lf 42334217707533) (lf 42334217707533)) (node (lf 53330676293657) (lf 3416479) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150418326558640242840) (lf 1409068) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7584096273)) (node (node (lf 6420178585566483398790) (lf 68727597867109) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318121808009) (lf 3522847) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956087) (lf 103972048137830297584173128)) (node (node (lf 963857191877664902) (lf 1153058410315284664) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11142328850567594852390) (lf 3178821) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 11953940561512800755716) (lf 1826911)))) (node (node (node (node (lf 4630683653) (lf 140202833862875) (lf 4630683653) (lf 4630683653)) (node (lf 84628054252200188107194376) (lf 1144052860663316666) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783085) (lf 3244369) (lf 106114751783085) (lf 106114751783085)) (lf 56630151012359)) (node (node (lf 110511187370117) (lf 16577781927) (lf 110511187370117) (lf 110511187370117)) (node (lf 34636696870935) (lf 70926889525345) (lf 34636696870935) (lf 34636696870935)) (node (lf 16577405111) (lf 3228021) (lf 16577405111) (lf 16577405111)) (lf 121509793800333)) (node (node (lf 95118293049477) (lf 62129856897071) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517145063557) (lf 3178765) (lf 99517145063557) (lf 99517145063557)) (lf 16845856923) (lf 5704818709)) (node (node (lf 15944596496389) (lf 1117027413064843444) (lf 15944596496389) (lf 15944596496389)) (node (lf 10994736881380318601226) (lf 3522857) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 105015911243935) (lf 16846151899))) (node (node (node (lf 2617319431) (lf 8265145767599913156766) (lf 2617319431) (lf 2617319431)) (node (lf 50031738740763) (lf 17249050813) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607913) (lf 3539287) (lf 132504104607913) (lf 132504104607913)) (lf 1035945575462789254)) (node (node (lf 5033271307) (lf 66528037642281) (lf 5033271307) (lf 5033271307)) (node (lf 122606218076303) (lf 141304358772929) (lf 122606218076303) (lf 122606218076303)) (node (lf 35737953542169) (lf 3539321) (lf 35737953542169) (lf 35737953542169)) (lf 131406606491847)) (node (node (lf 43431850270727) (lf 132507192090799) (lf 43431850270727) (lf 43431850270727)) (node (lf 10847144912193109417990) (lf 3326229) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 68723570810925) (lf 7986733143)) (node (node (lf 99516071190661) (lf 140204444672183) (lf 99516071190661) (lf 99516071190661)) (node (lf 11068316684945203691532) (lf 3506479) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 96718788228421268288241696) (lf 68725987057741))) (node (node (node (lf 13355901063) (lf 876647) (lf 13355901063) (lf 13355901063)) (node (lf 981886983818403978) (lf 69826975096895) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1482805) (lf 3539297) (lf 1482805) (lf 1482805)) (lf 13490503816)) (node (node (lf 13624500363) (lf 16040943819) (lf 13624500363) (lf 13624500363)) (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703129) (lf 3359103) (lf 106115288703129) (lf 106115288703129)) (lf 7584096335)) (node (node (lf 96216999387271) (lf 9372026984762365821102) (lf 96216999387271) (lf 96216999387271)) (node (lf 31338833174537) (lf 3326235) (lf 31338833174537) (lf 31338833174537)) (lf 139100905906333) (lf 48934106505241)) (node (node (lf 47830836371463) (lf 66528306077785) (lf 47830836371463) (lf 47830836371463)) (node (lf 6936768500368374268044) (lf 3522871) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1153027620231151800) (lf 139103322218701))) (node (node (node (lf 40133852274697) (lf 1876133) (lf 40133852274697) (lf 40133852274697)) (node (lf 85837127663780156267462668) (lf 9445881518900173848766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16443154581) (lf 3391851) (lf 16443154581) (lf 16443154581)) (lf 1053962173398221003)) (node (node (lf 42334217805837) (lf 16174915757) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140078370853) (lf 3490053) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124075) (lf 1671244) (lf 4094124075) (lf 4094124075)) (lf 712789)) (node (node (lf 7600842271574514024582) (lf 66528306044981) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 828759099802173604) (lf 3195173) (lf 828759099802173604) (lf 828759099802173604)) (lf 34638576082975) (lf 6376104027)) (node (node (lf 13745439023113) (lf 2056315) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524510375) (lf 3293509) (lf 97318524510375) (lf 97318524510375)) (lf 125907840344261) (lf 53332690001999))))))
set_option maxRecDepth 524288 in
private def p700251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c346798827051a148c5f582fb05e633bc2de81eb0ad60b3217dccb517d60994678819d01c608d414787dd0fa21c3467988270e662114146852319da0bec6de820f0ad627b44f482cf111226e40b18db58af633e26d5c299146616f45bdccd319aa2faa247c265017600642478b1f16422b7c5738b551b69123e6c48d07153a0994678819d01c608d414787dd0fa21c343998a230b720a3429187ab0176006424782dd05320b8467781b119da040459a83b515be2d545e18c251b56091438284fd0a161c842b08a2f08de334c1198af701462fac67a84cb0b79123e6c48d07153a0994678819d01c608d4147828d0a461eac05d801916f606dc0d887010e2e1c8426682f304862d545ac8adf15ce28cc5bc8bc719a62bdc5f58cb51b7a27a4281848f08a92dee1328cf1033a038c11a828f1b12341c54e828d0a461eac05d8b3515be2d54120850b16f636fe5f58af719a628c25bdc0bb04ca2cd456f8b550482140c59b8ae316f633cc678819d01c608d414787dd0fa21c3414685231b7a0bcc67785bd03d612bc1164dbd908a0bec26685bc9b771d3442b4dab953a1e4411f8a3108aa334c25a8af717d616f26c4c26519e206740718235051e1f743e8870d1b5636246dcca8b1a1636ce41288569b5f126422e4d899b12099405d80191b5e2b7c5aa8db316422b9c6dacb39036e06c438082dd048536ce6d78adf17862d546c48dab04ca33c40ce80e3046a0a3c3e887dd0e1a288c14685230f5636cc3c88a3119a62bdc5f58db505ba0a64170823f19de33b422a85bd095e12c41198db7814633d26dacdab04ca33c46d6c19d01c608d414787d10fba36b43864db38b720674071826519e208d414680bb0032090c12282dd05c213f46778101076a15842378479045a1d4c4fb4daf9b1236ac1328cf1033a038c11a828f0fa21f743868019166a06c416e8dad99e6209c42b4d899b560994678819d01c608d414787d10fba1c3451185b9051a02ec00c845108be36c46d78dad076a2a2c2b08d0b0a2a143c6c44db1963e2c8456f8ae716aa2ce412282410e020b740d94dad88d611946d5826519e206740718235051e1f443ee870d051a148c3d58a3319a6215c57b882717d636b46794daf833a038c1328cf1046a0a3405d801919ee04042a582e105e611746798cef03e6136c1164dad853216f26d5c9d104ca33c40ce80e3046a0a3c3ee87d10e1a1ccc14685230f5602ec00c8a83159a2adc4278d051a1636a46688cd316122bdc66f8beb1b56113c22884651b5e36c456f8b55194e0914120878b140615f46d64db1833a038c1328cf1046a0a342918019166a06cc2de82f305ba15ac2bd8ced19e633e40b182ce9b5f11940ce80e304ca33c411a828d0a4606a467785bd0ad615f467981eb059936ae0ce80e304ca33c411a828d0a4602ec00c8dab08a615c45028daf0e0236c456f8b35036208342de4db196aa329c121829b1b5936be0db8b3515be309465387050f1636b65348a67123626da6d5c19d01c609946788235051a148c05d80191b5606dc0d88701041a09145ac8ae7178e11542bb85bc9b5702ec59a8adf16aa2f0c122824108aa1e2c501857d14ce12242de4da9946228cc5028a0308d6369e3908da5848a368e0db8da196aa330c59a4d9f8ad615f4679816305a1367630086609b372a8429d85c09b33127c24c8a7a9b2f116422d84f09b2b2a545508d0b1a1220946c54d938e1a362c3ee8d090a7633c26c8c857104e362c42c4d8f905225640b386ce9b1b0f7c67b4d6d8a7235b26c2c5a11b0936064128d808abb28642ae4d8b8fb61f3c3864d89904a26f453d4d138fc6344a481c90319ed157640f8a7c8a9b15742a6845c9b0f08a46774d858b4e11726c1c19f034634e60038d390e0936064de87549aff1bbc36a8ced1afb059c6804d558dce1b5467e8d01105225646aa4d7b8a66149c22a4d7982be05640074d778266059c15988171a0135d622a8bc5178e2b8c5738b8b174635d41fb83fb067a0aac4498a6a9aeb0e7442f88cf067a29a415583fc9ae70e546b8c14707f534b62208d2c9adf23d4474886892ab253c4aa88689adb2a842e24d6b92ee27b26b4cb671acf325c5d84d658cc2197c2ff860110d218d40074d638cc2197c42885fd0e921c326afca3313da357c6694d6184f21f1c3da87049abf335465a4d5d91aa198432f887d1ab72264434459b8b3633e26acccd5182d355e0b381949aab18bc3674d5396d2354662e8cda9a9f213454486d311f7342447d8cfe9a9b34146a5c94912e535261c483c49a8f31a44304d4587160fea68dc7c31a3634546128cc31939350e41488509a831f343864d3f9a6225ca69ec875079134ee0038aef15d934e66158d3799162ba269ac9a31a6729dc68548ef99fe23bc6844d3191aa0e1c1c2887f113621a226ec4d109ba1172697ccd518a934b647488f510d234ae4a089729a5324fc67c4d2799aa2d8a692cb6d19c2314a691c9491a1534861c583c089cb139426c845c9a3b22f468e4d1f954e22fc4f64d1d954e27b268dc7b10f7a1c1268cc8f719fd345e44784950e8a1c146138c2b15c62bac6548c67137224544304d158e32263a689cac310b1267e397847f133d0d1e1a3831908b90d1667a834519f1344630086c70cea003a1c1c38319e9343e06c86829a1b1b1c36780d90d01) (q (ReplayFast.packedGroup 6 0x8d4146854d1a122a8c291828f0f56082c05d80191c2e388c383870b0fda1a140818b1f15be2d545e18e311c56140c2ba824508aa1e44232846b1c4e28ba71bccfd013635e2715c0bb00320994678819d01c608d4146854d1a12148c14787ab041638aa718cb2115ce2ce458f8adf16aa090412184510e0206da711c26519e206740718235051a340c2a68d09154633b4291828f0f56082c05d80191c4607f414c8e310a0615f42ba82a71a1638dc386877d048a2d645738bc71852115423581a914661c14669875b1c732bdc62a884c9c6f2a8c3d58cf10e1e1c9c3f38cff1c6a341c4fe8ab51bd138d63b9884d18aa2bdc6698a31146636963c8897b1b49325664b8c949c67213410e85d318ad38c60ce8cf1046a0a3c3d5828d0a4615346848e2b1a0538be40488071a1634044a38a7c9c572a8c5bd8e2a9c5b142c5184e2b9546384a712cd01128e341214cccf10ab633dc681854d1a122a8c29187ab046a33cc71287950e1a1c3c14c850304822d5456f8b35036e11942358e299466389e6698af717d617122adc55b0a961172712c2cd059e05740fc42999a062a8c29187ab16f60a62711c19d01c609946788235051a153468480bb003233bc6f08dc51c430a5c70d4e1f836238762358a3296f7119423585bf16f628ca70dc22d046601440fd4e19956a341a70bc01901760994105819d01c633c411a828f0f560a342918cfb0a9a34246818aa30ad6143c22e8e1588be384e2e08beb15ee334c5188a330a1638463c88da69afb13343b985bf17da2fc457d8b01169a316c10e884d00ca201c6be81929c1f0a84706c2010406382e2df8e09909a2fc4703cc5d18b538163c882449bf332546f6cc9717dd374610e8d8997da174e65c8b4c85f7334c57b8beb0b810a666818aa30a461eac678819d0e1e1f9c0db8cff166a2b7c5aa8d890482090c285878b1462334c57b8beb18aa16fc10a884c841709946788235033a038c147828d05f633ec2aa8cf71ba2082c17180f71a061f8467f420b9ba20a6c14c826519e206740718235051a0bec67d85510a8e117424185550ab23424291828f0f5602ec6768ded0fa21f7438687330b9237ec677820b09aa17542e9849f0936341c7008d0b1bde37e46f9c9131be633e420c841302b2236c1d84e01904a29ec53f88dd1441082e05d8265033a038c6788235051e0a3417d8cfb1ba20a6414d8ced1bda17243e887dd0e1a15442a3845d0ab234241058a830bc6110c6828a991b7737fc683420f99360db4106cb05173d082e0ce80e304ca33c411a828f05f633ec14685590aa2151c22e8dd1053233b46f687d10fba1c3405d829b0b9237ec677820b041a00646fe8dbb0bc610f467a84431a0a083c68485230f5637fc68388bf1c0212b442b8329104a0db46858b9f1b52380e5828cdc9c03268c4e489eb1a1632dc6d48afb19ad37fe4e289fa9bfb06746788235051a15442a3845d051e1f443ee870d1bf633bc39985591a12120c29187ab157e2b4c2eb8d0b1a0a065c6f78da919a22c2466f8a69124624846be8cf89bf7134c0f7822c8b9333c43e887dd0e1a1ccc2ac8d090aa2151c22e84830a461eac0ce84a30932164c2cb85c90b96129467c8d0b045a33bc4fd8d071bde37cc6fcca85146229a46fbccd11beb338466f4df39226248c6f8c9731a0937be5028791048a2d645738bc7185211540d487049bdb33b46e8826501c60bec67d80bb0032340c16f8cef1bc2040c5bccd031bd62de40cd4deb888637a63758d049bcf1dbc1198de5814a33f26f1ccd519a5378658f8b2115be2b9c5aa8b39036206cc2288ddf8e0209126e8c26519e206740718235051a0bec67d85510a8e11741478cf30b2a37246778ddd1a060bd46e84ddd8fa21f7438681f3104e0b326e8cced04ca33c40ce80e3046a0a3417d8cfb0aa2151c22e8cf30b2a340c6ee81f3059a0b2441b815702ba340400786df1ba2375a6eecd0319da067411a80e304ca33c414782fb19f60a342a8854708ba33cc2ca8ddf1b9e12742e982c902ae05940ae8ddc9bbf33b40ce823501c6099467882fb19f60a3467985d7032e057417d8cfb033a038c1328cf1046a0a342eb8ced19e6055c0b28ddd801e376e6eb8d009b47368c1204dd995ee334c6d44dd78db2066c6eac09b19f9373e2ca8cf10bc6110c6828dd50f2a1c343f38dce9bab08d416781650dbe34026e9ca7b1a1537462218d049b9f1bac67f4d2f9a5e334a6e6c7f7100a0b3c6e5c1651a0137260f484d304590bee0ce80e304ca33c411a828d051e0bec68487e30a9a340c17b82e505f233bc6798ced1b6307a46d8808b0455371e04b800e9b6307a4116822b0932025c1648157001d08a625784cb1b6e08a24fbc9c509b627da17dc2650176006417d8d0305ee0b9417c8dc5164236c45738451167206c26e2cced19e6340c51185b9033a038c1328cf1046a0a3414780bb0032040c0808685076a362456f8b35036206cc22f870f0ac21fb42878dc38f2a0b3c6e0c1651b571b4c6804d89876a33bc6818a230b722d5412084fd0ac211bc1198b79814a1b9467e448f94ce29a444789b685f70674071826519e208d41468523051e1eac05d8d891a0e2a74247844f08a213044bd8dab04822d545ab8adf15c62de465482fb1b7b2bdc6698a3285f70994678819d01c608d414787dd0fa2) (ReplayFast.packedGroup 6 0x8a42ac85470aa2342422e810315062a7c54d8a891a0a341c685844309aa165c2f1410384ca33c40ce80e3046a0a3411485470aa2117424185591a1233b4291828f0f56340c10580bb0032090c46e89f70e161fb43428103163e378456f8add1786001c01d8a1f0bae2ad468387731472213440488071a1634040cd8197157a056c682800f0de2375255ac19d19e208d414685d70ab23424291828f0f562b3c55c8d051a1620246d48cd315ee315442687710dbe33f40cd8197156a340250fc1d10e1611743d589c51a0e1dcc50f8d7d0bc612bc268849f19ea01b410e8b4d15f6315c42687f71012201c6858d011b3229fc4a68a209afb10ac221843d19f2341467a84cf117e3546036832d043a34961b68ca7969e290664b8b9a938b271426a89fa943f15ac2c9859719f2342c0a58809056a349442649f791ba33c40ce8235051a15646848523051e1eac681870d0efa1f5467f8a410baa27dc6838ca70ee6287c62a8af719a628c4519850b12f6369a653c9f71a0e06746778de7143e315457b8cd3146228cc285897b036309146d081b0948306746788235051a1564684828f11ba1c343ea8cff0f321e542a3855108ba148c3d58d03148233bc5bc8d511a0e1dcc6538d7d1b3231546ec8d0a9aa32de426a8ca696f334243d584990b2e129468588091b52334c57b8c55109a1dcc59cc9fb1a0d2906678819d046a0a3c38687d516f233fa46eccf1033a08d414685591a1215442a38523051e1eac68187090e1e1f9c67f8a41167223744fb8d070ee6287c62a8af719a628c4519850b1b49287e42688090dd6342c55e8d0491bb117468487ab194e135424f8d070ee6237462a8af719a628c46d489ff0a16342c71a87f71b3123766be884d143e28843fb88dd14fd329e6f585e2967333c40ce8235051e1f9c67f8b7919dd291656f8c250e09290667885591a12151c2a8845d0a461eac0ce84a30932165c2e584a5045a342c4fd8cef101236a46838cd30ee638e2121c19d01c609946788235051a08a42ac8ced051e082c05d80191c62040c3428e23033a33c411a828d0ab21a1414785470aa2117467985951a06090c6e187ec9473315457b8cd3053328c4519850b12f61152121c19d19e208d414685591a120a3c2a3855108ba33cc6e48cef0a461eac681870f0532090c2eb8dc1032d27de5678de88533165411a849d09aa0b3468387f70ee638d4426850b18b6354451842439b9e340a114cced033a038c1328cf1046a0a34291828f0f56340c10580bb003233ec14c845708b6120c59c8d090fd21fac52087d71472291467f870d048627dc114856b0afa342c4e48a7b106a36aa4fbcaa91a0e27144f9493b927621a2114c19d19e208d414787ab051a148c67d82430452383c4fb8ca7095e127c2df8bf11602316c6be87731b9727cc6834ca7994e2fc45808c5b1afa1dcc6dac9fd1a0d35f642687f71c5e37a2653c5bf099a341c4e289f493ef0a5c22d8cfb093212944fa8d07099a1dcc6be85bf0b662fc45808c5b109a1fdc40386eb1c4a29da114c733033a33bc0f789f71a0e2aa411485bf17da2fc457d8b01196e316c11684d7093233d465381b3166a2b7c61287050ffa21343b78de50455329e55487170e42213468f87f71c5e3412121c23519e607cc65382430ad60b34164883902c636d46854ca795522a5c6838d0b138a20e42d48a7a8487067411a8cf31b6233bc0f987330906090c5aa8b5716b22b7c5718ae7166a32a45e38c29194e11540d487050f161e447084ca7833a08d46d88cef03e61ccc228850b036e1d9c65382cd05921fdc41b883902c621346808d0b19f2314c4998b0919be29a2653c5a91bb6342c3fb88051b960b2a121c19d046a33cc6d88cef03e61ccc120824308a2142c380878b036e2cd456f8ca71c23376c16688371b5538166708bb69bb7120c2d485a51a1633e42e08be917e22c245808cdf18b6299c534884d125e1dcc4db4b3999f633b40ce80e304ca33c411a828d041602ec00c8a230ac20ed40808b1f164238c456f8ae716aa2f0c59c8e050af233e4210819702ce376c6bc4e05833a33c411a828f0f560a342918aa31c0a091422a879108ca11ac697cd2f0b7d3816551819d19e208d41468523051e1eac228850b036e1c8417dc2fb145d380e0ad8dc58132003a55ac15b09e3026c007429999f633b40ce80e304ca33c411a828d0a460a3c3d58d03041602ec00c854d1a12156c67b8e17095e11bc2b084fd0a1e0a6455a87070e161fb4342810309e23782697cbf31c0628ba55ac19d01c609946788235051a15342ad846f0ac213f42578cf71a1233ec6768523051e1eac10580bb003234bc278c1fd09ea13c45518b7b0afa15d42bc8d0b19f2109c55a8af719a628c4519879108d609146b6c4551a972d646568bc6956b2fac6b68d05156a352a5bdc5bf16f62fac57b8cd3146238445194d2f84ca33c40ce80e3046a0a342a68d091546148c14787ab041602ec00c8dc5054e3814386877d048a2d5456f8b35036206cc2358717146634bc4264e058f561c3c0d98b3515be2d5412287911c4e28c26e2c5bf16f62fac0d88af7166a334c56f8a3116aa381214cc19d01c609946788235051a15346848ced051e082c05d80191c62040c6e2868503fa0a64711c7070e161fb270bcd0319f60674071826519e2))) (q (ReplayFast.packedGroup 6 0xa3c54187dd0fa21c3439987e31a120a3429187ab156e341c2668b7b0aea368e5bc8e288483099467881b3033a038c11a828f0fc6342414685230f56082c05d801916ea334c57b8beb04812dd65198a3108d61c842858da283630674071826519e208d40d98ced051e213c3ee87d10e1a1f8c684828d0a461eac6778b7519e6006405d82651506082c0d84b759b6207ac11682cd08de143c22e410184ca33c40d9819d01c608d414787e31a120a3429187ab19f6082c05d801902022dd46828aa11b66342c6d48cd315ee2fac6d7857d0b8136e62668dba9b5f082c13280bb048136b64de89fb14f611bc2878dae96eb06cc1328cf1033a038c11a828f0fc634243ee87d10e1a36e40d98ced04ca33c40ce80e3046a0a3c3f18d09051a148c3d5820b017600645ba8d07099a36b46d98d0b0afa16fc6eccdd917d536ce0d9826519e206740718235051e1f743e88db30e192dee2df8beb15ee334c7078b7a94f7209453d85151c0136b61328cf11b5a06ca5baccf1033a08d414787dd0fa21c3439987e31a120a3429187ab10ae1fdc413882510461d2c6798d0b1a0215f455a89fb095e16fc5f48b75161207fc7064b758afa2dd45f48bed16122bec5b68b4d056a12141008b791a5d2dd610a820316ea16fa709cbe91bc333845b64ab5826605440cb842f19f104061328cf1036606740718235051e1f8c3ee87d10e1a0a343d5820b017600646778de102020ed47188856836306c45f58af719a628cc2358ab51c2538c6684852319f6067441388250e9a33cc685822d151615f4257846f16f613f42b04e2f96122ca2716cca9136d37ae1228deb0e0938ae67a834119f1376e4768dda9c4f0cb41fa4e1f95ca001a70bc5910b2e1172707c4531c1d385600382451bbf377c5724e11927a250c4344b5f8a8e154422e4adf95e62d7a242c1d3056a121410e4ab58a0615d455a8adf166a387a55acb551786091455a84549c1f142c5bc8a2e9c1b2db415a48f791ee21a2697c57d1bde34ba6f6c24508a206da49dc941127536ae6d582451bd730a46efccad16b1251e4a389729b4b12bc26684c91a0e33d456080a7088234fa660ccc3198135f647e8cf695cf2f0c22a4a398a06172e22a8bc3178e2b7c5738b3516b2377c0db41b39a06082c1328cf1017608d400c819d01c60a3c14687ab0a46040c6d28d09036615542a3855119ee117407b848319fe1f9c3ea870d0e6628e46798d7d1bd61bdc3708d051a0237b468387731c1a213462a8af719a6172c5bc8a2f13fe37bc6858abd139220d453d4b7988d61c840db8b3515be2f0c6128455047e1c122e5c26519e2151c2a8845d0a46082c05d80190b962de2706c7f71012342c2cb8abd1392251c53f4ded89aa2b3c6ff4deb88ba34245418a9b138a341a6bec19d1bf633ba51cc26519e206740718235051e0a342aa8cf701ee33fc3f387d50e1a151c2a8845d0b2a07cc51c47ed9676090e69b800683670994678819d01c608d4147828d0206369468485231a0633ec55187ed036635f41218cff0faa1c343d5820b0dee061437986e11a0a33f4680862b1bda342c6f58dc29bdb20242be85c11c1a2dd65f882b516032c045ba4dc3906a251c3634d7d84ca35f20d9c7ed1a0633ec1328cf1033a038c11a828f051a040c6d28d091546148c3d5820b017600646e18d07048633fc3f387d50e1a06c43998be917d62fc45848af716022db46698c5b0dee061437986e11a0a33f4680862b036621343fb88091a16251c3638deb8d2219620d9caa30e2e21240d98b3515be2b745e18c25000e1c143c8823f145e25ec22a8de98aea077415a4de78e0a2cd46618c24927f251449f8ddb91f221a26e7c22b093a08ca6e1c0190176099467787ed1a0633ec678819d01c608d4147828d020636946848aa30a461eac10589d1048633fc3f387d50e1a1ccc6e186f70de61b846828cfd1a0218ac32f8659012606c45f88b0118b621343fb88091a22251c68541b1836217142e08701047e119424281b308aa2cd46618bc29b871c5c0d98b3715c6310c379877a9b83251449f8868836317142e084650a0606c26b6ccc316a927de0548cf48fdb340c67d826519e206740718235051e0a340818da51a122a8c3f68019017638c467985230f56082c4fb824319fe04143ea870d1b82370c1208bf11602316c42687f70de61b8416682cf19fa34040f8875102d61964300800e848317142e084b3097e140c6b682409b8733ec1da8d091546148c2b5850f1c2a15826e0caa30ece08542e28beb15ee334c6e0845108d609045178b590f222b9c6148daa9b8306dc59a8adf16aa38b41204dab8eb61d9c3824da791ba17024fbcd0304ca33c40ce80e3046a0a3c4fb81029b4b157c3f58cf701ee33fa6ccc1cf043935f64fb8cf0907b292c41e47ed803202ec1328e3119e6040c0ce80e319e208d4146828f1a0633bc6be8d9908de1fb467f81050faa0ed4386856103d6143c51cc2cd106e1b8468047ed8d0a03dc3f68cf70f2a156c0f48a389b33340c0818d7d19de0994679819d01c633c411a828f048633fc3ea870d03d608b26bec19d01c60994678823513ee0a3a55ac79108d628ba121c243020528e624c82cc943f325c59749f78fce1bb467f48dd9bda2cba121c6ed1a0508a65828bf282070674071826519e208d41468d0319da) (q (ReplayFast.packedGroup 6 0x27ce56689f29cf727143984e79905a29f273bca7d1a1539d65458e738a76171272bce5719d939c629f83c89cdf0cac2c383fc9cdb0e2c2c083fa9cd70e341fd4e6983ae0cb425b84969ccf15142a7845c9ccb1ba467e4e5799e6395c67f4e639cc2154c2a4845d09ba393a730c5e50bc2163c26e4e5f98ce218272ec59509aa178a72dcc6510c13966330865913e6015444e86409caf1b5c42b8e5590563402729c4df08b939462c7824b0599393e2ca85e29c9b0ca44514e4b845a009c0de81c3015e00340278e469c9315242c785de9c8f097c22e859505911f960cb819b02ae140a3e9c7e50fa61c32722c8090afa0aca721c0a1012a003c47b816b0cea250c31686ca967b024c04f800e95df2bbc59e4e4191fe33fa5e6cbcd1c7f1c145798c2e9c7b2bac71dcbc908a929fe53f8d0a9a6f34dc22a4d57884e355a2e4c1570b9138e64a88cf89c6f2c145bb4af1800e2bcc578495392a6342a571cae3180516962d2845c9c6b11544308bc91c63322c6334e2982ca20c43664e0f8cea19cc6b24569884e15a46cd4db19b622eda644caeb1911380e1d184169b4726344308da3193938060538cfc9a6f001c69b8bc89bff105c67c4dfd895607e26fdc249051d29e653c8d0a9be72bb46288c688a2b14546854d23932627f24fdc57d0af2348a117c9fb0cbe08bc25587530c5e07ea6f3c1650325302e65c8c0a9bbb09242e582328683107420c841706820e8422e4dd9800e36e45fb4d239a4633e24dec9bd1a15241e4838cf69b8f37d45f44dad99fe36b467b47ed8fda06d26d9c45515e62f323facdb305591fc63fa87090fe137166f381b49b77338460c4b1f800e2c7c6dcccc315b936ce70985c09b6333845f44dad91fe34122b4c57919f10996132808b033515962b484590ac936a61d28cf89b47330c63049c592ea28ca471c6c91a01172e0458dc68b9305740074503811a3712278c38901c109960cb819b02ae371a105c72713f9040600c819d01c608d405d826519e2082c0d98101051e0a343d587d10fc61f843ee85230aaa2d7c3868d0919fe33dc2418dfb0e6603dc6778ced11c633cc5bc85030b922a0c5688abf0bae28cc6838d0b032e066c669806515ee2d2c2788da31bf913c6032804f0542205c10e8d010eea056c2788cfc8b9333c40ce8235051e1f8c68487dd0fa21c341468b5f0aa2172c68589c51a0e2a140ce8cf1046a0a3c3e887e3051a15445af87dd0e1a271468385cb1a16238c6798dfb19de342429187ab146633446698b0915ee337c5a58c9116ea065c0cd80650b92368e14f858b043a33e43ba8e3696eb10ac221843d19f2341467a8a3f9246272645f89688b9306746788235051e1f443f1828d0aa22d7c3ee870d1a121ccc6fd8cef0906172c6858def11c633cc2a385551392340440b85c914d2178c24d8df29393208c42b45cb9c2e272453d4503846a33c40ce828f051a2d7c4718cf30fba1f443868dfb19de120c23285cb0a0628fc5688abf0bae341c685819b032e133c0278cf50132003c5418dfd102e056c6804a3f895e08d4678819d051e0a345af88e319e61f743e8870d1bf633bc6ff8d07099e33d421e85e30b92165c68588171a02066c0cb808d1c05238e2ca8ddc836328fc6844101833a08d41328cf1036633ec08081b111c6341c6d48a8304160064071828f051a1eac3e887e30fc21f742918d0919fe1c3407b873319ee156c2418da304ca33c40ce80e3046a0a3408081b3051e1f8467f80f719ee156c3f18d090a4606c43d58cfb11c6341c6d48a83041602ec00c8cf31bba15ac2df8beb15ee334c5ba4da981c612bc2668cef051e0a343e887e10fba33fc386822d01ee07bc51cc55b19ed238e0808cfb036606c455b8d0b15863424541820b04ca33c405d823500320674071828f051a1eac3f0852319fe03dc67b8da90ab6334c2418af717d617142e08465147106c667d81b304ca33c411a819d01c636b40d845a1826605040a18cf91a0225243668a7f14ee16844718a208a2b14542878a7891ef23ac47b4dad851e0a343e887e30fba34243868a8b153a342c6d68d06927f33e449f89729b5f23b44344d2f8dba34025bdccbd16a331745a842fb83aa16fc5f48bed16122bec5b68b4d056a1cd410e424198a22d720d8c24119e606c40808cfb0366082c1328cf1017608d400c819d01c60a3c14687ab0fa21f8c3f087dd0a461c346848cff0e6603dc67b855b09062de417d8d0b1a5e12bc6dc42fb84ca33c40ce80e3046a0a3408081b3051e1f8467f80f719ee156c3ee87d10e1a1ccc3f18d090a461eac1208cf3036233ec10580bb003236b44e48a7b1a0e15ac2668b7a8483040467d81b30416099467880bb046a00640ce80e3051e0a343d587e30fc2148c6848cff01ee33dc2ad8ddd0ad616a46858dd90b8106c60808cfb0366082c1328cf1017608d400c819d01c633bc147828d0f561f443f187e10fba148c3868d0919fe1ccc07b8cf70ab607bc11684af09b6127c24c8d071bba29ec54e8cf31a1615f45bd410199f606cc105826519e202ec11a8019033a038c147828d0f561f443f187dd0a461c34684873302022a0c0d882411b5e342c2be8db109662de46f782fa9b63099467881b3033a038c11a828f0fba1f4438687330fc6342414685230f56082c05d801916f536be0ce8cf1046a) (ReplayFast.packedGroup 6 0x36be4b88858882b21645698cfb159a341c0548cf5099602b46788ac71a1214ec55d8d0b15061c2403288ff19fe105467c857b0b7a2fbc57e8b2f1c0236bc21d8ced05da03d473e8189028233ca700c13302b605ac6768cf305aa105a6d7c70910b22b4c55d80a911fe105467c8cff19ea02b467880651c0223e46d785a50212065a6d7c62d1b5d38065698cfb159a341c2658a831576342c2bd8ac71a1214ec2de8bef15fa2cbc4b586cf0d9620ac069819719e633b416b8141082f03d40c44415801a002c211894b02da0e8c20b841509420d4c431886711423434365882b01a616c422c850f064a0f7a054ce011a023bc46768e0319de02a47498cfc9c07380c7204ef78f6e3bce11d827c9c07216476080ad19e22b4c67d8eeb1c0234047788ced086a2b1c684853b1576342c541806501ea3bcc67e8d2f1c0616fc5f78afd165e3bdc77cc13303113bde6788ac71a122b4c67d853b19da03d43e58ec1150616fc5f58af716c60a040ce8cd3182e2aec6858acd1a0e1c3c42987f71dee23b447c8a3310d225d431687310d96179c331868e9def244c708886b1d3d3bd66ef82469c0715ac2be857b19e633e40b5894b1c053bce7008d011dc23bc621a85031ddf0424776c15b032d3bae17482ed19de028c6764e0191fe33fc36b86d11c0233b2774c5bf17d62bdc6698a31146625dc74f88111dc93b9e07d80eb000d3b965008a031c61352e22a8d4b048d3b8e17482d319f633cc730ce4f1cc13b863748cec9dbf15ec5344e619cce398276ec7051d462e2a727c4d11c9d265e4cb8d069db733fc3078ed98da23402725c7051856322c0e88ae9000d178672584d309be399c70b85e09c9717942f1854f1c2d29265248d089c8f169438484391db20b1c162858f1c8e137c7254ed98bc2178c2698e669daf14ec76aca9d09961712769c8990cb13b466768d010dae3902767c0d3001d3b3620c8cf89d972b740034ec98da233f26d8cdb107f53b1e005800d01613b1646e81889bb718b46ed4eaf8a762a2c2e045a580160034057459f99f2167c2d24e8b8bc233ea47ec4db09ce117205ac2e11d1502b642c80ad016a0094007812511fa3abc0de80931cbe1cc2599cb0516653abe55d8d0b15a633ec54180ad016a0094007805500a604940718eaf1d5a33b4384806519de3b041798ec51a02237c4158cf30afa170c5f78afd165e06240a08cf90846252c1d2c4150d960e943404ec59d5a33b409286d719fd19fe21a8972816b02b405a8d2f0cfe33f2697c0a1012a003a33fceaf1d5a33b433f8d2e9d87105467c4ebf85e615ec1e8467f816a3abc05687091d7e3acc33f855b92d61b3447f855a8cff20ac33f4ebf816a3abc056870900ca06740de81c519de003c47f8055012a33f446f8ebf10b23b065698acd19f613346834ebf905633cc7568ced1d662b4c5668abb19f6341c68582f30afa0f4246fc6c90d9e237c3404eb3886a183e4b988f91c210f463ba8a91043e36242e140b59d5e3ab405683d1037a071439680b3016a003a1e8ceaf11fa1cc41e885fd19fe183c759441b883633e2759cd011d5a3ac636b8cec8c1f17f40568eaf0e123acc2adc8ed0d010f4605688fd1d5e3ab4398802b001e014c028870f0e1202cc14a822d0cfe216442985230ab6157c2aa84af0932136c73e8a8315761fdc6848cfb1a0e3404685860f19f2108c1e8460f8af624cc6ad886b11fe183a756c1191d593abe05688fd009e003c0158eab804e1cc2754c329134612b2749c8ff1d250f464b583d1082519fe14782950a960982056c7090e0e002c08680ad1d5a17240ad8ea8815b04347558eaf001a002c67680ad0cfe23fc7588cfe9d7b0ad415981d11c29377e6ef80069d7732b45724eb993aa299a75bc1d303a234da75ac97714653ac614788530e5a19643608eb49d5f06f4147467f821a002c00680ad0cfe3aac1e882928cff1c24755810d01c219fc396828e8cff23fc32c88ed11f219fc31688689d5704341278eab0ab611740e382949d57043406e80d51d5a036c006800b11fa3abc75b8eab1d623acc0558731086a0de414283de9d6f003400580ad09ae02ba757c8ff1d5d3ad636b8d009d5f043406a8ead01ba036c006800b11fa3abc7558eb1015610d475987310cb20a1431683df063a36ba759c6030cae38443654eb181ba035447e81bd10b21cc432b896b0d953abe006800b11fa02b405781bd045a10d439884a70c1e0c741bf4ead8876065a755c2490e121c1c754c85915763a7642188529cbf23e43074aeb95d6397a6adce9d0b7923f647e8acd10b12e4e4b988ed1ab502d602a8658816702d400480b291fb2e4c397829508f223f2753c1e51d4b1c145a08ea3998e309a750c8611be737cc0034e9f952216fc74ecdc71d313a563fb88529d1f1ecc5018a2e9d1b220c23e8acd158e26725c9ce8d004a0434007805502321cac74780951d2a33f2579caf317253a6e22a81e5178a331c5a04e9994d229ac5008a031d2f269c4d28e309d2b046467681251d271ba467f4e9187421042747c65901693a36012810d001e0464676812519fe024c7324e8b8af20aca47ec8fd11f22672744ca0111a53a1e2118d049d0b0cfc741c4551716331c5e24e81845a08cc028809d804a003a048c091013a003a73fc22d19dd39f641588529c631c144308e311855)))) (q (q (ReplayFast.packedGroup 6 0x33ec676842b19f12ae66838d0b157233ea568ccfb1a0e2b44681443f99f6341421f8cf488873414676844319f535865768c2d000e067c10c81d5053a35824a8c95112ae21a2485c8d512d6242a08ccced023233da781ca33146225ec780ca0508a93bfe4f58c5714fb32e465b4a7794fa129453b47eb9a121fac67f42cd859a08c416880d51679109667a842519f13bf650b894d14f93bee42b88591046362a778c46703693bbe3ef88589ddb05147364eeb89c2135422e4ea3934e269431387051d46300a774c4e3037608ca771c97912ee3a5a42acac71b16215258cc13516313b864bc81a30eda3b6276dc27b042e2d8c66a8b4a9db3087c5bd89ec9da31c147728c2b0666090a58cc0e5046e06240658b2919c22c62764c32f065a3a82364c6750d913ac64b48af7193639bc582cb051781196e34f81170216003c04786330cb523ce4798cf69d3b15f4749c143102e0ad2748c6730d913a3631586c8845708ac6774e7b98ba2cc2732c27d04f603bc07281a11a6d398672989e713ca131c3b68bcc95ef25a46488af719a6397e5188a331cb328145018e5392f225ec5e6409d819a02726a0c7d91a81391e0cd81170b9206625e6cbcd08a90b2616482cf0e9a07e2584c3a10b1a104a57dcc5318ae2c2457d8b6d169a0abc0d982189c37013c06b800e9bcb0e141bf8029064d1066433834b0826106406b83b095fb0f141e4838b071e0bfc1818e3487cf314c62a8c5718b22c2457b8afb15fa337c5d68cb7165e27ac4f481891172386c74c8a6307ce379270dc3f307d6299c6f2ca27078923fe26585c28bc3134c72945638dda1b946f28cec89f70b24679420b8416341a132c319090102a622b84e31c35028e7488cf8813702a43ee8cf111fe028c04d8eeb19f62b4c7308ee30ac633ba04dc0a311fe026c05487dd19e213ec2b1826519da0bb467d8ad31c8e36ba132c5cb021209922b1c0a311fe02a43ee8cf10e121c1c67982d505ae33b467d85cb15a6042442b85e1032e056c42144fb99de026c67e80a90fb233fc3ee8cf101460ba467d8ad305a6158a27cc4fb08ae13e2706cb0516a5376e26a8e668147376c05188ff013633f405487d91db5376e6ed8ced11fe026c67e80a90fb2383467f49fd959a27f2706c5031dde3b6246ec239046e34da415c1d51c95158e679885710563b62116cc2b0e09028e0518cef1bb633b447f809b19fa02a43ee87d919fe1c1c6c58d090f561c3c3848a8315a62b3455d884f1d8233ec6838d0b045a065c01281090162015446f8ed8845b33bc67e877519ea230c678853b19fe0194099856319e615f42df8bed15f632dc4f589a50459158e0b28ed8845b15f446e40a39bb633b447f80a90fba33c43838d8b1a121ca405185cb012e33d408483b3032e33cc09980d702b6340472c8ad3159a2aec67d8d070ac6342c29d857d1daa08b440b8e0c9cb31c24383885712e6210a706cbe9039e2c24706456387be11bc2b1845b09e525ce47c893b12e50f7e1ef88f91c8311c419242cb859633ca701c2cd19e5376e05487d919fe026c7324daf95a6215a4fbca851d3123fe04d8cfd01521f6467f843b1dc118f6415882919e6342c2adc57d1d5d026e0548725013634046ed865888472bdc11a8b6304f9026e05487d919fe026c75840ad93ee33ba04dc0a90fba33c421d808f013602940078cef02120ecc679855b05a634042118ad31d8202b2211c43b02120ecc2ad87070e121c94211884310ad02b60568cfa8ab7042421d8eec815b1f7467887071b16342429d843b0e4a1c9c38786a70846342c0568d07159a3962211cabb12e63b4c3208658815b2a7421d8109076633cc3d580ad102e15f474f885b1dd10ece0ab8196815b042421d893319f205640cb40a9815a0ecc21d80a9032d105e0ea8761043910567728a3081530ecc0548d01004a04740848cff001e023c76443b381523b421d2c0d9001d04a61328cf2815b013c0548d0110b202b46788abb0e121c1c47f88ed11f225ac4b88cff02520e9420a802b076510560278d010e121c1c39880270767003c74e81571d610e965638d090f9621a4027813315a633ec29d8abb159a2a0c03289751d1a2674519845708b211e466989cb15ee2cac1ef80d70766003c20288a30c7a026c67682ed082d04a601280cd031604a2054c85915a633ec5668d07015233d426580ad19e22b1c684853b1576342c541870700ca10541d28133009e003c0158029004a009c47f8cff084623e470888ed10d21cc44ce84790ab60f7a46ec2fb0b8a2fac57b8cd3146628c44bb8ee48ab7115c22c89cb0766059c2028ced114618b473244238876108c6768cf905da03d40c4857b11ba16fa1d2c8ff0ab633e44a58daf082a21645698cfb159a341c0548cf5099602b46788ac71a1214ec541870919fe1f2c1d2800f004a009c0cb8ced05da17145f58af719a6380a1d2c05300aa0e92701c02b1cf5156e6d7841510b22b4c67d8acd1a0e02a467a84cb015a33c45638d090a762aec6858a830e1215ec2de8bef15fa2cbc47f8cff1c06065c67682ed01ea01940c4814119e620ac2ad4e0391fe21645698cfb159a341c0548cf509962a0c0568cf1158e342429d8abb1a1615ec2de8bed15f632dc20a8065004a003c094808b011e33bc67e82e911860f443ba819d13da397c700c9750e61) (q (ReplayFast.packedGroup 6 0x1a14488490f94460ed4342890e9213288c1da89651211268651189a08d971b2c680455d9a12342c2ae8d028827104c67c4295852a33c26b2ccfd1aca33fa686c6851a1a3402510ca23144128765118a4b1439343e3538d0e92c70f843538a4b12c5257e1f086a7149625944af490d94461a141da896512192a065408d0a84bf098c12f425d84c60a5c12e425b852e098c12d4291852233c2146c28d19e10a3e1478cf085270a4c67843b1876a0ec21d6c3e1076a0eb26d4cda919ed0f2e1e58cf68813102467c43a399ee0e8c67c43a9875233e21d5c3ab19f10e9e1d38cf6875f0f841da83ae881b103467c440b881633e2202c40519f1101e2038cf886e30dc467a437586ea33d21ffc3ff19f10d0e67c834319e90d4e1ab8352868f33d41a38cf686930d2467a435587c20d521a5c34b19f10d461f0835706a10dce1b98cf48b6f0f8414b8a4b0b6d0d3e1ab83e1069d0d361f08357069927364e889cc83f70a5c0fd41f983fa07e20fac1fd052e07d20e4c1fd04c607222b3c26314460ed42b34d859a16361467c4565944616e413183b50ac913d64e881fd0b7213d227bc9d106ae07f427b44f393a20d5c2dc84f28a8b33dc2a28cfa874333e41d08cf68a9334242a48cfa84a7094c678425984b233ca2cbccfb0b2e342a2e6c5cd19f516c62dc8a4b052e16c22e3c5c719f5164667d85911a15103e2078cf88803100467c458d99f2163467d459399f6164c67c45b387c20a5c52585b90b650b161628cf294df29bc68542c1858233ca163c2c719e517462e88cfa8b9f173c67d45b587c20a5c52585b90b6916be1f085b9149616ba2d6c3e10b720a5c2d645ab9a1633cc2d58cf88b47342c2d18cf28b3b33ec679859d1a15166e67d859b1a15166667d8cf30b3233e22caccfb0b2a33ca2c7ccfb0b1e33ca6c0cd071a16360468146c78d8e3402367c6cf1a01363e6818d0b19da33e46c78d009a9f353c682460d8c1a33fa2ffccff0bfe33f2350c6a119fd344667f8d011a2233f2304c60919fd17f667f85fd19f9182e3058cfe8c0b181467e460199fe180467e46038c0633f2303c60719f92b5651189d1108a292c4b28ad49aef33b46bb8cf8870f0e1c67a4233846633ba118c23119dd34fe67a8d3f1a09176e2ed8cfa8bc7178c67d49f993f2341a4fac9f51a0d197632e8cfc8cc3198467e465f8cbe33f232cc65919f9240e4818d088bcb179467d45df8bbe33ea2eec5dd19f502c60fe864306ae02c232bc65719f9025667e809519e9029e67e8ced014e33d20c5c18b19d90de61bc8cf4813f33f404f8cee844f089c67740a599fa33b40528cee9bab3754676409799da025c67740a199fa028467a4191832233b21bbc37719e902b60568cfc813333d404c8cec811b33b40468cf481570d5c0fe8181015502ce1ab81fd0302190c059444987c225940c08357076a1122223c3570b720f841da8965088d0c961ab832486470d5c1da832289f30d5c2dc89d103fa13e2348c69119fd1a5634a8cfe8cfb19f468046818d0a1a02341c6a70d0519de33b8cfe8d271a4c67f467b8cf6340234dc69b19fd19d667f86751a0102be0c0864306ae02ba0fbc1fd052e07da097c3b504c61a14097412784c60ed40c0812682570ed43428181025505e63538181052e05e20bbc3e1052e06040bb417b87c20a5c0c086a702f50b3e1678cf285a30b446794193832633b20ccc19919d91b363668d008c271a1430941cd84c607320e5c1fd03951846321861083e307c467941f383e633ca0f5ccf303d633ba483ccff120e34222aaccfb19ee1554678455f99e233dc2af8d088aaf342467d855719ed047e67b811f19e1046608c8cf0823b33fc676811d19ed10ce67b8cf5086633b220eccf919ee107467a443999ee33ec21c8d04886f33ec676843719ed107e67b8cfb083e33e2091ccf7024633fa08acced022a33da210ccf719da108467c48438d4e292c14b884282ff0f84353829702fd05f61f082970d4e06040be444b87c225942dc8181076a112a222c3e10b720d5c0c083b50889065e0cb8cec832b0654676419b833633b2090ccff024233c2088ccff022233da085ccff021633b208bccff022e33b268ccd191a0923ee47d8d048d471a8c67f47eb8fd633c234bc69719fd1a6634c8cfe8d3f1a7c67f469d8d3a33fa3edcd030fb634223f4cd090fd233c23f1ccf11a121f8c6814d8b9a12362c68147cd99fe1f3468147e799fe1f9c67847d999fe1f64681484f909e340a51eca3d1a111f7e67f8d030fbe34223f7c8451446098c3f747d79a121f5c67847d599fe1f5467847e199fe33c43f08d028fe3288c13188450d0a1fc241acd0b106a3402411cd011046340a412cd0b104a340a41ccd0b107233ca40fcd0b103e340a41fc845052e1a9c41f483d908a1a9c41e4841908a292c14b8840906333cc4188d00906f33cc41b8d0090773404685883b19e520ce685883319e529c65388d0a85870b0c679482d9a06342c4168cf29cab340c72a8cf2904f33cc4138d02904333cc4108d0290b32164681485390a6340a428c8511a05215e42b8d028fe7288c13186850fe515862dc8a23076a158256dca23108a16e44b28a4b15b52b5e51189d10b72292c4b28ad695b3288c52585b9108a274456c4d9199e634246c88d02885b33e467d842d1a0910962128cfa8857) (ReplayFast.packedGroup 6 0x23de68288f719fd16865118d0b0b42341255acd05156a33b26d2cd0519da34246d28cfc9b9333cc6778dc919f5367667f8d9d19f9373e67d8e171a152d7e6788b5f19f529ee5118d0314f6342a6a6cd0b1a9a33e249fcd05127e33da6e6cdcf19dd251e6828d0b128e340251cca3919e1365e6eb8cec8b730d5c0fe85b91b2d367e67c8d9f19d936de6768dcd19e506ce42281b29b2b36546814d7f908a1a145118e2282072114081495392a634024abcd0112ae33e24a0cd051282342a4a2cd05128a33e26aace391a012536680894d1a15253e67c894f1a1534a66948d04927b340449e8d04942f342450b8d0a850b0a14678428b851633c2143c28719e1071e0e38cf0838b071467849c19382341a4e3c9c71a1529ce5398d0a9387270c68349bb9a1626ec683424b99e2092c679424d99e2093467949ef93de341a4cdc99b1a11264668389911a110ae615c8cf2857b0af467942bb857633ca208c41119f126fe68389bf1a15265668389951a1126664cc8d068aa333ec2a88cf084c30a5c13041c1838233ba0dcccef037233c20deccef037a33c20ddccf1037633ba0e1c1c319dd06fe0df8cee83df07bc67741e799de079c6794221844233ba0f4ccef03d233ca26bccf509ae33ba361c6c31a011afe35f8d008c6318c467e462d99fa18b468046378c6e34024dec9bd1a0d28666858a191a1125666808cf912b2342a53aca751a15286e6858a1b1a1116a668585a919e5169e68585a719f1134e67d84d319dd13a66778cfb09d233d226ccd0709b233d226dcd0709b633ba26fccef09be33ea271ccef09c633d2273cd0709ce33ba277cd0719ea13bc6774225844a33ba270cd0709c233ea26acd0709aa33ea111c22319dd13b66838cef09da33ea2a7ccf70a9e33ea2a9cd090aa633ea2a6ccf10a9a34222accd0919e2156467d454b99e2152c67b454799e2151c67d4d139a0e34246788d131a050c7667b831d19e90c861908cf486ff0dfc67a4381870233d21bec37d19e90c6667a831919ed0c6e67b831b19e90e161c28cf4863f0c7c67a44d199f6134467a44dd99ea137467d44e59a0e139467a4d2d99de36dc67644eb9a0e33d42758cfa9a5734146958d0a949734146858ced19ea34b468446338c6633f20f6c1ed19dd18d631a8cfc8c7718ec68049d19a06342c6aa8cf8811f33f40478cec812733f40498cee811733bc0458cec849f093c678425584aa33ca12bc25719e50926678824919e51ade35b8d00857f0afc67946c18d823402362c6c51a01056667c815919d9057e67c815f19d90586680816119d9056e680815b19d905ce680817319f105b667c816d1a01055e676815719e505a667c816919e505be67c816f19e50576676815d19e505c6680817119e505ae679816b1a01058e6798cf902c633b23eecd030fba33c24c9cd07132634224e5c9d11496272a414cd031a1620a4680462b9a0218ac67e46798cf23402339cd010ce633fa35ac6b51a011ace3598d008d731ae468046bb8d76340235ec6bd1a0118be67e862f1a0118e631c8d0082cf340467c816719d9250e68089431a0935f67128d0a92973404682894b19f105d66808cf902ea33ca0b2cd0119da059467949499a1633e44a48d048807100c67c437b86f633d20c7c18f19d9109e67c8cf5084e33b221dccf719da10ec682443199ee33ec2188cf49af333dc7438cf8885333e4682842919e911066828cf5088233b24b7c96f1a0910be67c8d05085e33b221eccfb19da10f467a443599ee341421a8cf48bb3176467d45d78bae33ea3e8cd030fa233c2338ccff0ce23402417cd0b105e340240ecd01103a340a128c25119e11a963528cfe9ac733fc6818d6319f9350e6818d0b1a863402480ccff12023422482ccf7120a33fa479c8f319fd35766ae8cfc87af0f5c67b4a47948e3422521ca431a1128de51b8d08946b28d468448f199ee23c46844d319a6233d21e7c3cf19ed0f661ec8cf687ab0f5467b48eb9a0a23ac67f48e99a0a23a468448f59a0a23d4684496d92da341247ccd0511f233da476cd0511da33da092ccf119fe049467b411b99e233fc08d8cec87a70f4c67b43cd879a33da1eec3dd19ed0f6e1ed8cf6821b33dc0868cf0821333dc0848cec85130a246784283850633c2089ccf1022633b20c6c18d19d9041e678810719d9043e67f810f19e11f3e68487cf1a052b4e6828d7d1a1125ae4b58d048bab175467d4a6d94da342a567cd051c32342a55bcd071a062adc6854ac39a0e34245618d02947728ec6844ab19a16340c5588d08959b341c6828acf19f52b2e6828d07159a340a560cd051a0e2b046844aad9a16341c5568d08958b341c6848ac519f52ace67d8d0b15663422557cd051a162abc68449f193e2341a564cd051a122b2467d4abd9a0a342c55e8cfa957734146858abb1a052b1e6828d03158e342255fccfb1a122b2c68149cf99f6340c5698d04933f33ec6818abf1a1525c64b88d04933b288c4e8899c864f27444cf4263876a0c9a098c3b504c60604342813092cb33e46bc8cec889b0ed41ab818112ca16e4226412d84c60ed434281810259256e6bf8cf88d4f1a9c4b28a4b12b5258652589ce8c7f190c31f46418d4e19021f0c3e10d4e292c4b2896092bb0f844b28a4b12b935be6828d6f1a112556685895519f124461da8a2312ca))) (q (q (ReplayFast.packedGroup 6 0x9c73f4f9d9f16227459c4f9b82d61b327ccc81d0e193e5e0ea82b49f2b38646f845958b1e16527c9c5590bc916562ca845c9f2309347bd4f8b8cb23e2c32f486f90de0dba7c7cacd127626ec6e78a789f072b347c18f8991f63df47c44f8d86520d9a7c4c8f51be23e244f94f8b8056184a7c4c6d311f53e1e31b88370d8d18c631886589f0b20242c5814105653e0e6b78acd10b2362c52189c11b953e067be8e8a9eff0bfc1e44f7d8dda110a7bdc293052200b44a84f7997da3dde65c8b98910b197c3308899110a21a27bacc9717793dce09983f10d9a1fdc5344f718312019437986609edf019403f84d707093db656987bf1b593d961e783a11ec93d763ce86ca88130d0c1d0840909ba0dfc18c831d08ba3d74434488388fa220c1314f698b1a3da27b5c6cf0d961e743404f698b2611727b3cec31d9a145c1d84f6589ba0dfa08fc10d023e003a7b1c3a1079a13741be4d0185a2340427d409d809e02727b0cde511060dfa752cea503c528965318a2513d1386e2098e1b1d993d7e027800e9ebb225c1c2805109593d6e1a28b0909ba3d661bf8f5796120c641e7845d0b26104a7aac0650102197a75bc2db03122cac5978cd5192e2d8c5b9828104fa0ad40d0819f046e3ada7a9c5ab08353d4644d8352932b13844ca8ac51b693d3e2fe87309e9b18bc32f4f4b9ada32727a4c87314653d1e6ae8df09e8b2b3c7a1cd191e8324ec6f84d1b8ee6020c461821d043e0dbc4f589ed092a1d140d183031a363a9c79fc7fb10993cf631786ca9e7723d449d4f399afa1b3a79bc4e5070d3cd634a865c9e67280c5184f319afa20ec3674f2f90761b32796c57b0b813cae5cc8cb919253ca63398f278c7621a2792cc551e4733545d64f2197d63c7e66a8bad07913c761c68ec89e372b046f84f19934a22b44f54f178ea2190278ac76f0cc128f617c82f105ca28f40cd4f138e9a362a788c2f905e20bdc172808b1d2a04a277ec23505650486090800e86e30dc477e8ac70dda23ea787c6630d953c365828cea9e1731745d94f098ede1dcc0564f07852a033c1484f059a5635ba77ec3711dd21b5c47d4efb9ade3bbe4a28df09dd7014c1aa47d78fd21f5c3864ee99be23b7e4a18d6e97e711d423e837e86e30dc405388fb1ade2fcc769cdf10da2250a760c5370b892fce1b88ac7014e1b9447d437186e211c251ec1990226172251dc7f7100a20240b286cc86e30dc41dacdf1113635ba1b8c3b500ca029c696837106ea2b042668ac705ee2abc6b78a3b03620d14240857b033a0f421dacaaf158e2b0454188fb1ade2b4c47a83b5147a06c41a488a1068a15ec7638bf305e20b9474a87e497e73b0462f8bf517e6170c2e084cd0a6e06ec74a82949d8f201440481651d593b06759884d0f823a540cd4eb38ede197a756c7f7100a1b3a74ac1070226003a748c6730d993a364998ede9d0f0d146b74e818af2170273ec1bb1b0d39e612482ce9c8326ec6b74ddb8dca2b1a238c38108e20e126dcc47308f60dfa6bdc11512c9342e69783869a1318bc3674d07952226945354d05931e001c6dc8c9c996f32dc65c8ce49a072f246bd4d018f42097a67fc00f06860e0267ec8ab13d533e66638bc508a933ce18c8cef868a0dfa4a8c47f0e5e072a485ce8b0bca163426e46859a02254467c43b5876a1a144854a7794ee342a166ccfd19de0b346794cfb9a02342477e8d0a99ef34046848efb1a0533d667f8d091dde340a678cd071dd633ea676ccf119de3ba467a48559a0a340c42a8d088d9333fc3648d008cb733b467f865b19f90d5e1ab8e4095f733ec67b8ddb1a0d026e6828cf70136340a422c84515f5399e6828ec11a0537066828dc119f123f667788fd1a0d27f66828d0713fa340a72ecd0719e6397467d4daf9a0a33ec6d78d029a5f33f46978cf49cc733ec67a8d091cc633ca72bce951a0539466788cfb1ca233ca727ccf119ee33b47568d049c2334047468cfc93e734047088d04830306043428e571a05237e680868511bd24ee685893b1a090b266818d0513e6341a14bce8119dd02a66778297015233d20fec1fd059233ca2cfc59f19e5099667a826519ed2c2667c8cfb161233da051c0a319ed392667d8e6719ed2e4e6828b9319ed183e6828cf70c1e3402723cd0519ee33d47598d0092e7342c682897319ed390e6798d031cf2342a20cccf9076a106233fcd0519ee19fc67a43df9a0a33dc1ab83de876733cc1d98cec9c7333ec6798e4f19e92cf667e8b3d19dd37961da8de519e938a667d8d091c9233ca712ccf319fe391c67645e199de178467d409199de024467a4e239a0633cc73e8d008ac7158c6774e2199fe3a446804e199da633f231ecd010c7a340a6a0ccff1a82340a321c3570c8607f476345a586ae190c0c085a49bbb33bc6798ced1bba33c21a0ccf719f20d0467a49fb93f63412281cced0a0633d22e5cced0b9633ba6fdccf31bf633c23f2cced19ea1f94679456999da15a467a4e1799da33cc7148d009a47341c6918d08825333bc0948cec9c1f33fc67e8e0f1a0137f60fe8dfc9aaf340467a8ced1aae33e26f3ccf319fa33d467f8d051c8634026ebcd0119da379c6794b7599f62dd467647d399fe1f4c68445c999da1724679422f9a0e340467e8297045e33ba6c9cd931a05370e7108cee944734146858dc31a01) (ReplayFast.packedGroup 6 0x3c368808f1ab93f960cd8d8d00520f7a4e1c9c30bc93f8e369860e90df21dc4374f3786323cda4e1ce4913862ce27f0c4d51b5a10e45668fdf8dae183a7eec58d1d153f6e2f285e30b263922780cb35036d1c7e0e981d103aa001c5708ae9198e322c6548bc91e02123a26ac4d50e3e10b45668fb91fb31b4c7c04b5d848e0e7c5ae8c51174d3f5e37686e11fab23dc7e6c9431be13f262c98b5e9f733bbc47b4fa39cfe370c7c1c75313e93e064a58df09ee301f40c44e5d97ea2ed24e0c81505691356566871f085a135477788f71be2252c36b86d11f99135626a858d0b2633c45af85e48e3f1c7c17789c098cb0c0c45d8e68938323dc7c18acd10b235043ec89c11f460b22572c7e110b126ce352828f006a184238fc9b30e3e03dc07f8fb893670bbc2768acd1366216442b8f81167126ce17784ed1f062b3442c88570f2a082c3f946218dd205042a187cb00fa06245958b2f1652335464b8ce116c62eb460b8bdb160e09f41408e7107920f142e682370476067c0d18303071e26cc76485f90d1e19bc6078cad18ca2b946148861000e1c140e8862100991c7e1778acd0e3e39740c084429cbb1c7c1778e5c9e170cbc1b64e5d959a39747c18df111aa243c431887b10ae372c416882712c11c7e7b882ef1f062b3438f84431f923f347e98fd11efa2354487886310fe3c2a7e9c19b03320334097800902fd3f463218ecb032e3f3e027817e9f9b3e0c5668f7d10b2215c46a8795121e1fcc431887d0e0e3e3a7e4cf8305de3dc438f8443159a3f247e78f7d128627cc43f8f0b0c863b2c7e681969f9f0bbc7c18f710e3e110c7e681989cd339a41e44fcd85de2b347be8fcb8d8a215a78ecf1d07f53f2656688571efa1afc4f9887d0cb11c7e2a187cb159a050436b885910ae1fdc40e882310521c342c5820b0e4a33c438f84fd1d6d3f1e42c88570fba1f447e2c8270e193ee62218fb89f87216442b87dd0fa23ebe411870c89ab178c74584d516bd3dc61778f83159a216442b8faf0f2a1f747d8870d08b2115c2a884e1104e3dc44124fb985de3e0c5668df111aa243c43d8faf90b2215c6e58f818f2a1f743a5870c9efb110c6f8471f80ca01fc330401f8e3e007c0db4e718a5a28761c583c48b9b0bfc73842ef943a23dc1778acd1f5e3ee47be84e119e2151c2e68dcf1f013efe5e584549f1f196433080550c8117367df85cd0b1e14643768f8f0da6151c7e08199032e041c74a80551f853e3e42087951f1d3f0e47188df0f2e3e3e3848f8e9f83056c0b0800f1d2a066c013828c9f7f151c7c04fbb95e230527becfbb05de287447b8faf159a3efc4df8b5f1efa17927dfcacd12c212947be85e29f7b2ccc66e4fbb959a2ce27dcc2ef1f062b342768fb90bca178c2a88b5f094a128c4fa8e7f037a3ec27dcca1d1efa23da7dbcb5f0bbd3ed63ca87a105213ebe7c18acd0e0e3ebc2768db5167221ec3a989a11f6706ec73f4fb190f626827d7cf831afe1c1c5668f7d1f1e33c42f285e316be3eb62528b389f5718ac32c4fa3967221ec7c8c4e113413e3e22c85471f5a14647454f7b9a6629fc28d8a209c5f197404e86a4943b3e0c4338863121e0bbc5668a1d1f4638bc4d0845908ae154423a8b391376270438687d51f223dc62db85de9c5f2b347d189991ee22ce44e18e2f08b93dc65668fa319e238be2a3872b0e4e266439788631ef60a5411a824b0a3e038c08d82df1f1e3e140a08b6d1c5e3dc250ecf8310ce218c48782ef159a372c6da849f1376225c4e0889d09c233c42768b5f1f563ebc38487e7143a3ec428c8e8b0de6110a7d8c293021e0ebc6f885cd0a413ebe38687d504a63eb61498291005a072a7d5cbc30cb21c3434e86a104a60a4a7d1c86309da2ce44dd89c113862d7c2ef8fa308b206ec4cc85b70e1a09343ea82909f4711744d0858f15bb1cbc6e142ef9f062b343e182ef08862b741758fa310ce218c4878f451be22a244a18897113220147d5884d1b962ce423a89a10ee22f0a7d5c443159a3e0c6f888970a8631547d4ccd519a63e9e51989751b953e960d081a313193e8e1778443159a3e8c6f888d510d221ec43e8443159a37c46da8dcb0cc21964047874f0c8213544b08d7c9e1713ac5668f0a9f471b9447b4f0b86fe0e1c775845b08ae12842b385dc9d9700940974e6986de2eb466a8b9695cf330c5734add85de110c7c18acd09da17942f1850f0ace11e456e4b3199863b2a56ecacd09da36d2177cf83159a1bb447b8add09da39a42a187c302820bbc5b48c5d19b63c2a177c2ef01e6150c3e18281033a2cc45958cd519a63c2e59c8db5137625d45448a329663062437986e100ca08ba56ec6ed11ee0bbc0798f830a862b3456e838f078a2eb466a8b2b1f461b840a08943031237c403e843e95bb1bb447b888705de03cc7c185430f862b3456e827d1f46050411c86f30dc218b44a18b551be21b1c21f87f700fa3adc0c4858516623c2c57e4fa38dda39a647b86f30dc2250c3168b550d8e20dc4188df38e1a2f0e2fe865896ab1a4c32c4add910e0bbc0798acd16c62d9c66a8c9716562ec41e483c50dc20e344a18df1087e01f418183010312218409e8df293672fdc5ff8cc318a2318456e8bc3184a2d545c28861000e11543828247062a16144d98e689f43330459a4f1d87fa0e3c78e4f9f8462)) (q (ReplayFast.packedGroup 6 0x250c7c0887d10fe4024032807d1a6219741c084d10c5e0d52804c103016640248028f810b1605044f9887f11ea21ac4898dc101ee0b6c0c48b2b165e2ca466a8c9719c22d8c5d68cd3169e2edc73883fb07fa0e3c80785cd1cde0cbc71a500f865213545428f8102060dfc2578417201e3f0c3e585431dc209f45188a3304763b9419b8e52a01f223443088c518c2330c63d500d865e0cac71a4e6b8b1624cc7358ec89f9317947e485e2a017164c1a9500981663f5a6e0c0b311ee37046954eb78b36104a5fecc8b17f937060598fd711ee221c68c88fb05b6040c26a9005122637044a1889b1132050440b8ae50a8603cc80486dd1d6d40267b88b2b165233546708bad176e3b767378afc9d6f03cc2a1858b02822a1416d900700ca06245958b2f1652335464b8ce1175a339c5b98bb71ce229ac53482b507fa3adc4d384950f06074419e87c91db9401e32e838108e218041314f6d851e1a9401a8f6ca00b02cc6f85003851e0a5435285470cea098220ccb5f0a8e164c20c4fdf8d963b3476186751fbd02ce4e786ed01653eee7dd866ea003001c33387049fff219c431890e81672af44e7880909aa1dcc4b58ac915060b6c08188f7110e02cc2a180f30f86213462a8c5f18a633545fa8ce116c6334c5ef8c3704fa0a045198a31046e08ec0cf81a312ee28047728ee310c207546338c690e8e322c6288bc915da3c0c00384bb0b12012c24b40b381661bcc3708d609ffb27ac1b686151c9b268c72640b38dc202ca7fdca33146225dc7f2c9791dc902ce7f280b30c5a3fd402780ab1ff3180432c4ff596aa1b2a7f2c6f301413f7e2c683b081430284697862d021e19d436580d51eda3f1634e86589edb0a4c352828f0aa23b9e2fe81ca887320847e2410388723f7c0818ce51eb636b447688f90da221a44f98ee699cb0664672819a9eb7023c6ea85c9001e04240cb4ee782ca062c0cb8115001e18ec7b54e478fca2114672c1150b910d260c585cb03320d240cd4545822a003a0c5c10902b6065a081cdad08723f7c0c581031be2183c3688544978b30b43824545814a35720c5c1030872062c4b943dd90521b3a0c5cfdf09aa10e46d688f90206062c2a2893f0cfe0f74745467f893213dc22c85b68a8b36b47ef8103031623e421c85e51fb60f761ee819b032e013c3078b9302fe1b4c32183db81363e2a1bcca8516962d3466a8cb919a633945198eb512f23a620c5c1031fbe23b447c88691b5a10e4723867f11362f1426e8545108a3a2c28b818b03360f6c1c0418b86f2062c6c64bc59a621b4405341039fbe36b421c89cf0206158c77343478da60582081cabd139e20247b68a831fbe23b447c8869110e36b4569843909aa0b7c3b9884d18aa317c62d8cd517ea31746248cd316ee2d4c65e8347095e17545e281031fd219940328ee78332066c3698109069304540b0800e820710e47ef8abd139e202416f84d50ee62a0c7b6884d18be2fd45bb8b53068e17545e288ed11f221a4081806503360f6c084811507020d240074bc5895e04640cd819700ca04cc10f819d052a0a343cd823501aa0acc28182610b160e847f2434789aa10e45698dad11da23e44348fdf139e2af47b68a8305be20243b9884d18b6317465e8c5f17ea2d4c5bb8c5519aa334c6248887068e2f142678fe90cca019404186d31ac318b432f4665882e087c10e81a303a63b947818a2b14622f2429782671916394c63387930cca21825e2c4d5087236b47ef89cf1eda2af44048a8305be1dcc4268c5f17ea2ddc1a3810300ca0e1c1ed819a820710e447688f910d225ac7ad84d515a636b47ef89cf157a3db40818a8305be20243b9884d18be2fd45a98c5519aa334c5b18bc50296051c6b08c5117963fe25e2cabd087223b447c886912d63d6c2c58a83139e0b7c7b6880909aa1dcc4268c5f17ea2d4c5bb8bc118aa3354669888715a6121415982b51e0608e411b823b03a207545e28bc71ca6331c6568a2b17162e8c500833d073a0fd2422c199032e0424281434785be155408c85db032e15ac09982b3046a06ce3698fc082072a0c16f88090ee6213462f8bf516a62ddc0718103095e065c0cd813300ca087c0d982b30b1625946cb816682070b7c4048773109a316c62e8cbd18a6338466f8c5f17ea2d4c5bb8c5519aa334c4438103068e133c7f4884500da3b9c5748aed191631445e48c691e0621844d485891402299a422c417043e068c1388414868f202416f8773109a317c5fa8b7716a6040c0718c5519aa334c7ad858b108a01940ca8387070a04cc1a382b5056613f40e981d51fe921162c582df10121dcc4268c5f17ea2d4c62a8cd519a621140a58ee715d2322c5e48ff99e0612ec7fbc1d30439211616f8773109a317c5fa8b5316ee315466a8cd3108a0acc24281d504723fd611d826b1ca628ca081c0e30ee60b7c2aa85db032e066c2b5813300ca013c159823502060a4c146821f004e1ca4267800f0396035c18c8d8c9fe706e41464ff18dae3f0a7eecfdb0bc215147ee4fef89d20e127f6c6350cb93c0e781852f0a8211527f5ce5502e21b3a7f4c8b91ad53f9e41486c69fbf3f9c6d684391fbd3f9e6d68fe18dda273a57dc8a11d99270e26e8345161113567f084d511da23e44348dad08722b347be8943138613ac6788afb1d16145c7f28109022a) (ReplayFast.packedGroup 6 0x26944568efe9efb02cc6ea808f001e13540538b770402040c0cb896502b619fc7be8a470da621625dacbb51efb3ffc78ccc5b1be1397e5428e5e973f2a1466e8cd117ea33845cf8cdf06de0c0c74c4c5b91aa258a33fc67f0bc92ed67c985590cff19fc7454b77840202cc26a8a83139e2b24332c2df0ee61efc404884d18aa33546248cd318be2fd45bb8b5318a6338466f8c5b18ba32f43728065014e023c6ea84cf001e3fa410e821f082e074c5da81971d2a3c643324bb5816e04cc0ac815b0b1624cc1598e9914d2068c6f7420191ee08047eb42278bca089c1464201816608047be88f7110e346447d810309aa40ac4e78bb5033639ae3518858978326a44f54bb5a052162c5428d2d0b96230c05b810b032e04cc0ad8933102e3c34801854310b21eac6a08f950e66337466c8cd117ea325c6708bb5178231cc66f8e6f07f639b41fe8a6915fa0cb450180f90772394c0038e6b10f22ba42f58c8b0459400e3f09002a05702cc10090290b16135447d8a851efa040c404876f205606640cd80e30236045c085854305b21f0c007884d02c23154629893319aa33845b18cd319be09f45198a3114d608ec5008ee2a05b337c535502b8b96042c0cb86d902b540a680e811702162594813c5cb033140760cd819702b2172a7bec8f7014a066c8138117021618d4007420191ee08047eb4e3d833a1cc25bccd410d49080605984d511f623dc4438b790206150c81089cf05a62a1480e858b1efa244c4a1881702a240a43ba88590f561a8c6a08f950336065c3998cdd19a2334c032804f02fe2fd46708cd5016e2dac5bb8b5319be32d424282b3056a08e411d81d11ca638f414081a304023a6445b89ec9c7b03e40808007043e2ba42638e3ca053216434e8e18a04f066c7e0c6a10cb93db6053900696f32de44e78ae496f302cc08d819b032e135447d901d1a3223dc7b688090ee60b7c08d819b032e013c0998065150a162c80187ab0fce1f54426870d18aa317c3998cd517ea334c5bb8b53090a0acc11a86d902b63f04281800f0a46133c0088a3316f2087a801c04f204e05fc007802700560a3c35287a52005409e06c80d50d4a26cc396828e9edb013c08d8dd5001e036406a8f6d204b1f9c34e87d50c621c3280ec8f7128a407455e8df0a03b040c05988f7128a135447d8887203a150c81089cf1ef9408e3848842a0432a14169877310121f0c4268c5518be314c62d8cd517ea338462e8cd316a62f7c61b8cbd146628c44bb8979140628047728e9710c207546308c670e8e330c6458c7b17923c0c25d8589082e27ac24b83630c96231280ec11b0832066c0cb815912ca140c0138295051a1f54130845908b6163427b85daa0032b8c3138c03180e331c6288ae11722001c19e819f0be20c040114e3f9c7e2e1a7f2cbc91796322c6288ae9185a4002576c58b0282221c0c48b2b165e2cb466a8c9719722eb46698ce716e62e6457e8aed146628c415a81e11fc937965a682b4863f0d141bf83851bca0c7c70d4b4d969a32e45b84fc99f9217842c685471d153fee2c9858d0bc211742a985e49f2b2a146a087e10e66150c7fd40b381661b5c7ca440b86fe102c2f14fd7957a34aa7cac0b30dba23dc80e8fd71f2a407e34e8858a03b02cc37089cea037228431a8ecd0826035c0bc4c0d9986303280cc511076102ce05986e9016623dc4a18df10de6273a80bc16d001d02ce0598abd128d02ce059896b13e621f468c86ed10ae405635f8658a02708ac6e690098c5e07ea7f0c5430f962cac5978cd5192e2d8c5d68b7304fa0a042e683c9056a08dc11d83011b8a077c3f640b381663f846f840b38166040c26a88fb11ee37c431689cf200a0a64032865e9b8325dc18188b9079221e45d78cb918e10a6654288090c5a3fd40998dc10b163c341718887053206245958b2f165a335464b8cb9175a334c6738b7318b22e647c282b5046a2bb44308c67191630ac804884d0eb21d9475986590e0a3b9404e869d047628c4807c523052540264308c67191630ac2c58809150a1ebc3dd8e970e0a299c0f08a2915f92bb618188b907860dac19483e51146268c53542999b822a1440481330b163c3417180e301e603c40739009201e21847648c6718d2322c6288bc915da001c809884d18aa317c66a8bf519a62f045bb83f51f0a0ad41dd81dd0531404e17187ab0f5e1eec8094f0d871e28044948a691e1a0fea809c0e701e203cc071813310c23b246338c69191631445e48c2b15da1c14003803b03be05dc15a80d516da2dcc1498ce1192e2d7c5ca8bbd09060fd41dc838b06ce131422a500f950a1d643b2884b1d6619647728b3d0d3a03541498523146233746688bf519c22e7c66f8e9914ce24a44ec89dd1d920db2804c0e31b82162c0998809150a25dc18188b92012403c4268c5518be316c66a8bf518ba334c5e08cbd145628cc4f28a5107760fea807c8b912ee202454287ab0f5e1eec80788790bce1a94808c65d0cea2cf2807c58b18e231dc6398cb917ea325c5b88b9f19760ad41b7836b13ca12e419689a71d4940264bb884b1d66196459e85e70d3a035443c829318e2148c65c8cd714654016056865e9b8305cc0b6800f167a34c6300865c8167370480280b30dae35f2059cdc10dd2370436b80b295c721843138ae318c502ce80280b313e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2be451186c7105e37ca57cc6932021134e3498a2309a518860d98443085a05044b8843f12da040c26a807d099e0b6c57c862111f635bc07b8f7116562cbc66a8c97175a2d3c20b8b99143a2eac10e821f1762074c0e881a10346067c1c68fe516312eae16d84cf00fa050407b8f71165e325c5a7841716e62cac66a8c17175a221c3ba876d17561b5c31686590cbe179c01580ab0d1e013c7874bab943a1eac3da88510e0a1fdc6168c5117962eac2c28afd0a7a11525d5c2b3056a09bc0e98afc97331f8c42c462195f206cc22182db087e10b44b88103173203dc7f886d70c412e6657c81b308860b6c26a843f099e01f4216814112e2040c47b888717423dc45958b2f165a335464b8cb9175a2d3c5ed8b9915ca150c57e81d30b0a0cac10e836d13b2125a5d0c0f315c92be60d9843f088610b44b686ed0dc22be447b4b9f882e392c10e4af98de635843168ff5009e05dc00580aa943b14ac50e4a7b87163efa4b1c2ff06dd165e0ea88030569154e74585e30a921782131c2630701103e0e782b4876b126414982950a3211cc22e4379800e3aec6644327998e2e82113c5530a9211720d9c0b3064e040c100837903662af411383b5081e2d7a269c6c7105e1c321dac5e51d16137c6e74327840202cc0d98abd06f229ec052422789a6165a0d9c2010166040c0d98227064e35bc1da89631df5199674b89ea880b37c444c865c876b0c9c6b7822704020de40598ed301490c9e113820101660c9c0cc83b51be21b4436286e510ad0ed605983270336040c1008199019a06cc097802d006200247ff822706f210141da451b8c821972202c65d1e2e08aa1dac19b03320334097802d006200240b38bab09a61974115862b03f50c9e10083790166029436882010206089c26a8379016634b40528df111aa243c43589131186172c05b80650366150c3e580ff1296162c2b18bab10ae1fdc1938065150a12bc42b881d10461c343878b9f1462280c5008664864f230c54287690eba3a646718cdf19aa33845d68cd3172a0f245198a31060227845018ed106d9089e1008103036603fc1bc80b309aa2a0c4e78ac910121efc16c85430ac606640cd80cd025e00440188f15109a31546298cd519c22d8c6698c37050209f475a8a33146208dc11d897b12f228043f68dc51d2e077c3a386150c3619720d9c379040202cc26a83b5080a23d47c985590bc23a2c28c851b044e066419381b30fc50c9e52483270521089e0458e95044d10161bc83b51f92040c05982011ffe10140cc819b1d2a3c640b044058116172c74a8af9032d0ed61bc82010166273c1a3c5630332066c1a38e9486f302cc1bc8103040210141da8abd081f35347e98946880b0de41da8abd016606640cd8e9500b605841008df1127621f4368865c876b02cc1bc8199033608040818405176a0ed46b7840f12c73f4c7e6440f876a35bc1bc80b30332066c2028eee876b02cc1bc819b020608040cc8bb5076a101426a8fff0f96150c5db8eff1be2235420789631f952ed626a83b506f202cc0cc819b080a08040818e9502be2ed40b04665950a3a5c74c8cb713d5103603c83011cd10ed61bc80b30332066c20280cd0402040c332812f005e10341da8380881b02cc1bc819b020608040cc80cd0cca04bc0178009080a3ffc2064b6d84fa0acc6f08b608cff3384816440d9be234fc1c084d106aa1032332c379016606640cd86650205101610080b30206135454189cf15920b7c3b988090f7e213462a8cd516c6334c20283471d2a150c77f44059ffe2a0c06680e30cca150c097827d14620024017823513fe0e041c3849b0b9e175426e8355080a1482332ce95022601641c0847110fe098a1bcc379157a3c141bc8abd040202cc0818d4d0cfe2db43328fd1128d19967ff89471be224ec43e86d30cc92ede74585e308de159c22d84f696ef067c1404b6d84020de455e80b314f6029a33fc20106f22af433f8a7b9be21b446be45978b2e178a33fc20106f22af4059808f1baa3a54007819702b60354369867f16be165c2f1849f10b21f743e88a7b0e1919fe2f28e8b051a11cc6e7466590ae171e4128f8e8817215c3ee87d1104a1c321bcc20106f235bc33f8b771da50de633f8b77040202cc08184d50cca150c37283790c863e547658df11f96065a1bcc20102063ffc5bb80b30a062db40cb80d106f237c446a8c5b121e21fc485840b06ea171c2084bab8bca178c28785b708ae159a1bcc0b30a061354100806516ee19fc08186650f9602dc2a186e50eea3e042c58df1122627cc43f8bab095e137427e8bb1202a0de25d8c2d3043a087c0e981d10342067c69b4bab8bca178c1bf84a10a1e16da5b6caf902b1199633f84d5150a2ddc10080b30cca1b447e14af99e32056a33fcb7700ca0804059810309aa029c0478dd5099e003c05b8f7d01c63a5416990031ade221c6f889131286251440b81510b1619fc29185530a9211742418afd17562eb45d78bb119c2335465c8c9716da2edc60c8b4b15f22d9c15a8e6d07fa0fec20b81d1071e40043588687050206840d1819f1fcb3f9422a50038166023c7be8e95014e2ddc100810309aa1f2c2a18eff1f2a37c44f9887d200540563fb8856a007215c80a8df09f2b1f2c77f885710b21e543f9870710853bfe54282d3099e1dcc4049021109a) (q (ReplayFast.packedGroup 6 0x338457a48d398fe234a61ecc8111a530ee64188d2912b31e444a487998de21e261ccc7510f130de6368878986b31cc43c4c3398ee21e2618cc7110f121866358860985f318c4304c2998c221823c9cc4b0f25309e624879297cb311c3c94747987a1d1a5f1cc3b0e8d2f8661f874697bf30e43a34bdd986e1d1a391cc310e452f6661a872297af30cc3914705985e1c125eacc290e092f4e61387048a1b2f8c2864bd197ca14325e7cbe10a19125e5ef8496978f2f7424b4b1d97b2125a58dcbd7092d11b65ea846c961f2f3c2364b0d97a611b2585cbd108d911565e3845481972c740654b079636032a026cb0f00992c0e586804c95ff2c2c0264af5960e0132011cb0300452b8657a802282fb2bfc011400795c2001a094c1290212172c672417b82fa00340bd4d758b1635d26adca8b1ab50fb61f68f729ddf218c7ce4e6585ce39921e8c4cd07a10bee16e82fa863f218c18f4eeda03618b2204c8e108113afe03f8ebe8ad315a42204bb58e162ed2769c3cb1ec93b464998eec9d7710747ab4181950606026eec2851bb935de6bb81628b2f0b7c2cb45539ff6154a756cf5b19c9270e20e89c299e710746794e9d8dd63f6274cc42f1f713a261718f849c9702047b74e47959e251a6dbc8091b6d27464ad89d09c8b0b8474e4ab582862ad2717cbf31ec1367e2bd8d9e816b050405a4dfd900a395a2adc2d70ab537ce1728e449ae715fc6b94d1f8996347a485c4251215365e2198e46908b10cc4224d95883e3f726a7c41f1fb5337e567897299a72b0c6c84cb7957e33da634c11b1bad2c2620f8b0898cf2adc42c455d9562157249fcd79127d292e5578a4a985b041c6fd4a3d9e2228f2615c01d1de130965558d9496c71d4c6fe4b538b3237fa050cc25036602842218e2517922d8c47b888711f6040c26a854316a63f5a5e4c1290216172a5a9c8050f862a6c3b982eb1a9e315462f8cd517ea334c5a98a31146628044bb897910c23b946338c8b17923c0c25d81db043930960d980a108862d8c08d81971b2e172260cc28f0d4a09346874b639c4a23dc0b28943032e045c0858bbd0c76003a050c6e101411e7e3cf8a2095f73a2c2f2858f0bc11f9e17f83c087cf2cf46b240a191d623dc47d81b3020613544a180a1085a10fc4b883e70fcd2be60b8800e8c431a845de865c8243043c0904547837a1c321f3c88715360bd457c854701e6150c3e183e70b3a20ec73b86cf13fe04cc5188fbd1ee10f9e3e1854301e6133c3b982f515360f9a2a3cb630de62be44438d61177a18842ce883b1cee151c36386711441151e28f8547052518865de84cf0ee60bd457d8bbd099e1dcc17a8a9b0c412be6379862c8143028447b894303661f9e57c86970d3a1bcc31686cb0cba05ac59e47d58fce1f543864af98de618b45cd8af90d961a847174c178c761b2a5d6ce5313d92e6e3168af90d961a940b581710c02003a5b1c697165f1f9c3ea8f870e19289614a829303720924007429982d6003a050c103144a028447b894311d623ec0d984d51be22af4379862d1f8a133c3b982f5110e2a6c31682990a861f0c5cd83e787ce04cc0c48b2b165e335464b8b63175a334c5a78cbb05022bf4518821d1fd2068c0ed8ee487cf2a6c3678ead106220dc426870d18aa1c3c66a83e7175a26a457e4b9b8b3205d46ff8ead0712213479283c4853335843168bbd099e1dcc17a888705322bee57d818916562cbc66a8c97175a2d3c5cd821f033a0a525dec69b013a1b2a5cdc52316be120c57e4afb82663fd214cc17505321a6c3654a2591ee250c0d986f314492ba634d86cc944b35843168d2f02d6211e33a86ca814323dc4a18df1020623dc4a188eb11f606cc26a8abd01421bcc42342998b3205d457d8298908f133c07980e30ee60bd44438a9b1ac218b47e282990c4306144238621192e2d3c62c8cd9043a087c4268741033a0a542918b5f0906397a310c4cf01e6039c07880e31fea05c40558601004e38bc14a866316be120c310484781c603cc07880e71f8a0614267877305ea2a6c3dd87af108e3fd40b880ab0c02009c71782950cc6148c5af848315d2269c3108c9719ce2d3c65d8a25043a3fa449481d91d4118865cd8bbd1902188460b88611d92319c1b38c8b07720bfc5e483f50b02115260bcc73173625dc45c830310de21e2574c4cf0e0a30b46158c2518a2322c6618c6915d22cd4003832d182e325c5a78cbb043e3fa40db8ee512f633645164c1797362ef41b6836710e20ee4430892907f118861c789291d1110664bd8a2c869725ec4f442998b3205d420c8fdf0bb60a541a5847309ed028607986f3014235820d9c1b3087e110c4b88c1705320194040865f0cc2216442b87490e4a1e543864299982e06cc221829912e2188436b8cf68c43188460b81b30886040c14c842d12e210fc36b80f70282215c7e187f7104620a440e82d50b161c340c4870f1fc1305e0d984430dda0a625d0c3e506d12bb6195836c853306cc4b88443087e25b4216810309aa23ec47b829917422bb40328081203e1982576c85910ae1eac3f08d410fee0b542a188250e922a145764bdb90b22f2e6a0882310ad2ed641289c71ef50a6647b81b3088610fc14c86e101022eae0328d609633403c1e242998c42040c0d9844309aa23ec47b843f12da1b84379862d0532) (ReplayFast.packedGroup 6 0xe3407483c4a08b25e43e48a32a01f1214548820102361f840cd8c9f032e21447f08bed1eee29f447b896b201d080610081b2a0872ffc6515041846e360a81fc1d50c2e269c5ef420191f6080408d811d090a038c81d86d9129640f660b88f6a0771f0c29b8a9705b220247be8beb17e2349c7918e07050209f4426823b0ee21d5c3b19039948a2cd461583c8a06f26bc535503194d240c45008aeaa06b131c819c1a1043d40c65358a6913ee26a450281a31c76131c10f42018402065a817c97513f140b631b86110e1221027fdc4c90b853f7e004800b02fd080624288fb1b5a080436c8a3d0afa14e454581331012056c70f816700223a045f58be917e23c8c6f08e071be625047ef8fed8b96066a7efc2b50ee2165c0e8884d04861eec3d7822c92830e3405d83c4890b25047b084849f3b35f441d8d08890b25047a18abb1fbe25042428f619e0a023c47b86a11fd912166d68485032d3d1618083c8890b3e7440381331ec228f44a08f4511f623dc29c88870336019405380a51baa132c76a877312ca2fac5f48bed0af23c8c6f085d30566121410f810115f93f2e2bc8ffb1f9540862bc8597045a2bac7fdc38f12560fea131c47104c53e7665689419f3a40847fd88f7128240b436c8c16a05b40840cb86d902c9408647b8941205a1b6447b8941182e4084816cabb1be1305e34d81171e0a387c60b502191ee25046d688fb1f3a3d847a29021032d40ae305870ca0432a7429c8a3d0ede059c7408bed14fa3ddc807819aa03f074c80dc1b704353e4e4618f9313d540465188a33109a25e44bb87fd100608b457588cb119e0fea807c15b00ca32e428186a51186132c35b900386da39344f55001967e32ca7fdcabb1fe320b44284f9d9f3a36b27f2c56f0aea36cc65989b89fc315e447f4f9d9f3a23dc34b86a3176a25047ec86d91fbf065c7eec5c91fb737546ce4fd982ca3cba7ebc4cd099634b47124fd18a7214dc3f54f9d8f563d847a286a31f3a23ec34e8bb5153a14e41728cad100e3c544268c5f04523b547408f869e2b1dcc0528f149f9714e476a8be91bc22fac6f18579056608ec11c8bd519923ef650a8a309f3b1a8c3d58f611e8a23ec47b869712822ed43b78f9d1a561b644438fbd02ce355c1a286cd013229c470d4fbd85ca14e454e8e8117d62fc47918de31c0e28cc426897712f625e43fb87fd10061b34382822d1c3e2e1c5758011062a0e3c1e04f9d8db23e725dac8f7128223ec55d8bb51a813e7626588c30a722a743b782e51daa2fac5f48bed17e2378c7028a7d1c0e28c44f5884d13fe268c3fb87fd10062a04366856b0266387c0b38011191314e42658fe913d627b478e8979126a32241164935911e24d47cac8cb14613e4e041821d06da124419789b89f0f066c0cb81590a053e161148f7d85ae14dc7404f7386020dba7b7cd411ecb209442b4f61957a3d0a7adc825103e1c327abc99f10b13c9638387091086214a2c6cc13174d028e2c680a29a9f2bc460a866c8c3f312c30f8c489217353c48584d11c913c6603f865e9973013c65c4f17923e24646a34f11801200340934f0f801200340938161011a0662782c1170216003a781cafd1cbb397464d4eff92a625344344ef1978a32c44db4023833e0c040114eed87860f04074852b1a6d3afe15982b5046e08e40e98d369cb70ff41b68f771775320e1818c829c3f05840ad800e9a2334ec5788d47141a1c122fdc71d0bf531c636386cf0cea34bc6384ce1937a20d46994cd59166229c5754cc79c5e36d2662cad117b5330e40e867111c532e6015800e995b065c0cd816102b632ae6ea800e993f065c0cd815b0a05325e568885099172a644bb8c8392d230c46494c818d22196263fcad110ad2f462c1823917a131e67df8e3b178a2bac3db8a0312ee28aa5e8c52f140a2f4263bc76118eb269c4f54309978a08b46a38309048531ce4118d4082230444091800e98e31adc35d8f4d1a221972637c5ff0cb931b62fe865c98d71e543f74c638a06003c4608dd498c305cc76680610d9d317644c8eec8813107c2044c51899a3afa2b4c2d70ad12ed64338bb497cf2afc67a49d18dd62742593cbe7164d2c5e5f38b16967f2f9c59f4b8797ce2e1a5d4cbe717512d1e5f38b46978b31445e24c4f98a2313a622cc511889308e6288c22982731446094c0798a2301a5ffcc5117fd2c966288b24968b31445a24c2199163082608cc8b182130166458c049707322c5c14b1599162c525d2cc8b17492e3e6458b8e989732b472d4bd5995a2f5222accad08a931266568e1e988f32b46554c3f995a327a5fdccad17f52e066568b80971b32b45c64c2f998e30ba5e9ccc717a5001e66380069853331c6624bf9998e2fe25bfccc716fd2d5e6638b56966f331c59b4bf5998630a25c4ccc31711125e5fa849688db2fd4236402397ea008a5b5cbf516d51e4e62e87928e8f31743a34bd998ba2f62026cc5d009905f662e817c96d331745b44c3d992e30f261acc971869032e64b80ca9607325c581489599722252618ccb918612f7e65c8bde97af32e45eb4b1d99722c72585ccb916152bfe65c8afe91a73354469487999aa21e2613ccd5184d1c8e66a87228a1b33542864b0f99aa2c3a583ccd5160d2b8666a8ae097cb33845f24bdd99c22f725e7cce1179d2c6e6708b1a95eb))) (q (ReplayFast.packedGroup 6 0x28f42bd8ff509921b642e181651faa2fac5f48bed17e22b046f18e050ba6381c29c904b0236065a825c0830ee2087c10e87c30dfa41240d081a3109a20045e2822d146229545028fbf03ae39bc195824301860fda7fac485147a2a5c03d8ab50ee223ec29c8f2d17e2381c7fa811b0f862134402903c9feb01ec3f24f3f8a3a0ec2100c20100f6389403280a0979301ec08585031c492ad65e48e248dfb1ec479f45ed83461ef41404201890a23ec47b86d9040101ee03d8f610bd91846621877a8bdb01ec37e81b3090a2ad45658df11faa3ee46d689131aba205c0a885ed0c22029255ac07b156a3f3274cc7af1e65311e5028a66956b01ec74c8a3d090a2a5c2be88090dfa01ec6238cad0336065c55a89331fbe019404780a7001e132405b85c317d22fb46f08e051bea174c6f9859707fa39bc53582390476224c77887671761311e51e8485152e15f4404807b0dfa23ec6d688f70a723cb45f48bed1bc238146fa85d3188e019404780a71baa003c26480b71fea05444998e8d1be6165c7378e6d140637bc6d5821e9feb23dc70f862d12863fd2623ca97147a14e47968be91bea37845f58f23110e15f44048195026641346f98597056a24cc746850b1282074c5358a03048a26dc6238b588dfb06cc03d8f610df924b64968d068dfb01ec37e8fcc98f306545e7cd9d12c91bf603d8f6100f63a6403d8bcf20960b5c47d8c7900ca13342428a910afa14ec2df8bed0ba6105c5f58de320b2411437e4c79899a01ec5e7904b05ae1214548857d0a7616fc5f58de318f21db43b090590dfb2f4c60e86fc98f3121403d8bcf209606542668a9105ae15f429d85bf17da174c5f48df51c0a37845f58de31e4604cc6d688f720b241144439047209a205c49982b51e1a29ac73689f70e8a074c7718bb118f20c340ff8b0aa09b387c3168d30a0971f84656819b032e023c0528dd502fe036406a86a5051e0a4c2fe847703952f3e5e781b2a07f28145344bcf979e3ee42428ad911f5403e74b88cf07893f360cd8f6d832e3af66ea89649d3302940cd4bcf83662f3c242893302a228f42c58a8f101201ec47d8dad11ee346456c8539110e37c42e0889911362fac5f48bed1eda3c8c6f18de11c0a37d42658e6f1be60ad41fd8e6d1d1a29ac57e87910e8a394c08083b91cbe2c2c3dd8bcc979f09a42424b478c02387a134c8fb11ee080656c8fcc80f7080403d826915963a62134c1b300f61214134811b022e047478289650a6e415c5e7903d04d336b4100807b203a12141348b470a6e2f3e47d881705ae2a442be84cd0eea16fc5f58be917da378c6f085d3207e411482c8705209605260a48391846e0aca134cdad00f6059c0ca8065040241343ba84cd168e0b5c2428a910afa14dc2df8bed0ba6412416b84cd152215f429b85bf17da174c10f81a3043a074c81a841717d6378c5f488fb20b2397c5e28b9f04d23efc5028391179d2d1e3f08f872052066c0cb8643197225940b386a5004e23ac34187a5051d01ee0d9820100f62b2c5a3811b022e042c08e8f051d7a21642e590570fb2015c118822b09ce073275ecebd09092d1e6d6820100f617b416b848515963f544998151102e162c807885903361f7c6a08d2d1516156c3998be91bc238146fa82b507fa39bc5358049065e078c4db8b471965403e100807b0bda12145658ebd9faa24cc0a888170c2314dc16b858b11f623dc545855b110e2fac5f48d271e46378c6f08df5208e416415a8a6b03a21d140e989b71de232a40d187c9000e03e414045ed95962b9203dc1b304021214807807b05ae0b7408d87e10336065c2e5809701b21a9468c8f250c2101ee242900f1266054440b8a910b1601ec3ba875d0ed217b40cd819901c6046c08e8f0500ae14dc7be803b04562fac5f4819d1a4e37847028df504ee0ad41fe8e8d0f22124475245ed9266054440b8a910b16019469688c309963f8472d8be9065a0cac6f08df505660ad474687911d4901ee242900f1266054440b8a910b1601ec071811b023a3c1429b8f7d00762fac5f48bef1e4637847028df505660ad41fd8e6d07fa3a346838a6b0f2208dc3a2838f09223af475281e31682001c61785ed116e0c3c69e8c349d7b2a447be8bed0ba61334827904906f2284a03dd00f040212146d6893302a22a442c5807b0336019469688c309963f845f48bed1c0a3ddc1b7830106063c7203dc93302a2205c548858b099a170c5f48bed1bc238146fa85d305660ad41fd8e6d07fa3a34683879103a2074c1c6807b20922ec469d808317220cf203dca91099a170c5f48de1056608d43f08ebd051e01ec829c19d07a1403e82682dd0eea403a826d04d022e3c1470f9056a01f36b481e900ea09f2a447be8beb1a4e14dc77b90548c97192c20b500f91f61214826900f20a62a442c584cd0b862fb42e990490a6e29f45f58de31e4608a4822904720b2413c5cf81d5134e31dc325c64b17c141663db8f32a01f080482687e1201e066c64f81970d76190c65c86a4a0a736b481e9052a0af022c0cc50559522413a67ecbc51d2e33f46a3503d91ee250c81e505391f61fdc8078485152241344078815209d41464f68ee313d5413e7be8bed0ba62fac6f18f230a6e4114823904b0e0941360cd8197012e387a825c4cd20922bc40378b9ea093067c03d821ea08f) (q (ReplayFast.packedGroup 6 0x3cb40a2893317d237847028dbb1bea0fec1c78145126615ec1fe87e11bfa3934746861514061ac43318d4f0d4a01242fe8e452165249e2888345063e2fac5f78f23143e0f141e4838905fa3b0c1c0813300ca062218fc5c10b8a15ac257831e8a2315ec796814512662fac5f48bef1e46381450f83c907fa062417e8329027f01941c04139910e14e476a8beb17d23c8c6dd8ed10272019403480750cbe35943308615114202dc2f38d3b030e0f146e083891a8e3b0c49388d1026605a440b86b082733b4429c8ed517de287c5f68f770ba62fa46fa8de117d6378c79184cb1506221c09c80e301e6039c07887e1027e17f46fe90b3028615f415a82b302021e1428890c5882e074c0e8821f1cbe2bc438887048a2308d414782930376158427e85110a1e09142098b590652431417f83668f0b280c3c28a30a18b31246f48454a16710e4429413f8fc21a948598661216a1a0c3ce8852827306241e283c902661ab409f813907120c0418186af15e237fc430856b140229a2768c9331da136662e98d98a09f413c19e4ed18a723b545f78a1f17da3ddc5f48e05099615ec0a28ed107fa0fec737832d071a3d54862806500ea0d8c3308f1d0bce25dc61a50c583120dbc07888b91e393f567ea826911ee25ac861c62d0cb243062fe86930d8e3e664118f98a17f0f8c1b340b384d201ec4e780b3090942f64138d4110b142e631686589faf144c130426980f609a47eb90b90dc223dc85dc62d09a619620ecca4503b22cc240dc81b189b2f5462644d391ee18b42fe84d2a17309a44b58f42a16f12841a950b580160034055501782e6405a134cfd704d201ec3708ff8a16718c432c86610faa18d44508b3d02421a94858c0df01b23b0a7fcc94b11ee18b45aa86cb02e605b47fc800ea15f154426f81bb0901032e13e80cb16cd42b674b89e6a1570b2c16890a98a32097a134c2691b59429e2c090a5940a1432851c0ad1fdd42862c58a6aa13f2bac7728e3b1352299a84ec36f06da0c0c7645099960233a259acae7166a06d27aac30105fe34da134c07b1fae09a447d88f709aa2a2444382f90af614e42e08beb1a4e3c8c6f18e9921361b84690c4d511f614e42bd85c117de287c5f68f7717d238146f08beb1e4623dc44389430c5a2f0c84c8b550d8e1fdc8338f0d016a0ad44a08ddf01e242747aa8d20a13b389c0e890049c4f090c69d8b5b17220914229838b067a0fd2690c9411a420cb47138de907160ee4122836716b212f422a4d2192822bc4121886116b60c0c69082449bbf25040c48e71079200f412280151bbd39361fe8e4d14d5426e07987c3078a0f241408a33071e11a443a87211b454266099814120ce1b3a0d5cbd503563122134c07b0dc209a25d5c249052509a647b8fd704d22eac050509787fa42567ba8b72a1271eec4265091906e3842847c6751a5d423627585dc8683167c1a0508b8aee170a844c1330286167c7665087824228922b8c5c50b8212f425885711f7d421625789f4a10719d47b350819682078a53dcea5178a29ec7135033898640ca83fcadf182941f62cf81691bfd20f616784fb03d620f2717c4a1094a38bc4fa507b871a0efa83cc3a30121168e2d185a908b92c7e58f8104a0ef0c6c1c35075896a15d42e150738b8a170426084b50ade38ea837c97b20dd41c6578830310c130c62a19045186141be26289eca0db0e3c575506b83d620dc168460d8c1a003a834c1e7001d419e41888370e1941962f085daa0c725ec830ca05140238d2618cd3b0fda351c4bd84671861417e3dd87af0e09398e5648e62a0bb2ff411643bd841a08a41b783bd0b8905be1a1816f1d99416e16890558a320b2a827c007171541367f489ed1a8e2ffc2fd500f8f2a21027faccc914253f5e379807a9cd719d436642019ace2fba03dc07b04020b1a694c62d0d952f26534900f14d528f670485c4858f38940478dd51e0a17240cb420180f608041638acb090b21641e3cd4105df209c42b42c7840236b403d8e25156a0bbc4e782c702c616640cb85e31d16042c782846f0a06014c27b8ecd0822116c69483b0858f080417789cf1cd60b1a1d9cdf513ed0b1e10082ef139e01ec55a87751b5a389403284850766065c47d87e5026617240b28cb91186133c008802712660f1c2a18bb70ad60b1c72d885106561eac6a08733150a397c6af8cdd12ee2c1478e43c78fc223ac60c42ef80f62ad43ba8dad1c4a01942428a911fae0bbc0b1819702363c145e482e90a6e00ec46185c517da174c7bb8a7d043a0db44f58c77092226940f2833f171e2d0a177c4850af601ec7eb8a91156a1dd41e382e9023623ec17785390b790f1e242857b00f63f5c5488ab50eea38942e18beb17da3c8c53e82ef01c6046c08585370a06230c4f589a9134a2bf2177cbed14fa2fa470284850af601ec7eb8a91032e23ec3f281330b9205947f4801112663c72100c20109aa36b451e8485152e01ec1778163156a1dc4827811b021614dc1e384c920990f1e8278f05023614dc08580e3147a121454b807b05de058c55a877111f60d0c28187c308e20e047fa859f05fa31542088f2307120f1a827c07b05de058c0cb504d8b8a2fc47038ff50f8623ea7fac84d0db21fdc4a586cf0d9a19cc7b388a111ed2dde07c8b7685df36b410082ef040201ec55a8485152e) (ReplayFast.packedGroup 6 0xf8c6eb81eb0b960b2c05b82350a1a43b2882c07b0882110c265843b1fa22a5c2de8bed14fa40ec461876f13d626a463a8beb1bc61eac72f4cab811e32aa881c2d1059614642d7503b91ee3c9e34e90b8987b23dc34e86f321712cde0f28ea71682069c003460d9826351a304c60d0e1a182c3048f27001d29ee28785608c6718cc047865e917722ec59b46458a7215ec17887c31d5e412c5f58be917de2fc42e58de11c0a381c6eb8809184e21343ab87630c9e1914328870520760004002814b065a37a40268c3d097a29ea880c1cf045543fe0dc822aa07740ec07490fd81f22bc2613ca030476309a825c2f10af63abc5f88e0717da174c5f48e0517d6378c82550fb895e170a51ec7ab1fa228f2423c16d108d43e661686770a8d43de0328dd68c1b18dc31c860d10d143d62e481e7059543ce6ce85c8a1e31dcc0528eb2a14b18b443445818b020e2c29690a4a1df28145018bcc98a325dc628503f8b0240fa876c36f06da0cb47aa4c3d94824274494838f140230f2875c2390afe0aca874c5430c763bdc71850e79ede2162872c9a513520cfa780c71f16623c0410b50e3937a2ce2870cf6f18cd437e0418bb0a1bb20b442b50db92ee28b286cc7f710a1188635186212152216281ec2ff098a0dba7b0c13d026e090a310c6211ec21b6481e504b8992412a7b0c6211ec1435e1418d86a1ab26f44df870d1333266422e46218de6188275fc2b503a23afa869c07b088a36b2576c4b915d9434641c870ca19f0cbc1b350cd845637340fd46218dc21882865ca7d13d5188603d88f712da18b431050a992e201ea83dc0250155401e04986330cbd3b1629c8ec51da93f5e77b81351a7131d63ae8c749fab25e43b489ec9e8702a433042fb85f63efa332cd6b0cc9103e207822a9df327dc4978d469c971a647114c5191722cde1818878924f1b3416582d10ce242a245bc08916262cdc0038c2b20f518ee1c783c48a2324a4803447190d621a220cc9790e450f464978ea0876b0c0c1e4431fa0ce3e6a17dc38d1a7501ee03d8dac84d31cb47ea417b95ce0cc459840e78fb208ac1188473039902d602f822a8167001c1ca8cf8815317f4859407b816609a403d80a90dba2f6a054c07b015202cc13489cf05c20bb436e90c6815309a40548abb1e8502a6288817b00f6249c059826915062b2c563853911ee34644b580a900ca02d41a2831f1c960e041c2847104c62fac17e845d005e3c8c1e083c9071203cc20987e10a1e0ed205ac07700d601fc03288870a722a0c7968beb17d22fb47918de114fa02d407180f30dba432c86340b59ce20f241e282fd071a0e3c1c38d3b0486351c25788b712ee0c344f389a91c7502a64b588eb11ee249c1348ac7159605ec03d80b30dba14e454180b5068a0c7c7eb8beb17da2fbc2be8f231bc6174c50f8ef905f6038c07980e701e202a42668775082e0f4410e81d303a2397c121871b167608b40db8a03083102a67eb88531046207438681bd01520a5414785130ac10bee0c483c502660e2476140b58a722a0c2bd8f2d17d62fa45f68de31bc2174c31d80e301e6039c07890c70282432c266877518a20bec10e810103a6074405a8e5f0486203c38d822ca1971f8442987f71046207405a870d046a43260de828e83af2bc40eb8db2a18f3954862c7e110a518ee29c8f2d17de287c5f68a7d17d63c8c44390b103120f241e286750266050409e813705fa0e3c72a86cf0c762284007838106fe004404884af1a761dd46a38d6b916e35aa85ec321070d42c67968bef143e0624099814121133954366508387fa0ca41c05007871e28044694e4585960b4428c8e4487db0e041c3849b06a905ee47d80b300f60fb40bd4eb98d4a1b1c3058f9887db249c059807b04d22b2c47b88eb12d61b7444388c30102132c29c8ed517da3ddc1b6832906de0c0c1808bef143e29f46058be91bea38145f58de315160fb47eb8ef90afa401c0c480e31d72400c7fe85e70d4a19d435b8f669d731d743b48ee510a628b43fb8eb89ffb230c7fe8654a00f0ca40998135008a3d9c7618ecd1a760ea45c885b109060cfa77cc7e1109e03cc77c8fb89faf39540ba8fb887db0dbc18182ff06da0cbc195906107d93f5614a8fd7051d3ee684186cc87db0dbc1818301151615ec1f681891e3a039c494909c87db0dbc180836d026e0f8c1f883ed213a198c4694f4f867a2bcc60a4ed1940228c2722c2cb0d92097a493c269139e1446059807b02f737c447b86dd128504e64e790bd1b5d02ce134807b016604e417082ed05e605163f090b30bfa06f43308093167a04846fd41399faa01ec059826911f623dc68c8539027237c47a18fb91226225c44c889b151615ec796814517d2378470283fb0712249c7688511200e038c0798d2f0fc238647e38dfd0d2605ec159823501c1249e59c8dcb178605e623a8fb0827302cc47d85391a3223ac47b8fd500f609a45418acb157625ac09c892701c603cc3f08e45068a0c7c8588f4f00ca401c1c082630c6a00cc00586011ece05e460c4f4f97da174c5f48de117d6378c07987e101e2039c0718a830a7237f47a790890bfa1804859857d056a0acc080878504c6431405650b1895e399c0568384a1131a9433090b11a5d3d3e3f08143211242cc5f98db91e9d391607980f101ce038c54185390af6)))) (q (q (ReplayFast.packedGroup 6 0x20fa37cc6f90d4a17f430085c90326023c0078dcb185a11fc7d846f98df21d5c341800b12a2372a3abc79d0ead19de29c8aa309920bdc2e28bf11c0e2fb453e85d317d238146f088870ee61d8c51d8fe9109a1eec3d790208c6b14e42b690250ffe18d42fe86010ff219dc4dd8d208cef15e417280a5032604cc44385391546132c7f08beb17d22fb45f88f231bc637847028a7d1c0e0acc15a823512820a4c14781bb0ac213f428a89a3138e227438690f10efa40444f482450f7625ec60c4635814a064c35286310cba343c33b883d0c6a05fa3ffcaa30fee201c5cd84c905ee17145f685d30ec626ec7bd8a7f049a168c1498477051d1d8e7ee8773032601940478dd5043e1d8c007456d8a722a8c3e182f10ada1ffc4dd8c3d1a4330740bcc5fd1b9605e459c456d85e21f0c29c8aa30fee201c2b68b9a987b13242e28fa917d515b626485c517d62fa45f68d271bc6381453e8b77146227fc69989a313763ad42b64c1d814a198260ccb5917aa078422a47ff85e214e476a8bf11c0e2fa470287c31546213478a87590ee61d9430087f902a23f2a3fcc5c917f915b63fc87ff09962a8c42486ab0d5a3c742b685731ca627a25fec0a5032529ee37084d28f4717f433047578f4634ca269c0bf0eae35f431088f709a640ec31686a50cba19d46554757817e02846be862100f636b447b84d32076111431686a5211e1972050c07b08861b8403d84432076028205fc07b017e10bc379807b017e10bc3708ff9017f02fc47d46f9985a0a3c12686828a1b029432f414f829e0cb41fe434d8342360c1218a111c7502fe286807b0876110c05f86210eae0b9417b82f117fa0d3437c88eb1a3220f40c985cb21f230b41248c1c907b17240dc828f1832093481546f98e1607ac61e81930b96022c6168249144a06ec53d883c869b01ec286844305e20bdc17286f9088242a431087d503d630f40c9808b220a23dc4b687490e962ce445184db069930f60c790ff0b912ff63108b9b814a2d1e87981928eaf02fc36c80bf1266201403d850d08862a5c2bd843b0a723cb45f48df514d6268c5f58de30df2110485486210eae23dc4b68b471b9625d44258a32968f221c54b88050a723cb45f48df51d1a280450189330af629ac5f88e0717da174c6dd8e051bc221343e187bb147639bc1fe83fb1c9a3bc4196838d0c2a1d1435882b50cc6353c35280110cae17240c94a3b826628ec6ea819288eb11d44d04a3b826605440c98065011e029400784c9043e1d8e0ce8c2c8eaf1be405f8933100a01ec2868443152e15ec21d85391e5a2fa46fa8a6b134642a459c8dcb08ea1c9c7d846f980f61434221857b152e110421d80bf1266201437c876f11f6230c26585390b7a2fb453e8fe91faa356a37cc07b0a1a110421d8443017e188447d84cb0af62a5c49988050a7216f45f58be917da2fc47028df51eee29f47038e8d207e24b45358a03140226a4771875711721be46ad886105ee36cc05282ff1616064c0d781331e391d5e53589a713da1d9411689f717fa0c0c43c836f002e17d237cc4cb152e22e44ec90931d3d19162928fbe8a1b1b8405f42f98376154414a40bfa152188403d850d11f60be4221843b088223dc68c896d017e1be432282e505ee0bc461e4645910e14e42bd8a891e5a2fac5f48f231bc6378474c8b9b0eae1dc43b18b47045a1f0c8238c11221219a451d86750c892e6e54485391e5a2fc47038bed0ba62fa46f08beb1e46221c2bd8b9b168e020c264821d043e348440481d103a607548848afd20be040400c8af1028e37ca690c19d051e0a54125856108f211bc6da4b47968e30f469086750b96064c0998e1f0566377e0dc8235051d348661e8b470d4a34840c986cb0d9a025c8164d218d4a04cc70f82b30c1608d44d94c3d98d2172c33a82491bf630760de89b2968f202451d8b4718d12e6e54487c3209621344048a3b1bae2d1e33a85ca8df318b45aa86a5168e1b2a05fc07b11f60be4221843b0a7215ec2208a89099616f45f58bed1e46378c53e8e990df2230c3b78c751faa414411685110c76304405f86688df301ec4b688f70a1a23ec17c84430c4218b487886f905ca0bdc5cd46f980f625b447d82f911ee18b47638443087614e4544857b0882132c2de8bf11c0e2fb453e8be91bea221c7f4884d0df21eec60e89f7125230ba17ccc3d151236b447b84d50a72221c17c8f2d17d6349c7918de321363a643798d20987b1bcc47b888700f625b46d68a890a1a18b4050857b05f2111429c8c711e5a1fdc5f58be917de2fc47918de31bc2381450f8e071d3230f442687c30f76379c0a08e89056a25046ef80f11c4e077c024870507ea2b7c28382449bcf23dc6f38d60987b3c2475940a180f625b447b8621087e02840d9807d1735143628688fa965f20dc0b288fd03d64154835450d8a1a42a461e903b00f6110c21d8fd108821eac47b896d0d2e221c51d910905ca0bc45975109952e3cb45f58bed17e2378c7bb8e07146228cc42689750e2a1d5c32786511b6a3b94257910786060dba882c1eb0b96346e12482ca8a1b30f481d807b088610ec7e8857b152e110431084cb0b7a2fac5f48bed17e238142e98f7714fa381c3b788c313d626a488287eb0fa60bc451e87f71012294c52d816521ee0dbc1b6830306020bfc1968f1d1a36) (q (ReplayFast.packedGroup 6 0xd0426e8264880310043ab85790b411d5e2268aa700fa0bcc26685c317d22fb45f786ef0dee1b8c6fa85d31eee29f450f841706de0db47b882ff06020c0c1948133028204d409d8af1000e32945c5875721ca27ac4f3876d0e0a263c501880f14cd1d5e4ac88291d223ee22d0c07d099a10042d0836d0652113455382f30ad615f43ab8a1f0fce2fbc2e247e78a7214dc37b87e30dc6350a3abcf710dc604cc4ac8ecc8b432a9c17984cd1eee2fb447f85c50dde1bdc371857d1fa2350a232ca910afa23fa200c01900fa0bcc26687e70dd210046b78a9d0a723b1476a840d026604d40a1813b0dda2fac5f68af1000e252c7918de30ba63ddc53e8b8b078a105c1b683890652106c23283dd1052169c31586cd139a1d5c2d04465a1ca27ac3b687050f663cca200c0190fce1ba417984cd10ce25147ff8df108ca3ddc5f686d70dda1004548857d0b85119600c8fff110e01f417984cd06de0c04181883d0a4a15bc2dd8beb17da2fbc79185d3143e0f142328f7101860e4c0e88ea0907b01f4266836d06520dbc17f87e7128a00643748df11ffe219c44382f30ffe11945a78a1f1ee21b5c3768133026a04ec31684011eaa228c36784830e96272a232c07d099a0dbc18082ff06da1f9c179821d0ee622ec0c48a1f107a11943d588589177050c67b483d969e01f417984cd1d8a35bc443883d0ade15d43ff8fbf042e0874577883f8eda06da41ecb7317de133447f85bb155214943f187ff21b20ad23ffc1d303a23a12200c019105218b479c8d0d080215723f3c07d05e605042228ec5031223d450f8bef1fc22a447a044658a6e132c5958b2d143e349c2e98f7717de09f4140841706da16ec11d823908ca068c2458bcc8f3b1fec4008bc48ec705ac68d428b96be0a2c6e446f995da43b236ecf7706cd125e19584968bdf18bc04a865e88eb047c146426996be176a09cc4b9065626a458e407ba0ce1afc035c6030cb1006609c8019176a00643f0807b0dba110c0358acb090a0b5c6a087330fbe10bc2bc844108762a2c23a82690ab624cc0a8881717d62fa47868de11c0a37d4159814f1cde0ff4535823b046e0cbc4db8ef1195230bc00385ef130622ea23ac01900d62b2c23a88568dbb1b7409c46f395962162370c30105fe3c0236ec01904d201ac56588570dba11d600c8d410e961d2403587d90fbe2b2c32c82c9167217fc23a46d990ae19363a58b3880d704e4854807b00d611043268443085e10ec00c87ab0fbe35047e886d91eca2a7446184cb0af624cc2de8beb17da378c53e8eb51faa40546ad46d9803242a45e5464d803242a442c90a900f601ac221842f087600643d587df0fc21f647e88a9d0ca63df45f58be91a4e378c7028eb50d3a193233bc0e9046e09f2326d03b00f610bc00c87d90ca6054422185791a8210ec7e887e10f56110432682e916ee3c744998bb48ca710e442b464d814a215c3a4865c8c6b2a4479646218f3a210a1e3c057001d09a600c90a917b501ae0358139a152006442c408190a6208c134870c80d704e400c807b0fbe1f8429d8a9d05da0f1c0358143010210a421a8e8101e62fbc36e8a1f0312019434e866081030f1c03581430032350439981390fc20bb43ef8a9d0a761eac03d8ed517d62fbc50f86211af203cc7b88ec500ea378c6938ef700ef0a0405f8a3280d70f1c00c8d410e6604e43f082ed0fbe2a7429d87ab00f640ec0408429086a050474080f317d62fb45f78d271e46378c53e8a1f1dee09f4140863b031208e411b807f00ee01ac329864d0ca202fc6188d3b13ca28bc66689a51429020681d83c70032350439981390fc20bb43ef8a9d0a7601ec2658ed517d62fb46938f7714fa18846bc80f3118602041b78fd51d8a0c0409d8fd6878f42a400c83c68c631a5c3664621a1a604e214cc1710531039e3f08d9d01cd04e60d98019027115b63db880f184d14560c981b91c3d134e1b6836f065e0c0c6a340bf8e4211ac6e24019803223ea050c19f0485007e2b9832b07f9006605080bf0c4201ec6d6897111ee23ac68c896d0ada110c2178441003e1b644dd85391546221c31882e51d022fac5f68f231bc6174c7d387ab0f861eec3d785150ee2020c264821f043a074c0e881d515fa1c1400c8b3f15e206dc1c687e6803f028436c807b0ada110c22084cb0142230c3b78aa3085e25b468c88eb11ee25c46d680bf0c42134c31882e51fc22fb42e98f77181629f44f689eb12f6268c31a85150106087c20b8ffd1f26400400f45158cee20bc41a870d037a0a5428a85611442115c2d68a788cef3dec69987090ce21e9c4d9463591ee1a5c3ea8637144518c67ec8165107619c431886ce89a701ec2b684430882132c05088c30ede36b429c8aa3085e25b447588f712e202fc31087c305e2357c76a897917da134c7bb8a7d1fb243dc41d90030ce218c644e8f7a8adb1bcc05044d389962a8c29c8ed517da29f44f58bf11c0e1f0c426873f1fd22fa47028beb1bc63c8c69385790ffa2f141168c8d126a134c64483fd01f20cbc87444d3828e052c152824301f209f2232c2ff08ca0dba050c07b014210bc37088f7014202fc4a490ba8143028447d41798ea21962050c0a100f629ec21d85390882134c05f862112e223dc475896d0ada40943ff86350cee26ec37c817913761a943ab8f7b0c62) (ReplayFast.packedGroup 6 0x2c9c2ba8b1b056a0cc419580c102a91e3615782b1026615e421781988ef725ec5f68f7717d237845f58d5909961dec505878d0f222c5c7df8b4503c600f4024836c962f15d424881dd05660db41b48015010a2c4c5fc80070bf202e4347477b97da3ddc5f48de109961c1458b877b1ca612440ee836d06d20054042477b88a615bc2858ea500860aca247c239018b2f146668a148043400c54181b305ca00645608acf0f7e15f4404901117d62fa45f68bf11bc637846fa8f771c0e213437286d300420ad40628a311466280c500873b0e2a2f145e98c430ef613240e9820721de26142348d4706ce22341b743df80321efc519871520961842062c73b101206cc2be85350a5240843b381d31b6643bc659848e8043006456087bf03660b945678809150640445f88e070dca21343698be91bea37845f58de30afa400c09980210a4614ec29a85290a72408408c843b0ece1d6c0ca8dd5011e003c05b80c5140643bc6d581d3056103165158a6914ce25d448989a313f20f7c47688f901be34a44344021950606cc1728acf1012006456087bf20222fc4703884d17d237845f58de31e46400c7dd87670eb6412c21d8a8303660b94567880900322b043df901117e2381c4268fbb0eb61d9c81586e50da62fb47bb8beb1bc6356480190550f7e3a645228bf70042000c062868f1e9217e2010ca4517ee2f546078705164e28c4500866f0d1e179c7a486610bf23b9403280010042433c0aa505580321b4c372900301c632b2825c809036615f400c87bf05ca28c474c8a33140a2f143828ca315be40ec07f80fd01da091457881d1056140ee2e68d3d13193eee09980192006158c0cc900300322b043df8acf150640443728c1d0bce158c09986d317d6378c6ac8f23085e10ec0a5814714623a64500902d07921a3c1808fbaa05b038c0c9502b8266006456087bf03662b3c54190110da62fac6f18f23200612c425e84c90ac640840cc842f0876052c0a38a31140a40967df8f551a7603f41e450218a72405621d8348a0232b3c0d9857d00322b048018a8305ca156c2e185c1099214e421d8346a0071bb400c4ff7896e3fda6f5c0c70a0e37aa800c0ad04613ace2c48eb2939704ec4e5461197a618427bfc53d1efd145e28b85b68b1b11ec0e640c981921632295c2390a553ff613c8ff9854208627eec23b17893f2e6d48dfe9f73068c3914fa98a863d027d3c19b1f2706641e3c2330462033401683c69f0706640cb808f1d293d966568e95011e05840cc4f63925227da7a8c197020e409a7a0ceb51462418c5194f13898e12ec1088f129e7f0b643e0884c9e6724bc8504f1391ba09ea784c9b703a6122410e4dfb89da179473f823300a237ec25181fb08f23e0a295c52b04f93c0627685e29d8f054478e4eb38b063efa74dc16503313a2674489649d230bec7764e89837e08ca742cd3b1e2d393684b82b49c4f1b9c36d8bda9bf717942f1850f094611726f3c4ab1671372640f8dad933e214230bc75d0c2e269c5ee4d79801e096c0f34d5f83d61c326adc01915961bcc69b88570f2a1fca69bcac310b23c4c42b4d21a16607ac6a04d1b956e438268cc2d71a3133d65618cf49a330ab47098d9a8a8b04242a24d0b82ca0b3a372c6e519df1bc400c42fb87160bea644c1bd046530f628380c71a6d30c62bc81510565309e2b5857913f6238260cc7f7100e3ce25e5ca31176b359c66c4b9b84f617045b48bf094f720244038d7c94772ac4873458d91a219bc2c6839e94472aa447f4a2195523f824e5c1350485271e1148e80928b1bdc00c48e192ca10bc766449d93963242132c8f3120a21a20f9c923124205d20b7c265036207cc4a281f304ca089c0b786f70b32058c4e3849b093a3b3420884fb11c21d5a4e5cf230789271e2cc842b0bc507ce0f989b3904e362c3f3cabf10b107ce1328227157e1f9c0f9899a8fcf16643f382d09337362c428426584ca10ac4cd89b313362afc42b49b38dc639524cdc265128b1bdc21549358952227c3a5896091f7395416748f7922624840ba841a906712440248e9a868320cc86842658b320d0437b826491e3264c6e548eb88b611640068169075241f47a88410917720ec73b483d8c5e003a268c9010d09102603380731a7509962cc834102c6176c13284dd081213ec12a85030331102626884e909ba058c2cc84090a3a09542088503068606540fc800f00621d44378865c8813058c0fe8051033109962cc8e8b158a176c0b1816f04ca102476688e10eae13ec24e883d0762419400681fc907b12740b18459075213dc813440984ca16640b785db02c6126c204835310ce1d5c0fe84fb044b08940cc475781b63cfa204c00d00ba13ec28e88db076109962cc85db02c610445a9849b113610220b7c5990aae107c3f3816f04ca10445a9889b06821bdc2ed849b08130d4c029819884cb107c2ab859904ca3a2c203c6f7157d099620f87e707a6065a0b7c7e7083e166413284070746003c204816e880f107c2cc841116a60d142034265883e0c6c41e80250eae09945a9840791aa240c43442658b320c6c41e8025117638ac3ab802d0aae0e846d4840708ba21a44cd82649177107c7b18410907b107c2ab8d8d120623c41d0886909ba33ba3f3c1750dc6058a3abc345083e0e022d0c8bd1a150d0655f8e8a84cb))) (q (q (ReplayFast.packedGroup 6 0x2fac5f68bef1a4e174c50f827d043a062411a829d039e04cc1654df381ee3b126f6c1b30af208f26efc6cb155e310e46c8680955f3d7436748ed80322b1c3b287cb17d635643474765950639cc563473b8cbe00ac32c45018c5a1b3a207ca7d17d90f7e0d982e507be317c114840f0b86170425790031bbe14dc29d8ad2881f0f7c62f822903660b947fd43df80321bb4207802103660b9411e83df099214045f58de30ee21dcc0108dd50cc2181c49d8df1087610bc302865f03660064369884b11da18ac29c890f14661c3446b8975105e29dc73b8db50b7216b2280c01903660b947dd8bed0ba62fa46f0801100123cfc42686ed0dca1b4c74a87ad0d1a37547a4850102660654217814b028e090c59d8b5b045a07541588ded043514065f48de117d63c8c17285010565103e0d982e500420f7c5f48de1001200643768563081e3cfc4268d290f5604cc77e8e2c881f08f400c86d31afa00843768f490ac62fa46f08beb1e46349c00881b305ca212c20780ff0a6e09f4140823704761c5c62185cd1be237143f6842f0e76052c15a440f801206e46948133081d0f7e00c83df0b8613243b2423d83660b9454b823d1bc22fa47fd81b305ca008454b823d1bc22fa41ef80190ecb1bb40dc800b0b9643ec11943df80321bb43698f49047f14dc2e0423d901206cc54b802105ca00645578df3056a1bb437286d31e9208f407f87c10a6e08ec2e08beb17e2349c7918de31c0e0a0479f87650e76080c1ef8c42847b00640d982e510122abc15a86ed0dca37540e790ff003206cc1728011152e20245578df3056a1bb401086d31e9213242cb81d303a2170c5f58bf11e46378c7038fbb1f1a00640d982e5152e20247dd86e500221eb411e823f109a34ec7df88ed0ee614c48254fbb8f721d9c4264f8d8e0a2bc405d85009e9310ec3074e2d80123a540dc828e962f01a41214aaf955e2c5a6efc1b91833002c2e58232962f04cc40481b3152e002417280190dda158c6948b171e7e317c1148eaf18852c5e004813300321bb42b18d2903661b9400882e518863abc58b8c189a533a540c94c4380321b4c37286ed07a6143260cc195163300c43304b178366006437686d320422fa46fa8beb1bc63c8c42585630266202454b842f0876052c0a3902d1a763a6451983c5194634f438a903b07d62f22557c133101206cc54b82e50032132437285c317d62fc47918de31c0e2abc3df884d0dda1b4c3b9875b1baa198432f8605006218ac0ca870d08761df429c83de955f1b94476c0190dda3754369877b8cbe0f4e3168d6e831b074c0ea8cf91c5900868018a8303660b9400c802109960f4c557857d1012288c5f58be917da2fc46938f231bc2174c703877b08761d945938c19109a1eac3dc87ad0dca1a3462188ed0319140617282b50b2e074c280418d887606cc2be8b17026606346f98597046a37ac58c4b178326064458b4c438dca06cc00c856318862c5c0c94c438266063470f8ddf1be530663b9876f21e21456052862f0c56433474a8514967f387c0c94b278da600623bdc0190da606cc01082e507a62abc2be8a2317e2381c5f48de117d63c8c693880920062a0c00c877b0eca2c9c099815b02c237cc15a8e951fda1dcc2cb81d3109a1a343dc87ad0a0337ac5e283c50a0214c47df4765901206cc17280190f823cfc29b80ff0eb31dcc3b28759050209f411d9038964f400c00c83470ef606cc01082e507a62abc2be8a2317e2381c5f685d317d63c8c40484cb20062a0c00c8773109a1b9434687b90f5a2c9c476cdd511d92c9e0ca8b179e9a3a52476c065011e105c7fb821f001e2f1405b8b9f060206941e483c311c313fc7df477b95a60f4e0d9900307a614ec29c811908761dec40386e519591e3647688f910d11dee80181b307a600643bd878d0e02400c0d983d30a7210ec29d81190a5214d40108ad900321efc2658a8305ca1dcc4268c5f1c1a08341148fe111fe25242b585751f7e2bbc58b821f036e004400e8f8d11c12c5e00c8065032a1b4c0b3478d83660f4c29485350a76008456c80190f7e132c54182e50f1a1dcc4268c5f18ae38341148a7d11fe15d47df8aef162e394c4f689e9115a3f9258bc6ff082e075403c901a8f1b400c0d983d300321dee369902087a700643df81b30042132c54182e50b8a2fac6f18a3100321efc0d982e500422a0c26585c517d6378c75a8bed14fa3ddc2e98f2315b2400c3bd87fd1006201c3c686e514660f4c58b8a7b11da23e46ea88691c3e18b460c4b1792f22f146668705162e351c50a88ad0a1227ac1e2889301fa03b41b6806d15e12c5e4bc8705167e25ec4678a09078a394c07f80fd203d29ee47688f91ac221a2465c36d06d201e418b43d39506400c0d9802105ca00643df877b14f61e3440388030ffa2b642b184cb0b8a2fac6f18eb517da29f47bb8be91c0a3c8c519897912f62f146668b85164e394c50a85751196233c58b8c4306520cac1ae842f02ce0f0476183d30329310e1fb842f02ce066258bc9eb09262c5a593cb85099615bc50485091a8e22b44f5888f11262c5e1fb836d06d2059c00a8317205a0f123c6c8490ef700643df81b305ca008454184cb0b8a2fc47038beb1bc63ad45f48de12006213437286d30ee61d943ac85631466277c4ea877b0f1a1e4428587051ca6) (ReplayFast.packedGroup 6 0x183c79f8d7d1ce600843c6883b1dfa18b479c83a50d8d3cfe0818f3f1f7737b47ae4f9d801e3d7e59e8f4c9ebb183c5698ad91ce53cfe6f6860f1596006401086ed1d593bf60b88f9c9cf305ac73c43db87b6006277ac81d0fa2214a762ce5510ad3a3e4d3874114d537b66f68e7380321e3447c862d07b70f6c32f4e018e12207455786130d8e03647af865c9bdb400c21d4c8d86360fb2190c73b0c5a0c843c649cd8d7e1b0c4e64c4389921712303c6b30d6e2732190c0770c0e0c8449b46458a62191258cc4cd0b85273616584a3059d250616582cf094607e249bc0091baa3a546eb48558ee61352303c07700721cec316800b001206cc3038a97101215f41ef8d2f06422152303c0770c0e06e40058b3d0e7618ac00490cc8c0f00e403b873b0c5a002c00480190c0e008469786ed10ab3a542208d5707da00dc33046079afa00e439d862d0c5600646f88d6f01821bb40d9853900321efc172842f088215e474083df17d61fdc6f18a33146225d44ff8d331cee29dc2d689cd0b7236d2026c1d100da0cb40a5804c80ef00e439d862d00321f0407f83211baa01dc1758607036614dc42a842f088215e46f684c90b762fac6b78d271e46378c060852b1dee17b431d8a3107be28544018bc51999181e1908dd50e7618b431581650c0e1982476ce991df9232640087050ecb2b7c33cd047143a091a303c6070c0a27cc434870d20ce19e436640778642375403b8b191bad01de19088c9088210bc01c8dd50eca0bc429b801901fe1f0439d862d002215e46b780c11d020f7c5f587fd1006349c6f18076919300e41908dd50e7618b474d8855801206640cd86c302ce00bc6f8802107d91d960d9840188863a6a190d0030071030654d8aa309a900e639d862d001603046be894b13e621ac30381770072162c79f83210cc2006407a814105b6244c008800b00ca34bc0c48b291c0a3c743c643218642030201cc0c10e761b0c01c8dd512da066201cc00b018227cc303817700720c864b58fc283931b8442987d10e1905de59e866080731cec316878d0e7618ac31680c11afa27cc01c8acb10f604f66e58db5026f127c4b040398e7618ac31680c11afa252c35f81771ade006401c807d0e1a1df417380111b5e150c3e580f50c6a37cc5f5813d026e349c791824304fa39c45ad8246807303044f986070e7618b400580191a5e0c843c6812d007225b40e48473070d05de173801901ea03044f9860710d61cec35f894b1afa244c315801100161c3c3308daf1a5e026c26485370af616ec5f58be91e4635646f18e051e3a04f409b8b3118922fdc60785f910aa14dc3e58a8b0c761a3c82c866e81831cec316862b0022002c00c8d6f1e7e05dc386870f0c0a1984032809f1a5e009c04d80f7080239546d782f3099214e437087cb11922a0c55d8acb0eca3b145f58e731a4e3c8c6f1876104fa0f1482c87050a0e030456f8246919300646f8844502ea310c36646e18fba214a200c0190cc2026c07b80650e1e0b6c0d984c90a7210045418abb159617147628beb17da272c09d8d271bc6174c20b8fd7045a1f747008e8e880306cc29c84c905b6006407b870f1be2111442b87f7105215f454585bb17d62fa45f68bef1a4e3c8c6ac8df50ba6287c1e283c91ee2030c181813b1a762cc46468bf70bf22324370840113ee22b4466893691933bdc3e58f5c82ef20746d7881d0efa3cfc39d862d1ade18ac0058009003205dc59e86610bce181c01a803110d2232433c86cd219a388c77a81750f5608cc42b80f50a760bb4257876517d6349c13e878d0eca2fac791853b143a23b44a0824720fe19ba211c42317d505de39d862d02ee1e3277ac7d1049a0a3a0bbcf3f05e620743be873b0c5a35bc008800b0012006429c80f71f7601946978027004a13240bb8ffb1dea1b3433c87a50f2e21a4147885110d61f2c3b28a8315962fac6938f231bc609f41e29045018e141c12385f917f62d627fdc01901ee14e41798f8d153a3b1476a8141026a04ec5f5868b1a763c8c6f18a31174e0f144678509073d3e3640e8acb10ad05de00c80f70a720bcc40e8ffb20221b340998177031237cc5958acb1a4e3c8c6ac88511f1a0f12808c4c9003203dc29c82f30efa198c3cb885115062b2c2e28ec517d62fb409a813b1ab2174c578868f082e1f143824ffb8992006407b82f3103a3bd436686630f4a1e5c14788ed10a13bd6179881d003204cc35b8df31dea2b2c4284fbb9e7e1cec3168d6f0e12004433085e70c0e00dc43486791f7642cc77ac81d0d9a05d400c80f70efa1eac3e88ef51fcb2aec42b4ef58a720bcc2bd8a8b1d5e42c45f580671a4e3c8c13e8e71208e3bd27ddc81d0cf21b34008800b001205dc42b881d0cf21b3409988c9003203dc29c82f30efa2a0c55d8acb1cce15f42e18beb17d22fb45f78d271e4635646f18de114fa287c1e283c91ee206242148387070238ac46b84f508be3e343d4823505660ab440a820703a6414472f88710f8a38fc18a4f8d8efa1eac3e88f5d8d1e14ac0644f3f8e7618ac6ea86610c0a00c4386881d10ae25c40cd434b803203dc10d821f007a01f4214863b071a414469d887106953bf67f485cd0c760f1473883c920a20e34456836510c2075c10e434b970a351c18a89a5069539ce4e782f31cce006429d87cb0eca)) (q (ReplayFast.packedGroup 6 0x245436686cf1a8e19cc31b84708a830d642a08c971a821b5c31585dd0cb2197c85a8cb88c9b18ac64045dd9902238a2a0c41f0dae208a25ccad10c9a107e36b881d0e1a09941e7c62d17850d6656884ed10b21b646a042758dea0062135cbf51d922df4718413f928a03d407780f301c6148c13a826b04e204fc25c83cf0a82107c1ac859b133e3a2a1acc90700320744033813b05aa0d645438ad1117e133c10b8b4f169232546f082ad055e29844b443598a461504483841f00320744033813b05aa0d6415682af0ad6160c2c48815102e297c4078a4f0bba12bc10b8b51197a40845e2870f144e13844458fb104ca227c6e54a27917e394c4f3488b883e17746788b090eef24143424359883e00640e880670276148c16a8b7316e237845808c950ba633a437a821704321b5c25784b7099e11842ee856b120e14bc54390211b662ffc622888b06660d841ac8969122a218461a87770bea205439c8c37144e299a61ac7150e2630d2445ca4116061cdc297902115ce301c5be862310b6222c718454180320744033813b05aa0cb42a090e70b16248c4eed09705590f3e09f80e301ea03cc077894504ea09ac25c81d100ce04ec138852300320b541e786f50dae15044ee84af042e2d246f082ad055e162c3fb8d95920a099477f862d18e1277621885230bc915060e88a83157e2b444cf85410b16248c1568b7316e22c047ba85d319d20ff410b8219066a1db44ee876121de2992620c913112e3bfc543858b055a2dcc5b88c950ba625a410b8219095e278c43ccad116710f3e218890504ca0d1476983cf1b1912e629184b9086213a42ed803b00321bd40568231094607ec3a6875110a61a7432e44b989721de636b8bda897304ec01d852300320b545418abf15a2267c2978541117e12e45738e3b17ee1de41c4887916e6310482a832d07f233ce5828c5d993625a2620c41f07460e8400785e10bb615ac7b482ad037e073c73f48798032325437a896912460e8c6d483e68ef32b444cf8abf15061de443c8019133e15ac2c5841f1b1a176c482826506ae00a401b86f518ba197243cc13b133e006415987f7102e1bd44298f2704c91de600c88bf16de2dcc5b88de3192a29f437a8969122a246c4918aeb083e25dc6c68a2b05fa294443c89e50e2617d225cc1dd066212e42c489a9178e0f2e58082ac827f09ac291894501ea03bc07980e505aa038c5988c491a7631045d1813f120e14bc2a09021079633cc20f8d951b1a267c17e8eb30ef23aee20f84e906323da42ed4779928a2b444cf89a9150603d400c82d509721bd445f8ebb0ef229040c3836e8ef32dcc65d82b113d6279c40a87789d7712e424881e106d2290465d89eb13ce1de64bc877899e7148c00c81410b0a41546798bbf1c0a2c0464782ad091a073c3fb907f086213a42f28a8315a225a445e900099e7161428b83fb06561244249839d086213a415688cf0bca2c04541899f19d229921e5c0e501de34ec07a80f3120e40842978c49174609c413582d503a60f2c0a08585055a2dcc5b88f750ba6145c2438187042d145e1fa83fd119a0e72245c06500fe18b478c43cb81c603d40798523027e107c6c6890504ca0f2c1a283cf9d761b5c34243cb8a4604fc07180f3083e363417e80f501ca03bc69d89072042074c138826b05aa12dc03e8217169e2d245208de106ce122c832413f81ea03cc4a280e501de34ec815827104d6148c00c82d50712241c81083cb04ca0f3c28b81d3027e0e8422e8cf3096e01f410b8b4f169229046f09065091640e41b688bf19e1419616a8185055933ce26e8cf2827f074c0a08585055a2dcc5b88f750ba60fd4194832b090e04fc10b451787960e2483281410b0a41541fd8bbf1c0a2c04647848d0fee41fc27485e50bb6145c4cf507f8032215c54189c915a14196479801907461bd41f350639c6e326a82ac01912462494825c99f17b540e62b58589133e1772815c483120e408629785411f7d407e29385331f7d3ff644580411d41107620e8ecd1ff70d14132448d856612341574f6b910e099279fc6750ce60f9a718c36d06d6118c18b4ddf9322372a4a2c0f51289357e29d8906987b18b41324bcb87fa0fec195832d187a02cc84082ac927b068c3b68ffc8daf1b8c36b801891db1cfc4478e30900f20244038958907b0b3c168824d1abd100600c86ed0da6158c200452d940a14b45e58e7090631b34367867d10790eb6315870c84af20c433d82570d9a038449e83ac8c0f181c4764971801a18bc7b548ed80321bb44a5832100420a6421781991956023c476819692d70f1410085c491db0344069907d1d861b2c22b878d8c5a0d4a303c021064200644b58607001e18bc0b88dde8c0f3fec4b5897100420e94006816b0c0e1fdc833870f0f1a1b2c3168d6f20063cfc80d88ed1d37029474d501b9d2a065a476c0190f7e008454180ff0a8623b456684c91cea2fac6938f231bc609f474c8a330cf23d2c81d50118cae1cc2476c54301fe1efc3b984cf109a315462f8c571a4e3c8c6f18e0d14fa2ddc4764f3f83323d9417580a48f1b00840b589710f1a0062303c02102d600344b5832100323e6c36780dd01a618ac1658f3f0c0e07e27fdc96b12e20084190801910763bf40078f9b02d61e36069878c9e7f1bb43fc478d8dda065a1d2c3211bda) (ReplayFast.packedGroup 6 0xb541cd81010472278410d8b4b16a2378c65e8ed113d241444bb8c80853f03d400c80f3120e310454c813f01de039414f87c912f20c4415481d103a628cc3b681a305aa337466d8b6b1c1a2f6413d823911ba15044f0846d10ee2fda154c76d03461f2400c82d50552019c19d8cdd16d63834789821a867725e400c8a9914650aa63b681a312f21f2454c82a886231db40d189790f92006454c82d51a76019c0e882a9843236f45a5429f86222514485899f01de039416a833b101e08ec14f8d3b02760744157429f81ea03cc4a289071216267c19d8a030476203c4ea83110032310454c813f01de039416a839b03a2074c6248c0f05520acc2c18eb3053e25ec5b48cdb145d0aa6501823b101e00640a18cd70552338c53489150cd62f94668905887372514485899f188204fc16a82b1055e160c759818313c2068476d433b93aa0c444a2890b133e310424580f501e6241c09f801901de039416a882b178a08b44e5824300ce296419d8cdd16d6383413d82170472278219dc22d04862f145d3882b15323b441cd83cb13c2085c19d85891cbd296608081a11d660ab24f0c4bb098e3efa19dcb511532397c5198a31135212ec5e3897706763b924eac311128a242c4cf80f5003203cc4838c41153204fc07780e505aa1edc136827310562f1411689cb0486270415780670b1229642c18eb31ca6131c10b8b4b1bc628b2188c9451216267c07a801901e6241c6208a99091605ec09f80ef01ca0b545b78b711bc6174c61c8cd713aa203c415822d0622090c5008ed100ce28b4139821913c2085a66bcde3028604ec4e5856d045a1edc76849d581ea0394077813f01e625144838c4118722c046748b710ba62dbc6f1890b133e006454c848b02f60b5466b882b045a0c44121891514023b440338a63145a09cc4ea821898732dbc6f18019153241125fbc07f00ce37642fb4541843240d40e888dc86232dc42e982d510562f14522822d174e2fdc121839b00ce0f2c1888fbf098e1502188cb8516e2174c5808019089e16244d484bb178e0cec1888bb11a8e1dd44bb88b10bea30e266bcb6f1bc6267c00c890715324162640c8a51a8d242e07a80f3120e05ec245890a97a3074415a43cb8b0608e41e58bd08bf725e482e85fa988b10c41bf4c41891603cc4a280f5120e05ec620429f853e074441587b71cc9310656884eb1ff610c41bf83191ed20f6484644b989d62b446da84eb0862241c1bf8bf3063a268425c87d9192d0ce61fd83fd073a2e8c6258339189130de5d48704986b20540ea8b1794d6275e84c82b4891703d44a2877901ea251407280f301de04fc483817b04ea050400c82d515062b444cf858b1246122c482826512d2221c36b8187116218b4802888b19d2336c822905913ee20ac3fb881518e2105413682731881222e58089c1111620547cb49c18f6e09b43e4882b0559222e5a88b69082a33446fa888b03461db413d8ff92061222e77289f714ca203c4ec89db1056087220ad04508291b8e05690a3094e08c236cc1d1209d122e07a80f3128a241c0bd80e501de04fc13a899f0b16326c71b81410032248c58283fd06521b646488de315a22a0c16a8265208a4164371882b1d26122a371cc9b1c6e38346488de3208a416441582ad0dc6040425d82168dc7326c71b8c911bc60ab415a826d102a397a36cc431214515060d0821686631804352417b81ea25140bd899f0ef105ee07a80190a822a6445f813f01de03cc07282d50dc6324464d8c8f1bc638dc1068df5066221745008915208a4164516897b0db2269c4eb822d162e05ea36cca6314ca2054527417b86da0dbc18b8b7d02f62cc45228583027601244e043318dc6326c582820d1c1a32446f180f50032150454c88bf027e251407780f301ca0b540c386d70dea06144458777099e3b8420b836d0ada1b640e88331042e09cc57b456d98922bc4607856d0e09222e54c858b12460fec1fe832d1d9231244bb8ba3145a28141ce477794ba2cf43bb888a94bb30f432f46e381ea00642a08a99117e298452e807d0dc5298648a896894bb03d400c8541153222fc09f80ef01ca297457886e314c22184584c91b12d1298607a8019153222fc16a84cf1dc203bc07280071716090c4bb8969030a248c52f8b7119ae41645198a2d045a09b452a81d5055d297e7bb8a7d06da43944f346e381ea03cc00c8541117e2a6413a86e312d2244c491888b02ee18047ce4a5d81ea0b5407280f301de00642a088bf153209d44a286e3027e04ec36c896894af180404f865c8adb19ac2b64a4f978a3aca513c317170e218236cc03b00322a6445f891312461b644bb888b001e18040bb84cf03a2289c4f38cb5197e378c7068a3304e6085a513ca5d14a2296c51682b51c6e3372445cc3d108d1b6600c891b153222fc4308d47170e304c33586d90dfe1c048228cdd19ae38dc1068a7d1c620cc40248a27056a0ab452d82391115289e54c858314ba222e6d984c5144d1b6600c891b1a8e2a6436c8b7119ae41645e2881503be0ad41578a5704da28c236cc019123621845c388bf1eee38c402580490db2203c11d856d16de0aba36cc0191236351c4918913178a3a5c399881517be35043b08853103a1c34132862d18da211c59e45dd882e2f122a0c0f50032251407986f50a8111c600c89131236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248c2c58de11c0a37d41fd83fd090e170c5f78c950b062d6c71d849107b20ab43c2c80f0489160e0018001171e2e941ce885f119e29845348a65102a124c6d9833d196622fc4db4487800600042438db31c7632cc5c78ba5073a217c467833d14d229942658815136d107e0008141083e06240788906883f2ca450f8e7b1c0a2fbc64c83fb07fa170c2e0848708c213fc71d8b8f12d222341b0833c81df0c6454a86ef0dae1bd4491858b028203bc20f85830f0a24140c447858dde107c36b86f50f09160e07780010b0606243c2c07500e6401447789012149160e5948a1f1c0a2fbc1fe85c30b822234243836108c2149c741833c883f03bc18c86ef0dae1bd40a0853b0ab62fac5f78f23143e062403a8073002a40141e48c3c86331bdc49181410b062a0c55f8ad1063203bc3c2841f12d2326c5998189002e0054645441f8dee107c18c80ef0b062b4455f86ef0dae1bd4491858b0282242c0c4806500ea13a411881cf1116214c30e87f713ad1876429861d1f31242e3c285831506248c482ce7b193225a220fc785063203bc37b858315a22afc54189230b16050403984b9033e06245948b2d1cf637847028df50ba629f464c856f07f60ff414f841f0916224c53285091cc11e1618c80ef0dee160c5688abf0dde1b5c37a89230b1605044588785111735043158fc48f0b214c40e88230e1a17f430e866119d60194599818886331bdc2c18ad1157e2a0c37786d70dea248c2c581410fc2168418c83fd1c0a3dd46478ce712d222c430e866b90a63bd47d7461d8e1e395c4fb45a18fc21df44078a0314d2214c6718ceb19ce208c6f18e37192a1c3415989690bfa08d43c288bf0cc2148c04a812105250c6619486f70dea1b5c37785830fc22b4454180010022248c2c581410b4201cc18c83fb177e381473d8c8f031225a407180f1117e15541328431052a18b46dc861c8b431bdc37787e10dae1bd4491858b02823bd442987f710460f64386870f0bfa1684306c969117e02b433045a19936323c71b8df5056a3a3c75243198dee1bd436b86ef0b061f845688a831246162c0a0807309720c644b48c9b166638dc0c480e301e2155414982351cae0aca18cc3890fc2004445f860d0b42155421882651b1a0a5431683190c3b3b9c32c45a1916222340398001124603c42d0460d9162223403980011246038c09285a183120e3c5948b2d15d637d42e9822d034e162624588bf067a2e2c6178bd3119e1db453289db043d160e36b86f70dde2f6a2b7c23b101e0aca25cc9a71869107e0cf848b0002272420f448b890e124410b441f867a2e2c6178bd3072e1db481a8cf8883b325c3d587df1a821934140862b1c22150c32c865f197242d425c43d98926124458b43cb9bea323a130c51d01b609820f7c1cb03de1c3213ac217043e1db441541ef83de08c2072c7a504c1028e07a80f30032028c0728aa1120d039607a827502f6251407a80e50032028c07982d50dae0ce42bc8d1b12460f2c1ec841f10a22b0c1ea8d9a87b3208c42943cb8032248c1e583d597de0df664a896881cb03d44a280f306fa039436b833887971f7c2ad8d1a8673241413286852185039607a8019014603bc07980e505aa05042bc8967120e14ec6cd8beb17d2378c6f08e0507fa0ce43db826d0f92270468c82b3009212443a08ea486730fec5198a3110da233c2848338873712fc2e2437d81ea09d219dc38507aa0e0a188c60d0cd906165988b11011105ee07a80f3128a028c0bd827500322a9c0c28c9b0dae006447982650c5a295c188800f0cea197c05688bf0eee25a449189131fcd0c4600683e6830b006455382d504521b5c0c284cb030702b452e417b81ea00640518aa701de039416a84cd0306326c706822902f61714121827100ce09ae0e882168307061c05184cd01ea03cc00c8aa705aa060c11481859abe17120c1c0a3099a03d407280f301de251413a8019154e0b5466e86d7030a060c4b389070a763b8413585c50fee20a45f4857d20b2378441582b484d7215c2668019154e14ec56b85c517da3ddc7b5885312261eac6a08f95146618ac4bb8c71185e09ac6428938830703d407280f301de251405181850dae09d400c8aa705aa0aa47b581828553006414fc8b112d109ce2b785751c75060e00c8aa712d2006445f8183105236520c1c019099a2a9c2be85c317e2241c29d888a82f741d46819072814703d407180f3120e05ec24580a304e63fec1ec818284e713a47fd8c44830713a42188ebb1b1a41e41be413f8f6e1f245e240a3928a242c4cf8c4101ea03cc483817b09163fec21880ef01ca0b5414f89a7102a1d840ea80a31a7604ec033813f16e20ad41578589020215045a48bdd0c3a2414132868513863d6209fcffb0862174c5ef821d0c3a12bc48286851eb1028e14f81d518821d844a2890b133e20544d380f5003203cc4838a99027e03bc07282d501462dbc5b88b011bc6174c53e8bdf19d2060c10d841713d227ac13989771da23ff20c1c4c713c23acc62340a3853e07546208761128a242c4cf881501ea00640798907153205ec2458ffb08620b54154826d04e60abc15881330286060c2b585831d66028c20e841113c225ec26e868507463b6418e85a085530a7c0ea8c410ec22514485899f102a269c38180f5003203cc4838a99027e) (q (ReplayFast.packedGroup 6 0x49615687850569022605e807f071600140018a8d1246162c0a0808900ce01240928241030e326c5998e3704eb062415682b501461e12092c9e112d2326c080cb331c1a38dc0808188811302f403f838b0282162c4918003000a000469d89e101122bc454684b9209e26a41ec880f12d21c14649876d2195022605e807f071e0e2c0018a8d1246216c449812506260222092cccd151a248c2c581051bea3ccc532880f142504166478968817b01fc1c7800500062a34491858b02820ff47028c8f12d2248c0a0858b07fa2efc5808bbb00062a3425c8001117a22944588c2f1a8e300c69d806703a23a4c3118afe80ff02f4377807f063102f619b80050dde000437b89230b1605040828bbf07fa1b5c05e41059cf62c040c480e301461f842aa8b1f052607441be40bd8dee1bbc19b80bd0282162c4918003151a12e40028001024a2ca45a4818901c6028c37a87e1020a155458f8b21052a16840248bd5033a1db410c4125866e02f40a0858b1246000c54684b9000a1bbc00086f71bc237d41ca818916562cb473d8d270ba6049464c82a8824b08d428382750fc204942aa829284eb162c2b78399066a1fd413a854113c21db45e243999a76360c4f0827485532a3425c82ad056607444078af10e0a0aa43e4893c85532a343f081250aaa0aa414a8969033a22942c4439581c6028c3f08555163e0a4c024837d846a0ab219bc1410b16248c0018a8d000a1bbc00084cd16322fa45f68bef1bc238142e98a1f07fa1b5c19b818901462c7c0248101855a040410b433780fe081205ec6ef120d001637789230b1605041c680bd000a0ff45df8e7b066d001605e838d0dde05040028b29066f062437a83198dae08160328a5c830f000c54680b3924625a2044c9e11a8e0cdc4498fbf12f6279a002c0bd018e0e641c68005016e1bbc0018a8d00021bdc491858b028237846fa82ad05661b5c7478491101e08140598bd31302022461788b10632078c5a18b45171e0cf42628307030e322c2f385eb02ed061e38780bd018e1f7c65b818717d62fb46938a7d13da1c5c3888279090d0c664588981098e1db44f6831386fa32ea044c001000a05042c580c71bc20ab424880030dde0e341cc8395017a37d4159880f040a02cc4918a8d1d1e2f4c6148b7f17f2216c446832f11260c4c5328a130632078c5a18b15120a062437a80888633260437a84c70eda06a473085f7196a10645148b0e840b12444918a8d1d1e2d045c581e3040a062403e8f6b0679081654689231cf632647b589c90679061e2e085c320ea13fc2308fbe80071bbc001818703a2248c0a0858b0632326c58283fd06520fec1148b3305b6000437b8205014602f458f83bb0dae217c54385c1198908160c486f510be019403e8205150e170c6ce8ad109d60e141c18db5110610c20c3c9230282162c18c8c9b160a0ff419483fb045238dc7068b331922349c00182db00021bdc1568e93056a141c06387f7102a203c37a86ef10be061c0c4806718922d64122855b1b0610720c3c2db0146061c08082450fc2122c10b8b59192e12fc22a488b911a07440e98d3b209e21e645a8d4690bf1bd436b86ef083d0c6637783188feb068c0d08bcc86331bd437b83190dae107e3ef8ac310a2208c7cc85fd0cb2348c47881378c5a04da18cc923150e25a437b86f50dde1b5c00182db1246162c0a08319083e1eac3f08d410146150c399862b0cbe01940c48b2b1652349c7918e0505020f241fe81a310e22234874441f85b6050419d86610cb2107c032862f01c6009409080ab0312150c5958b291e46381431d83c907fa21c4446866b985e31f4463433b8bfa18042ff869306763e64484865f1aba235c317862b0d9a003c38680d50f51107e35286590d66214a19dc5fd0bfe1a4c32b8f991212235436343198dee0c6419d8675083e183635285fd0b073e64429441f8dee222a19dc26511e618b46b28bc30cb22d5465c8f9911c50c66088862f1786197c32c8f99013a1a54471400380061bd437b86ef06b20adc48380030dea1bdc3778359056e028c16a89230b1605042ad8be917de381450f8c9507fa06241948065063213bc19d43198b16050449183fd152a0d8c4b442b781460b5400089230b16050454a85371d022fac5f48bef1e46381450f83fb07fa06241c7838d007e06141da8ec881df115c0e18dc280071bdc07786f70b16000c543848702821c1c3ee81bd056e038c14a828f0a4608d428988fd1cfe370c0e784ab10f20b843fa42b7837a1f740a082b70a460c6456884ed16be379c73f431985c217045f786f50dde287c42c85fd03121cc403289f104650ade14a8291046a033c14b84af09da0b842e18be917de378450f82ad0312073c032822a80071bdc68940018dee000c16a800115062a1c5cc40f18e0e408a000c0f10fee000c17082d505b6000437b892302821bd436b86ef17b632dc77a882315a21c3438785fd0c1a162c64d8c8f1c6e2c146fa83fb07fa29a45358a030926269c7528deb056d03c637b800305aa214c077c6ef0fc1000e37b86f50dae1bbc07787e10006019403984870e0e06f48098c6c800703bc18c8a950dde248c2c58141083e03c40c48b29143e2fbc2e08539000503c637780ef0dee1f8436b86f501e2099431686590bfa121e36b866a800714a429a8a950006) (ReplayFast.packedGroup 6 0x3c6a1a5c4530656145a183c4c3060e0dba17cc6e900310b264bc8a32845f0c3423490ac82f712fc29885ba807305ec00c86e9007106165488b18824b34ec5d3403982f60d2c36b803900ea04947dd89ce824b05ec36b8039055101d656582a880731b5c0bd8125069601d4565803905f2061405684ef045e36d4397847f039906160bd8125069601d40d98acb0dae0b5400c858b02823e3467b82c903090be6092834b00ea05ec56586d705aa162c0a081b3003211146f889431aba35bc032818595160be203ac12505aa05ec2c580751c0a0e6203ac185152201d20c2c17b036501d62c58141030a0fec1c6838f07fa1b5c0bd81250696028c16a80190a6e17045f48bef1bc237d450f856f000a062401f835f13e623d429b85c117de287c0c48beb1bc63c8c69387cb00ea0f421afc5370b822fbc50f818900ca2fac6f18f231a4e00641af8d611ade1f2c1e8d0450502360c00988b6830b1b5c0bd812506960b5400c858b12260f440c287f7149a29540d985370b822fac6f1803906fa35bc43388630c5a3804686437d8f9628c21afc35f06f90f460bd812505aa162c6f0839997d20e620c2c12505aa05ec2c581851e462fac1ccc1b306132a4411f4185824a0b540a0858b056608dc15a856f02f600640c2844f0a7a0c241cc863503650e660e881d51b06028c16a8beb17de349c50f828103121f1c039882a861324bc36b817b024a0b5400c858b061206cc8028a910b8218b45f58d6f1bc60e563e58fa8830b049416a81410b160acc11b82b50dae05ec0518019072a06cc54885371efa2fac5f78d27143e062401e8399200a061431680131ade0eee3e5828087330b540398ebe872b049416a81410b160acc11b82b50ade0c260a0858b02f6049416a834b12520d7c49789130dae028c184837d888a37c21afc019158e01d44e74309996e150c42b8afd07923e640ee81e10e1e0c221a5c17b200504960bd80190dda1b5c09243138e92197a092c17b0b1608141708fc315062b2c563812511fe2fbc50f831280eb03dc29c8df3078a0f240348075071a0c0c1e88f1c862708141708019028200e41d280f71be63dc40328f9d040f197c0068312824b05ec7e18ac715060814170858b0282049400c865f00ca0be447c83da824b162c0bd82051f862a0c56582e1066e399c01c8ac700320504317800f016e049403282f906bd0496317862d0b160b8458c8bed14fa174c5f48de117d6378c791817b003205041af80f70a720be473883c5079201cc03382fd18920fb45ac812503a607540ff82071cbe1ecc1a5435f886a3d7219bc0ad200a0c6631783138c5602f217cc0f70a72369c0c442c980ca01f432f86610c5a18ac386872b13fa0b2426c8960855337b43074205939e3f0a0bdc6f70006000416d82d505c21bd436b86ef04ea1f8424381bd0bfa1cc40bd8121012618bc15b417b85f221ec4ce4005934e205453540018dea162c0a0892300020fec7028c8f00062a3414f86f70dde1b5c2c58141124600041fd8f7519ce38145f48bbf1cf6000c546817b0dde1b5c10286d71246000c546858b028200041fd8e05191e0a7c7ba8ce717d22efc73d86ef0dee0014032817b8312038c05187e11f861874429827503623e6458c81bd0529001637b86ef000a05ec15442b78fc231b42c142a98fc231b42434275957e3f0a0bdc003151a162c0a0892300020fec7028be91efa05ec37b86ef17723c8c1e2854302032afc5ed40059246000c546858b028200041fd8e05191e0a7c37b86ef1eea339c5f48bb91e4618b40028b19020205ec0c3c3c50a86060e477890110d104063158d411f86187455f40058dee1bbc3158d410c5e248c0018a8d0b16050400083fb1c0a323c14f8f7519ce001405ecef500ff151c86640018dde000c37b807f017a22f445f88b1015a401433085fd000204045948df50dae30f43158d410e1a3bd4002c6f70006248c2c582b717ce1b5c30e4001800602f445e86ef0dee01fc45f80ad0cc217f480280050002248c2c58141030a00fc01e83fd177e2c04749862b1f3204166a08852820305040c480a30fc2121a05ec6f5017a13fc283838b08a201fc00286ef00062a3400086f71246162c0a08101020a162c6f08e05056620545e54101828202b408081831652287c6f08bef055a17040e784e90461060e0a0818901461b5c3f08487187a31b2080c185007e00f44ee40bd80062a34491858b028202f467983fc817b01fc00286ef00062a3400086f71246162c0a080bd071e233c4b48c911936323c6498de31c6e2c141148df514fa1b5c5328a690926269c40786f503060cb45e588ff15e22f9c382906f1ca61c4451540bd80fe00143778003151a000437b89230b1602f401f8d3b174e0e7437a803f15e2300469d818506563b241af8fbf12fe25a46418c930bea29f438989ec817b05040448101095e25a464d8b330312028c37a80bc820331740a08b33045206242e180a30dea13a405ec7e1015a08cc0de848681130cb41958d3b048638ec5d384c5030e0e7203fc00500062a34000892300fe0e2c1c780bd0202022403e84cf030f42747bb8c9312d104060a0858b1246000c54684b900022294458888b1a8e21841208d3b00ce0cd46d984c7020233ac0c38b4f1692287c6f08274830f131c10b821d035227645e2880f14d5))) (q (ReplayFast.packedGroup 6 0x33c451e85c50eb62fac7918de3078228cc51882ff131a32745228a0b15cd0fce1ff819684bb038412e851908b60d4c20d421180322be425082df161a2c5c3ca89db0fee2b743d586150c5618b435987d3201e1c3454f85430e1e1c9c3308cab016e0abc42e886b116a0c0c43488db01c208d412e821109fa0fca157c661195602dc032854305be151c54f8b1f16421d6c1578cdd19b62dac71b8229009a3df469d8af115721c146da823b19e209ec27e81a104063efc2c282b0855f150c2a38a3314622d0c5b7898d193a2cc452281d1029608ec5818b73055d2dbe26182ff03420d9c5cb8d271e4609ec1e0838f091d2d0e1968ec915e2281c3824b218a860b7c4268c5518be378c706822914663fdc8198f7d131a2ae464e8db515ce13f46784b1f85be3c5445f84cf109a279462c8d3b192a3c5c4b44b17961a1b3458ac6730cea32ac6b24b0d9fb6387a57ccaf9161a367470f4b0d95f22c54365862f0c563c146a08b0c962b1a4c3304b0d8d9a1a942fe8f9895f337540478cab1c3e3c1433a86cb0c56195c5bc4add822e3c1434c8e1f1e792ace1da8e5d053d27960e88d5081970e3411b80e901950fbe5f58bed17de3c8c7bb8c9507dd118e18183c087df0f045d0896887d303e420642118a8e0f04108827b16c22d9c6f08c9512d20fac1f442118342118c64c8b9d12d20fbc1b4821106d5118e0d08e07009a2134748858513c90fce5d98f2316d2381c648827b109a25a43ad89e507e6118a2a3c30101f2151c5bb4a598562295e133821a88c70b7c5b48b011c0e09ec24684631099123e11d848e949b18ac36343e987d20aca517c01912d2326c5828d731ca6241c1c683fb0ad6162c5598a7e9453162c49182b320c625a2150c2a5054e0a8478e821b16a22efa4fec23b0f6209f20becf55178a08b47df8243098614f4586807901f205f24f2c2150406084c0cf82b1213a29045b9434d833e0d324d6cbd5135a312a4eecaaf0d9a18bc31687a1001e21a446d80e093b717f4348870d0c561b2a4ebcf050325275605f8b9b047228546648bd51306312a4e1c5431a4e378c519904514623ad44bd8d4715d62bbc66581b5142a142c13d49c19d6a3c724c0cf3f0d9525164538d46927b10cc0ca490b8f063bc245bc433033516de0a3824489570cbc19589b686b322dc221835915a21b7c37586f1094302946ce8f9d02162cfa23cc4a1069d0d6645b844309da11e42db80a511e608c459c8753095607ec004805f00ae0d64375819318da073408d435989da02941188b390ea612ac0fd8057001a002445b843712160d6409781928b6f1b942db48d191a20e34336490b87b221622dbc8b71c4e110a23cc4ed08ae16dc2ef847908ee3e8a479c4ed014a08ca2dbc45708b222dc21585b711e6029437284ed10b2215c412879501de1c32479c4ed046611fc6da48b789da22dc48588f3116e13b449e83d10bb524f647988b708ae13b455c84590b6e3a240cc48f3814a23cc27688b712173c042f284771bf522de45b8ad1036613b448580a50dbe3e4c656490b916e23ce3728ad0918f01741c248b79e023da427685e50a1e373c7d685b6911b06f40dd85a31079222e4c78bc51945217e3378c131e2d1e166f487ec8e6f14c417f85c51ef20d9a0d6c28104fa091c6a58b59035a2f52397cbf507262b9a38bca1d071e335471d43f185fe0fc2389c32b096e34947fb43f1898640cc653836e87df0cac19683f107ca0fbc7768ebf16022eca0c1c183155a372a0c1c9bb0305118e0d082031f7e3f74157422f88c608ba37ac6e90bd61c341198231038207a46bc825508b91ba62f5824d0c1d10fe21f85e285f31bd417c42e185c22faa371c8d512b918d644d83828c4f226431f46219b0e1d8c16581b915f1183e644870c8bef2afc71445f590c625722f5c1eb04610a461ec829086e737fc1b9841a8b4306ec0de859f20ce20f22c4c7810f1e09e22a9c96113f10cc60b686b70662003a2a3cd690791150643089a91b6513fe1cf84c797522182248cdb521aa2ce2171cdb521c62ce438689bf15b90b5616a803905c6122e4cf84878dae101e414885685c71bdc0d942d585c60b542748425080e38ac7248ebb070d101e2128fee85c70b6c0d942d583661094274810f05aa2ecc5b486f705c6176c2f18523157e0b6c1e882330462067437a86d70dde11142b3828108b61eac2c18707201231b21e8c47704650b8e27484251ed20b6c17142e19a4e0a0216ac42509d20b542ed852307920bf417042d5884a0b54203855285c70e1c23d823285ab0b542a183c905fa109427482e18dea02b41c342d585aa0b6e37a80ac85ab3da40dd84e90465050e099814311c5043e08782e105b60f4401c82d505c63f2437a842c85c70b8408782e30dea273a1e8c2e105c60b5424341ef87a2267c11981bb037a06e40f78dcf1f6d121e4cf846188162162222c42509d233b47b486e304d110760038d3b1806351c3138977134e1cdc4f2410f85c60b6c16a810f0dae081e10382051ebe02f220cc0bd040b18ac32f410f85c20b54171810f0fc21bbc0d9410f821e1c1c17182d5090d043e16d8b3d05c60b8416a8419021e1b5c3778204821f0f642fe810e88330b8c16a848707b31f441ec410f821e3d5c42986a50c4219d21ecc7dd0e190f463e88dc8873318bc05e435f9dbe) (q (ReplayFast.packedGroup 6 0x2b1413c8325167203e41d38cf080471eac09e86590bfe1a1432f80a700ca00647cc883515261ccc250906705be1fdc4898a410046213462f8c531c1a37d410f84cf072d008e52084a120ce074441a813d0cb217fc342858b0032197c05386331e0a32ac03285e70e763e64549874b0e661c2c16f87f7122643c4104839719c633ac6938de30452170c24884a503a2074c3d580b705be1fbc0118995158a20ac69d8325167208ec678827b09fa0e9c29e8fbe894b1eac3f58a2b195a25d41d440238fde008a248c0b70032124445a8ee51a221fac011c995158a0c9459c8cf1074e03e40114491992a12264b48018872f074c2c590a1072e29a21ffc95d110e162c32f80a700ca2a4c16f891316e62dc46f08b011482174c6298ce9109a428453490f1094a085c0e98397936e3bc46548a0d142230bc269818c842b128409e8913162a238c3fb8f9920ce1ccc41a874b0cb2179c32f8065014e32ac3198f050bfe1a1400c895d110e0d5c1b087ab0b1602dc54982df042a428453484910912074c195839718be2134726814b07fe0ac45b98a4106ce0db400e88b51a2108560ce87ab106a419c09e86590bfe1a142c5865f195602dc00c86331e0a3e64549874b0e66128416f87f719d633a471b82291c0e213487882150406170c15882b5046a052c256823b1b0512b63f58cad051a0ea42a889a087ff1e4428583fe89231eac2c5801915260b7c8508a690922317c42690f1136e3bc46548a0314221fac0d08cf88923162c00c8a9314d2428416f8e3707e63bc4501879114221fac15881a103190d863d5858b00322a4c16f8767109a317c6298c571c1a0e5c6fa8a7d06c222fc26789ed0e42087a1b0d0a10f563c246598361043e2f5c257902e86c3068c0d487eb207e36ca1abc13d162a238c32c85ff0d0a006441a895d110e419c2c5865f195602dc05386331e0a01942f3873b1f322a4c3a5873309420b7c3fb891307e605f43b38305860a12442e18357169631541b044918ece2fb45f885d31c0e0d8610f871b10990d5e3b3836109c233c41ab81cb074e242456285491b960a544ba81a30f7a1c8a1b0c767167227e4562897512a23ec448487bb0e46153c0d18294860b1d9c25784c9167227e4562897512a23ec448487bb0a9e213414a8fb918a905f658a813d0d0a162c05b80191526128416f891302fa29a46718ceb19ce378c5828c9512d20e5c18284af0992130c1b08b3913f212b41fb8ac512ea2f144708a2c872f2c1471b81d306560ac41fb823509e10c1600c813d12261a1458a8a930b1629a46738c9512d222d4675820d1c6e33a4671895d110e02dc25082df092208b45e28c0518222bac3118669009a234c1218389072e03847df8235060a42fc159449180322a4c2c5891314d233ac11482df0b8638dc7068ce31bc63c8c6938ce9095a33c427e8490895b2ce44fc8ac512ea1ebc5154491816e0b7c00c845903960c941d389090a920a545d887b109210e9e22d84371c920e9c6c644918b16241c2a48295047615bc3c982b10296080c7aa858904f603e429e8e9082fb00644ae88870b162a4c16f8913094a05f45ca8b9d1eee12446f08e051bea2d446498bed214225a42e188b51dca2b1459c8cf109fa12b44db8ef11952283461744ad8b160b7c0e98e6f0562085c0a5879107ff360c6d5417d8b1600640be81d306560d9c1b688b51dca241c18083ff029639320bec019095a117c0e5817d1dca134e45a830682fb12b42288019120e0bfc8768367116a0cb41ff81a502fa28346178bf5195232744db898b2142338c5708b0f01f2134a0bec2ff08a23bc45e290a11946338c4c58b0f02fa134e2918294895b00648778907095a283c508822d178a2bac45a84d2895b43b47df8e3b116a2f145068aea894b12bc26484c3096e2ce48778ac489230b7c5ca8b9d1bea2d4470390a11fee242c42643ff8032344469d8af110ba22d438284d31406241a1f9c58b15260b7c87888bf099e25a44f28c9b191e324c706820d1bea29f410f836f14d227b400e872110ea344209ecb15027a2c34365862f0c563c1435286010bfe07de2fe89dd0e1904f65868af90942006456e8b170fee1e544ed86610cb2029c315862d0d661f543e9870d153e1c9c13281f705d63f6410883f315b604f21f9caf915ba2c5c3fb8b0d0f2a276c2508661014e006432c862b0fa62a7c359862d04ca07dc3ea82eb1fb208443d585430a8e1c34393870f195602dc0478065195a10ac491825d0eb60ea44d18b6312c2129427d8483046a0eac50190ef045a130c17f81a1048609ec19686dd16c90eae5188df714c50ea64fc85d91b9509761758a9f109a315462f8c591bc6383464a8a331da240cc4b488b51152368a108c7ab09423c54267884d147a316464a8b75195907de5868b170f2a276c2508af90cc2029c00c86590c5a2b7435982650c561c3439387290e1e1f4c54f87d5195602dc0478dd500ca1fdc3d582df03ee403c108825d07520eac434886b10fe0fcc78a88bf099e213451e8c5f0856166c1068e1b06520db21f9c3890f56150c16f854707e60ffc22e84ad090212442b28ab8895b117c16f854300322a7c3d584af09c228f42e2875b17d62fa46f18de1146628c44c68c9d166229140e8823b14160ac42ba8ae687ff006454f87ab090626fc2d384ad095e) (ReplayFast.packedGroup 6 0xb4408d87e1032e100c428895d14dd12b62bc849088cf0db41b7832f08ce007451344a592b212862be849187aa170a1ffc01905ba0b4c08d87e1032e2144215895d133d0fe626484cf19890eae62688188163008c00c86f101610e9e0cb842b12ba267c150c69710a102c605886b910a61a5c058cf0500ca244c011801903b21eac1d380b11a5a230412e8d410fbe1f840cb873305422f6c1d583f91a360ffc201906b12d211a66fc855a87ff0064223826487f323044898ad712b229bc83583f385ae0f547f043ab804600644608437085633144cf854315ee2dd47958aec81630974058430580322a9454f8a930306264477f40b1874e3c140ec87ab00ca244c01180190fb235043ef87e11f321ccc47187510542065c42b83f3016210dc4cf843d085633142a18af70656083a058cf05032e0064174853b075602c4213884507aa0c121f9c019117a230455b86e3084d0eae00c809907530f5462143a79e0a07644898023003204cc0b28e1f02b6059c0c78011012e026463188d504ca21a44ae886b12021bc43f082d3074e2a0c54c90e0874f150c00c896919362c141148f1d188615ac4cf8bb719890e5e027805511c50d8600c8aa1154e26440c143058a6e17047be856b05a10abe12e870b1a821c242c142a195062f6a137c42707010976677802283b31a9446a813d90fa21a2011c023027a18bc78281d90d86064a0ecc0230c5e3c14316862b0c2a2c5409e89130942006403280a71956195c05b86a50f5635043ea87d311aa09941758a9f0a8621a4435887b0a8e07643b381a30422097413784af0986133c25b89f91b6a268c55c880906c22814500884d1f7e36cc62b8d3b10c222a4199889484df0bac489821f1696174c6938c5704f621341508806842313246218d89043d076625080230c5a18bc7828b150cae099431586a50faa1f4c2a18d4105d61eac05380190a8e04f446a886910d62a7c65580b700ca244c137821104ba13246218beb17da2fbc6f185d3192a28c451989690f1222fc424821d2066076464e898c84bb008c3178f05162a195c316813d11aa21a443d80a7003218ac3528d410fa62a7c25087d505d6019435f86c3122632b4215895d04b9084613784a1004618b43178f05162a195c132862b0d4a1f543e985431a820bac3d580a70032151c09e88d510d221ec4358a9f195602dc03286bf0d86244c108895d055e28c45198305072e09762ce825d05a222fc2678f15039e25a410e8e0d19350e5e00c8a9f099228f43b9875b16862f1439b8ca313190c163818b43140e083c12e84c918861cdc5f6898d1eee32741b688a917e9083e45f84cf041e25a2157ccdd19b208a464a8969117e310c12ecab90b3a372c5b182d0842309bc011862f1e0a2c5432b862d027a2354434887b10d6029c00c82650c561a943ea87d30a86350454f84a105d61eac655806512262564108825d0eb60c1450183ab1346372c4fc8adb055d0c1605b8357178a28c41d58cdd134608a46e589f90ae20abe2e78cf10bb223aa137c4a1004618b43178f05162a195c132862b0d4a1f543e985431a820bac3d580a70032151c09e88d510d221ec4358a9f195602dc0328615122609bc18282af12b209743ad836114060d5a1b0ca31075633744d182291b9627e42ad85d919590d5e5e28ca3045a2e945028a011dca22a41cf896919223c8c6f183c1146611a44c642af90d221ac4ae82ae860b244c403880310121ff41168bc504863334196814b009a2efc66d83fd07f228c42bf8279919e2852137ca9f117e133c78a89691922326c64c8de31c1a381c5188b9f0f122132011c26f1c3e2f0c011426f9baa34c2011c023014e197435081928047008c782808f1f81085671b82b082fb3d541e44023962a238c011870d105e419c09e87950d4a17fc342858b042a00647cc8a930f42128416f87f71226197c0328cab01c20e240be86ff03aa09bc2678005082e3834675426f827a2c5435285ff0d0a006446a895d112e221c2c586011526128416f891304de12bc2648b3904f22b143e1884d04ba317c7068e370432099c158426f827a2c5435285ff0d0a180425082df122608745a58b4f1692174c7918f751bc22fb462b83f70562170c426832b04f21f0c136826f15fa241a13cccad051e25441d4417d8cbe32ac05b8065027a2c5447180230e1a1e5435285ff0d0a006441788d512ba225c44390670b1618042f382151f322a4c25082df0fee244c1f9830502f9085658a88e300461c3441787a10f2a419c7cc87f7027a128400c90f10ece1d6c32c873b0cbe179c2ff8065011e32ac3428f0501c2236c4ae889702f9008e09e88d5004508264548f0a80472c54471883520ce04f432c85ff0d0a162c3198f050cbe32ac05380650bce1cec00c8f9915261d2c39984a105be1fdc489895d110e0d5c3d58361042a0ffc01182b1046a03841c4820921e2133c7194209846a04f4342801912ba221c7cc8a930942419c16f87f71226082410b84af09922ce44fc8ac512a231ac25642098b162d3c5a48f751bea0fdc8508a6906561e4477840238f5620d4833813d0cb217fc342858b0cbe32ac05b8019014e18cc782873b1f322a4c3a5873309420b7c3fb891303a607440118b6719ce2fbc62c90a114d221348788209136e3bc42e18ca914061e4400387eb132a)))) (q (q (ReplayFast.packedGroup 6 0x2b5c6f189c513f100de35280370705096e862885300322a547be8beb1bc614dc16b857b12461eac3e687df04b615940808a31117a27fc27246238eea414226cc019117a2a542198427124618f223ec671103a1b32182c02b00961b343678f29001d07d64598944816322841c0404b8056056c735402b80460064378802300320c1401588c1117a02c444c889717b611f44fc84d909de012c6a0884f0eaa188c0b2816103e9188e0118019060a00ac46080b111321b2447185030d32064a025c02300320c1401588c10162012c43188670c4511f65ed804b00460064182802b118202c4431886708fa188e42986c51212211223ec02300320c1401588bd13e2012c46080b11132226c43187d9109e268423e8bf30c6a063c36485028a9f11f44d044e589b213942da852084bb047449e404b80460064182802b117a33d2015c0b11132254c4ab888712260064025802b04ba188c2a787ab1a821f7c3f087330a8625a46488c9b1bc608a47be83591d6a10522a7c6b901622264025825d0c4600ac4ab886310ce244c00c88591212153c0d88295037206f470f8b3f1f32199235cc0b112ae2264025825d0c4600ac43188671226006408d854f921225a42a78cb68c47059472a86b91c96238a234c6f10045020621e8c9e8057012c1a4804b0c66047405889571132254c489825d0d7211a40c9815b0d7a00ac16b86228057047435c87e100560204352446981622264025811d04ba1ae43198953122600640c785cb0cea1b247cc87d90d4a241c1eb872d12d211a414a46b982ca39546eb86658d92172a319c4370691012e0118019009618cc378811b0162218c43380190fc209d44848555086e09bc14a819b004e387a319c04b023602c444c895312ae244c01180190af6199426686f112d2326c11486b90b860b740b28c691caa18ca35cc04b0032008c058895712a615ec33286f10fc2133411485c305ba39544288ad7120d1996025802300321994378811b0fc2214c35c86c51f321a940cb872d0d8500ae3f0811b0ce2330c3528e1f005600d40cd86c387ae0a52332c0b110c6219c00c825d121215c2319c1970d92111c281457195863f0a080c5390ae1012e058895312ae244c00c804b0c66040231ec0190c670ba42bd85370ae30f542e0410180960974058895312ae244c0118571198a040400c854312d232446478c931e4637d453e90470b9e150c6f190590b161dd40029045045a2f1460889e10cd2144482845cf8a8608e41c590a68ae3097402580b11132254c4ab8913004600640b28e550d92238c66286630eea173c2a189691922324c6f1851114fa41648228665099e140c2b845cf8fbe0abe55f88508097047402582d305d20594137404b84ba02c44a989571226008c00c804b0eea241c2e78cc480970474058895312ae244c00c82af04de173c4834047808e18a439e874314d5011e025804707f90abe058895312ae244c1578623920e00642e7c3d50b4d0abe058895712a605942c586bd1c3e04cc157811d04ba244c00c8437120e066c64f802b0e261a943d58d4112d233141fc87331936324c57b8e3714fa14bc2b78bac8b4f15ec75742af823a02c444d802300ca020c2198381032a0c6c70f426f886e065a058c02300321bc4058826f18d205941578e550326042c85580b104de05940c98f051caa07c4082455189da08c2137c02300321bc413743a787fa0fec197906c84df02c413783a70ae2008c00c8551117a0c1448985a70336064c21b842b02661af40ec87ab1a821f7c39985431d62267c7b745a7816209bc00c81171c3e066421586e3209515d6180856c8ae310f40cd8f051e1e04722a8c26f04ba3312137c25d04dd153e7c28c9a8a930b5c29b857d0b822fbc64a84f1918225a2268c7691a3e1c641ffc721050109be1ff801904de1b8c26844e194d22f24252c23b0f0609f2137c3a705ae0ffc18280b11226008c00c853b094a038c782811d0076156c5f58bef17e2349c7918c95079225a417e88c10c9e191c269834304dd134e45388b307920f14823863b1a8e34ec00e830b05021c5c09f881503c226c43a344ad82ce10840ca44a587fe0c140588913004600642ad8bef192a25a446086e31aad0ffe77f80230032346c45e83a7120200644ac830512260f541b043a78162046c3f081930d7a07621b0c57905ae366a182c019060a061c54a83611dfd061e5418019198a2a6454687df1a8502c600c80b1009e015412e83a7030e0ffc4148a95151a33121ffca83003238844348361198a214454c87de86c3006454a8360874f097472a84d2830f02c4046804f04ba022c1fc80230032230402a8913030e38841ff83a7095a244c25244a195e621821d3c0b1009e09740c380551c420e5c00c869b074d061e27084f10162023412e808b07f2008c00c88c100ca244c35c8f9910521c3c3ec81d901c6047408d82d307e212846628969041e324464d8c8f1926349c7918e0d041a37d453e8ff7082e0dbc4f589ed0606224c0c389f70a863bdc527418781c6263c64e872f030d128616984a089c302c4046825d00460064460808b12261dd427086b91f321f640ec811b05a62f6c6628ac307aa18f2270c0b104ba1382278c0b104ba1fdc270c4e1072d1286250801889c31a5c42944d3816201540278e2104ba014415780191c8a) (q (ReplayFast.packedGroup 6 0x1dd4267808300322a6446087ab1a821a5c12d86150c6e19545ed8265209a267c2a18ed0830f008c00c8037118225a40c381671246412a0c3ccc50056065c5ba8829133e0a8436640e9996e1f7c0fa8037004606d404184c9067e061c00c88c1120e14dc07480f9077a171465f8bed0ba63ddc1b7836d05fe0c0c2348775043e087468f81a300923412234c907006e008c0da80830032230426485370fbe0cfc0fa85c517da3ddc1b7830305fe0db45f48de1030e0ef464d896911de2404434888701f203a4561848510a2350c3fb89230afa245475f8d47008a2c940aa41f580322a0c54a8d42836b01bc01b801903ea387c0b381b507e3111c48341f5806e33d42658019154e07d43ef833f030e01bc01188c10056064c711885300ca172c045857d1f32208c05b867511fe1c3c365890717d22fb45f7863f01f237847bb8a7d192a221c1b7836d18ea25a418189151a8e2f1469d80450add0cfe16b8e22830f061c29b8906830f241c01b801900de008c46081870266387c0b384d90022111c0da84c9010616ec5f58be917da3c8c7028f7718ca0f141b683e51e3906d604b819a830f00dc00c87df00de008c460818719ea064c0fa8aa70996388c42980650a9217147cc891b122a2fac5f6870f1a4e3ddc53e8c651cd240f463a8d4706022bbc5e281b5047609da0c3c02b006e006401184c901060cfc5538775030e310c72a8bed00963664493433f806e008c04184c900321f7c4608ac3090a350c42888ef12022a542be87f707d23194734886918860bfc4438beb17d22fb45f78f231bc23ddc64a83c51d7e0db44b488cd018601147504187810613244608aa70eea310c1f8821117d62fb40d1819f1a4e3c8c2e98f7714fa0ed420b821d1fee0db468f89eb03a22374445898f112609f464e878117122cc43978b07028e0cfa065c4c91542310c5f58bed17de3c8c7bb8c95078a0db44b4838906520f94761406f823a01bc29b803700323c1401d81171c3e042c0718023118200ac06582d7030e346c5ed8a950afa2b0c6cd810117d62fa448d89151a4e3c8c6f083b5078a0f246a383011a7608dc33b80c31a3204fc1bdc7410565061e037802b1e0a045c70f810b01960b5c08e8537006e006401d80e30046230455384cb0b8a2fac5f48bed1a4e3c8c6f08df51eee29f426883b5030e07d42be8c750a92248c48d89151a8e21845a28bc515e6203c11d84a50562299c24a81e321ca020c1b641f5905207d20c3c06f0056045c70f818710522ba20c3c01915ae2f6a037c02b022e387c0858f05030e331482580cb00de11a4477837a88d310ac2c58019124600dc08e8f050076038c2a18b751922323c7918de31bea411c31d83c9208a00142ba437b8056240460b886880df00ac78281171c3e066402a8bbc806f00dc21e806f098202047878f0480df00dc08d8080806f006423480371052431401b88290096140c0ee84c100de0dea260c11d0866327a1bdc02b02ca032c4eb41dd82ce109c0cc406f806e20a4025850306f607d400c84e51b362fb453e85d317d238146f08beb1bc63c8c26985371a362a9c01190471232247c2b481331c3e0044037863503ba12d426086390c7a0e2c71d8db315d6333c323c9771d6a28b43c18a148c7b366c5f48e051bc22fac7918537154e0f141fa8049056a34643c5826d138518e617d904f07e9077648f89191b362fac7918537208e2fb453e8aa71ad6077475046359bc641143ae88530f5628c44e1848f0f120aca0eec91f12322a9c29b8d9b17d6378c8228bed14fa2fa46f08f23117a34744f58d6b12f621845758b87062a0f041c58e3b1bd20774476823b1a3101be5538775099a35ac78b8d3b00de173e0e8821c8ad320a401581930d9a1a6442944e5806e20a40258503005613640c981991e0a109c2bc80ca89b305942bc816689a7006441481f50a6e0dec68d8aa7004622f401589690202324464d856b1bc608a42e284af099a214c0fa87ab1a8228c411889ff0ea62a021bdc02b05ae3f6471186991bad07d655887df10a100de015802300322a5401b80e3022e3c14085811d0236387c01d8f0f0a6e109c491857b01960b5c7be8beb17d22fbc6938f231bea32540fa86cf0fee3e64534870f094a0ebc5ed8ac30202191c1bd41f5806e046c08e8019152a3c1478784270056042c08b8e1f01963df45f78c9517d237d45f58f231a4e0b5c2bd892308fa14dc01d80e30046185431c870d0e1e07d43fb8a69094a2f6c1bd8ac3075f0a7c5e4437b952a3df45f58f231a4e2fc416b857b124614dc080864f09a507d601b8f050c720412065cfeb1caa017c49340378196064c01b81648197327c219802b004600640c78d2d0a0602341bd867500961b2c7cc88230fb218fc352886710c62274396872b12122f6c4fc81b109b23c1a01bcc9f084e15ec00c892308662a540158193167e04cc00880cb04b61b040fa803706520ff47028be910a63df43f041f582b6327c213843311b60eba065c1330046198c35d8853084e15ec00c892308662a543d58d410fbe1f847e887330ad20b5c5f58be90202032c6f185cf0a22381445988a7146628c466a81f507fa3b9469d8987066a38ea12dceb918e61b1a01bc19302b62cfc64f8427003210cc54a80230d6e1b0412d80370f5635043ef87e11fa21d3c2b48bdb17d6) (ReplayFast.packedGroup 6 0x3a636f80e888e320bc699445780ae11c4150843b077700847f18018816715e40a882b480af015c118823301661bcc3948d5a816708cc0ce823108e20d6402b82a11a6e115c0598ab718ce346c42b8729103e1fca059c53b15420b5c2ad8beb17de349c64a80b301c60eec08e40b3833602cc21044579182307428680350e5a017c3a881cd08ae07ea238c23103ce15140df82330462079c2a2847103ce151436d8dd688e31fe401a8c1c88d32adc86e437b838608ca0dfc43b033505fe0df8d8681770a0413d80bb048d015e02b81b90465015e08c8193067e108421d81191c3e0dec36f8e1f0b9208c402b817f01aa0a4c1fcc6d50fc10dee1eb833f8232066a182cacb1a7d0a8618282a10212003c2778d2d0866231c11843059a5a22da150c4ef1a5a10cc83b425b9226248480b8ec283bf2b1467b40e58fae03920e2ca1d1ad214aa074c6eb004503962a68a48814301b40a581d1065a2bd2037c547076a17e2025c53d008b068414040378b0a12dc0e98496805736cc71d87050b12199c05040238032008c378801b80361f84015882910a500ae00d87e10236012c7cc8e550056002c0e2860b030d00ae022804b1f32006c3f0811b006e008c59f802b0c863f0c0de80e48057006c08d8b3f00ca387c0228275009639542be8f990ae21f8401580230b9601bc16e905301d1061e07486a481cb06c414a404580361f84711801b023600ac0228e1f00961b0435d825a8097006c862404580361f8408d802b0326011402586cd0d9e03a402a8027001d011600d811b0326065c015847d0fc200dc01180190fee3e6402285cb07f201bc33980e9038a071c0078bdb00a62a1c46081870526039413085190836248c2c589691936323c64982291bea29f45348a011406188c56881b585ba170a0c3c3d70bae40642b084470a1e106a074c295051e144c072406f8d961a9402a860b001d01164118f990036046c0c981970fc200dc0158023003200343218675037a1b2c35282950c7e21f41de83d6803700ac011801900de03a40c381b50036065c0c98bdb0b96022c33a804b0d9620a472a8823109e156c31f8bef10ce218c64a890903be108200dc02b036a006c3ec8f990c61006e011818705d200dc2648083003203a4550853b18862fb42e9837b11823ddc1b6836f17de32545f48de117d6349c1508e23067e15f453083051dee15bc00d80b9008a15b2182c0e90032061c55082e90a7600dc6218bef192a008c460833f14c2388c264808317da174c1bd8a7d1eee2fa46fa8beb1bc60a8401581b508fa01bc311830486f71dac0d1821e860b00645508023006e2304530857d010613241b6832906de00ac5e283050fee0dec535849311263bc21bdc4c906da0ca41b78aa11246246c6a38307060621d42108a2d1d9a3b0c87783a1090616c2182c023003200dc4608a61010600ac02586cd0d9e19cc30489691246246c2388d470e1a21ac183830310ea0c1421084ad145a009c76190ef0e620e842418998867f388c01b80230106061c2648019118203a455082e90a76310c5f68f7706da0dbc5f78c9514fa302c2e98beb1bc6349c150802b036a0f7430a8969067e0dec3ba8fe913da195482485fa86f720a455b8850867f224411d87b7146228cc7ca827b141611ac43a8c4b201a321c49c42a18e66350471181870e66350419f81b501d214ec00c8aa100de00dc015802305420dec80e81930842172c0458675108e1a9431f887d077b219c484437b8992020c621875f03aa3742150c1870e663504074801906c22fbc64a81df803203a40c38aa1004600dc4608853016620a20dac0e9030e14ec00c8aa1004600dc460813302ca387c0b384d906c200445f58be917de3c8c6f18de11c0a32540da84891246247c150870300e209b411c823703be2bc46678fbc84db0b5c1bd8d1883bf08e411b826d15e234ec43083b5077901c6038832d03be186c58143bd999a2e9c50a834b145a26147df42a18032059c01b8023118203a40c38aa10a7604cc0b282d706c22fac5f48bef192a122448f8923036a37846f182a10f6e1f2409f83ab199a351c8758a15145a25dc68d42a18032059c01b8023118203a40c38aa102ca387c26c836117d62fbc64a8489123e248c0da8bed0ba6378c00882a1046e08ec11c82d70a7628cc518848f13aa1dac26490de8543059c00c8037004623040748187154214ec099816509b20b5c1b08beb17d22fbc64a8489124637846f182b3173628cc51887210f120eaa0dac91912d1061e074806f0056008c00c81b50c66061c0c985cb011619d402586cb104618fc0fac86710c624220c3ccc501d201bc00c8a99030e32446f181b50c66150c8228bdb133e41646478df519362c1479180370266059470f8167002241542c5904707fa00141968d38836b33140118775006e133c04180e900322a6403788c1030e324464d8c931e46378c1068a7d06de0db47f489eb0926224c0da826f032e150c180842b208e2bf41968f551a762bc484e83b914123c5c60a88d314621e0433441b5998a00dc267802301060064460806f01d22a640c38c9b041a0db43ba8c9314fa27ac4498493134641bc7ea89ed181638346488de3005604cc0b28e1f02ce0b4c4f2801111ba06d40fa88291b5907d620b8019124628a43fb880f145e2e7a0dac011198a))) (q (q (ReplayFast.packedGroup 6 0xa442c784fd087a10dc2ec842b117e150c4b48c911936323c6498d271e46378c106905904b2019405285cb15da40f412a8db309f61c140e785ec84b3150c82382310466064c0e781e7033a038c78281391efe1f2c6a5827e844b10040e084390066163c11284fb04aa172c24b822a844b00cc2c78259044a178a12cc1c10802209c72a844310b21b546a04223880226cc0e0c40110ae163c01982cf04b2116412a85cb0dea1764813403385221004099822304aa096428e8513057e0ae401981630b9205942e581c11f3e08ac2a8870d0a9213a401687331b5e24942908857157e17646c68a8d0a86048c3334521933e215a091c7ab10a500ce200822304b20ae415f8255046a0a442c785211506273c4cf8ad1157e07cc2fb803309d203cc2a188bf0dde25a46488d271e46378c7bf83c920b2411418088530f56350413f87331b8900ce290858f0522088c12a8259057e0ae420085f70bb2273c289851d0dde1bdc11580330dae0a62019c1230066363237bc2bf013a1bdc0148d8c8bef3e7c37b82308a43088c20082bf10ad088e2008521044610e416181c0844714840ab8223080217dc1e388570bae3fb22fbc4010baa215a290c4010bee10e442b858f080217dc21c8e0303d614822fbc4010e0e148424ec4010d79088e20082230872395416186d70383055c2e485cb038208aa111c40110a6088c2c78e0303d6100424e88570a431b8c4e7449d880207ac6a0858f02ae05942e5849d1d161b544e7449d90ae176411942238b1e380c0f582910802088c2ed85df0bee2a0c4e7899f15a21c8c6a087290e1a1e6429083890e5610dc5ba854301fe1272395c4010dc51c8e2008852852310042c7845b16be092c38d8e51059e07ac1ec82910526088c1e3471b8872209c38d47178e2e172402b82cf03d610e438dc1bd05211c5e0898ff28e272cc458847098a7e17345da8a328dff40341b646fb82ea252c5a946ed83d61f5437646f781222cf46bc86f1815e013c1684125824a0e7a21fc9cf087d0dee1bd870c8c1f17ac30786e910421bb47018e7d0b291bb60f481e716be421a373c4e90462079c0f482330bd61b5c72a8e2303921ca42a4900507060e1c316835508491b8e37786d71a82388a36ec8bf1ee51b6e21c87db10b11b4e5218dca8a9b14ac13e828104761fd229ecf9910a107964a9803912ad00f610d821f007a079225ec1eb03d2079c3eb854d1d2a28921edc32f115a0db21cdc2f71885080629e84bd0b8a08047bf42e185c2135417480750a7a006407f839b17d63c8c7bf80a708823d1a1afc42f1be22524402894a85c31b9403a853d003203fc1ed82d305c20d7c2218441097e171417f8f2086bf03c41af43db99a60b8600c87cb034201d429e80ff09aa12fc17482e10b8901d603a86d307b603c47a443db887623e45c983da8da701d4368cb271e911b1621d8eac80eb04c436b82f900e91b0e38a8a328d7b1b5c762437f86fe0e1c2548eea86af2a1c1ab43af951a0eba35dcc230df51ae661086fa8d6f306c37d4669983e1bea078c01b01e104c637b9002825b04b4005813087c30f84433895e8b6b2444432890c8b6716cc22d85b48ccf22fc75840cb8a72032a332ca85213d1076542841c86770cec00c464f81463f5a20aca85082918f65428f4082032a840804639950a414231ac2d31d7d0cc602d83308c63126471745c78b8e20a2311c8b11915186e6ed8018860b11041824071829601c216cc2d913f90df62a1837c81df1c1c077461781ee40b21a3c6ed068d182e5438ed08bf72a1c53045ed9022185a09cc587027116863b790f08b1b0b945104589924623da2c2ca891d3115d617585ec8ae314e476a456d82ea16821e3c09d078d15a600490f48a97109c7c3418195360602200c0e90801030654f80c08a9300cc2c6401b85f2006a074c6f701d114660eb8860817b14d470e4035806a029415080f1017913b6489892509cb0e8c6ff44d385ca3a02260c32904b7248c12d42a1806a094e00d80a4849f2b0c67b41ed95062aac42c8c2510ad006e37286e70db6006a078c6d10031015e2e484fa806b00d400c80bd0da600d405e843b00ae139c56586f3037e337c0948857023204542a2879501e207b438640bd88760a847a4812900422b2a01ac05709da03a42608aa1049e136405e825317de325401a896912460fe655b8406806b093c01182a10dce134c32f862f0c5615146eb8193219a00d470f425389da14ec55084af0b7a0d842bd8ab71d8902f6074824f004604646eb81931c3e05840dc80bd04561d44373873a849f015c26080e911fa0fe436a811d18ce214c26c819309a2152c14a82930372092c12782531086003c36d900689a3319c276857b154212bc29d85bd17d2378436d84e51e4a43ca1fcc0e909a20fe2192cd8d10fe0c92268c4d909a2015c27684c10a762a8407484af0af616f45f48de10daa1f6436d811d0326139627384ed21e60b5c40b8fdf0166073488044d181d2134226cc421203a35ec0cc44d18daa346a260c0e91586215c07484d1098203a40e08f990daa33d2269c8c10cc1130602b80e909a6136426081bc89b3015c26980e91586139c0e68b9889a703a4268cd37045507b638381ed039a08aa260cac309ce073424bc72910b1124e17285790b85122650a845795d6332a02bc05708ae) (ReplayFast.packedGroup 6 0x13c04482530331022602780171c3e056c7f6802d011217842c8828b1d160a5e074899e8517005c2ea828981d2101a044c04f1832387a042ca33146225ec4bb8aeb1c7608e428282b2806717a462840178066002c0278359003603a405282970516008c31980170856256c0cc4017804622fc0528a990b16248c4b48c911936323c791820d160a37d404481930c2e173473882910296051c00b83f707860cac7aa40179e46173405283e3002e001c17d8b13010a2bb200bcf2306020dac1b483c9002e12bc2a18c5104660a2430e4291953222fc491896919362c1464883fb07fa39bc095832d201a0bec2f88c508113248c45f81331c3e0fec1fe812b1cda00441c6832d0112001c58980848517013c00d80a5052e00cc00583590daa0a2c0d78290852f013c274843d1f4d0a460278437023a066a0d7c8bf12422a644b48c911936323c6498dbb1bea29f40d7428b809e10ac81441af960a205c2c58151029e428481f800514d23c341fd8e6f134a280c72c838d035e1ac47518ae3083a17cc62841af871a3d544688d4f181e11545ea853f098a06bc2364285917e284c6648c4918962f544be85f31905055615882b5046e055213fc39d04d32ea4667403384d200cc07487e684d3002c0d980e90fbe1b5465b425981d206ca111c0e9157d088602781ef81d2110a027c131009d07061b283c882ff027432e412b871e24641fd411f9e46349c14083c9033a0bf424040ef827604d469d40af8cea1a9204bc847001e05cc4c040939d9a035c209404f85f2002c02782d5014613a40568445007207ba027c04f0915015e42b88251b15013e36b800b05f206cc027820701262cf437787e1024219d4306404f85f2002c01c81b30dde015c59e867502da013c471807b97863e62027c00b00720be40d9804f15a22a0c55f86ef00ae2cf40b68675016e024c0328777117e18ac31686571a821a94429858301a21afc03d901110f6267426f80ee80f7150c00580a30072043c0ce81c31ed2106c1948353090601ec2fd89691236025c5958b9703120dac09d830120e1025e6938f2304ee3dfc1da82391c6901ee051810f1922326c6938f23166609dc7bf83c9031208e418089cb1c75015e32f862b0c5e350486685830e5a1982027c00b03661bbc3bc40338366002a012ce1912b9002e2008025001604ac02b80330bc201ec38581eb0bd6209c7cf804f167a1bbc36b82990c561b22027c0af0b4a013c855407b825610043718056804b088c02b400b80ae04ac01985e1001616540dd8e7f0dde1bb2005c0330bc2070404b812b00ae05fc0f581e903ce1bb4110845d16be09a42ef8259004a002c1248f0704fe0a3439382c301a242bc1bb84490b4a0c8c432886306a6106c53686a700f5009604b8057004a003c5128029023d09fe124828d019a0b3a12cc70d049a3ed4146883d019a00920bfc0330bc2070473f81bd021a100421c410d9cfe0b4470183c7009e0a141438a24812f015c01985e10aaa025c2ed843108020704086817f1cfe3e7c0de84390de20b320bfc1eb03ce05fa08fc727215d0436086811f078e0a5c0f3828309f5025e2aa85950376025c0f382bb08e9088e20082f9044508967b18ef88257100409541c1846608c40dd81e908b904ae02b89cf0d79015e01985e100ae04ac0e08443159a178a0e0c057025600cc2f0801b014a23cc11881e908ba11dc2ef840115a104ae02b812b058a100463f412b8b2a00cc2f0809708ee04ac00d80a5046104ae02b8443159a2bea04bc0330bc239fa02bc40100ae04a40e0812b00ae096401985e10bb6025c1484057812e0a2c0e0805702562a6401985e1087a10dc2158225133e175c5ba89231922326c6478c931a4e3c8c6f18b051bea0ae43e580ff0a86411c50e90451efe0f2482c830104fe04e42c38e6f1d1e010c69c427f9a962cd413f42b98dd21c5a112c4370066178404b85eb0256177c15c86e907b208945af42b9806617842ef81c105230f442b3417f87b2289204bc0a500360a2a02bc12b006617842008ab502fe025c2e58191031e0a4402b82d101ba10e43ec8e7f0e5a1a92148c28b08022ad421e88bf03822a64011842b124a10dc4b48c9b041a05fc0328aed207a02946478df51922378c0e781eb0dda35042a19045020a3d5c82c87f70bda40fc5e6417f880204ac01985e10bd63504307815d032608c4161885282bb042c78281e702ba3402095c401006617842ca817f025617ac1bd81991042174442b412b8b320a2c2ce892303822a6403280a51a5a04ac2788c911936324c6f1820d15da0ae42e8843705de21641ec82911a810ae6145812b1a5a01942cc859d1246070454c80a509e2326c1068aed1922378c64980330bc216540bf8ab502523d44148c3950f96150c72f89a5065e186444a417f82ae172c0bf428b851610042ca80330bc2273c22185e508ee39fc16288568517110c01985e10bc610044e74259806617842ed826905163774112c1e91c5a015a0e0c401038104ae45f88bd01590096012812a82ff0b040bf85c883832afc36d8abf0381088e05686e683830bbc4cd4033806612740e04033806607ac20089cf0dc60702019c401038200cc2c782d10dae39520e0c4010382395411289cf04461b5455a42238802070472a882d044a273c4908ad11506088c21c870f0066)) (q (ReplayFast.packedGroup 6 0x1dcc1ac877100d60c9419f804d0ece0bdc1aa862f1d2a0b841a887bf0a72038c2f3835308820e6c5f58d271e4635646f1827d07921a3c51983030f1e03844c643598ee61dc40358325067e013419083550c5e003c066860706b204c4220819886b31dc43038131014d0d561a8865f0cb202747ff887d10d227cc46c86ca86a30c841e9865f013a35bc474894312e23b3c365433f95062a8c54b8aab07a635bc47a89bb11e23e2a126c0a70cc1075e259908a81c30934651404d864a01ac17b87710ee604c40748849009a2b041a883d31b4a0c8470f865f0cb2075c05385c317d237d407089931322184a070cac11b6a372c2dc89a3093e1174237804f13fe299c5398f38809f196452488f50e4a3e2a026c1310ee21dcc07483211c3e2124425833f064a01ac17b87670a7203840538cab0992181c1cd80b717d62fa45f68bf11e46378c6f08a33146225d46da8dcb0b72268c24f845d08be11cc237804d0cb20d440eb804f01fe0a541468d7f0e4a1e6c38643539be221f44f9435181d204c42178e9c83af15e42bd8f30809b268c4ff80a7099232ac29c86150c5618b44b08d7d1be210bc026856b0af222ea026c0fd016e013c07f828d046a0924158804d03a620ac5059024809f03f47bb8e7120760f2431d804f193a32941ae8ae703ae2c7207ec0fd1e890386035853902621dc43b980e90642387c424884b064a0bdc3b386610cbe065430a862f0c5618b4220842f001e181c1cd8351016e2fac5f48bf11e46378c6f08a33146225d46da8dcb0b72127c22e896108be35f443e88690cfa236c79780e1184e013411a82b103a640945058e7101fa20aa19fc77100ca04c40748321167d0c96074801884a318b4315862f0faa076435285ff0bfa1804434870d001e235c12889dd0d821ea2191c02300323bfc0018684859b196439d8bc30532419c34988e285770a6483388e285231a5432c4259801a055c0fe40e594361f5c07288391ba503964f789bd01c902ae70786710ce62d54011862b0c5a18bc32b87d50e1a21a4055887b1d5501be454887880d703a442a404f85860dbc15d836c806f04dc01781b3001607bc169802301fe1f2c2a1803700d62a640278c911a4e3c8c6ac8de31dee14ac33b83c5208a0df406488cf0d1e0e7c0378bff174d01ae01b81b301d210ac0178ad100d6215a027c167085600bc45f8a9912d2244c65681991956023c06980d10d963b0c6ff862d201500de09b802f03de150c00582d300461f2c0d9854701fe071401b8baf17663c8c6b38f7716d2324466c867701d2013c26788bf15323ad437c896900da3a12027c0ff15a2215c0278828806f06cc0748137005e06cc0f78543208e002c16980230f96151c01b8d3b029603fc2e681c50516162c1488ad1009e215a01bc1b303de00bc09b8023001609642a180ff07920c0c31d8d4705a61f2c0e285cd1f7e333478b803715062a1c203403791520b4c07f87cb038a150c4b48c911936349c6f180371dee0df44d78a1484eb03f40768d3a849b1d9c3ad8bc4842720ec73c41ef9eca110c0f780e915a23f0a0f7c023026e3d94221842b005e002c26788bf03de3f0c13a8a83133e248c5ba8c911936323c649820d160a37d453e824d0b160c8c16681331cda0ff41fd8e6f05220cb41c68f55207a41bc4bd853f042611b2166c58b12460b32191c58b124622fc0328cab06de0db457686dd016e0c0c1968f551e3a40fc1528580859b064c1028e9507b218bc30e865d0606179c311424d9eca3f0c2e8802302ca395449b88fb1cf20934007862f11bd07be0f78f64805f10f4053802f05990c76254889f06a900be18e802f01010c7600480a7087a32b40ee803107da18b432e4223814e0c741c34137886e0452027c04f0dd63e6441183130e4e1c9432c8dcb026e082a027c2230f96150c02786eb15a1013e541852d0fee248c45f8ad5156625a472a83cb009d01ae6568167033232ac068806b0b26104424d85e280d732b40b3819919560344069808f00d63b0c3c686ca80d71afc34280e900d63e6208accad0316045465582cd9c3e066215cc62f03f106be45488b510c1035e08d819a802f09640d9801701ae10dc19181af124a01940a8800b067e326c647820d160a37d416688bf115222d415c8d130626205c2c58a871cde0f641d390a10e6632bc4db40d781ae0c8e1918016835f005c0d7832381e2029a0d7c32301af005c0788cab1baa3e0c08380d501ae0c9436a87e105de0c4c14981af0ab10c962aa8325051a11ec6c643238646326c19fc6d50fc20bbc1898a8d16e90c8e00b8437087a24940328151041a2c140788cab016e1b5416a800b0fc20bbc2c58e6f02560ff41978861116a43b4267831395a22162177c99f21cd0b3616a82c3059a12dc6d942d58afe3512166c36f06da0c0c180832b1e3a15fc6d942c38986258a15fc1cb051909a62758ad10bc9005e00b8437067d005e00b826885770c0c806426981e209a415f819b08860aec55f899f0daa06ba160c1131fbe064a15fcad101e20aee42c885706260f6215ccc6707b2209463f4269887a066c00bc11b0daa06ca005c00b002e06ca027c58b214229a44fb89a5135228044bc8aeb0e1238ea00bc017009e03a44cf86d521cd0886134839e809f005c02782210517267c2034089942a19bc6098ccc809f) (ReplayFast.packedGroup 6 0x4360f485a9046239fc156810c891b20b444643238b3205bc0ba88fb059e2b5441d430789ae138c22e42db9232247c43042bb898e0e720aec1931e0a05740f3845908b613cc11842ad837a0d020dac4c90369092e55b8ff083ef2b0c24240c3944a0a4c045824b11fa08c205cc0c301720f120f2c73914d505e6875909505a9050e3518012817f028c16b853b060e346c15d855a8027350439987d90fbe1f843d580190d2e0d5c29d8aa102f20bb415680a3069602fc2ad8beb17de079400940bf9a821f843ef87d906961a7434b87ab05da0064550853b0e66346c18380130b8a3b5425782db04621d4417c865c8027028c3998beb17de349c7918de3143e11b477b827d050228cc11b80bf03ee004c13281890dae18dc0a1430781460bb429d84cd0b8a0aee5f58bef03cb349c50f81e50276019c0c442ad8032350434b82ad02f107ce489892103e61b32156c01b0dae05d48484253954214ec2668e7517d62fbc6f18c95146641648228977045a1054148832282f300643ef83570fc214ec34e8d410fb21eac01182ad0872058c2a5819302f20c1c174825282f3058c01185ab05a207ac15d864302f10ab615683570fc21f7c6a087330f560b5c0118019154214ec2a58d1b117e3b545f58be917de378c6f08c9512d241145188917123a123c35786ab091a0212156c3570fc2008c00c87df1a821ccc3d582d70a76152c1568421032e066c00d8ebc86af0d5c21583ef832e066c0ac8cab07c7006c00c43578d2e1f646a080190696006c36b862b015e1b1a1a5c6d71f310c8e4528968863f349c7918de304fa0f14518879107c50c1e550873312420bd46cd8c4303d6367a17acbeb17de349c6f18c950c1628c4519905912d228140d788a9116a2b7c772872101750aee0788caa855b2484550857d102e156c5f48df514d2280c5028beb1bc6182c6f08d270536040433b8a33117e06bc45488b506ae2bac39089871c760a0424a80f9056a0534578429b9542156c2be8817124219fc5f441f7878a28c451988cf0e4230dc1cf41e584fa0a0477b9040815f02bc0ec86b516a9076601186a503b217f4300889903ca0aea057c69d01d2025e7d58d408007025c00183230d0a23544ae88990599025e43285ff015e0f9a001c02303ee2cf404b867500061a9432b82cc83ef008c70781f70cc2367400185fd063e3e7204bc09f167a025c33a86570d4907de707865f0cc23674315833103ed0a4648a891b15d5099e5aa802300321c1c36586c71f3220d483382f5000205cc423873b001d080e14886ca83ff26ec4de863e830720d4417870d1506002c5548993030629cc6e541839506002c5558aa9105e20d43868993030635f47208a78830729d46e5403f8af229f4605848b15e2302469d8b85007e1c0c2b7823b05660ab43fb87fd101a1e243bf81cf03a6407c2dd8beb17de349c50f827b04fa12040d081ff0406008c104836f01fe10c43148317156221bc43a86551a3e266c3158d80807f15e453e848b1a7600fc15982ad0fee07540e9882b1b06407c2dd8beb17de349c50f827b09021eac3e487bd0f8e1c6438880231a3e205c5568850807f15e42458d3b04ce16ec5f48bef1c0a325401f8f171e3a25a45558aa1154e2a5414d86d5120d00fe2bc82670b762fbc50f848117d238145f58f230472122c69d8ba7060e0d2c195835b11ba068401f8b0b07920fbc4ba898512fe03fc54a818286970da4181851684cf15e42e9848b1a762e9c5c28caf0a6e14cc133901f0c6a0cac0e9834b1196086c58e8e0510b61cd45f4822d0b861db454a89b489170cb4036836c890301f40518188860f0db4183832b1c7500fe26485790b762fb411c823700da34ec5788ba70696145c46e835b16162624382882b007e0ad223dc2b3055a075440c44759562266a14bcd410c9a2932144c92512460a24491829688db14bc224c23904f90fd65688ae4866b2b4424242a7887a178a14dcaad19ed00fe00d873505361d041538473047208dc4098803054a205439f87f70e660fd4194844917da174c19a803f095e132426680a7156e09344288db504160e0c440854f1b1500fe10e821b002600fc46e4335865612cc19a821d0436004c389808687eb11cc399847508da0fd47028be90893366c224447589662c6c5f48b4914ae16ea239c533034212fc10d8d890b7511b601187030e6636cc6678279086211266c584459562350a218c53b0f962a846df8d9a883b03fc3e58d271e46378c140827d07920df451987910e4219e46d08c2a88232b1c6c844019b1621621f1c507018e352a1e9c7cb05da0a02182cd2d06090f464dd83d1104a207c478870c87a326ec6998a351b950f2e07c8200872b29a44478a6681630c847ce400980120c6c05883ec86f7029c213824d1b3a06542ff8f050686098a1bbc11b03250dae560842f1df50d662178f82809b01341aac0e9164d0d4e49283fa84bb029c5e7825c86a3247448b8aea809b04c402640e188a615dc5098a64811f3bfc5568ce0809b1dc4047804d0ee2038407482e18c0e0aa2070c5450866029c6ab865f032a18b46468e1e809b03a4026408f811e3d32026c13106b21dc43b9806b05ee0c9419f804d06aa18bc1a887bf0a72038c74a82e10cc209340c8839b1be22fac4f98d7d1a4e378c4358585050228cc0708fa485c3))))) (q (q (q (ReplayFast.packedGroup 6 0x80e46c86a483ef0d0c1a2864083c722142f783ec838f0af41154169886e13120a1c0df02d23b0a09fc3e31e6902be00c83e3015d04361f18a5c81f30f8c33986751a5e359206bcdb10b81025e26d810c8007000c04b40a987c618b44a98c708007035c1928d4100060f8c63f874b0e922b443ec87df0cb22ce46e585ff1f210126053865e8007035c3d580030032248c2bd80f9004602a40a88817027e35043f087df0e660b5c29d829b0ab62fac5f48d271bc63784702860b01660524875835307fa12540248893136e32a46588327000e2d141ce8b7703c504fe07c81c7004502a607c8019152a000c2bd80d70f56248c1928d410fc21f7c05487330a760ba42e082f507c6029c879825881f31b5c001803901ae0c946a083e30c560b3206bc325062603e4011813f102e000c0a8858b0032248c54a80d705ba07dc0a181b517d237847028df5186202cc16a814f06a60ff48508e8d018e1e440ea832f095606346548b57000e0f2c122414383ee035c09f832501f2008c00183e3014e197c30a82030236050a101c2dd00322a5440b81510b16248c7be8be91bc238146dd8df5016615bc1a983fd0d6242840e981d111a2224c7a7414387c609342ff80a70cbe008c00c8d1310a6064c3a4805b028507de09f80d705ba006454a800301f2008c40b81510b16248c0fb81b517d237847028df5186202cc1a983fd21423a3428380c703aa12ac4678ca9064e0e720fbc0f9029b04741f180a7116d035e1f1832501f2008c001801919ea0a84052814d088e066c0cc80d709a20f1a0a6c3e310a6029400c82a119ea008c277824d200a08c42ff874900be050e1de8640827f0f8c19280f90046000c00c892310b207dc054833515060b1c429857b0fee208421c870f0bfa0934223811d0d4a236413283d70d06221c06e829305d2169c5f48bef1bea325481f8e8d14d625a450088b5035e3b944d887450e7211cc6d940f98dae0c9400180391c4502ae2f7811080070c9400182ef0156000c1f183250626350432d835681570c941f1800300161b5c07c8d410c5602ac13340f989c603e4001800b027e0c941fa8f1120f6141209fc3e3064a000c64b8ad10dae14f42fe86a50d662d5207cc32500062b44275842502862ce46638935192d000e0018097864a346a001c32519ea000c04b811b04a1025e001813f040614e400c80231242025c40b8a950afa0f8c16b855b02022fac5f48f231bc637846dd8df520b229a45008a0500de06bc6098ba902920e7c0a683c50782185435480f905fe18d4286414d975219b41cf86b1078a053487e4251800604fc10185390032008c4908097102e2a542be83e3098e0b740da810117d62fa44548f231bc237d45348a6b14022814501806f035e09045d48251195602dc122839f05620f0417f818c84a30f8c1bb420387c6029c1bd413f8006006404b82a10196080c29d8019152a15f40118921102e06d45f48df514d228145008a6b17de32545f685d317d6378c26483e304a2019465580b717621ce44b48889116a01bc772813f0d850946210811d07c631e2101c421023a0f8c7b680d681970f8c12e40038dae0f8c192841f09c6006404b810f152a15f429c85c117d62fbc7918de3143e114400180e307920ed417f83010196048410188a906ca06240778ca31a8e28043058a2d0f922632101c10f0afa2a5429c85c117d63c8c1e48301076a2fbc64a8a1f17d2378469381010bf6246c4308d4701de06240348af1046e19dc136813e81970f8c3178173040602ae34285ff0cb1000e00c84e308a2113404b810f0afa2a5429c85c117de287c5f48df517d6378c79183e3064a004c00180af00fa02ac051848120b20f141da8133026a214c065896708f902ae1f180ab07c6094486086a488a3006404b810f0afa2a5427185390b822fbc50f8be91bea37845f58de31e46349c1f1832509e2028c82c83c9078a13a4228810110e21414697809d016e19d423e88531c22350223ec7f71f3229a4535870f140228144d68ba3073d114604b832509e2028c1f1810f0032244c48a891b0a0a01940568d2f013a062405b847d02761fdc2898ba3073e114411c82b104ee067c38f451398920c3c625450587c61a8433044e9864a004c27444f187c617bc3f0812109d30f8c19d8661211e1a92271c6d70671137e21583e31f063af406b437b979e0dea26bcebd0335131e08d83e3014a0dde5e78192838f1b7c00c409787c6006404b8325066a131c0fb8469058e2a844908427084214e405481c705d2310c0fa87ab1a821ccc17a41f587c600644298439104e17f40fa8f8e84b30f8c0c986610bfa1a7c85941c787c60b1c21081630fc2046c1bb90b3195609246168293038e15842cf845b04b102a61f180a50151131e36b809681530f8c33085fd0152039e69080e6898b0f8c163409787c605d41928e5508fa1a142ff80971c4511f61f1847d0d9a1b3c3398e0f0cea18ac316862f0c1235043868869001e265c7554339864a0f8c19c44c387c600640f986cf059e0b44339862b0c5e1d5c0fc84a70b11089e3188226897f057c0cc44b78522328225ac11b0a9512ce01187e10526066c0cb80d51f9d12a6387822c8443233c110448f887a123a164d05f05921c1224ec2fb0781125e25a85730b79123e71287e5011a3c12156c0c716b9) (q (ReplayFast.packedGroup 6 0x49418780be826b008c09d80170002002c17380f3000600645468543013e244c48d86cb1bfe18542b5813516c22d9c5b48de11bea359c66d83c502e20f220acc0170046000400582e701e60c9472a8003003220a45468543013e3e6438782a10fee0f8c0c48b2b165239ec7918de11bea32640ac88a511622f0c35f8dff0ad63da415a82b3075e117c0ea8239122a19920acc023002e03cc2a180190002002c173818916563c8c1e48e7b19322cb453e8003151a027c4b485fb122608bc6ff856b02b1061e1928187015505c62898ba3073e08e450282b121b6345c5334135804604d400b800100160b9c079800300322a342a1809f02e2067c13b8239053a072c5a58b4f1e46325458481b08397085c10c89e10ec22f120d8c3c507920c3c27f4171804604d409d80170002002c17380f3000600645468543013e02fc327882b1ace1d844d383c517c2028c10a4159802e150c0018019151a008c079800100160b9c0c48b2b165239ec7918de11bea32641e48635056a0acc4b4830f03aa08e448d8664824f00040058017033e150c01180f305ce000c5bb82770f920a8c152829d13ee33ac706821713c60862054c0030032008c0928969114a005c2a180f3015203bc5c28d471402049c5b38b691ace336c1e48145945a25ec18a4127804603bc5c280170002002c17380f30a86027c0018127062a0f246b38cd9208a02fa093c023002e000400582e7000625ec0d08a2d04ee0a0466882a3054a1f241d940a9802e008c000800b05ce03cc2a1809f000606245958b2d143e378c822882b15fe090c054822c824b005c011800100160b9c0798543013e000c6488c9b191e32546938de3166637d48228189017e067c13b82a3054a27da05fc0230276005c000800b05ce000c327882b01531d8440a89a717c5028e11c82370249027e77b8d5320b101ee054807b02e605c2000c023002e000409381451e2206c483d80010006132c00c8023117e2a9c00b82ed02b20c9405f88290afa23fc5f68f77036201941b68329028a113429b8bef192a2fac79183e30146027c6a4825b12d106c619280bf030f0f8c3d18f98828b049c05f832507c63e64088862f1785049e1f18325017e3e644118d41028a056205fc001002e008c0ac80a300320bb40018aa707c60c9405587ab1a821f7c399862b0a763b5405f865f17de019459e8a1f031204cc36440cd8046005c1f186cd013a03346ce812680030f8c19280030032000441488231f32350442c8ad7024323bc48083cf10d1000600080f907c60c940558d410d3e18ac0bf8e1081570c9442940a987c602aa000c1590032008c00b82ed00062a9c1f1832502e6061c0d887ab1a821f7c00987330c56000422580bf18e2048405480ad03c506c60ac8173030e03e400b802305da0f8c192801903b21a9463886cd0c560cc419d800108e905ce1928823054235040b9418782b20064011801700062a9c1f1832502e21eac6a087df0e6618ac05f900482e303e41f181d90d4a043432b8c7082b30f8c19281590236350434c862b2122027432f416b922625a206ac3251caa0f8c06a4159864a395400c8023002e0bb400183e300f622fc265811b1a821f7c315853b0cbe3b540328beb17da3c8c7bb801304122bb40ac80f315f9056619283e31a8218ac34b869d04ca386436341218ce62534363411b864a388a03dc0f9064a39541f1825902d60a646978d9c802f005c08d86d700f502562e98f77042e0db416187fe80f7005c1f181210c5e0c9403d83e3002e0484317865f0d360e5a00bc3250fc202540e5826709be005c7e38169030e2afa04ac3250fc221640b883250fc20f8c00c828f012a209440f8ab10e1a17f4101890910c6171a04ac28f064a099c0fa80950006006456b8159088e06c42594159839607d41928267012a1f840ac82dd01690a3e1928267039605c43f083e3000600644838ad7104a207c38685fd04061a943418d0f01ba3e0c1eb829284cf1b5c0e541f5839605c419287e107c6000c00c8fc7105a10e44108ad70bfa080c35281b117561a0a0e5c171064a1f841f18e551f320516150813f84ce17f43598658816b00640018aa7117e15f449083d511fd025619283e3028a02d417781f50236048401c80950dae072c09f41f5816a0c94177814503ea0a3c36b84b4851f00e400b41f5816a0c9417781450fc2008c01c8172816b0f8c0b880b50236048404a86d703970f8c1928f990c5e31b205ac1710fee02d40a282dd0006006455383250fc20f8c0fa857916322fa46f082a1186208d436b80a705820a4c14784770f46072a150c325004600e441441f5864a1f8425a86d702e703e4133413f87c602543178173027e238a0c3c32503e905160c3848f0dae05120c3c145064a3f1c001801902e220b421c8ad7030e1b5c08d418787c617f41928fc70fc219840d88bab1a5d05c619290c4828b0c9486340d58c5e05c447140b5864a1f841f180030032002c42c80ad016a2b5c0c3811b032623bc0d8829301aa0f9a05ac14507c60c943f08853104a207c386807f037a02d463641878dae05141f183250fc2214c15b8823073105161f18325028905661f180a50236064c0ac89650c0206e40c3426d85be0b94005426787c602bc35285fd0c0217fc80b86cb13ba0eb212cc0af0d9909463398d550d99) (ReplayFast.packedGroup 6 0x164637826280270c940098a3b0006021c00c88bf00222a9c0008925002e0fcc19283e3010a1f6403d8017015e0ba405280e6815f005c29d8003010e006445f8011154e000449280ae810b005c0018019010e22fc0088aa7000224941f98084810f0c9404380131475021e0438019002e00441b08be91bc202fc5f78c951b7638145f58de3000224940a882d70a76000c553857901ae0f8c03d80a7016a0404095838d053e41144528aeb0cbe1854188822d10261ac205fc01705ae0044000823b101a30c205ac07b0299021e1f1807b014e0c940428d410cb62d1a042c325002620b44294013802200640018aa70002249400b857b00260214043881705ae05447f08be91bc238146fa856f029243ac0a78353000a3a3468388cf050a027613f8a12810f0214009807b002200641f884c4810b000c00984cb003222fc008857b154e000449280170a76008e1ea85bc802700442bd801900062a9c0008925002e0c9400987df0046021429b85bd17d22fbc6f08e051bea325414f8087102e0b5c0a8856f05aa3a34683812b08ae284a043c07b00260c943ef83e3014e3d0a042c013120d008e1f1807b014e0c9400184af099a08c442981cf0fee05347a1800300322a9c0088001002e0b5c0598e131ef9004e1f1807b014e00442bd801900062a9c0008925002e0c9429d8ad7002616f45f58be91bc637846fa80230f561f643058653102e0b5c0a8829b1a0e26a404240238032000c56b832510b1004e1928003095e133442c885704621d346a04011864a00441778011064a28ec0018019154e01ec00080170a76008c16b8087117e3b545f58be917de349c7918de31bc2325405a904512d21abc35589170026038c78283b507920f1401d83510602032c0518b3b185609da009c0b5003201ec00083e3064a004c04e896502be18046ea82030d4a242468788630e16146a04ec019010e005c01182d70a76000c76a8bef192a2a9c45f80b512d2244c00086ab0d5e2fb47bb8be91bc22fac79184cb00f6004405f83e9013a032c1e0836907120ca420d40cb8002005c00c82ff060618d41a88272817f0f8c5fe40b580f6108408e83ee813b15ac6c2845f0c69021e03d801107c6029c04389550bfe1982043c087003201ec213801700460b5c29d8003154e02740718f0502be0d0c82b8ec3099a0e244b5409d80f6152a043c07b0195008e00b853b00060064553807b00220c942d5882d02c613141688427117e132c01182e918862fac5f68bef1e463ddc64a816b0006006403d84c5084e22fc21080110b56058c192882d05a20b3c1f180870326038c78283c500ba0e247a9408782c60194655836d01b60ca47a94023864a07ac082401187c601ec07c8017019a02fc1698001016a027403d802307c6029c2138011032a3c1408b83431202098a008c0170002033440b80bf05a615f404e800306122fa46f0814917da174c266807b07c604cc4b28d770ade0ad4008823910560744003876d1626021c5d840bf80f6000405f80cd864a008c3ef8001003224840018a8d002e05bc03d84c5084e108445f8537019a0ba41d440cd898a109c0b18325002e0f8c00180a52166214c0ae859f058a070c115402387c6027403d8023019a035407cc42b07de042c78280f3995612fa06ac01705a6000440b854300322484001857d099a0a6c08089a71162094c3e48e9e819b008c03d8001017f005c00582d7016a109c814402380f6005c04e8543000200644908003151a008c2628427085622fc17480af87aa3b5204ec001002e0f8c03d811d0842407426282d3013a02d412e409d884204741f184d704dd01ee36b8000804b26942a04023864a000c00c800b15ae1212000c325000202740118abf090a0a8405f4023803201ec00080170046002c173809d0512000c45f8325153202bc012899f090a05044828480815f00640018a9900f6000400b802300160274144807d117e03cc2a1820f12d20cac1978f02804b02740118039019a046c01280d5022202ba012c3e3013a0064339869100490336192809d004600e472a83e3052e046a04ec339064a02743ef8001157e01ec0058023002e0f8c05f881d019a3c4483d8d62819b027419287df07c602fc09f8f98817f0c943ef8001055d027619280bf1052256407c809d0d36033207cc3250002267c414801310a102fe000800b004601ec03e8003099e005c00c88bf05ce2a64770833901e6150c2068e69060602fc055809f045a272c14889051ee102fe00b83390a86008c079801900062a64000800b00f622fc1738325090a39541918235017e244c4b48c911a4e048c13e40bf864a39540ba825100320004001848506461d5c2cc800b004601ec03e84c308360ca410740ab882e2dec63b409d821a0f8c088809d1a1102a67918de3078a28b44bd82fa80f70f8c19280f900f63504411862b1c2231c405783e30d3e05fa03dc3e3064a02ac7cc812101f20f8c19280ab1f32000472a82a1084a1c3c001801910522a340b987f700f6061c0328d2f013a02dc0688159024a185435f8ec31bfe0ca42b580bf116204d44fb80a919c6349c093413592ce006205fc0170046000400582e701e6000c00c8a8d0a86027c09a8969192202fc78f41358032245409a4125864a3e641f18bc2817f32446938c95002e150c0018019151a))) (q (q (ReplayFast.packedGroup 6 0x179c06480be81bf133406f40ef9a5e33fa06fc0f70a7215f408785c117d63c8c1e2838907920bf45f78a1f17da174c5f48df51bc602dc0b68dff1d8638ac2d8845909fa13d41c380650312105c06f830b003a0c3c10f82170eda0aac0e98e9f21de38ec466839515d5037e0778b85174e0e7c42e8a01028901ee12c853901ee39540ba86cd0d9e20c4315862f026a003c43e887b0286037c6ff907d039219842b580b505da15941848375023e2faa039c6d700d20c84151813100ce00e414c8073095e13340568e231f3a08cc13c86610bd61c940e6812d0e1a116412b40738af600e412c853901ee16f45f58d271e4635646f183c900e602d4176800116ee0a0413e90591d6a01ea039c039056d01a615984cb0dae0964151853901ee04c40338321052e2fac5f68d271e4635646f18f77079203f41e28303055a043c03980b504fa19dc2958ed109fe028c456806906660db2039c06704b204c415180f70a721b5c26582b306420a5c5f58d271ab2378c5f685d31e460f14156857d07920c0c07e85cd17de287c5f48df5058a043c07b807d1ee2272c0778b3b00e60aac0e98e3b140a0e4c13242c580ce096409882a301ee14e436b84cb05660c8414b8beb1a4e35646f18bed1e460f14156857d021e0f2418180fd17de287c5f48df512963f0c7ce800d02da10640328189027603bc16286cb0d9e034c06e8f99109e4322162cb9100ca3bd431583d90e1a18740de9011119a25d46a388ad14bd0ab616280b505da09f482c8ed10a0e0ab214bc4cb0a7215c42de810f05da0bcc2b58e55052d0ace26586d704b20a8c29c80f70262019c01c857b056616f45f58d59058b0c8414c82b79caa214c0e487ab0c56424432c86630bce02fa151c6d7026239ca143c70b03f109e672a865f038f18ac0e441bb83a201ca0a0c1c70392214c0f585eb045606ec14384f30932380a039c217107e0872033c067026206cc4168dae80cf050407a825905da14ec0988abb05460adc033894904422fac2b88072844302d46938f231bc63bdc33b846d078a072c110827880cf14ec17680b501ea3a040e28beb17de349c7918de3143e0a0477b83c50792072c8228067057b09e47d08c2a856f04c455d86bc856714ec17680b501ea15c45f58bef1a4e3c8c6f18001143e09f407e81cb1ee23d843c88b5b0cf10a8e09882a2855f2aec49f42a5957610d44b94141826202a655d846080e710a46f8406781ee3c8c1e483c51bc6043c0a0863b1ce20e340c48f710812019c0398ccd170a191c18a844f12f602a4519878304f10a8e55d82a18dae0aa214dc00901550a5e14c82d11cf241a2147cac71f8d0a167438ecc84ff013410e4239994a1c144d389eb047227a212cc13104b109d63f1827284b309643f180d504e72b1c42c426f8a620bea0e3c4390e3606f40e342679172441a12cc13104b21b5c5588cf684bb068c12dc76d043d016e02d865e84b304c412c803901aa104212cc13101aa096436b894b02ea395412d42598dae035412e8a9105da0964563857d11fe2fbc50f8be91bea2fac79180f5129624fc29b8d6f110e18b432f83c9078a03f40328303031204cc077825b1a8e1fdc46688cf14d109961ca8d4684bb2b1c0d9842d0b323a2c523885884b304c406a82590dae35f44148d6f11d218b432f86c7015e19ec697425981aa2b1c12c80390dae0c8472a82991dd225b412dc5011add096606a8131085209465638efa847321b44c7422f914a22c46a342199bfe037c4738d2f001e42f44344215905233ec2ae80af0c56266a000c41d0001083e1e9800084130cfc0004203886200020fac2750001013e0278000806700cc00041e39fa6000207ec0fd000100ae0158000825b04b400041d98b6a00020e5c37d0001070e4b880008363409400041878c2e00020c0c347000105fe74e800082e73b2c00041719ffe00020b7cf8b000105ae777800082d31a04000415d8ac60002097c12f000105664e88000829b1fc4000413f8fe6000209ac90f000104ae0c08000824f237c00040f581ea000207bc0f700010496346800082431a2c000411d8f8e000208dc7c50001045e3dc800082231a1c000410d8d120002085c7b5000104163d9800081ff1eb400040ed81da0002075c0eb000103ee2f4800081f303ec00040e781fe000206dc95b0001036636a800081ab1bbc00040cd8f7e0002065c7c1000102fe3478000816b1f2c00040af9a1a0002055c61300010246405879114d1021e82d830680f7068433c8059862a2e045ac401995963b1200bc5bd081e18e2009ce550ec602443748620802339540ba82ce80072b2c49f4001864a004c5f380130016000400c8011124a005c19280031532016445f84cf05de01ec2a1896907d202166488c9b19263c8c6f1820d14fa411c8229059091631dc69c407b80260c9403d82ef0022006402c800b0006133c45f8a990002249400b8169023a10dc0cd815105a6019440b858b01563b8472d832b010a1eac514866704762f14810408580b20044009800b0006133c00c8001124a0f8c192807b023a10dc0cd806502d2054445f82ef0b16396c195832904de32ac06c801705a62a64055881707c21a9432b826512d228a44518c93047208ec4d18a7d1cc1016600080590dae053202cc01307c601ec053843d03360664782811700b6) (ReplayFast.packedGroup 6 0xe421042df807210f2046c0390119029601c80a4814f00e4053418f8072063a0c8c03903210b5601c8e94859b00e46c742c780721f92162c0391aad0ae601c8d2c856f00e428142b38072109a156c0390881064e01c8192832f00e40cb42ab807225920adc03902b50a8e01c842e84c300e421d425b8072110a129c0391495079601c842a82cf00e40b341638072058a0dfc0391859066e01c8e1682a700e40a941578072055a083c039020d066601c8dd4813300e404c419580720662094c0390329026e01c819a80b7006c079404192d222a445a8ee5102a0792013c039014a375a011c02302062b6401380390da1009e07480238072009c01180410d8a393c07881648083040c013802315ae3f1a011c039004e040c01182e900b610ec09440238072040c020857b0a76008c05a8027003610ec6728d970252019426588c30eea16fc07b8beb17da378c7bb83db0c79010601c8103004e108402082e90251010601c8041004e058c21080b5020614ec02d8ce51b2e065c04d84cb01c6151421c85bf00a2108c165405b820614ec00d80228083040c29d8023004e006c01c8163084233940cb809b0a8a10e40288d9e804700e401381030d8a03cc6cb857b1246132c45f8022804f00e4081802715b203a43684029899a013470540278072010421d825b004e03c41a440278072096c02d8041023206fc727843b0206094c2d980f100721dd416e84cd00ca062c70f8503004e00a427c8fe1118609845f68a390ba63ddc53e821d06da27ac0e78ea884a7096c02d80f104a5098601c81191b1a0a3414a87d104c1096e01c805b008204640df80651c9e04cc21d81030afa3d9405280f3014e32ac40b84cd05ba24cc7f080b709722fa45f68de11c0a37d42e98c31003e0fec74680911bd637bc12d405b8072010421d82a3069203c401c843b014a06fc0cc805b0a890a8e08182d70a7615f426685bf17d62fb41148de30ba629f4151827984f222ac3ba80b51d6a28cc31e841513a6074c40a864a84f31dd46f180b518ee09e472f42a38072040c020843b05320452150c039014e29ea14cc53b016a15f416b84cd0b7e2fac6f18eb517da29f45f48df5102e24b414c8c7708290a662be82d70a7613342df8be91bea205c4968de1029202d45f58de31d6a2fb42e98229146228045018bf518f6231405a8eb5146618f420a8ee313be074c7fb8be100f23ff2020c04102062b5c0aa425380720464210825882ab03647e140f3807210840794041803600e408182d7016a14ec56b857d0082029442c84d910ae248c1b087f70f2a080c5f58be9027e28045018de31bea1c3c75a8e9714d5010608182d7016a14ec2be84cd0b7e2fac5f48bed0452378c6f08df50ba63ad40aa88a500821054491800482ab040c29d80b50afa0b5c26685bf17da29f463b8252808300e405a860b20b23ad48228e971466229411789df082a2c9440a800503aa2f8420b89210082055214bc889214104263d282ca81e700e409b810901e6151213cc4bb178109960758d3a809300e402442598072059c0cb413780723f32081c1030072036400d813684af1d44313420f88b23cda0ebc5391516310a0c4c4e71f6505d67208aad1671050e0e986d88277351c4308bc51b661d7c7fb41318a7239a463285bd05fe2fac5f68f231eee18ec73886fe81ef2a440eb89a921962fb2070cabb1f8503560858bc48027021c00940679352050c070403985f200e2027ce411a6500e6033804f01aa00e40ba40f59afa11c203dc3211afa0a643664039807201ec551804f1506121a027c06701aa00e40278a9709a9013e07a807b009e00e45458a4681eb00e45418858809f00e403d8a8b1506013c51b8858809f00e403d8a8b01aa019c54180f50fb6362c07b874f009e26440b740f7807201ec545806715061b4a07ac03900f62a2c0338a8310a229244c9834a80fb2a2c569407b81aa01ea01cc07d01ee019c01c80d5159e0a8201cc07d01ea019c06a8131007204ea098c0d500fa03dc0338131000505d6098816d9e762ab41e88d6e811f2ab4414885113361f3c31589bd1bbe3bfc0478a17015d01f603e806702621b5c12741459a4602aa0a1ca650f1229aa09dc131026b2b2c7e3407d8dae01f406a813100ce04b65658fc2823f14e41e440ad815a0cdc13c407d80ce03540988acb090e1b5c06a8067026201f401c801880fb1b5c06a806702622b2c154811f00f614ec17680b500fa02c400c80b70ab62fac6938f231bc6083c23683c514663b441cf8721207630fc5d1407d8dae0354033813115960aa408f807b0a760bb405a807d0a8e310c5f58bef1a4e3c8c6ac8de3143e09f41e28189055a3b4409d80a2823f019c06a81310dae2b2c19085ef0552047c09684ef015a36d459c8883063a0e0a096c0d500ce1b5c0988acb023e1354154848705ce150c05a80390b4e2fac6938f231bc6083c13e8a3320b219e469e8f4b1f4904ae565811f88523e02033c25900ce2a740958a990365043e0b684e48087010c13f406781aa019a077ce552122072206fca01140619ba033c06700f706cc36b813100e739546d740698d9a0b2c47189cd0571019e033825902620a8c07b85390dae01a419080730852252c03d810f0afa17045f58d271e4635641e483c505fa03bc06f80ad066e198405a852b013e)) (q (ReplayFast.packedGroup 6 0xc02c85390046259c008844706860d2c0cb819505d2310c0b982f5019e034c39980688023010472a802310a6016400181af00de0d0c013833500621c94097813f019e034c0088403033501be00180e7116a22a429c82e9188608045f58d271e46378c18f827d078a182c22980c709fd0106011800300b215f40428923088e0254080804100dd025616b834880df008c02c8003010a111c491806f066a0294192819500620c9a042c05902ce0214092811b016a04147e18ad7008204ac2be80030a72008c26482dd036a10340808beb17d22fb448d8f231bc6174c2e683b505222cec650822d036e40ec0ea8a2d042e294412b4041816a046c092812b004622d4454896700b215f4001853905ba06d45f58be917da2fbc7918de31bea174c64a85cd07920a34020906106ca3fda042c059004602147e18ad7040e04ac0b3857d000614e401184c905ba06d40808beb17d22fb448d8f231bc63ddc5188a33140a294412b809505860dbc3908303096e263212bc4c90afa14e4032819301c617341e483b520c20d6c108c1d31635081e02c802312ce04ac037c8b5115215f40018539036a2fac5f48bef1e46378c6fa8c95146228cc305806f040e0eb400185390afa06d45f58de314622fb42e982dd1fee084405e9060840f01b41b281f5023d02162be80030a72039c2ad82d717d62fbc1018d271e4632545008a050cee0ed41e284ff11522c2202cc059003601ce0d9807280b3002c011800303de00dc073854300b201cc72a892318fe22fc2678969081a02120eec1650692111c2b680a5068a079c11541cd9caa05947e3834912de071c36741af9caa05941a48ef5039218ac3678127080639e20d2c8c314fa31d47ea8f77146228cc72f8a0114063b94771832b15da33f449786491129056e0c980bb9e9a0b52029c2a302ce252c05d8259020e0b5402980551d863d9c47386ca8257029410341038546252c12c81950d9a034c0b9405982ca16640f288fb032e065406781728047008c02c86e501d20ab41a4407584da202442689c718bd0166081801b014e0ea42f782d4804701d40b280230dca03a405382ad0329008e03a8165000639540ad807502560594011801b014e07740c980591d8a388c56b824d09de01240188725046617ac118862d039a11fc0f4855280b3000c07380b50a5a15ec1748f2d04062fac5018d271e46378c140827d16ee411c08f8a33017a091c43a805882573954017801b1b5d01d603a86e501d2029c19082ad01030c9c0ca4075816a000c073802300ea162c0c882d71efa027c5f58be91a4e3c8c6f18df5050218ec08f8a33017a1c8400e8875062a2df45c28b8317ea29145778ca1125e00147d28c2a80eb008c15981670322069403a812b01020ae40ca41a5803601d20c8c02f003606ca04cc1910572023415b8099049239e43b184a30b5e07e422c850f0e0e0afa0c6c165017602341a8415b855a0b1c0ca8173011a029c06780d31f360b2c12b88e282070ab405d808d056e0b540ad81968177026c0ca816105a902be159825903ba023416a408185ae15f426685bf17d62fb41148de30ba629f413c4075814e0772011c0030a72150c16f8081020e0b5415b81610329000e001835500ea008c00186e505c101d600183550046000c37282a0804703a4001c00300462b2c03a400381b2000a023c0a70135000e05d81190006011c0b28193003639540b28ef501de0d1c37081c90cfa18ac05785f502dd011e0818023006a02ec08c827b0992000c491857b05ba06d45f58be917de378c7028df5192a006c4b488a9116a0ea40328347016e06341468a01140a01bc0d78c071752011c1ce80a107ee34ec1ae900d034a2c3c10883ad8e2a0102146ca3114d21eac72b418d8006040c05d811904f6008c01a857b036a2fbc64a801b124625a41d48347016e0d240c78065116a22a45f685d317d237d470282dd0992148c29a8529031a28040d7900d17520e741fb418d94d229943fb818d10a6085c1ec819d1c22037414643a98cbe064c31586c1039109ee173818b056e026a05dc0031246040c2bd8023006a14ec05a82e91b36080c5f58be917de28045018a05003603646938de31c0a37d464a8a3312d221b400488a900de2bac1208c071942011c7d2827b050203e405d8399814208dc69d400985ce029c02485ef00120e0c19381288007008c02d8002807300e46854037807200da126c039049900be01c802e86d700e41b542c180720b02111c03904450e5601c851483df00e40f740c38072030a153c039054d045601c811486b300e41ac41e38072078a182c0390609077601c81dc872700e435d43838072151201ac03900690df601c86b886f700e435b4377807219a21afc03906bd0dd601c86c486af00e425e4353807212b2040c03901010d4601c901a869700e47c1434980723d921a3c03919550d1601c8d28868700e474d433f8072143219dc039165d0ce601c9104866f00e42d0433580723072199c0390ad10cc601c9014864f00e470f4325807232b2191c0391fb10c7601c9056831700e40c5431380720d22188c03920390c2e01c8ce4860f00e46cb4161807205820afc03902bd0be601c8dd682cb00e40b242f380721722177c0391b6d022e01c808a822700e408942ed8072172a08cc03902310b9e01c843285cb) (ReplayFast.packedGroup 6 0x46d98238805b039c025400385660e04001812880470acc00082510566036c00d8036802f29ac53488cf0a120092001c31b0555000600083550006005c011857b000224cc29c802d0f5600ec07880d9024a01bc5f58be91e4638146fa806b0b9a39c40a781b100821bca037c03b005a02d40018017004615ec29c85bd013e12bc2648447014a02141a5403b800203c401d40418f56005c011857b000224cc4d48dfd14d500ee01680b5020a046c00b80230af60004499800301b20444156808d0082011c01b806917d20b5409988171b7637d401d8a6b1d461ac2016c00101e200b2020c2ad15960102016c003002e008c2bd8001126614e406c8071013e2fac5f48bed1e46378c7028df51eee03f40358a311466053c5008a050146039c016809b00de06c2016c0e30af612c41958e6f07ee04cc01640a38002008c49980170af6000c0a7853900d603f469d85cd1a7a06c478e8d470d5a40da04fc003002e008c2bd8539000216f425784cb09922b2c05286f3067e08c4105885702d61d2402f864080e3000406c8017004615ec49980030a72029c1568041159602345f58be91bc637d45198eb512f2026c4fb8071102e038c163409b9cbe18f4408892c811b000c0008023055a010405380170af614e42de84af1cce00dc042c3c7013501c600080d9055a000c00b80230af624cc29c849713522fac5f48f231c0a37d41e48a6b05fa1ab4841406f930a3b1c09a402d8772064c032836680470004078800106aa01bc01182a3002201c40528311032a058c155815f005a00c4866822b0ea21972038c0b50006039c00b853900020ba40eb854704022fac1148d271e46378c13e8281023e0f1482c8a330a0e031c39083031da20e7c5d18c3f0c3e11545ea89ad207620440ed876117c101be00b80010566029c011806f002201c414c8acb1e8d01c605382b3062200dc3308031055501be1598163006d01661598311078e00da00bc00106aa000c01180170002096c02c4017802e000c011806f01e20002037c9cf04b6002c0d9801109aa16645db406b81da0e341e240698696055c17983470226026a00bc00106aa0b7c0008003002e008c02cc9cf008337c40b88c5a802f005c16f800b02c6166401189cf087e065471c84dd011a0adc12a81fc806f029c0ca402381b2000200bc00101b206ca008c1370696044c15540018006008c00880cd0dca03a400b8539006e0594000835900822fac7918de301fa28c45198a01140a01640ae8187068a17341e28d3d007618bc0f3838d03622bc4031848310c2221c1a740598006004406680170a72008c37280e9006e00040b283590af601045f58de3146628c479180fd17e2381c5f685d317d2381417b804d099221344008a5500863c747378985130643ba021c0fd0172014c036804280a73124591815280830e6c01381070161000601b8003002e14e40118011019a039c17880411e5a2fac5f88d271bc6000470385750b0a0134037884d16b220045ea4041806e000c00b85390046004407486e5019a0a8c1a1804d07362fc4703884d0c0e0d7a01bc003002e14e4011801101d21b94066826d101215f41ef85c1064e2fac5f48bf11a4e3c8c6f18de11c0e03f45188a33109a2804502804d0e2a05740c383c50b9a34f400c8345001a02c200cc677050209f459a87ed0082052c6f44017802203a437280cd0046000c005806b03de00dc12d84d5099e039c2a182eb02ca065c0ca806502e602dc06780d301a2424437d80690a5a1fdc4268c5518be349c7918de31c1a083413e85cd20b23ad410e83db1a96076c20a4011802e395409180110036000c02c853900460064029812d0af6021200cc0171caa0594008801b0006016429c8023020615ec0428018802f004400d800300b214e4011857d00e2049408880b5020a014c09684cb118616f40988beb0ca2144400b407180b215f4008801b000614e4011807100a604b4042c4cb0b7a2fac5f68de300660692038c0590afa004400d80030a72008c073855b05ae2fac5f68bef013e08046938f231bc6174c33b828104fa11b407e83c5079228cc3908ed1060601040428dc500e21fb2042c4c9010604ec457813080830e2415181671296028c27f8dff1d8600ec44390b680230164011800300220dec6b6804102ca39540e6810300de3b141a1802712de0c8484480d31f3901be2bd80b50006039c29c84c905d216f45f58d271e46378c13e90590cf10106008839306fa000c02c8539004615f402081250242046c05a8105045a014c096812b102a37040da8dc70449010602c857d00220ddc5fd837b181a000c29c80230082014c096812b099e06d45f58be91bc628c475a8a331402280c502897b12f240344d6821115cd010600185390046039c2ad82d717d6349c7918d591bc619dc14080fd0792072c51980df0e420c0c2fc80be8023010472a812300820594011800300b2004403789230af6111c080834305d20d2a037c011008239540b2802300b206bc0378e231d8a2b5c0428c9112d2244c0f986cf0f2e18ac38687250669021600180e70a72008c7918d591bc603f41e283b520b2072c5198a05019202fc38e85f9208640ea037c00301ce14e41748c4304022fac5f78d271e46378c18f8c9504fa0f141da860b08a625a4063891b09fd00460208e5502ca)))) (q (q (ReplayFast.packedGroup 6 0x27606c83488133000456980d9005e00042af87e302320a5404c81bd0b05026602a8923000a22fc011857d05ba0f540c24055800200bc3f18273003600bc00882a301b200bc00882a301e6008c0b3805505ba04aa02ac005117e00bc01184cb08ca2fb45f785d31eee32544b489151236056c03283470dba40f413380b70522218459d8af103760292017c001005e10440028055118600bc01184cb00020b5c04e8fe117d62fb41148d271e4629f404c80e70a6e028c05c80871266205c05d409d80aa000401780f1013902ee01182d7000a11945f48df517d63c8c693853701ce15f427040b9860634f407d8c3281471da408e83ff13d902761518ac71f010266017804680ab00040178ac71b2200040178ac700ce008c002857d05ae11945f58be91e4637847028df500aa039c29b80991266205c0a88d071db902660178001010f2b1c67b406f83a604e2033c2a31df50156000826105523bec499881702a2052453483fb0ade43ac467809c805f006c017405185ca058c72a818b04b20c2c1c1805500a20e5c0848126805f0004017806701b2029471182051b15019e00288bf0046132c000857d05ae170c5f58bed17de349c7918a7d192a019c07980e70a6e3dfc1da83c512d20a4448a891b194201bc085811d1a2a42b2037c0e70a5619dc27f4067800a008c26582d70afa170c5f78c95147d00be00288bf0046132c00082e9005e019c29b85c517de325406c896902ca395448986cf0c56362c429406780460ba400288bf099603cc491857b092100be01182e9000a22fc265800108ca2fac5f68bef1a4e3c8c53e8c9518ee036401780e70a6e3dfc1da89690522245465080670eda263c11689e7021614ac0124067800a008c174846517de325445f896901ce2fac7918537076a0a446508f7f09962fb453e8c771a4e000407b8d1f1a2a1532017c00500460ba42328bed1eee22fc265802f12460b940258065068e06641b683a30981012e1a98f4d070500be002802305d211945f78c951391008e011802f00022b247c4402f81d2008e0118001005e010655f8401104e36ba017c1b30047000455f80d919ed0016017800500021b9405d4005805e0014000802300822b1c07880c880832b1c06482ad058e029c6f8803718b60bcc0188404805f03640028001005e03a4669402f81d200140178165000239540208d8b1c45010615c81eb010e17aa017c0e9005200bc0208023000a39540c68099003605940ad4041804615ec49180050002039c29b82e906122fac5f48bef1a4e3c8c6fa8c95143a411c1e2829f12d20e3c452822f15d6090466580671c76068401682770216091a017c01b005d00a6173801b022900160008005055a012c5608029057213bc69f4029800200140258ac1019200a41aa87e30de500a602082dd00460004002804b158203240a888171266028c2c585371efa05e406b8be9071e37847028df500e202cc2b783fd1d1a42840e98a13112600a2025c04b01e2012c00282ad0002186c774404b80de0ae401180a3000a0ab4000804b03c6060405c404b800a0004025406f8082008c002800100de033c3728274819f1dd42c582dd030a2fb42e984cd055a412430d8ee90b160b740c28be91bea38146f08933102e0544059892d00e2026c1fe81d3209d03261568ee880df008c0518005000201bc05c80bb86aa012a05cc0a7055a2b1c7748df1058235bc47a889b04c501be02080230b160b740c28bf11c0e0014000806f158e202402680cb109901be05180410a6e039c00280230b160b740c28be91bea38146f08beb1e460ab40008ee91266205c0a880b31d1a24b4038809b07fa074c1e4806f061e050a051c005008f0004569400581d2006c053800501b202ec1d4401782320b9c02340058002001415c80e901b2006c80285ef0cc218ac6c590cd0e5a160a002c023124601040008005002e039c29b8f7d01d22fac5f48bef1586036400d8f231bea325402483c9078a25a43158871071e266c33587f7052d005e0118017102e002600d8008802f00040028017095e006c17380a704460e1c18d80e915860514330401780820b5c01189230b16170c5f48df52142008c07489a3000a000400d80168137051c1c84017814e0b9c561865f0cc2240c478829a800b0104011801b002e248c2c582d7030a2fbc64a829f17d237d40028beb1e46349c00080e70a6e25a41e288a5071e351c5758ccb00ce1534085811d1789005e00b881700460104491858b05ae06145f48e05014e0b9c04f832907fa04cc04d409f814e0b9c1c0831b064e026e024808d825202163178382802f008c02089230b160b5c0c28bef192a0a7c5f48df52142006c053801713b225a200bc0230082162c16b818517d237d449190a1135229a46f080711a0e0b9c0028bed0ba638145f58d27099a005c0378133028e04a41a680e304360a7413b406f87fa0fec19e88cf0941005e01180410b160b5c0c28be91bea248c85089a91bc201c45f685d31c0a1334293853300de005c6b88d74808301040d9407182962f42037c2d314b1010606c819080530cf45c68cc88047008c1aa8041056600040b3894b0052398c1b8859f050900a601480ae8097029c3bd4029804601040d9857d101209b40008ad30566252c78d80cb0a6e00a415c86e50ef5010607480228077) (q (ReplayFast.packedGroup 6 0x1f2020c02509aa0364011403d804a008c000803d152a2a2c1568f1b1ade22640788048807b00940008a8305be13ac13482a709aa2a1c1138556804b00045468a91150a06cc02040238002001c0128023152a2a2c0434025800e00045468a9100e5008e003800109aa2a1c0ef400780022a5c0008a8f15261352000c00706aa0002002c3570311000600280250002334a002c00706aa001c40b80230afa00940028001008600d401e86f306d61eac3f18d8b1266054416b853701ce3df4399817901ae2db45f58be9018e0e3c11d8d271c0a37d4140814f14d206ac7fa404785ae08fa021c001004a001c40b80230afa001416e803d06d605440da8be91bc238146fa8c31126602cc1fd83fd14d629a4048850b03aa233c2558a13185232a201ec0d9000d00be01a85230a6e0d5c01e87d7005d00f60b2833b106e0ce4118402f8186028c16a8283037a419c1994007808e1b940008055000e02943bd400780aa0c841938001005e01bc2bd8005008e132402682f70b862fb42e980750156001c4898d6f0ef618b403283470d9e087c833819d0fd206fa003c0ab000a00bc033804705ee01bc2bd84c90b862fb47bb85d317d238145f58f2300aa000404c88010ff602dc00382c300ca1dea003c00500de011c033802f0af6132417b85c317d63c8c5f48e0517da174c7bb80ab013220043fd80b70916014c021832b000e0c0c07e849c800f01bc002804700ce00bc2bd84c905ee170c5f58f2317d238145f685d31eee02ac04c88010ff602dc245805300860cbc195804d0172001c0d3803c80a70bdc26485310a4a014c419832b04fe191403c835b03ea09bc1e140b785ee013426480b700860cac196836306ba09fc10f8ea7034e2cdc0d482fb01da0efa021c04307f902de17b84c90a6214940298363106609fa029c3f707fa0e341db836700f201b40294099800a00bc02382f700de15ec26485c317d237d404c40ab800a00bc02382f700de15ec26485c317d237d402a8321064e00044048099122635bc47a862d155e1b3c420870702dd026602a802506420004560802f00de15ec53589a311e223d405590b91add01d6002802f00ce011c17b806f0af613242e18bf11c0e2fac7918d27009a032c29b80e70dfa09f442680750aea2322037c047004a0004074836a80cf011c000806381d22b4a02ac0e9008d01162998044808f0004012824e80770b5c2938448805f00040128ac509aa03a467b4025805e0d5401286e5005d009602a804702ca01bc033800500020094052802706ae0d143178063007611e41a784fb0936435a01dc8671286070a012c04700aa0dd40b2802300ce15ec002802f0996013417b8a2317d62fa45f68f231c0a174c53e80990fee200405b8025007602ec4f6846b000d02ee400804d115a22e405c81a9000d00ee0028023008e019c0b2802f0af60bdc5118bed01321fdc05b80250ff6200453e85d317d63c8c02684cb017627b401d8721000d00ee011800500ce132c000803b11160e2c23140bb800a008c023806702ca00bc2bd82f714462fb404c87f7016e00944008a7d0ba62fa47028beb1e46013426588ad117202e40038721034e27a452d803d80863c72003c03d043e2d0403c806d00d6001a05cc7fb10021e741168d471252010c1d34025805e02643fd880100460014033857b05ee288c5f68a7d0ba62fa47028beb1e4608a40268047099614c429280bb0c8a2d1401e872113d227b452d8a53117200941c78c3b07ee04341ae83c2816f120c09c81cf22050266011802f000a019c2bd82f714462fc47038be91bea2fac7918bed009a0324426812501320f2407e83c500d62bf418182ff07160e3c28c8138813300bc07f811700460014033857b05ee288c5f68a7d009a132c0008531017626a407b813913d222e40ed888a80df00bc1aa8023005e0bc4065800500ce15ec51186e517d237d45f58f231a4e2fb402a804700de0574013837501c614dc140819d0132212411580c9039e04e457e4099804600bc00280670af60bc45118beb1a4e011c02a80cb17e2381c372806f06ea14dc01380e304fa08d40b28bed109a1bf43fb880105de0b2c0e781e9027216bc27e81ad016e01dc097406f808e008c01782f101960014033857b14462fc470386e517da29f45f58f231a4e01542658001009a1bf41d280e70a6e00b413e85750eca08e2033c02f0dca00bc02a800100ce00141aa8606808f00bc3728005004600bc04c858d17e2381c5f68a7d0172202413684cb00020d5403780cf109a045c07f8047089e26a409c89eb13d2078445c888a808f00bc1368005004602642c68bf11c0e202402a857d047a02e41aa806f019e213407f8117064e011c052818717d237d40648bed14fa2fac79180de80df011c011857d005e202404c80050b1a2fa46fa80c917e2381c5f68a7d17d63c8c136806f009a213408b80ff024a037e05d8afc819f0e5419b404780aa011a064c92f1a0d02ee0028023099614c4292803a817300bc0028055004220241368023019602642c68beb17e20d543728d271e46381c154884d01ce14dc3ac4099805e001402a80210002019a02ac0e9005f0004017805501320a3a051c22b037e0bb204cc02f00021f8c02a80d91c450156000802f0fc609cc00d8001005e1f8c13980990046001402a802f088e) (ReplayFast.packedGroup 6 0x15e40438beb17d22fb47918d591bc229f401480e70a6e0f141e483eb12ce010c69e8877061a0c3c4f686350ec21db41d58787021602fa021c001003e0094014801d15622a9c2bc808717d63c8c0738537079228740358bed0ba6349c26680d905a6000c16d8f17170e010c3b0876d1a862f143d58ef28053036401440378002000c489808d07b90096000801f099a2a9c06c8829059a0094019801b17d618ac0308474804b006c029401f80020122008c00107f1000e00080470002004455b840700020044034806f004a00dc29b80e705ae000c55b801f0de6015c42b87ab0fee20947ad870f0e4e1ca403f857902a22db411b8089095e16ec5f58be91a4e3c8c702828101fa17340a787ec811300044fa89bf1b8501fe000806900222adc03f401f800200440348025006e000c55b801f02d900de0008ab7006d007e037853909920b7405a80e70a8e02242bc81510b762fac5f48d271c0a00b413e814f003e2372044c00100ff0a8c6a6406f8002098466f406980020044024cab701b2101a001c0010006011e4168011156e215a004c001129e3f2a001c00100222adc0128003055a34ac1298cdf1c8e37c44a4893b13f621ac43d887f002e002401bc40b18cd005e27783048013039c05a82d702a214e400485bb17d62fa46938f231bc201141408ef716ee0f240d18635062a204c71f4009895e0dfc84240038002004455b815500020094001857900222adc16b80090a6e039c00d824d0bce03640478d431b36080c05a8725027e2fac0e2877d1a4e3c8c6ac86770c76022405f400980060364004400380360004008800301b2023a001c00301b202ba001c001004a000c55082b300c22fac019804701b212bc2b5882902ce0b344ac86cd02b2006c31682188007004400d800105662adc02480a7049a000c1078d84800700040298017014e0acc01b88251eb607dc302860307020e1400182ab12aa0f341b940378002029c15988510e4a04fc385879903ee39dc1c0894f11090046000801100a900ce16b8ec080230004008882d00fe3f92008c001004a2a7401b801100d201bc265807f04c20a8c29c85790b7a2fac5f48f230066381407e8f1d02a2038203fc01b006d01be008803700360ab2034c06f056600741734037800200dc02acab100ad010e16e8bb1002a34ec18a81d108e500de0008011004a015403480a500fe20b442b88531576010c01b8067028237342238a3880872a744e48c9b0452132c29d85bd0ad60294021866080ff000403480a5004a0154008806f08c22aec04e84470232064c06c80a51dea0584102807e813b0004012801100aa01a40378461157601f606c8001014a0c64166406f953a01cc5f78c951392098403e82a280d30004034806f1f8e2aec008802500aa019c2238119153a272464d8229099602742de856b01b202ae000816504260d1c0c9409d80023f1c55d802501b200042918fc7105a05940778193068e084c12487630cf629bc1498d930ea20f72033c001105a16ac0b18067059e09241a3406f800201a402a8025153a004416e806f17d62fa45f78f231bc6381464a89c9157609841518fc310b214e407e857902a21eac4e0406f953a3f842b882e480d300040128055153a004429d82e91daa2fbc64a89c915760984151807d21b9019e000882d03260b4416a81f10391015600882ad03b20b9a021c725027e03643cd80388023000402a8abb0036004201bc001091a06e417940118002004402a8ab115762a0c01280690a7600dc4e48c9b04523b5417480d90685004600080551576006c000805515760274000805515762ac45418025002201bc1b08bef192a272400d80668023000402a8abb0036000402a8abb0086000402a80111561015602a80578002015c42c409f8c5611d204dc00121b90156000805521b900de01b80d902c90246000841314f229fc1d0879e80e70b5c76b405580aa01cc0788090813328cc5188979018902460008946803b000429c8a9d016a0b5c7be80e717d607146938f231bc60a0477b863b023e072c75a80bd003a0c5450a8cc116f9021e16e8b1880e7006c02a4061800214e416b806080ab00040128055002201cc03a846100fb000429c84cb0af22a742de8beb1e4601ac07e8be91c0a378c69380b505ae039c0e58eb5038a129431d8f1d142a052c1bc4075800225ca039c001004a2a744e48c9b04520d8423040118002009454e80110a760b5c76a8beb17de32544e482af00c3039c11040558002029c02a806700e634ac6f8893b10fe21f41f6838100c21972039c02502aa01be00085390af22a7405a82d71efa039c101810117d6071445888a51a4e3c8c252863b0911019e00080250af22a74152801706c214ec05a82d717d62fa45f782031bc6381464a8eb501b225a4452809f06520ff41fb8147119e142415d405580860102029c001014e0b3404282c48087036c01b40418002353201ec0010b3607947454025800e008e000882d0a41001e0d980d9051600060008a83000e008c0128a91152a2a2c1b5893319ed009600380408047008c078800100822a545458025150600f4379833f10ae1d246c5403d808600040208a8b004a2a54669802306d6054401e8d13102e0b5c0bc80e70a6e15f426485bb17d62fa47918de11c0a026c0388e6f02f9010e0008041152a))) (q (q (ReplayFast.packedGroup 6 0xde1048002806716ec0188be91bc201c2018c5bb17d63c8c03580fd048500b60018011036600ac26480290af209b402681d50b2e2d3410e402b80020044156801f1c8d00a6001800100220a8c567817e804b000c136804d043a2d341584023800609b4026806d0b9d004e0018013002209841dd401f86aa000a00bc6e50005004e173800306aa1b9408a401181d2000a004c003000f03a403740038002002455d90dd0002002455d80070046216402b87ab003e004c29c802505ae039c0e2801700062a740398beb1a4e3c8c6f18ef70502047c1e29045057a28c2001c001002e004c011802501ce001c16b801f00122aec02b85390af221643d580030022215c49881510fee20947ad8b6d0e1e1c9c3948237011212bc2dd8beb17d2349c7918de10502173407e878515f9005e0008023004a004c00f80091576015c003801d002d008e01e8023004b000400480a88047000400980070a72007c2bc82dd0006039c05a8023038a151c01284c90b762fac5f48bed1a4e3c8c6f08ef7005a0a0433b863b078a0f240d1882b07ca0fac18182b511da0eac39e8b1d008e3efa012c0b50a860b4c2a380e702a224c44958579099216ec5f58be91a4e3c8c6f08ef7005a0a0433b83c507922bf431a81a310560f9418188ed1635008e00080091576000c48982ad1be1007e00080091576000c4898015854637c2009c00100122aec13080748013000c004800b002a007c4928165004600940098447063a0d42009c001004a0054001801f124a059441680090572004c0f38344804b008c0018015003e2494004800b003600942238342804b0004004801f002a000c49289130646008c00d82b905f2034c097803102ed008e00080090006007c4928913002a05941ee801b010a009a00fc0010012005441685ab02c60b440f582cf0006244c06c83230f4a0374386801b1c461c940bb40158012002c001801f124a24642bc81ed007a005429c80110046132c22385bd17d6349c7918d591bc603f4035801b069202540738037076a3bdc42f40238012000c00f8925002200f400a800b003a006c05640158006007c492800906260b9c01a800b03da005400d812a802b22fc265891905ae3b5c05a853b17d62fb46938de31eee28cc75a897b05b63c5c5c38015065a4034014846c802b0db41b48015062d007e004801f003601f200fc0090016016c16b801f154e006c01e806117d600cc76b84af00b1007e00080090016016c55b805710b2215c0f68061104a3d6c5f587270e5200cc25780888013002401180010012000c489801f124a05941ee80250056006c1a4862f088e0b5405381928057000401280031226002400f892502ca0f7441681c70002000c4898009003e24940b280250232064c18383231dea190c46c8168804b00040048003003e249401284cd154e244c191866302ca0f7441682e9005614dc00d85c517d6349c6ac8de3007a02d45bb8036807b000402a403781ce02d482280bf1d6a17e45ff8f168057059400d862b0c5e0e0c0c9834701ba2502012c00108d1007e004801f0036019a00fc0010012007c2668aa7105a058c2d582cf046a0ba401280e70a6e171404d8beb1562349c05a827c804b0004004882d0b56058c16882cf0006244c02882e509da37fc76683a1094e0174143825e803f000441685ab02c60b44167800312262adc7218a7f0f4e147c4de8b630e1a0034125825f0fb90026000800301b220a4004891300360d2442983d90c5608140c783dc8013000400f800312260094004899f051200f42cd81e50bc611bc27b845b0936127c75b809314f223941d880910aad002600f8025099e22fc1698003154e0364004891f00363f845f58be917da349c7bb848b009200ac01b80e7008900ae000801f004a22fc2678aa700060364414800900360b4c7f08bed14fa01247bb848b0ba62fac6ac8d2717d215e448f89130a4e14cc29d8ab1042a00fc7df8cf91b66301c0218ca905b6189402587030e0226e401589e710e602fa025c001189e378426782d3009601e469d8399028e11ea025c2d304ba177201fc0010af2120c0e9832b0b5a2c7450d8d34806f007c01288bf099e2a9c00180d90012006c1698fe117da01247bb848b17d6349c5f4891f006e00fc022c04b008901260008048808b15e426782d3008a0a0413e803b1f7e08ec11b81d30656360c4d58b1c809700046038625008e01263d580b50889011e169828104fa067c1cc403f8002009400f88bf099e00241698aa71fc22fb47bb848b17d237845f58de300060364414801b1226049407c80eb1d6a090c01f8133013e0f7201bc001004a007c45f84cf00120b4c5538fe117da3ddc24585d317d237845f58d270006036400d85791232247c78b8c07189e00a4312803700f234ec1cc814704fa042c23d4037899e122c01482d308ce097420b80d5050100260008003003e009406c8829154e133c48982cd006e15ac0048047006500260b386cd05ca043c63080091d9a0e0c0b488a106a61c2c31f8346806f007c01280d9154e06d45f68f77006e011e0008beb10520b3455380610036027a01bc0031226059c26788bf05ca00dc1b683291d860e8c00d8347009500de0328083006d010e1698271005201b4135402981f20992012c00101b20a2c00080d9003e000c55384cd004a) (ReplayFast.packedGroup 6 0x2e000802d0062000c004c00900a50006016806d0062000c0198a8300d2010c0004009805a00cc0188a831a4601fc6b7870d113a013404d400580220014005801700c60022005c0050102019c031806d0046005c01380d3010a04ba004c05500f60d12002c011000a020400b804705460154094800b00d60022005c2a3008e06540108074801301dc020812f01a60344011804b1bfd00160028011010100160028011004a0024005804880130094073803b00fa2fac791863b1a4e2fa46f08de30022005c02a804f01ce00ec044803d0a56001475a90450b9a03f41e28013008a0062003c01700aa013a002c00d18aa317c11480150012001c0078005004e02740838094800f003462a8c5f0452005400380671a4e002401f80e704fa00d411a856b0071001600d8004802b005400f80290039007e0048011003e0daa014c04700360a8c0cb81950043017416a4015801202440478021095e004404c400d80120054006803b004b005c00ec0550126197a00ac0150051001e0048021000d005600a80670012005c043802700b201b404a80d300e10016031806700da01bc002802300a6007402d805d004a00ac04b8072803b018c033808b068a017c02b400b803a002a00fc0610015001e0058007003e00ba00cc0070016007c00c409d8016001c00f81dc809f007c3bd4027800e007c01340018002013a04dc01f000203d204cc00102e9025e00081fe8007007c0008003000e060a01cc01f007101de00f8076812b007c00380b08127001c00f83948123002c2698002811f000c249800a811b001c00082e281170004003888c81130b640014087800e007c1a14085803e0c82041c00704610206003801f066101fe00090e280fb3df4005407b803e000477e40798002007c6704075800e0c42039c0011ef501c600f8f9a80df0004567406d803e00046be406b8002007c4ac4069800e23f2033c001003e20ea032c01f02c1018e00f816480bb001c045405b800e0bb202cc4470015015e003822a80ab001c0524053803e000479c4051800229da026c0011431012e0008a70809300041294047803e059a022c8030005010e0008a1a807f000c178800a807b09b4001403b8a6e002a01bc0cd000500d62e0800a8067002c554800280630304001402d80062aac005402b803e19f2012c01f0cf5008e00f86cc804314e4005400580022ab4002400f800e13bc15c800f046500360058003000e007c014826d09a62fac6f18021002e029400687fd1006184438a801114661dea006c003003e002c0038017014a00a401a84d3005609b40108be91bc22fac6f18f231a4e03a419080b10ef60c9c0068a3301fa061c1a28d3d0e2a00ec31d820100320f12010c003000e000400f8035109a1fdc37280e902ba0c846be877b02e2198419388310279004e005800300022aa404c4005800e00040078097000a0d5c2d1845d0146039473f400f800e06f4003800103720d04179888c8017002c003c001000e007c0088abd04b6251a003c0030002004c003801f1076059437280e91dfa3ce416a862b0156064c2d4834703f21d8a003c003000e14ec29b8062800f000400180071552007c065802109920bdc009804d00221b9400780e70b8a2fac5f68bf11a4e3c8c2e98a7d1c0e15d413e884d0f16206c3a0873f04fe07044f5400f874a0082003c003001e14dc003400f8002000c009801f02ca20ec065802109920bdc0088d7d00de3ce419180e70dca3bf401b862b0c5a171419088d91ade21a45f5800f029a21f443d8d270cf60a0471e870c8043004c00ac01f000600040b2883b0dca03a477e80a706420ab40948ecf00f5004e001826d002600440d98025099a2aa40168021003e00547f08beb17da3c8c6f185d3004600c43fe8803002e00cc29c8003059203f40358af0806700043fb8d7d1dd21dec6b7818f0a0100c6001802d002206cc01284cd155209b400a8fe117da174c0118bf11c0e2fa46f08579002601344268117019603fc0188525007a19145e281d5082e00cc2cb403d800600440d98013006214940128aa9005a09b400a8fe117e2381c026884d01fe032c2668bed0ba6008c5f48de10af2074c7fb82b500670ac403c81471c2900c6001802d002206cc0128aa9002a15e4009826d1fc22fc4703804d109a03fc0658117024a13345f685d300462fa46f08beb1e4600c407e83c500d62d6c415838b048a0ac200ac0030002004400f8d7d005a008400a402d80220ab400f8017014e0c84040402580060004008801f1afa06cc01584c9002600a42bc826d004a1fdc3fe8803002e0c8401b8327036a1b343678be90c2a18ac317862d0142003c6b7867b0a721c3401884a8804b000c00f802b002200f406680330086000c0ea803d01fe032c00881b30056132400980290af209b4016827f004a051c0a58b4f0ba629045f6817b0b7614941228e1516b20c0422a832b06cd00ce0018011003e00f406680ff022e00ac0d9801317aa08b45e28b5900661494322803f00870194041877a807f000c0e9803d01fe032c00881b3005613240148579007e16dc0124033800600440d9802b0992004c014857904da00ca01fc003005600440d980290af209b402681d31bca3fda01ec003003e00440d9803d0dca00da01ec003005600440d980290af209b40268e090369)) (q (ReplayFast.packedGroup 1 0xcc016806d00623c6c001818f00110036000803300622a0c006804d01190036006800b00ca00b40368031000600cc541807900a207ea006c0010105) (ReplayFast.packedGroup 0 0x11000e00dc00280010016003403140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700251 : (runProg 6 (evenMask 217) (s700251,get4 s700251 0) p700251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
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
  intro h24 h40 h80 h108 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s700251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z568,Z3107,Z568,Z568⟩,⟨Z1182,Z3641,Z1182,Z1182⟩,Z1751⟩,⟨⟨Z160,(R u113 Z2556 113),Z160,Z160⟩,⟨Z697,Z3263,Z697,Z697⟩,⟨Z1340,Z3806,Z1340,Z1340⟩,(R Z1922 u97 97)⟩,⟨⟨Z268,(R u118 Z2777 118),Z268,Z268⟩,⟨Z895,Z3337,Z895,Z895⟩,⟨(R u25 Z1453 25),Z3909,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u41 Z2086 41)⟩,⟨⟨Z353,Z2962,Z353,Z353⟩,⟨(R Z1038 u116 116),Z3491,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1568,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2412,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z593,(R Z3156 u121 121),Z593,Z593⟩,⟨Z1230,Z3692,Z1230,Z1230⟩,Z1785⟩,⟨⟨Z183,(R u113 Z2617 113),Z183,Z183⟩,⟨Z737,Z3279,Z737,Z737⟩,⟨(R u89 Z1378 89),Z3847,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u118 Z1969 118)⟩,⟨⟨Z291,Z2795,Z291,Z291⟩,⟨Z925,Z3375,Z925,Z925⟩,Z1497,(R u41 Z2127 41)⟩,⟨⟨Z471,(R Z2997 u121 121),Z471,Z471⟩,⟨Z1070,Z3519,Z1070,Z1070⟩,Z1594,(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2431,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z639 u9 9),Z3200,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1246,Z3725,Z1246,Z1246⟩,(R Z1817 u97 97)⟩,⟨⟨(R u1 Z205 1),Z2647,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z767,Z3301,Z767,Z767⟩,⟨Z1407,Z3865,Z1407,Z1407⟩,Z2021⟩,⟨⟨Z308,Z2818,Z308,Z308⟩,⟨Z967,Z3424,Z967,Z967⟩,Z1519,(R u41 Z2183 41)⟩,⟨⟨Z500,Z3033,Z500,Z500⟩,⟨(R (R Z1117 u24 24) u54 54),Z3543,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,(R Z1630 u24 24),Z2344⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z670 u73 73),Z3231,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1289 25),Z3765,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨⟨Z244,(R u113 Z2720 113),Z244,Z244⟩,⟨Z785,Z3319,Z785,Z785⟩,⟨Z1433,Z3881,Z1433,Z1433⟩,(R u40 Z2039 40)⟩,⟨⟨Z333,Z2838,Z333,Z333⟩,⟨Z998,Z3451,Z998,Z998⟩,Z1548,Z2233⟩,⟨⟨Z531,Z3068,Z531,Z531⟩,⟨Z1148,Z3589,Z1148,Z1148⟩,(R Z1656 u80 80),Z2370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z575,Z3114,Z575,Z575⟩,⟨Z1189,Z3651,Z1189,Z1189⟩,Z1755⟩,⟨⟨Z165,(R u49 Z2577 49),Z165,Z165⟩,⟨Z715,Z3267,Z715,Z715⟩,⟨(R u25 Z1345 25),Z3822,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R u40 Z1928 40)⟩,⟨⟨Z276,(R u118 Z2782 118),Z276,Z276⟩,⟨Z899,Z3341,Z899,Z899⟩,⟨(R u25 Z1465 25),Z3915,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u105 Z2102 105)⟩,⟨⟨(R Z374 u24 24),Z2966,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1042,Z3498,Z1042,Z1042⟩,Z1572,(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2416,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z612 u80 80),Z3168,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1234,Z3701,Z1234,Z1234⟩,(R Z1791 u33 33)⟩,⟨⟨Z187,Z2635,Z187,Z187⟩,⟨Z741,Z3283,Z741,Z741⟩,⟨(R u89 Z1382 89),Z3852,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u40 Z1984 40)⟩,⟨⟨Z295,Z2802,Z295,Z295⟩,⟨Z936,Z3392,Z936,Z936⟩,Z1504,(R u105 Z2150 105)⟩,⟨⟨Z475,Z3006,Z475,Z475⟩,⟨Z1082,Z3525,Z1082,Z1082⟩,Z1598,Z2326⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u40 Z2440 40),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z646,Z3207,Z646,Z646⟩,⟨Z1250,Z3735,Z1250,Z1250⟩,Z1827⟩,⟨⟨(R u1 Z213 1),Z2681,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z771 u80 80),Z3305,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1411,Z3869,Z1411,Z1411⟩,(R Z2025 u104 104)⟩,⟨⟨Z315,Z2822,Z315,Z315⟩,⟨Z972,Z3432,Z972,Z972⟩,Z1530,(R u105 Z2207 105)⟩,⟨⟨(R Z508 u73 73),Z3044,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R (R Z1121 u24 24) u54 54),Z3559,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,Z1634,Z2348⟩⟩,⟨⟨⟨Z147,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z147,Z147⟩,⟨Z678,Z3235,Z678,Z678⟩,⟨(R u25 Z1297 25),Z3773,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R Z1893 u33 33)⟩,⟨⟨Z255,(R u118 Z2762 118),Z255,Z255⟩,⟨Z789,Z3323,Z789,Z789⟩,⟨Z1437,Z3885,Z1437,Z1437⟩,(R u40 Z2043 40)⟩,⟨⟨Z340,(R (R Z2862 u24 24) u54 54),Z340,Z340⟩,⟨(R Z1011 u24 24),Z3456,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1552,Z2237⟩,⟨⟨Z544,Z3075,Z544,Z544⟩,⟨Z1163,Z3614,Z1163,Z1163⟩,Z1724,Z2374⟩⟩⟩,⟨⟨⟨⟨Z35,Z2399,Z35,Z35⟩,⟨Z579,Z3121,Z579,Z579⟩,⟨Z1195,Z3666,Z1195,Z1195⟩,(R Z1762 u97 97)⟩,⟨⟨Z175,(R u49 Z2588 49),Z175,Z175⟩,⟨(R Z720 u80 80),Z3271,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u25 Z1355 25),Z3827,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z1955⟩,⟨⟨Z283,(R u118 Z2786 118),Z283,Z283⟩,⟨(R Z904 u17 17),Z3351,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u89 Z1478 89),(R u41 Z2118 41)⟩,⟨⟨Z391,Z2983,Z391,Z391⟩,⟨Z1050,Z3505,Z1050,Z1050⟩,Z1583,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2423,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z3182 u54 54),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1238,Z3708,Z1238,Z1238⟩,Z1799⟩,⟨⟨Z191,Z2639,Z191,Z191⟩,⟨Z747,Z3293,Z747,Z747⟩,⟨Z1399,Z3856,Z1399,Z1399⟩,Z2003⟩,⟨⟨Z299,Z2806,Z299,Z299⟩,⟨Z944,Z3397,Z944,Z944⟩,Z1511,(R Z2169 u108 108)⟩,⟨⟨(R Z480 u9 9),Z3018,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1093 u81 81),Z3531,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1602,Z2333⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z2482 u104 104) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z653,Z3222,Z653,Z653⟩,⟨(R u25 Z1257 25),Z3756,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u40 Z1836 40)⟩,⟨⟨(R u65 Z226 65),(R u49 Z2700 49),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z775 u80 80),Z3309,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1425,Z3873,Z1425,Z1425⟩,(R u40 Z2031 40)⟩,⟨⟨Z320,Z2829,Z320,Z320⟩,⟨(R Z985 u81 81),Z3437,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1538,(R u105 Z2211 105)⟩,⟨⟨Z517,Z3052,Z517,Z517⟩,⟨(R u118 Z1130 118),Z3566,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1641,Z2359⟩⟩,⟨⟨⟨Z151,(R u49 Z2526 49),Z151,Z151⟩,⟨Z688,Z3247,Z688,Z688⟩,⟨(R u89 Z1316 89),Z3778,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1899⟩,⟨⟨Z259,(R u118 Z2769 118),Z259,Z259⟩,⟨Z793,Z3327,Z793,Z793⟩,⟨Z1441,Z3897,Z1441,Z1441⟩,(R u40 Z2047 40)⟩,⟨⟨Z344,(R u118 Z2881 118),Z344,Z344⟩,⟨Z1018,Z3463,Z1018,Z1018⟩,Z1557,Z2241⟩,⟨⟨Z556,Z3091,Z556,Z556⟩,⟨Z1167,Z3618,Z1167,Z1167⟩,Z1731,Z2379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2403,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z587,Z3134,Z587,Z587⟩,⟨Z1199,Z3680,Z1199,Z1199⟩,Z1773⟩,⟨⟨Z179,(R u113 Z2613 113),Z179,Z179⟩,⟨Z727,Z3275,Z727,Z727⟩,⟨(R u89 Z1368 89),Z3831,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1959⟩,⟨⟨Z287,Z2791,Z287,Z287⟩,⟨Z920,Z3361,Z920,Z920⟩,(R u89 Z1485 89),(R u41 Z2123 41)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2988,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1058,Z3510,Z1058,Z1058⟩,Z1587,(R u105 Z2308 105)⟩⟩,⟨⟨⟨Z87,Z2427,Z87,Z87⟩,⟨Z621,Z3194,Z621,Z621⟩,⟨Z1242,Z3719,Z1242,Z1242⟩,Z1809⟩,⟨⟨(R u1 Z195 1),Z2643,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z761,Z3297,Z761,Z761⟩,⟨Z1403,Z3861,Z1403,Z1403⟩,Z2017⟩,⟨⟨Z304,Z2813,Z304,Z304⟩,⟨Z955,Z3415,Z955,Z955⟩,Z1515,(R u41 Z2173 41)⟩,⟨⟨Z496,(R Z3025 u57 57),Z496,Z496⟩,⟨Z1101,Z3538,Z1101,Z1101⟩,Z1606,Z2340⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2487 u80 80) u104 104) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z660,Z3227,Z660,Z660⟩,⟨(R u89 Z1273 89),Z3761,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨⟨(R u65 Z233 65),(R u118 (R u113 Z2713 113) 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z781,Z3313,Z781,Z781⟩,⟨Z1429,Z3877,Z1429,Z1429⟩,(R u40 Z2035 40)⟩,⟨⟨Z329,Z2833,Z329,Z329⟩,⟨Z991,Z3445,Z991,Z991⟩,Z1542,Z2229⟩,⟨⟨Z521,Z3060,Z521,Z521⟩,⟨(R u118 Z1139 118),Z3575,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1650,Z2366⟩⟩,⟨⟨⟨Z155,(R Z2548 u54 54),Z155,Z155⟩,⟨Z693,Z3259,Z693,Z693⟩,⟨(R u89 Z1321 89),Z3787,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1911⟩,⟨⟨Z264,(R u118 Z2773 118),Z264,Z264⟩,⟨Z797,Z3332,Z797,Z797⟩,⟨Z1445,Z3903,Z1445,Z1445⟩,(R u40 Z2053 40)⟩,⟨⟨Z348,Z2958,Z348,Z348⟩,⟨Z1029,Z3469,Z1029,Z1029⟩,Z1561,Z2245⟩,⟨⟨(R Z562 u73 73),(R (R Z3102 u108 108) u116 116),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R Z1171 u24 24),Z3633,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1736 u33 33),Z2384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2389,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z569,Z3108,Z569,Z569⟩,⟨Z1183,Z3644,Z1183,Z1183⟩,Z1752⟩,⟨⟨Z161,(R u113 Z2557 113),Z161,Z161⟩,⟨Z702,Z3264,Z702,Z702⟩,⟨Z1341,Z3809,Z1341,Z1341⟩,(R Z1923 u97 97)⟩,⟨⟨Z269,(R u118 Z2778 118),Z269,Z269⟩,⟨Z896,Z3338,Z896,Z896⟩,⟨(R u25 Z1459 25),Z3910,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2090 41)⟩,⟨⟨Z354,Z2963,Z354,Z354⟩,⟨(R Z1039 u116 116),Z3493,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1569,(R u41 Z2282 41)⟩⟩,⟨⟨⟨Z61,Z2413,Z61,Z61⟩,⟨Z594,Z3158,Z594,Z594⟩,⟨Z1231,Z3694,Z1231,Z1231⟩,(R Z1786 u33 33)⟩,⟨⟨Z184,(R Z2626 u116 116),Z184,Z184⟩,⟨Z738,Z3280,Z738,Z738⟩,⟨(R u89 Z1379 89),Z3848,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u118 Z1970 118)⟩,⟨⟨Z292,Z2796,Z292,Z292⟩,⟨(R Z932 u81 81),Z3385,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1500,Z2143⟩,⟨⟨Z472,Z2999,Z472,Z472⟩,⟨Z1071,Z3521,Z1071,Z1071⟩,Z1595,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2434,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z640 u9 9),(R u118 Z3201 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1247,Z3726,Z1247,Z1247⟩,Z1818⟩,⟨⟨(R u1 Z206 1),Z2648,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z768,Z3302,Z768,Z768⟩,⟨Z1408,Z3866,Z1408,Z1408⟩,Z2022⟩,⟨⟨Z309,Z2819,Z309,Z309⟩,⟨Z968,Z3427,Z968,Z968⟩,Z1520,(R u41 Z2184 41)⟩,⟨⟨Z501,Z3034,Z501,Z501⟩,⟨(R (R Z1118 u24 24) u54 54),Z3553,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R Z1631 u24 24),Z2345⟩⟩,⟨⟨⟨Z139,(R u113 Z2506 113),Z139,Z139⟩,⟨Z671,Z3232,Z671,Z671⟩,⟨(R u25 Z1290 25),Z3767,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1871⟩,⟨⟨Z247,(R u113 Z2724 113),Z247,Z247⟩,⟨Z786,Z3320,Z786,Z786⟩,⟨Z1434,Z3882,Z1434,Z1434⟩,(R u40 Z2040 40)⟩,⟨⟨Z334,Z2839,Z334,Z334⟩,⟨Z999,Z3452,Z999,Z999⟩,Z1549,Z2234⟩,⟨⟨(R Z536 u9 9),Z3072,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1160,Z3591,Z1160,Z1160⟩,(R Z1657 u80 80),Z2371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2396,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z576,Z3115,Z576,Z576⟩,⟨Z1192,Z3654,Z1192,Z1192⟩,Z1756⟩,⟨⟨Z172,(R u49 Z2578 49),Z172,Z172⟩,⟨Z716,Z3268,Z716,Z716⟩,⟨(R u25 Z1352 25),Z3823,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R u40 Z1935 40)⟩,⟨⟨Z277,(R u118 Z2783 118),Z277,Z277⟩,⟨Z900,Z3343,Z900,Z900⟩,⟨(R u25 Z1466 25),Z3916,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u105 Z2106 105)⟩,⟨⟨Z380,(R Z2967 u57 57),Z380,Z380⟩,⟨Z1044,Z3500,Z1044,Z1044⟩,Z1573,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2417,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z3179 u54 54),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1235,Z3703,Z1235,Z1235⟩,Z1796⟩,⟨⟨Z188,Z2636,Z188,Z188⟩,⟨Z742,Z3284,Z742,Z742⟩,⟨(R u89 Z1383 89),Z3853,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R u40 Z1985 40)⟩,⟨⟨Z296,Z2803,Z296,Z296⟩,⟨Z941,Z3393,Z941,Z941⟩,Z1508,(R u105 Z2151 105)⟩,⟨⟨Z477,Z3009,Z477,Z477⟩,⟨Z1084,Z3527,Z1084,Z1084⟩,Z1599,Z2329⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u40 Z2446 40),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z647,Z3211,Z647,Z647⟩,⟨Z1251,Z3739,Z1251,Z1251⟩,Z1828⟩,⟨⟨Z218,(R u49 Z2692 49),Z218,Z218⟩,⟨(R Z772 u80 80),Z3306,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,Z3870,Z1412,Z1412⟩,(R Z2026 u104 104)⟩,⟨⟨Z317,Z2823,Z317,Z317⟩,⟨Z980,Z3433,Z980,Z980⟩,Z1534,(R u105 Z2208 105)⟩,⟨⟨(R Z509 u73 73),(R Z3048 u121 121),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u118 Z1125 118),Z3560,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1636,Z2349⟩⟩,⟨⟨⟨Z148,Z2522,Z148,Z148⟩,⟨Z679,Z3236,Z679,Z679⟩,⟨(R u25 Z1298 25),Z3774,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z256,(R u118 Z2763 118),Z256,Z256⟩,⟨Z790,Z3324,Z790,Z790⟩,⟨Z1438,Z3886,Z1438,Z1438⟩,(R u40 Z2044 40)⟩,⟨⟨Z341,(R u118 Z2868 118),Z341,Z341⟩,⟨(R Z1012 u24 24),Z3458,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1553,Z2238⟩,⟨⟨Z545,Z3077,Z545,Z545⟩,⟨Z1164,Z3615,Z1164,Z1164⟩,Z1726,Z2375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2400,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z580,(R Z3130 u57 57),Z580,Z580⟩,⟨Z1196,Z3668,Z1196,Z1196⟩,(R Z1763 u97 97)⟩,⟨⟨Z176,(R u49 Z2590 49),Z176,Z176⟩,⟨(R Z721 u80 80),Z3272,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u25 Z1356 25),Z3828,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R u118 Z1956 118)⟩,⟨⟨Z284,Z2787,Z284,Z284⟩,⟨(R Z906 u17 17),Z3352,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1479 89),(R u41 Z2119 41)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z2984,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1051,Z3506,Z1051,Z1051⟩,Z1584,Z2300⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z3184 u54 54),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1239,Z3710,Z1239,Z1239⟩,Z1800⟩,⟨⟨Z192,Z2640,Z192,Z192⟩,⟨Z748,Z3294,Z748,Z748⟩,⟨Z1400,Z3857,Z1400,Z1400⟩,Z2014⟩,⟨⟨Z300,Z2807,Z300,Z300⟩,⟨Z946,Z3399,Z946,Z946⟩,Z1512,Z2170⟩,⟨⟨(R Z481 u9 9),Z3019,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1094 u81 81),Z3533,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1603,Z2337⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z2483 u80 80) u104 104) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z654,Z3223,Z654,Z654⟩,⟨(R u25 Z1261 25),Z3758,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u40 Z1837 40)⟩,⟨⟨(R u65 Z227 65),(R Z2705 u54 54),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z778,Z3310,Z778,Z778⟩,⟨Z1426,Z3874,Z1426,Z1426⟩,(R u40 Z2032 40)⟩,⟨⟨Z322,Z2830,Z322,Z322⟩,⟨(R Z986 u81 81),Z3439,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1539,(R u105 Z2212 105)⟩,⟨⟨Z518,Z3054,Z518,Z518⟩,⟨(R u118 Z1131 118),Z3569,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1643,Z2363⟩⟩,⟨⟨⟨Z152,(R u49 Z2530 49),Z152,Z152⟩,⟨Z689,Z3249,Z689,Z689⟩,⟨(R u89 Z1317 89),Z3780,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1900⟩,⟨⟨Z261,(R u118 Z2770 118),Z261,Z261⟩,⟨Z794,Z3328,Z794,Z794⟩,⟨Z1442,Z3898,Z1442,Z1442⟩,(R u40 Z2048 40)⟩,⟨⟨Z345,(R (R Z2891 u104 104) u116 116),Z345,Z345⟩,⟨Z1020,Z3464,Z1020,Z1020⟩,Z1558,Z2242⟩,⟨⟨Z557,(R (R Z3099 u108 108) u116 116),Z557,Z557⟩,⟨Z1168,Z3619,Z1168,Z1168⟩,Z1732,Z2380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2408,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z588,Z3135,Z588,Z588⟩,⟨Z1200,Z3689,Z1200,Z1200⟩,Z1774⟩,⟨⟨Z180,(R u113 Z2614 113),Z180,Z180⟩,⟨Z728,Z3276,Z728,Z728⟩,⟨(R u89 Z1369 89),Z3832,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z288,Z2792,Z288,Z288⟩,⟨Z921,Z3363,Z921,Z921⟩,(R u89 Z1486 89),(R u41 Z2124 41)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2990,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1065 u17 17),Z3512,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1588,(R u105 Z2309 105)⟩⟩,⟨⟨⟨Z88,Z2428,Z88,Z88⟩,⟨Z622,(R u118 Z3195 118),Z622,Z622⟩,⟨Z1243,Z3721,Z1243,Z1243⟩,Z1810⟩,⟨⟨(R u1 Z199 1),Z2644,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z762,Z3298,Z762,Z762⟩,⟨Z1404,Z3862,Z1404,Z1404⟩,Z2018⟩,⟨⟨Z305,Z2815,Z305,Z305⟩,⟨Z956,Z3417,Z956,Z956⟩,Z1516,(R u41 Z2174 41)⟩,⟨⟨Z497,Z3030,Z497,Z497⟩,⟨Z1103,Z3539,Z1103,Z1103⟩,(R Z1627 u24 24),Z2341⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2490 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z666 u73 73),Z3228,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1277 89),Z3762,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R (R Z1866 u104 104) u108 108)⟩,⟨⟨(R u65 Z237 65),(R u118 (R u113 Z2714 113) 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z782,Z3314,Z782,Z782⟩,⟨Z1430,Z3878,Z1430,Z1430⟩,(R u40 Z2036 40)⟩,⟨⟨Z330,Z2834,Z330,Z330⟩,⟨Z992,Z3446,Z992,Z992⟩,Z1543,Z2230⟩,⟨⟨Z522,Z3061,Z522,Z522⟩,⟨(R u118 Z1140 118),Z3577,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1653 u80 80),Z2367⟩⟩,⟨⟨⟨Z156,(R u118 (R u113 Z2553 113) 118),Z156,Z156⟩,⟨Z694,Z3260,Z694,Z694⟩,⟨(R u89 Z1322 89),Z3793,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1912⟩,⟨⟨Z265,(R u118 Z2774 118),Z265,Z265⟩,⟨Z799,Z3333,Z799,Z799⟩,⟨Z1446,Z3904,Z1446,Z1446⟩,(R u40 Z2055 40)⟩,⟨⟨Z350,Z2959,Z350,Z350⟩,⟨Z1032,Z3470,Z1032,Z1032⟩,Z1562,Z2247⟩,⟨⟨(R Z564 u73 73),(R (R Z3103 u108 108) u116 116),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R Z1172 u24 24),Z3635,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1737 u33 33),Z2385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2390,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3109,Z573,Z573⟩,⟨Z1186,Z3647,Z1186,Z1186⟩,Z1753⟩,⟨⟨Z163,(R u113 Z2558 113),Z163,Z163⟩,⟨Z703,Z3265,Z703,Z703⟩,⟨(R u25 Z1342 25),Z3820,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1924⟩,⟨⟨Z272,(R u118 Z2779 118),Z272,Z272⟩,⟨Z897,Z3339,Z897,Z897⟩,⟨(R u25 Z1460 25),Z3911,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u40 Z357 40),Z2964,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1040 u116 116),Z3495,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1570,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2414,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z599,Z3164,Z599,Z599⟩,⟨Z1232,Z3697,Z1232,Z1232⟩,(R Z1788 u33 33)⟩,⟨⟨Z185,Z2633,Z185,Z185⟩,⟨Z739,Z3281,Z739,Z739⟩,⟨(R u89 Z1380 89),Z3849,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1972 u104 104)⟩,⟨⟨Z293,Z2797,Z293,Z293⟩,⟨(R Z933 u81 81),Z3388,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1502,(R u105 Z2148 105)⟩,⟨⟨Z473,Z3004,Z473,Z473⟩,⟨Z1072,Z3522,Z1072,Z1072⟩,Z1596,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2435,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z643 u9 9),Z3203,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1248,Z3730,Z1248,Z1248⟩,(R u40 Z1823 40)⟩,⟨⟨(R u1 Z207 1),Z2651,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z769,Z3303,Z769,Z769⟩,⟨Z1409,Z3867,Z1409,Z1409⟩,Z2023⟩,⟨⟨Z310,Z2820,Z310,Z310⟩,⟨Z969,Z3428,Z969,Z969⟩,Z1528,(R u41 Z2186 41)⟩,⟨⟨Z503,Z3035,Z503,Z503⟩,⟨(R (R Z1119 u24 24) u54 54),Z3555,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,(R Z1632 u24 24),Z2346⟩⟩,⟨⟨⟨Z141,(R u113 Z2507 113),Z141,Z141⟩,⟨Z676,Z3233,Z676,Z676⟩,⟨(R u25 Z1291 25),Z3769,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1879⟩,⟨⟨Z249,(R u113 Z2725 113),Z249,Z249⟩,⟨Z787,Z3321,Z787,Z787⟩,⟨Z1435,Z3883,Z1435,Z1435⟩,(R u40 Z2041 40)⟩,⟨⟨Z335,Z2840,Z335,Z335⟩,⟨Z1005,Z3454,Z1005,Z1005⟩,Z1550,Z2235⟩,⟨⟨(R Z538 u9 9),Z3073,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1161,Z3595,Z1161,Z1161⟩,(R Z1658 u80 80),Z2372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2397,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z577,Z3119,Z577,Z577⟩,⟨Z1193,Z3661,Z1193,Z1193⟩,Z1757⟩,⟨⟨Z173,(R u49 Z2579 49),Z173,Z173⟩,⟨(R Z718 u80 80),Z3269,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u25 Z1353 25),Z3824,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R u40 Z1939 40)⟩,⟨⟨Z281,(R u118 Z2784 118),Z281,Z281⟩,⟨Z901,Z3345,Z901,Z901⟩,Z1471,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z382,(R Z2970 u57 57),Z382,Z382⟩,⟨Z1045,Z3501,Z1045,Z1045⟩,Z1581,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2418,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R Z3180 u54 54),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1236,Z3704,Z1236,Z1236⟩,Z1797⟩,⟨⟨Z189,Z2637,Z189,Z189⟩,⟨Z745,Z3291,Z745,Z745⟩,⟨Z1392,Z3854,Z1392,Z1392⟩,(R u40 Z1986 40)⟩,⟨⟨Z297,Z2804,Z297,Z297⟩,⟨Z942,Z3394,Z942,Z942⟩,Z1509,(R u105 Z2152 105)⟩,⟨⟨Z478,Z3016,Z478,Z478⟩,⟨(R Z1090 u81 81),Z3528,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1600,Z2331⟩⟩,⟨⟨⟨Z113,Z2458,Z113,Z113⟩,⟨Z648,Z3219,Z648,Z648⟩,⟨Z1253,Z3753,Z1253,Z1253⟩,(R u40 Z1831 40)⟩,⟨⟨(R u65 Z221 65),(R u49 Z2694 49),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z773 u80 80),Z3307,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1413,Z3871,Z1413,Z1413⟩,(R Z2027 u104 104)⟩,⟨⟨Z318,Z2827,Z318,Z318⟩,⟨(R Z983 u81 81),Z3434,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1536,(R u105 Z2209 105)⟩,⟨⟨(R Z510 u73 73),(R Z3049 u121 121),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1127,Z3561,Z1127,Z1127⟩,Z1637,Z2357⟩⟩,⟨⟨⟨Z149,(R u49 Z2524 49),Z149,Z149⟩,⟨Z680,Z3245,Z680,Z680⟩,⟨Z1314,Z3775,Z1314,Z1314⟩,(R Z1896 u33 33)⟩,⟨⟨Z257,(R u118 Z2764 118),Z257,Z257⟩,⟨Z791,Z3325,Z791,Z791⟩,⟨Z1439,Z3893,Z1439,Z1439⟩,(R u40 Z2045 40)⟩,⟨⟨Z342,(R u118 Z2870 118),Z342,Z342⟩,⟨(R Z1014 u24 24),Z3460,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1555,Z2239⟩,⟨⟨Z547,Z3078,Z547,Z547⟩,⟨Z1165,Z3616,Z1165,Z1165⟩,Z1727,Z2376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2401,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z581,(R Z3131 u57 57),Z581,Z581⟩,⟨Z1197,Z3670,Z1197,Z1197⟩,Z1765⟩,⟨⟨Z177,Z2600,Z177,Z177⟩,⟨(R Z723 u80 80),Z3273,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u25 Z1357 25),Z3829,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z1957⟩,⟨⟨Z285,Z2789,Z285,Z285⟩,⟨(R Z907 u17 17),Z3355,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1480 89),(R u41 Z2120 41)⟩,⟨⟨(R Z402 u104 104),Z2985,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1056,Z3508,Z1056,Z1056⟩,Z1585,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2425,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z618,(R u118 Z3189 118),Z618,Z618⟩,⟨Z1240,Z3713,Z1240,Z1240⟩,Z1801⟩,⟨⟨Z193,Z2641,Z193,Z193⟩,⟨Z749,Z3295,Z749,Z749⟩,⟨Z1401,Z3859,Z1401,Z1401⟩,Z2015⟩,⟨⟨Z302,Z2808,Z302,Z302⟩,⟨Z953,Z3412,Z953,Z953⟩,Z1513,(R u41 Z2171 41)⟩,⟨⟨(R Z483 u9 9),(R Z3020 u57 57),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1095,Z3534,Z1095,Z1095⟩,Z1604,Z2338⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z2485 u80 80) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z658,Z3225,Z658,Z658⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3759,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1842⟩,⟨⟨(R u65 Z231 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z779,Z3311,Z779,Z779⟩,⟨Z1427,Z3875,Z1427,Z1427⟩,(R u40 Z2033 40)⟩,⟨⟨Z323,Z2831,Z323,Z323⟩,⟨(R Z988 u81 81),Z3441,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1540,(R Z2221 u108 108)⟩,⟨⟨Z519,Z3055,Z519,Z519⟩,⟨(R u118 Z1134 118),Z3570,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1645,Z2364⟩⟩,⟨⟨⟨Z153,(R u49 Z2531 49),Z153,Z153⟩,⟨Z691,Z3256,Z691,Z691⟩,⟨(R u89 Z1318 89),Z3782,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1901⟩,⟨⟨Z262,(R u118 Z2771 118),Z262,Z262⟩,⟨Z795,Z3330,Z795,Z795⟩,⟨Z1443,Z3901,Z1443,Z1443⟩,(R u40 Z2049 40)⟩,⟨⟨Z346,Z2946,Z346,Z346⟩,⟨Z1023,Z3465,Z1023,Z1023⟩,Z1559,Z2243⟩,⟨⟨(R Z559 u73 73),(R Z3100 u116 116),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R Z1169 u24 24),Z3620,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1734 u33 33),Z2381⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z590,(R Z3152 u121 121),Z590,Z590⟩,⟨Z1228,Z3690,Z1228,Z1228⟩,Z1783⟩,⟨⟨Z181,(R u113 Z2615 113),Z181,Z181⟩,⟨Z735,Z3277,Z735,Z735⟩,⟨(R u89 Z1370 89),Z3842,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u118 Z1967 118)⟩,⟨⟨Z289,Z2793,Z289,Z289⟩,⟨Z922,Z3366,Z922,Z922⟩,(R u89 Z1490 89),(R u41 Z2125 41)⟩,⟨⟨Z459,(R Z2994 u121 121),Z459,Z459⟩,⟨(R Z1067 u17 17),Z3514,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1589,(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2429,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z633,(R u118 Z3198 118),Z633,Z633⟩,⟨Z1244,Z3722,Z1244,Z1244⟩,(R Z1813 u97 97)⟩,⟨⟨(R u1 Z200 1),Z2645,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z763,Z3299,Z763,Z763⟩,⟨Z1405,Z3863,Z1405,Z1405⟩,Z2019⟩,⟨⟨Z306,Z2816,Z306,Z306⟩,⟨(R Z960 u17 17),Z3418,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1517,(R u41 Z2181 41)⟩,⟨⟨Z498,Z3031,Z498,Z498⟩,⟨Z1112,Z3540,Z1112,Z1112⟩,(R Z1628 u24 24),Z2342⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2491 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z667 u73 73),Z3229,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3763,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨(R u65 Z238 65),(R u113 Z2718 113),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z783,Z3317,Z783,Z783⟩,⟨Z1431,Z3879,Z1431,Z1431⟩,(R u40 Z2037 40)⟩,⟨⟨Z331,Z2835,Z331,Z331⟩,⟨Z993,Z3447,Z993,Z993⟩,Z1545,Z2231⟩,⟨⟨Z529,Z3062,Z529,Z529⟩,⟨(R u118 Z1141 118),Z3578,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z1654,Z2368⟩⟩,⟨⟨⟨Z158,(R u118 (R u113 Z2554 113) 118),Z158,Z158⟩,⟨Z695,Z3261,Z695,Z695⟩,⟨(R u89 Z1323 89),Z3794,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1913⟩,⟨⟨Z266,(R u118 Z2775 118),Z266,Z266⟩,⟨Z883,Z3335,Z883,Z883⟩,⟨Z1447,Z3907,Z1447,Z1447⟩,(R u40 Z2056 40)⟩,⟨⟨Z351,Z2960,Z351,Z351⟩,⟨Z1036,Z3488,Z1036,Z1036⟩,Z1563,Z2276⟩,⟨⟨Z565,(R (R Z3104 u108 108) u116 116),Z565,Z565⟩,⟨(R Z1173 u24 24),Z3637,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1749,Z2386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2391,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z574,Z3113,Z574,Z574⟩,⟨Z1187,Z3649,Z1187,Z1187⟩,Z1754⟩,⟨⟨Z164,Z2575,Z164,Z164⟩,⟨Z704,Z3266,Z704,Z704⟩,⟨(R u25 Z1343 25),Z3821,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u40 Z1926 40)⟩,⟨⟨Z275,(R u118 Z2780 118),Z275,Z275⟩,⟨Z898,Z3340,Z898,Z898⟩,⟨(R u25 Z1464 25),Z3914,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u105 Z2101 105)⟩,⟨⟨(R u40 Z366 40),Z2965,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1041 u116 116),Z3496,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1571,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z605,Z3165,Z605,Z605⟩,⟨Z1233,Z3699,Z1233,Z1233⟩,(R Z1789 u33 33)⟩,⟨⟨Z186,Z2634,Z186,Z186⟩,⟨Z740,Z3282,Z740,Z740⟩,⟨(R u89 Z1381 89),Z3850,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1977⟩,⟨⟨Z294,Z2801,Z294,Z294⟩,⟨(R Z934 u81 81),Z3390,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1503,(R u105 Z2149 105)⟩,⟨⟨Z474,Z3005,Z474,Z474⟩,⟨Z1076,Z3524,Z1076,Z1076⟩,Z1597,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u40 Z2437 40),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z644 u9 9),(R u118 Z3204 118),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1249,Z3733,Z1249,Z1249⟩,(R u40 Z1824 40)⟩,⟨⟨(R u1 Z211 1),Z2652,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z770,Z3304,Z770,Z770⟩,⟨Z1410,Z3868,Z1410,Z1410⟩,(R Z2024 u104 104)⟩,⟨⟨Z314,Z2821,Z314,Z314⟩,⟨Z971,Z3430,Z971,Z971⟩,Z1529,Z2195⟩,⟨⟨Z504,Z3042,Z504,Z504⟩,⟨(R Z1120 u54 54),Z3557,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1633,Z2347⟩⟩,⟨⟨⟨Z146,(R u113 Z2511 113),Z146,Z146⟩,⟨Z677,Z3234,Z677,Z677⟩,⟨(R u25 Z1296 25),Z3771,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1880⟩,⟨⟨Z250,(R u113 Z2726 113),Z250,Z250⟩,⟨Z788,Z3322,Z788,Z788⟩,⟨Z1436,Z3884,Z1436,Z1436⟩,(R u40 Z2042 40)⟩,⟨⟨Z336,(R u40 Z2846 40),Z336,Z336⟩,⟨(R Z1010 u24 24),Z3455,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1551,Z2236⟩,⟨⟨Z543,Z3074,Z543,Z543⟩,⟨Z1162,Z3613,Z1162,Z1162⟩,Z1712,Z2373⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2398,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z578,Z3120,Z578,Z578⟩,⟨Z1194,Z3665,Z1194,Z1194⟩,(R Z1761 u97 97)⟩,⟨⟨Z174,(R u49 Z2586 49),Z174,Z174⟩,⟨(R Z719 u80 80),Z3270,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u25 Z1354 25),Z3826,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1949 u54 54)⟩,⟨⟨Z282,(R u118 Z2785 118),Z282,Z282⟩,⟨Z902,Z3347,Z902,Z902⟩,(R u89 Z1474 89),Z2117⟩,⟨⟨Z385,(R Z2971 u57 57),Z385,Z385⟩,⟨Z1046,Z3503,Z1046,Z1046⟩,Z1582,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z615 u108 108),Z3181,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1237,Z3706,Z1237,Z1237⟩,Z1798⟩,⟨⟨Z190,Z2638,Z190,Z190⟩,⟨Z746,Z3292,Z746,Z746⟩,⟨Z1394,Z3855,Z1394,Z1394⟩,(R u40 Z1987 40)⟩,⟨⟨Z298,Z2805,Z298,Z298⟩,⟨Z943,Z3395,Z943,Z943⟩,Z1510,(R u105 Z2153 105)⟩,⟨⟨Z479,Z3017,Z479,Z479⟩,⟨(R Z1091 u81 81),Z3530,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1601,Z2332⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z652,Z3221,Z652,Z652⟩,⟨(R u25 Z1256 25),Z3755,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u40 Z1835 40)⟩,⟨⟨(R u65 Z225 65),(R u49 Z2699 49),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z774 u80 80),Z3308,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1414,Z3872,Z1414,Z1414⟩,(R Z2028 u104 104)⟩,⟨⟨Z319,Z2828,Z319,Z319⟩,⟨(R Z984 u81 81),Z3436,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1537,(R u105 Z2210 105)⟩,⟨⟨Z512,(R Z3051 u121 121),Z512,Z512⟩,⟨(R u118 Z1128 118),Z3564,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1639,Z2358⟩⟩,⟨⟨⟨Z150,(R u49 Z2525 49),Z150,Z150⟩,⟨Z681,Z3246,Z681,Z681⟩,⟨(R u89 Z1315 89),Z3776,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1897 u33 33)⟩,⟨⟨Z258,(R u118 Z2768 118),Z258,Z258⟩,⟨Z792,Z3326,Z792,Z792⟩,⟨Z1440,Z3896,Z1440,Z1440⟩,(R u40 Z2046 40)⟩,⟨⟨Z343,Z2875,Z343,Z343⟩,⟨(R Z1015 u24 24),Z3462,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1556,Z2240⟩,⟨⟨Z548,Z3082,Z548,Z548⟩,⟨Z1166,Z3617,Z1166,Z1166⟩,Z1728,Z2378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2402,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z586,Z3133,Z586,Z586⟩,⟨Z1198,Z3672,Z1198,Z1198⟩,Z1770⟩,⟨⟨Z178,(R u113 Z2612 113),Z178,Z178⟩,⟨Z724,Z3274,Z724,Z724⟩,⟨Z1366,Z3830,Z1366,Z1366⟩,(R u118 Z1958 118)⟩,⟨⟨Z286,Z2790,Z286,Z286⟩,⟨(R Z908 u17 17),Z3359,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1484 89),(R u41 Z2121 41)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2986,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1057,Z3509,Z1057,Z1057⟩,Z1586,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z620,(R u118 Z3192 118),Z620,Z620⟩,⟨Z1241,Z3716,Z1241,Z1241⟩,Z1808⟩,⟨⟨Z194,Z2642,Z194,Z194⟩,⟨Z750,Z3296,Z750,Z750⟩,⟨Z1402,Z3860,Z1402,Z1402⟩,Z2016⟩,⟨⟨Z303,Z2810,Z303,Z303⟩,⟨Z954,Z3413,Z954,Z954⟩,Z1514,(R u41 Z2172 41)⟩,⟨⟨(R Z484 u9 9),(R Z3023 u57 57),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1100,Z3536,Z1100,Z1100⟩,Z1605,Z2339⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2486 u80 80) u104 104) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z659,Z3226,Z659,Z659⟩,⟨(R u89 Z1272 89),Z3760,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1848⟩,⟨⟨(R u65 Z232 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z780,Z3312,Z780,Z780⟩,⟨Z1428,Z3876,Z1428,Z1428⟩,(R u40 Z2034 40)⟩,⟨⟨Z328,Z2832,Z328,Z328⟩,⟨Z989,Z3443,Z989,Z989⟩,Z1541,Z2228⟩,⟨⟨Z520,Z3056,Z520,Z520⟩,⟨(R u118 Z1136 118),Z3572,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1647,Z2365⟩⟩,⟨⟨⟨Z154,(R u49 Z2532 49),Z154,Z154⟩,⟨Z692,Z3258,Z692,Z692⟩,⟨(R u89 Z1320 89),Z3783,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1906⟩,⟨⟨Z263,(R u118 Z2772 118),Z263,Z263⟩,⟨Z796,Z3331,Z796,Z796⟩,⟨Z1444,Z3902,Z1444,Z1444⟩,(R u40 Z2050 40)⟩,⟨⟨Z347,Z2957,Z347,Z347⟩,⟨Z1027,Z3467,Z1027,Z1027⟩,Z1560,Z2244⟩,⟨⟨(R Z560 u73 73),(R Z3101 u108 108),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R Z1170 u24 24),Z3632,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1735 u33 33),Z2382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2411,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z591,(R Z3154 u121 121),Z591,Z591⟩,⟨Z1229,Z3691,Z1229,Z1229⟩,Z1784⟩,⟨⟨Z182,(R u113 Z2616 113),Z182,Z182⟩,⟨Z736,Z3278,Z736,Z736⟩,⟨(R u89 Z1371 89),Z3845,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1968⟩,⟨⟨Z290,Z2794,Z290,Z290⟩,⟨Z923,Z3372,Z923,Z923⟩,(R u89 Z1492 89),(R u41 Z2126 41)⟩,⟨⟨Z470,(R Z2996 u121 121),Z470,Z470⟩,⟨(R Z1068 u17 17),Z3515,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1593,(R u105 Z2314 105)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2430,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z634,(R u118 Z3199 118),Z634,Z634⟩,⟨Z1245,Z3724,Z1245,Z1245⟩,(R Z1815 u97 97)⟩,⟨⟨(R u1 Z201 1),Z2646,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z765,Z3300,Z765,Z765⟩,⟨Z1406,Z3864,Z1406,Z1406⟩,Z2020⟩,⟨⟨Z307,Z2817,Z307,Z307⟩,⟨(R Z962 u17 17),Z3420,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1518,(R u41 Z2182 41)⟩,⟨⟨Z499,Z3032,Z499,Z499⟩,⟨(R Z1116 u24 24),Z3542,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1629,Z2343⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2495 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z669 u73 73),Z3230,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1288,Z3764,Z1288,Z1288⟩,(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨⟨(R u65 Z239 65),(R u113 Z2719 113),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z784,Z3318,Z784,Z784⟩,⟨Z1432,Z3880,Z1432,Z1432⟩,(R u40 Z2038 40)⟩,⟨⟨Z332,Z2837,Z332,Z332⟩,⟨Z997,Z3449,Z997,Z997⟩,Z1546,Z2232⟩,⟨⟨Z530,Z3066,Z530,Z530⟩,⟨Z1142,Z3579,Z1142,Z1142⟩,(R Z1655 u80 80),Z2369⟩⟩,⟨⟨⟨Z159,(R u118 (R u113 Z2555 113) 118),Z159,Z159⟩,⟨Z696,Z3262,Z696,Z696⟩,⟨(R u89 Z1324 89),Z3803,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z1918 u97 97)⟩,⟨⟨Z267,(R u118 Z2776 118),Z267,Z267⟩,⟨Z894,Z3336,Z894,Z894⟩,⟨(R u25 Z1452 25),Z3908,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u41 Z2085 41)⟩,⟨⟨Z352,Z2961,Z352,Z352⟩,⟨(R Z1037 u116 116),Z3489,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1567,(R u41 Z2277 41)⟩,⟨⟨Z567,Z3105,Z567,Z567⟩,⟨Z1175,Z3639,Z1175,Z1175⟩,Z1750,Z2387⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700251 ok700251)
