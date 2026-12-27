import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s688399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (lf 990878240020267148) (lf 106115624272048) (lf 15369543845)) (node (node (lf 110512261243017) (lf 3342711) (lf 110512261243017) (lf 110512261243017)) (lf 10847144912192706764806) (lf 12249124496039062568972) (lf 140203907735787)) (node (lf 43432789794823) (lf 132503030833297) (lf 5973401623) (lf 8523800671)) (node (lf 47832447049751) (lf 4228358203) (lf 139103322218653) (lf 3227927))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (lf 87421577519247) (lf 125908377215173) (lf 7047274569)) (node (node (lf 11476787339) (lf 1376296) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 12322920488879339913230) (lf 132507191877809)) (node (lf 7600842271574581174410) (lf 4094074917) (lf 6510288983) (lf 1040497)) (node (lf 48932092846103) (lf 68723570860077) (lf 69825364451359) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (lf 35736342749201) (lf 1035945575865442438) (lf 7181262891)) (node (lf 42334217674757) (lf 59927477723179) (lf 123709085556881) (lf 140204310323415)) (node (lf 936845489248256140) (lf 4228309015) (lf 123709622509721) (lf 3260675)) (node (lf 972878684850667668) (lf 35738356211759) (lf 1008928926440472734) (lf 3309867))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 22541666230281) (lf 22541666230281)) (lf 55528357404677) (lf 58829174317131) (lf 59930162339885)) (node (lf 7527046280383705464964) (lf 8781505959783715651750) (lf 5973385237) (lf 140204713140459)) (node (lf 99516339658901) (lf 31339638497305) (lf 53332555816989) (lf 3358987)) (node (lf 102815008776331) (lf 106115691372719) (lf 1892581) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 1302559) (lf 1613893) (lf 7986815079)) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005338443943) (lf 121510062301325) (lf 140203907735759)) (node (lf 113809185431691) (lf 132504104607889) (lf 14967054551) (lf 140204578889919)) (node (lf 100615985504407) (lf 3959775259) (lf 1008927826794610844) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (lf 122608365592727) (lf 1026937276696404100) (lf 7047258185)) (node (node (lf 13624500363) (lf 1638472) (lf 13624500363) (lf 13624500363)) (lf 32438747488267) (lf 8781650092566125265038) (lf 132507124760752)) (node (lf 10035172900632860393480) (lf 93091568025198314593222676) (lf 5973401625) (lf 1024113)) (node (lf 84626873552489231146975240) (lf 35738221912093) (lf 69825364353055) (lf 3309861))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 35736342732817) (lf 12101532535098123534344) (lf 16040943787)) (node (lf 95118293049483) (lf 11068532865973856059404) (lf 132505178546321) (lf 135805122822326)) (node (lf 15944596496389) (lf 12416639143) (lf 119311307448473) (lf 3326211)) (node (lf 17044376608779) (lf 34638576082975) (lf 12986944728738600517664) (lf 3506477))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 84122371432583) (lf 84122371432583)) (lf 125906229469349) (lf 12175328519691929477130) (lf 62129856929839)) (node (lf 1171471) (lf 97318524526761) (lf 102762974726248130400518164) (lf 138555311341754)) (node (lf 117110136316053) (lf 4362543145) (lf 53332555767837) (lf 3408145)) (node (lf 1286173) (lf 140200686117039) (lf 1876069) (lf 3326269)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (lf 52231030431771) (lf 55530236715013) (lf 7449927719)) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (lf 10920940888539839889416) (lf 990904631520952460) (lf 140203773485231)) (node (lf 96217938911371) (lf 483383) (lf 14967038151) (lf 140203773386943)) (node (lf 100615985488007) (lf 16845889723) (lf 53332690034719) (lf 3244315))) (node (node (node (lf 4764803079) (lf 3539279) (lf 4764803079) (lf 4764803079)) (lf 999903581552459918) (lf 56630151028807) (lf 7584161833)) (node (node (lf 42332338626571) (lf 1966192) (lf 42332338626571) (lf 42332338626571)) (lf 102816082665643) (lf 123709085573321) (lf 139104664461525)) (node (lf 1224996691971784712) (lf 12148056213) (lf 5973385289) (lf 925761)) (node (lf 84628054252200188107210760) (lf 68723570810925) (lf 140202833862871) (lf 3309863))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (lf 53330676293649) (lf 114912455598217) (lf 62129722712141)) (node (lf 95118293082253) (lf 95119165653132) (lf 712789) (lf 860249)) (node (lf 46730922074117) (lf 1515577) (lf 6241869899) (lf 3424517)) (node (lf 50031738724379) (lf 69823216672815) (lf 1013431976714764496) (lf 3457327))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 128656686538890) (lf 62129856700463)) (node (lf 17043571204103) (lf 132503030849705) (lf 14564368533) (lf 8389566557)) (node (lf 1237015) (lf 106115288719513) (lf 51132995575837) (lf 3522833)) (node (lf 33537319477269) (lf 140200551833759) (lf 7852630117) (lf 3350935)))) (node (node (node (node (lf 4630814725) (lf 3457353) (lf 4630814725) (lf 4630814725)) (lf 86441664234464075638292494) (lf 11953940565911115702276) (lf 16040911047)) (node (node (lf 10403029131) (lf 1179664) (lf 10403029131) (lf 10403029131)) (lf 792726454291169416) (lf 61029271330887) (lf 9372022478413690945710)) (node (lf 113811198828687) (lf 1532087) (lf 16577650839) (lf 1148555359906676926)) (node (lf 963870386419851398) (lf 1126004372998013082) (lf 53332689936415) (lf 3391773))) (node (node (node (lf 79187223900077411688054791) (lf 3277139) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 53328528793629) (lf 12027736550504451858438) (lf 7315742795)) (node (lf 24740957921293) (lf 1053944579064422538) (lf 132505178595473) (lf 134705476960436)) (node (lf 114908697043081) (lf 4228325431) (lf 53332287234073) (lf 3187075)) (node (lf 101715094462601) (lf 95509714816837451367415836) (lf 140202833862815) (lf 3506473))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 22541129293829) (lf 22541129293829)) (lf 55528357437477) (lf 972891882211819656) (lf 62129722662989)) (node (lf 112711552835717) (lf 11142328842320922066958) (lf 1761493) (lf 2056315)) (node (lf 46732801122309) (lf 3825655833) (lf 6107521051) (lf 3547567)) (node (lf 10404369013426366930954) (lf 96114251522628260181950494) (lf 123709823844560) (lf 3195187))) (node (node (node (lf 110510650499205) (lf 3342709) (lf 110510650499205) (lf 110510650499205)) (lf 30239321546759) (lf 59929625469003) (lf 69826438291503)) (node (lf 43433863553039) (lf 106114751766697) (lf 16443416773) (lf 139105000128732)) (node (lf 30238247673863) (lf 101716973658265) (lf 139103322218709) (lf 3293461)) (node (lf 85837127663781805736280076) (lf 4362575929) (lf 6778560549) (lf 3473729))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (lf 120956816408724) (lf 12953567416) (lf 134155788124324)) (node (node (lf 6198790635083801870468) (lf 3424633) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10847144912193109417990) (lf 12249124504285601153036) (lf 132507192090831)) (node (lf 43433863536647) (lf 106114751733905) (lf 6376054855) (lf 8523604031)) (node (lf 10256777044238889312262) (lf 4094124075) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (lf 105014032031895) (lf 117111478853765) (lf 7047274537)) (node (node (lf 13624270987) (lf 1409068) (lf 13624270987) (lf 13624270987)) (lf 32438747504683) (lf 131405666967695) (lf 16175186128)) (node (lf 7600842271574581174406) (lf 4094074901) (lf 53332287348761) (lf 1040481)) (node (lf 48929945329673) (lf 68723570860061) (lf 69825364418639) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3211615) (lf 11208351879) (lf 11208351879)) (lf 53328528793617) (lf 1646665) (lf 109412288176133265261412394)) (node (lf 42334217805837) (lf 59927477723173) (lf 132505178579089) (lf 140204310323383)) (node (lf 936845489248256136) (lf 3691307031) (lf 119311441666201) (lf 3285391)) (node (lf 972878684850667656) (lf 35738356211743) (lf 1144036915261587614) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 3506539) (lf 40133852274697) (lf 40133852274697)) (lf 10773348927599102173188) (lf 43435877294091) (lf 68726792233005)) (node (lf 7527046286980976582794) (lf 8781505959783715651726) (lf 6241820741) (lf 140204713140411)) (node (lf 117108525703317) (lf 3825639465) (lf 51133398229021) (lf 3391755)) (node (lf 86871888846986) (lf 106115691372703) (lf 1925349) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (lf 34636696870935) (lf 46734412161093) (lf 7047274567)) (node (node (lf 1138699) (lf 3309947) (lf 1138699) (lf 1138699)) (lf 1035927981531652230) (lf 990906280989769924) (lf 140203907735727)) (node (lf 87420906365063) (lf 8855234388183685070992) (lf 14564384967) (lf 140204578824415)) (node (lf 118208171548823) (lf 94905178124558541550600218) (lf 1135028616360984732) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 855771350710796430) (lf 1026937276964839556) (lf 7047258153)) (node (node (lf 1155085) (lf 1671244) (lf 1155085) (lf 1155085)) (lf 58827026554891) (lf 123709085573325) (lf 16174940336)) (node (lf 10035172900632860393480) (lf 12416622757) (lf 53332287332425) (lf 1024097)) (node (lf 84628054144109948558278664) (lf 68723839311917) (lf 105785658228184424664186958) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (lf 53328528777233) (lf 12101532535098123517960) (lf 16846250187)) (node (lf 112710479093899) (lf 11068532865973856010252) (lf 132506252353681) (lf 958553)) (node (lf 29139004497941) (lf 12416639127) (lf 123709622395033) (lf 3350935)) (node (lf 32437673631771) (lf 69823216705583) (lf 123710025212121) (lf 3522861))) (node (node (node (lf 92918464454791) (lf 3408241) (lf 92918464454791) (lf 92918464454791)) (lf 810742502202318980) (lf 12175328519692063694858) (lf 62129856897103)) (node (lf 17043571204107) (lf 106114751783085) (lf 14832836821) (lf 139654822969530)) (node (lf 117108525670533) (lf 4362543129) (lf 68725987057741) (lf 3440913)) (node (lf 15944730714125) (lf 140200686117023) (lf 7315726437) (lf 3211583)))) (node (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (lf 52228882882575) (lf 46734412128261) (lf 7986798663)) (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (lf 10920940896786378440712) (lf 990906280989720716) (lf 140203773452463)) (node (lf 113810124955787) (lf 168229171806260) (lf 16577716439) (lf 1148555360443678942)) (node (lf 118208171532423) (lf 12550758555) (lf 53332690001999) (lf 3277083))) (node (node (node (lf 2617434119) (lf 3162451) (lf 2617434119) (lf 2617434119)) (lf 999903581552427150) (lf 43435608825863) (lf 62129453998121)) (node (node (lf 24740957888523) (lf 2064508) (lf 24740957888523) (lf 24740957888523)) (lf 96218878664843) (lf 132505178595529) (lf 139104664461493)) (node (lf 1224996691971768328) (lf 16443154597) (lf 48933972287513) (lf 794689)) (node (lf 84628054252200188107194376) (lf 68723570810909) (lf 123710025162911) (lf 3326247))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 40133852209159) (lf 40133852209159)) (lf 1351717) (lf 972891882211819716) (lf 62129722712109)) (node (lf 112710479126669) (lf 96768634421388) (lf 745557) (lf 860217)) (node (lf 29139004465157) (lf 4362543159) (lf 6241869851) (lf 3449251)) (node (lf 32437673615371) (lf 69823216672799) (lf 123709958095064) (lf 3506479))) (node (node (node (lf 110512261111943) (lf 3539313) (lf 110512261111943) (lf 110512261111943)) (lf 30239724216359) (lf 1679437) (lf 69826438324303)) (node (lf 25839664226311) (lf 106114751783057) (lf 14832804037) (lf 68727329235005)) (node (lf 17044108140551) (lf 101717107875993) (lf 68725718556701) (lf 3178773)) (node (lf 51131384569877) (lf 140200551768223) (lf 7315693637) (lf 3375425)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3244363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 86441664369572614550798358) (lf 117111747322053) (lf 1108016365720617126)) (node (node (lf 11476770955) (lf 1245208) (lf 11476770955) (lf 11476770955)) (lf 828755251310133384) (lf 12322848423038629232654) (lf 1974385)) (node (lf 6420178585566483398790) (lf 12483739828) (lf 9076798002144061472918) (lf 1148553160883421374)) (node (lf 1253401) (lf 35738222026797) (lf 69825498701855) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3293523) (lf 9597689991) (lf 9597689991)) (lf 18144022437905) (lf 12027736550504854511622) (lf 7315742763)) (node (lf 42333143965709) (lf 1417261) (lf 123709085556937) (lf 2023543)) (node (lf 114910844559501) (lf 3825655847) (lf 6510288921) (lf 3195139)) (node (lf 119309428007063) (lf 1564735) (lf 122609976598687) (lf 3522857))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 40133315338245) (lf 40133315338245)) (lf 29139809902597) (lf 972891882211803272) (lf 62129722662957)) (node (lf 112711552966797) (lf 11142328850567594852366) (lf 1753300) (lf 69827243499579)) (node (lf 10182981059645284720644) (lf 35737953542185) (lf 104576584825608357357895706) (lf 3358983)) (node (lf 10404369013426501148682) (lf 106115691405487) (lf 843877) (lf 3227955))) (node (node (node (lf 92919001325701) (lf 3211639) (lf 92919001325701) (lf 92919001325701)) (lf 56627600613383) (lf 59929625468997) (lf 61029808201775)) (node (lf 25840603750411) (lf 132503030833321) (lf 14295802005) (lf 16980590812)) (node (lf 47830433718279) (lf 106115288604825) (lf 123709890928797) (lf 3326229)) (node (lf 85837127663781805736230924) (lf 4362575905) (lf 107598678076773038304034852) (lf 3522881))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (lf 120956816408716) (lf 12953567408) (lf 1892455)) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 100617059377319) (lf 12249124504285601103884) (lf 140203907735783)) (node (lf 43433863667727) (lf 132504104607913) (lf 6376054807) (lf 69827243663423)) (node (lf 10256777044239291965446) (lf 4094124059) (lf 139103053717661) (lf 3293463))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (lf 122606218076303) (lf 125908377247941) (lf 57731273269289)) (node (node (lf 11476885643) (lf 1425454) (lf 11476885643) (lf 11476885643)) (lf 25841543503883) (lf 131406606491847) (lf 16175186096)) (node (lf 7600842271574514024582) (lf 3557072917) (lf 5973401673) (lf 1040449)) (node (lf 48932092846101) (lf 35738221977645) (lf 52232641437727) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3244383) (lf 11208417415) (lf 11208417415)) (lf 18143888220177) (lf 12101460469257547055112) (lf 16846282987)) (node (lf 86321394720907) (lf 11068316684945203691532) (lf 132506252353737) (lf 140204310192311)) (node (lf 936845489248239752) (lf 7986405399) (lf 123709622493385) (lf 3293443)) (node (lf 972878684850651272) (lf 35738356146207) (lf 1843297) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3260783) (lf 40134926016521) (lf 40134926016521)) (lf 10773348927599370608644) (lf 50032947060747) (lf 1957999)) (node (lf 7527046286980775231620) (lf 8781505959783715618958) (lf 7852433477) (lf 139105067163835)) (node (lf 99516071190661) (lf 3825639449) (lf 68725718605853) (lf 3490059)) (node (lf 102265051635850) (lf 140200686117047) (lf 1925351) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1138823) (lf 1138823)) (lf 52228882915351) (lf 55530505183301) (lf 7047274535)) (node (node (lf 2885787659) (lf 3342715) (lf 2885787659) (lf 2885787659)) (lf 1384489) (lf 936861435992506508) (lf 132507191861423)) (node (lf 113810124972175) (lf 450613) (lf 16577667287) (lf 140204578824383)) (node (lf 118207768879239) (lf 12819325099) (lf 1826911) (lf 3473689))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (lf 999886538786652302) (lf 1630279) (lf 57731139051561)) (node (node (lf 15944059559947) (lf 1687630) (lf 15944059559947) (lf 15944059559947)) (lf 10994736881380184383498) (lf 132505178595533) (lf 2007157)) (node (lf 1224988445433233416) (lf 12416622741) (lf 6510288981) (lf 1024065)) (node (lf 84628054252200188107210772) (lf 68723839311901) (lf 105785658228184424664186910) (lf 3211559))) (node (node (node (lf 22541129293831) (lf 3473761) (lf 22541129293831) (lf 22541129293831)) (lf 35736342700049) (lf 114912455614661) (lf 16846250155)) (node (lf 112711552835723) (lf 96768634470564) (lf 8265082710607389065360) (lf 7852597305)) (node (lf 46731190542357) (lf 16577405111) (lf 977398781112287384) (lf 3391749)) (node (lf 50029859676187) (lf 69823216705567) (lf 123710025212113) (lf 3359023))) (node (node (node (lf 110510650499207) (lf 3441009) (lf 110510650499207) (lf 110510650499207)) (lf 1026919682631073957) (lf 113813212455051) (lf 62129856897071)) (node (lf 25839664226315) (lf 132503030849709) (lf 14564368581) (lf 2072701)) (node (lf 954862087250813060) (lf 3825541145) (lf 53332555702301) (lf 3457297)) (node (lf 51129237069845) (lf 105015911243935) (lf 7047258181) (lf 3244351)))) (node (node (node (node (lf 2483200005) (lf 3408201) (lf 2483200005) (lf 2483200005)) (lf 52231030431767) (lf 55530505150469) (lf 6912794663)) (node (node (lf 80396297311661228071944203) (lf 3178881) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 10920940896786378424328) (lf 1695823) (lf 140203773255855)) (node (lf 96217938911367) (lf 1499317) (lf 16577650887) (lf 1148555360443678910)) (node (lf 118209782210711) (lf 16845856939) (lf 53332690001951) (lf 3293467))) (node (node (node (lf 4764917767) (lf 3195219) (lf 4764917767) (lf 4764917767)) (lf 18144022470681) (lf 47833655336967) (lf 7047028777)) (node (node (lf 15944059559941) (lf 2080894) (lf 15944059559941) (lf 15944059559941)) (lf 129204361732267) (lf 132506252353743) (lf 139104664330421)) (node (lf 114910844559503) (lf 16443154581) (lf 5973385241) (lf 14167666970339222224960)) (node (lf 101715094462613) (lf 68723570745373) (lf 140202833862863) (lf 3424553))) (node (node (node (lf 40134925950983) (lf 3195235) (lf 40134925950983) (lf 40134925950983)) (lf 29140078370853) (lf 936859236700815496) (lf 68726792478765)) (node (lf 95118293049477) (lf 1433647) (lf 745559) (lf 729145)) (node (lf 46731190509573) (lf 31339772715033) (lf 6376087627) (lf 3482023)) (node (lf 50029859659787) (lf 69823216607263) (lf 123709958095056) (lf 3522863))) (node (node (node (lf 84122371432581) (lf 3178869) (lf 84122371432581) (lf 84122371432581)) (lf 25841275035655) (lf 51132458688581) (lf 69826438324271)) (node (lf 25840603766799) (lf 132504104607919) (lf 16443482325) (lf 114852565098911132447113276)) (node (lf 30238650343447) (lf 106115288703145) (lf 68725718491165) (lf 3195157)) (node (lf 85835946946058649289785356) (lf 9371806279240076607646) (lf 7315693605) (lf 3408193)))) (node (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (lf 86441664369572614550798350) (lf 125907840344261) (lf 7584161895)) (node (node (lf 13624254603) (lf 1277980) (lf 13624254603) (lf 13624254603)) (lf 828759099802173576) (lf 12322920480632667160590) (lf 7584211053)) (node (lf 7600770206283894702214) (lf 1482805) (lf 1777753) (lf 1040509)) (node (lf 13745439023113) (lf 35738222026781) (lf 69825364451407) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3342675) (lf 10134560903) (lf 10134560903)) (lf 35736342749209) (lf 118211393167559) (lf 7449960523)) (node (lf 42334217707533) (lf 33538124898341) (lf 132505178579145) (lf 8523800679)) (node (lf 114910844559497) (lf 3825655831) (lf 5973286937) (lf 3219847)) (node (lf 828746454143238280) (lf 35738356244527) (lf 140202699579551) (lf 3244331))) (node (node (node (lf 40133852209157) (lf 3342691) (lf 40133852209157) (lf 40133852209157)) (lf 55528894308389) (lf 1663051) (lf 68727060930605)) (node (lf 6346382602072256233604) (lf 11142328850567594819598) (lf 1744981) (lf 13946306041455445884986)) (node (lf 10182981059645553156100) (lf 35737953542169) (lf 1810525) (lf 3383707)) (node (lf 87421711769739) (lf 106115691405471) (lf 876645) (lf 3277107))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 30239724199943) (lf 12249124504285601153092) (lf 69826438094895)) (node (lf 43432789794827) (lf 106114751766673) (lf 16443416725) (lf 16980541660)) (node (lf 30238650327047) (lf 833265998702641304) (lf 139103322218701) (lf 3162391)) (node (lf 121506572230805) (lf 11806208975238779568160) (lf 16443547845) (lf 3547567))))) (node (node (node (node (node (lf 141837671120900) (lf 3162439) (lf 141837671120900) (lf 141837671120900)) (lf 120956816359564) (lf 12953518256) (lf 7449944167)) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218610196615) (lf 121510062301381) (lf 132507192058063)) (node (lf 87420906365067) (lf 132503030800529) (lf 5839052823) (lf 140204578889967)) (node (lf 87421443301511) (lf 4228341787) (lf 139103053652125) (lf 3326231))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (lf 122606218043535) (lf 954875284611965060) (lf 7584161893)) (node (node (lf 13624369291) (lf 1572928) (lf 13624369291) (lf 13624369291)) (lf 58827026571307) (lf 8781650092566125297862) (lf 132507124760752)) (node (lf 1187857) (lf 7852171285) (lf 48934106505241) (lf 8523620417)) (node (lf 48932092911641) (lf 35738221977629) (lf 69825364418591) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35736342732825) (lf 12101532526851584983048) (lf 16040943819)) (node (lf 95117487743115) (lf 11068532857727317475340) (lf 123709085524113) (lf 139654554370230)) (node (lf 1220629) (lf 12819308727) (lf 123709622493337) (lf 3318163)) (node (lf 1269787) (lf 69823350956079) (lf 6510338141) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (lf 125905692598437) (lf 58829040082955) (lf 62129856929871)) (node (lf 7527046286980976582788) (lf 8781505959233624260750) (lf 5704818709) (lf 140204578791611)) (node (lf 117108257235077) (lf 35737953443865) (lf 53332555767885) (lf 3375377)) (node (lf 102265185853578) (lf 106115691307167) (lf 15705358564) (lf 3178813)))) (node (node (node (node (lf 9262121092) (lf 3293511) (lf 9262121092) (lf 9262121092)) (lf 52228882915343) (lf 42336097181701) (lf 7986864231)) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (lf 10920724715757726105608) (lf 990906280989769868) (lf 140203773485263)) (node (lf 113811198713999) (lf 483381) (lf 14564384919) (lf 140204578693311)) (node (lf 118209782161559) (lf 12819325083) (lf 53332690034767) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3490127) (lf 1543577607) (lf 1543577607)) (lf 999903581552459926) (lf 47834058006599) (lf 7584161865)) (node (node (lf 24740152582155) (lf 1835104) (lf 24740152582155) (lf 24740152582155)) (lf 10994736881380318601226) (lf 114912858316945) (lf 13724936101521842143284)) (node (lf 1224996691971784716) (lf 16443187381) (lf 53332287332377) (lf 925793)) (node (lf 84628054252196339615170568) (lf 33538661785629) (lf 123710025162959) (lf 3260711))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 40133315338247) (lf 40133315338247)) (lf 53328528744465) (lf 119311039013061) (lf 15772246187)) (node (lf 86321394720901) (lf 96768634470540) (lf 8855378520966094717072) (lf 7852466233)) (node (lf 29138736029701) (lf 16577388695) (lf 6376104027) (lf 3416479)) (node (lf 50029725442059) (lf 34638307647519) (lf 123709890961617) (lf 3440943))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 1026919682362613892) (lf 128656552321162) (lf 69826572574767)) (node (lf 43431850270731) (lf 106114751783081) (lf 16443449557) (lf 68727731888189)) (node (lf 954862087519248516) (lf 106115288719529) (lf 68725987057693) (lf 3490065)) (node (lf 51131384569883) (lf 140200551866527) (lf 7047258149) (lf 3326271)))) (node (node (node (node (lf 4630683653) (lf 3424585) (lf 4630683653) (lf 4630683653)) (lf 86440483642843358226989070) (lf 11953940565910847266820) (lf 16577847527)) (node (node (lf 9597722763) (lf 3211649) (lf 9597722763) (lf 9597722763)) (lf 101716705222793) (lf 52232104534087) (lf 8855513644349823500462)) (node (lf 113810124955783) (lf 1532085) (lf 14430036119) (lf 1148555360443547838)) (node (lf 963870386017198214) (lf 16845856923) (lf 69825498701903) (lf 3326235))) (node (node (node (lf 4765048839) (lf 3227987) (lf 4765048839) (lf 4765048839)) (lf 18144022470673) (lf 56629748359175) (lf 7449976939)) (node (lf 42332338626565) (lf 1053944578930204810) (lf 123709085573265) (lf 138554908508340)) (node (lf 97316510998665) (lf 1499191) (lf 6510288969) (lf 3162371)) (node (lf 119307280507029) (lf 95509714830349899919687724) (lf 123710025097375) (lf 3457321))) (node (node (node (lf 13745036271621) (lf 3228003) (lf 13745036271621) (lf 13745036271621)) (lf 24741763391493) (lf 972888033719779464) (lf 59930564993069)) (node (lf 112710479093893) (lf 11142112669538808283150) (lf 185823505596500) (lf 13872483031964266987576)) (node (lf 46732801187861) (lf 3825655849) (lf 6376087579) (lf 3522821)) (node (lf 50031738740763) (lf 96114251527134608856891422) (lf 123709958062288) (lf 3162419))) (node (node (node (lf 92918464454789) (lf 3195253) (lf 92918464454789) (lf 92918464454789)) (lf 56628003282983) (lf 42336231399437) (lf 61030076637231)) (node (lf 43432789811215) (lf 132503030849681) (lf 14832803989) (lf 16980590836)) (node (lf 47830836387863) (lf 106115288703129) (lf 123709890928845) (lf 3277077)) (node (lf 85837127537679366701088780) (lf 4362592317) (lf 7852564517) (lf 3440961)))) (node (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 86441664369572614550765582) (lf 112713432342661) (lf 62129454243881)) (node (node (lf 10403045515) (lf 1294366) (lf 10403045515) (lf 10403045515)) (lf 828759099802157192) (lf 12322920488879339945998) (lf 1657386792662171752)) (node (lf 7600842263877932630150) (lf 3825639445) (lf 53332287348809) (lf 8523849841)) (node (lf 48929945346069) (lf 33539064438813) (lf 52232909873183) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (lf 53328528793625) (lf 127007083520135) (lf 7449960491)) (node (lf 24740957888517) (lf 59926403964965) (lf 132506252353741) (lf 13798732086115580952630)) (node (lf 792713258540826760) (lf 4228309031) (lf 123709622509769) (lf 3227907)) (node (lf 972861642219094152) (lf 35738356244511) (lf 140202699514015) (lf 3260715))) (node (node (node (lf 40134925950981) (lf 3539301) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969221) (lf 50033081294923) (lf 62129722466349)) (node (lf 7526974222789667537028) (lf 131403519221903) (lf 5973385285) (lf 13946306041455445753914)) (node (lf 86321931657349) (lf 4362543157) (lf 53332555817037) (lf 3424519)) (node (lf 102815008792731) (lf 140200686117051) (lf 194620672491620) (lf 3309875))) (node (node (node (lf 110512261111941) (lf 3277175) (lf 110512261111941) (lf 110512261111941)) (lf 56628003266567) (lf 12249052438445024641036) (lf 110621361578709332567834702)) (node (lf 25840603750407) (lf 132504104607917) (lf 1761367) (lf 2089087)) (node (lf 47830836371463) (lf 1531963) (lf 123709890863261) (lf 3211543)) (node (lf 86321998758028) (lf 106115691389105) (lf 16443547813) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p688399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e40c286af119a1df242bc8b1113e229c11485d70ba622ac44d84c51152018c25a88ad0aba14f442b82f5060a0bfc35086c7114a228445188b501f20db431a80bd07d61c6c38c812d0d761da43b5874f0ea6208c3da881711060a54149844908961b5c1298275085e1024356860310b222cc33189538c36120a42cc8e10dc21b042f34857913614f4031888f114218d420283bb07ce0fac45288b501f219f438e88b311c2160427f889d0176215c3b3876b0eba1d4c3e68829102e0b7424f844b04ea186a114c8ab113e226c2c685b30b6e16e426d88ad116a08a42e684c51152018c4a9853d0d8e21644aac8a1111f101c20283dd1189216645a889b00c614f436388b3051a101c20286fd07c61ad41be4857825a03e445283e7080919ce3b3876b0eba1d4c41487b5102e0a54224844b04b210c4219842f11b2135c23180ef1072127c3a186730deb21642ef46c785ea0c1417f88a51142228c07c867d0c6a02f409687670ed61d743a98829102e128424f86c708950ad642b85de8453227c2dc88b50b661764470871d116507f62db88ac831f063c1bd8305080d065621784a0831f22ac11488b312aa0ad426d85410316174c2c586cb031e05840fe81950635063e0c788e90db30ddc18d46cb87ba077c11742b5914208a445989550a8e174c2eb855d0af6131425a889d115225641a8837706e20c6c1ee84050e3a22d431a83dd1132019405d88ad05ea0bfc35088a511461c6407c8663076a1b641cb812d046208bc3b4876b0082047c3a787530116208c44787b5102e121424186f50526117c3658275056a11224acc71d116a0fac20149558b72254e38e88b48d8f10cc217861b88be118c46c422992a6238411489550bb108a64a988e11142226426284b5115222b4032822906a20ddc1b8831b07ba18d420282f505fe1a8445288a30dfa1bec07c80bd0dc61b9409688b50d8e136c3b3876b0cfa151c358875d0ea6174c2f388290f6a16342508293085a09c430d4229898a254c11489558a8e136a114c95711c2174c26d822912aa070a114c229080525560e0801f02c605a4043800d007625524abc3dd080525560f2831b07c608aa4a9c4d90a8216cc0c585d30bae160426284b512a6070c0e0801f010e05bc006803b062e0794116495386ee0dc418d83dd080a08bc11982f503c2047c004803b02de06fa4a8c58309b501f6038807d001d253e3a38778929b10ec003880911121cea3f0c7e109ae1d2c41e47dd8fba0c4a4a5c41902ba25264a4880092330bc448c49498e861dda4a3c9370ed5251638d88b4918f231c189410b820e042a3d1c7590f451d26003874b0e91250e22284490bda10624a0c73d101124fe18985df0fba206643388588eab1d5440c48658e862192463c007118e1f72171c2e311490d3e1a78196927b051c10347158e2a22d249dc745108e216a183c307114124e63d0882d90de20b249bc885102d24d60558207840e2272256c4ad11592426484815a9267247c3b3493186261d2c3f0492f9066056a496c8491257224c41448c18a0a060a15ac42f11b101d615a88a480d301a403a410b8216003a38bc7170e32185c460419587c60652494c13105b6249e47a87668d571aac45846a38d4622c23cac8470f29249607b81309247131445449218a3a14f42eb84c71151247e449879c923b1d743b3490f83b2243c26b428591420a1445246a981ea03dc45288ad05ea1a2c25986a88d131994344849f1159246e13a82d68e7f1cfc00349198d161a9248bc13111db23b41fe490d87be0f9418d45f785b617dc16b47e788961114305843a8d0f001c0ec890d0e7d1a0e34186870bcd1e5e3a58796867305d410f833903610ee63f383b8922b21f441b48139052224c4094913861e0572488c067036123de34288f6921f20dc486c87d0f21132626488a892171ce41bf87d78fae0c4a484c777120f231c003483389ae1dcc4438832920b06fc1a581c48103020445048439112210a481c5190a2608ba480c84d11ff21bc3b648ed91da1db23fdc7590ff523f60288275036223ee14987b78f1a21bc3db48f98e7220cc26b48f78d02179a479c58d11e622c247ac8930f9923ce2cd8599116a22b4344871891e322b434488b091df07040e2803d033123b643787f891d722143c541eb83d622740e38147015607fa322c5b10e2e1c6c32286e88f771d643dd418f86e2063c474c541038106562bd84db032a16cc117407980f222a2473c7171169239628484da80eb01d400748e38866126a087c5b50d2a043c25b84a8833b06740cf844a91c315e426d48df8b6a1a5438c48d78752235c13287d7110e1e920dec1bd113523761df83fc91b705240a688c891b3103c20588c9800e232426b48d7874e0e7418947c7855203ec16d469385f61aaa183c3070d551a4634886930bcd10fe3cd886f0f8d107e22d8459083a107c2f3843f001d0fa61f488a491ab224441148d38d4e22c2468c85b0bbd233e15182da919b221c43a45f78c220a022f8c5f10bee0b2a465c0070e8e1d12464c839118f219c3a047138e2622d2462c36f06ea0c6a3ccc8910f31230e29f854509b523061a7818b0d9122fe27e83350d7122f61b588bb0102226a144c8a10512229245dc35106d20a6e14d88a091732284451826705a522de051847088df129c25480a308dd) (ReplayFast.packedGroup 6 0x229445182e911410bfe45188a705fe22c217ec8a711320bf445142eb9146229c17588a481b3228c06c88aa8b87125437f82090b85049616a849504120492091c2d50412125409381228283050444c4145828a226206bc8ab01ae2272257c8ab113212bc45644ab915622bc25588ac819b22ac06688a2898322ac45784c1113112f645888a9097a22aa25fc8ab116212fc45744c39162226426188aa890f121c45545878b0e22722bcc8af0af222ca2c2c8b30b0a22722c0c89d1166160445748e19166238445745839156160c4594489891222aa2bec8ab115e15f4459458983d211cc2e285888aff22ac44e857f115d16be45685af115d16c645a85b1115d16f645a85bd113d17362e688ae8b83171410484950b8116ee44f85bb115916fe45688b50b7e227a113c227113d16e645788b50b72227a0fec8af03fa227a2d9c89f0b6622ba2ecc5d9115d17462e888ae8baf175c45746a58d4a22c22c5c6ed03d211cc2c542f5914a229c17a88b085df0bbc45342f3914e226417988a4860b229c458830511410c2645888990612229a068c89901a2228a441c8851105259e32e865f0b0f22cc2c388aa92cb04cc097806101ea0bbe45082ef1149258e2a3854109b5258603280611152152e2a5889a92bf1b8c1b8840292bb091403181328e331b84347871892b712c42a589598bae17642d788e092a70c940ad493b8afa152c2ec4933846e03dc097491d81f21262339c6730941212647085d4815b03ac05681c9025202543b388930ec11f5613b82750e8d1d663ac87d48fc303dc2d4821e837f06fc44d476f909e1dba03dc09700f515de2bb84da8f3b12ec46185d68f171f84189475d85620f6c17047539092212c3ae87530f3a1e2c10c81eb03551b6616482cb05460a9c12a8259127d0dc61b886d8845708ac44f48cd803a037a1f6c11103c20fb41184405880e23141ef84048f1f1d643c7489783960724463489582ee1d0241cc83909ad08b6116889e845f08bc44f40818102226a367c1770a5206c22b2c565039a07e2042c00b01091b3636686cf0895210e25a869281df1cb407745ad89ae16b44218834911f10c4310844890ef10342424085801a02123a0c4d71072219c0b98741000d204e2508813089120ae218842f0de2172c41588d5090521660e681c911b1205646a88148de3127c37884a090af101c1bb890d08091be637c88b2905310bc28084488927124c45542e585ca229239bc737000d206620687448113002c00680888f9b002c00680868f6714f40d94743880a229a363c2410d8d01fe3ac877080e701fc039800e85cf0b9c4524687843e08740b986868deb1d0c37a477d926608723a7c1850e97135c3bf888910691d1e2ef893b000d1d1629e862908951cf6199826e8e731d1c2228745081e001a39ac74b0f651c6e18981850e071f64444877e8e0304ac3b3875d1052128424f84310de310bc2e546c7878a0872353c49f0ce704b448e882885db0bb445841c185060c4c3d688890fb100f60e081c5007a01ee00e800e80df01bc03d800e8b9f070444d45cb88be11842dbc4d70bbe206441c45a38b721c622cec6710d3d125e38c88b485a702ac05e822985a6228a0c7c6150c1a1122077c89f115622c444c88a7031e08a407784968763198c1d882ca87a309cc1e882dc898b18b414a449985460f2c16d44979162227c4538497114a147444d88c31152018c262830511420db42ce85b70b7222b424c88b48b3b22c445385a305fe228c05e8305114218d42e285d5096a1a8445680f9025a1dac3a987b5102e220c14a844b04aa17e42058499116a0fac2e54499860a228431a82ff114602f407c812d0ed61d4c40b8449085e1b1c2ce84988b9722d439a871b112e1aec39e86d710ee1aba2d1c2ff114602f418288a10c6a1c7433188b50b720fac2ea84b50d4222b438d80f90d7604b43b4876b0e9e1d4c41187b5102e220c149844b08921b5c13a842f0de2254a262c89f114e223c262871d0b451316453889f098a22ca2d1c8b507d61012262c405080e1bf41f1832f06f912663b58753102e112c20587b5052609d43b3875d0f9a19f407c867311b21c0c15282da892f0f9c17a840481df08a444d88a7115622c424b85cf1136227c44788a1080a101c1f183dd07ce0fac1be832b114a22d438e88b301de228c16986a7059a026c32482b8892f13ac44f88a7115622c417a830505fe229445088a301de22cc38e88b509b60fac27585cb0a1e14342c586cb0c8903be1b680bd00c21474470858109fe14fc44e88a9048a18d409987670ed61d743a987610f161ed440b81b103660a4c2248343006605240a68277030a1dfc3c1873d0e861cec41a880d000e135c21d81cf08c603bc15280948453226c45388ab0b8a22c411485d70ba6131425a855d115222b403188570b460bd418282ff114a228445180f9017a04b43b387690ed61d743a787530f9a208c3da88170a7a0db431a8449052a112c2188497093217e424186630cae0afc2ef82db10a61c0c39c88950e69168e44d889f0452175c26288a900c612d445685d3115614f444788a106da18d4202840707760f8c1f383eb06fa229445a831d01f219f438e87010b4622cc2c0889d0176091409687670ed61d743a987cd0f161ed440b888305ba06cc0d8829508961b5c1398275029a)) (q (ReplayFast.packedGroup 6 0x7a40938473119903be093847301de22ba042c19b024e110c04248a3916a23dc458403d807a226a3aec8a5114e1d744514405914e22d420288a08d2722c445086931145210e45888a3114222b442188ae8b47227c45785a311690fb645283ed113d23c64538955113d01f6454807d113522664538957113d0dc644d8371114d01be44d806f1141215e45388b510ae226a2bbc8ab0aee22ba044c28d0886066c04447cd851a110c09387cc8f3b22ac457879d115101a644c806911351c5e45a889b0e2e227a1a7c19b069d23be45888a5116a246445048e991562544459410b9132042c44f42099136082447746ed914e243445a4645916a1bb432288ae91bf240c44f48c5913224844574689916a1a2445848c3920a226a354c8a7116a22c435488a8916f226c47488ae8d0b22c434288b48d1f22b434788b48d0322d434088b08dcf1b9c45a46e58dca22ca385c70b11691c3638688b48dc322cc37088b482d705ac44e47078e0e22d2360c6c111691c2638488b48d871b0c45a41df913a077c44f46b18d6222ca359c6b311650886110889e8447088c44f46c58d8a22d20c8c191113d1ad635a88b283cf08240f3416782ce226a0afc89b02be22720b1c89b02c622720b0c89d02c2226a0b4c169113505960b2889a830f226c0c3889e8313226c0c4889e86e722841b9889a894b12944564695915a229434a88b48e231c4445a470f8e1e22d2371c8b50dc622ca1f8c8b507e2227a1bdc89b114e0dec450437791360ddc453437991360de445041b98372226a0dac1b5113506ee0dd889a84cf228c13388a084d309a445042998532228214ec29d11410dd64508375114d0dbe453836f11411a8645088c5114d0c1e45883071131123624688aa89231244455418d831a226a036c8a900da2262038c8a900e2226a0f0c1e1113d077644e81dd113d0b7e16f88a4844b089444f4109915a042444c44a3894622b2083c899020e227a088c8a50222227a08ac8a5022a227a08bc8ad022e227a089c89f022622b22bdc8af0af622722a4c8a90a92226a2a3c89b0a8e22ba2dac8af116a16d4456443d915a10f4454469b91e222d2346c8ad11621a344524119915a229408c889e821b22b444c810d113d1a2e45a88a50d1622c209ac13511310a5e14b88a08603228c44c830111610be645188a705f22282176c8a305da2292178c8a511620bc445042f7914a22c417b88988607229c44c830311410bee45188b105f62282247c48f1155122e24588aa8ba7174c45745d58baa22ba2a5c8a90a9622ba0dbc1b71135113e22788a88a87226c2a188a88a8322bc2a0889a8a7f22bc29f88a88d2f22a446188ae8a8b22bc2a288a881b7227445580db1145034e44e88ab01a62262064c8a301922272063c8a3018e226209dc13b1131033e44e80cf1131031644e80c51131032e45580cb1139153635088b0896322bc45684b1115112ee45588af097622a2263c8af1152131c44c44cb915e248c45844b3916222a425988ac895b22c425688aa896b22c445784b51159132645888af0996226225bc8af115a12dc44c44b99162132444c44959162226425c88ac8577110c0cd854c84d70a3415d826a81cf0aec0f4812708e6039a06fc1e908e6049c06f40e383d20aec239812701c5110624a844085ab0b5434d84950d2d1a4645a8691114909b614682bb04d90b8617088a4883f22a420f88aa88df11cc23788ac8dd31bb437446ff892a22da34cc2d5092a1bfc34c46eb8dfe1baa45ec8b5114a22b446f88ae83cb07a40f241e3841207a40f14203840622720ffc1ff11390806100889c840b081444e42b785760ada03ac07511450ace45182b311490ae616a82b88def1bdc4594287914a0a1c450428b85aa0a2a1fac2d504121bfc1fa4199841206620cbc19b032d1ade37686b686fb0a340cd837c8563229415888a287cb229c1f288b487ff0ffc45343df914e0f7c45a43db914a0f6c45343e1914e0f8445243f3916a227c1f988a487df22d41f7889e87d7229c44f83eb11690fa645383e911690f9e453889f07ce22921f1c8a707c6227a1eec8a707ba227a253c4a7115912a625488ac821f22bc45a8899114a043c456441d915610744544425884a22aa226c44d1151106e455841b1151108e21188a888431084454442788e6110c213445188a222a214fc29f114107160e2889a8387070c44d445788ae22a222ac4551151116e22d88a888b31164454445388a622a237ec8a9117a2282166c2cd11450b4616888a28df71bf445945c58df622ca167c2cf1145101e20388a68807100c45344018802229a267c4950d36110c2398127099d13362e2812708e6110c24a84cc827304e444c407980f2226209bc1371131020604088a880ef228403b889880d7226403588a0827b04f444c4083851a066c093808286170b5434d8127051a0aec185426f851a09ba238c49508e111b6455846d1159021e0938443051a021a072c2bb03d211cc07240dd83d20aec09380dc81c30aec239812701c1047624a81270412047208dc2d50412049c08d411f85aa1254093811e82430b541048127092a048209fc13f113108c6118889e846708cc44f414382862262215c473085505be0f4816e82db066c0b64429888610a20c9c193113d062e44f818b1135035645180d511390346068889c85d3) (q (ReplayFast.packedGroup 6 0x1e39d800682470bec18b804512bd0486091800d024111de23b883a923b27241f54753847e1d4a100c09b0401227e33e891c815b08dc05642e98476227a047c08f13090a261748288922b155448a4977848625da239c4bb08e51bf61b486fc92cb0c644b2496385da258a363c0f50d8d231629d88c48f8f0f243e348d78642235a2d7c4ab0b5d275625889d491430bbc45041a385d61f12009c1a3002527ae17c840493d30be447849e785e21aaa4f2c2ff0d55254e00a8952869f14641a7451b8b7a146a4f1c115001d150e2a18452890f032c24349e182c6136a4efc161040d24f649e81b293bb001421d49db91361a0a4e4c3bb0dda08740b089c893b310b422946c184e60a4a2d7c9590aee15042d785d6872316c4360839093af1b8c37c49d58d2e26424e8c4f109b51d0636787410361216e01d811b0016020a41dc56d0a6e102c206840f0b9216442ca84d71076211c42d87a90bbe0a9c233863d05920b1c46c82d9075e27424c4c39f1311274e15187de856f0b9405082b693a309d413149cf84aa0a524e6c17f043d272e1a38205040e0e3c196831a9393071c10149c786f6101a4e2c51d0a6e175a4e1c6970bb127060a481fa937f10cc2244815890a205422549bd8bae15ec4ddc5b109b526e611a81b1036605d40b9814b0292231a30dc4830c3612124dbc40b089526d628485c288d311a40c1881b0f0321f43c049b391362642480c901025d25062ef8439128221524d8c27704e624fa400c867100126be1e886d8935b02640f3498581ee03c44c2846a8213018409940c7818e04240a049ab908e14c44d4c83b09ad12a62da84a8934f0d644d2c1750361268e203837113430f743a149698a86136a3e2c40713420dc21edc2ff080e1d0c1b883db071a03d44b4812e8ef3077c350475d84ca1f143bc42898d420a243ae45f9890612142308463081a103c3a345ed8bf217b24d0c3db0e85267e3cc8768933b24042e44771896a1dc24cdc0610251266641387cb8ffa1f2a4cbc2c90e0e1da2092c277052503960a28143012e03940048124932b00ec09246038c060b6a4c9c5b309b526462ec85d70af616bc26d498f88be118c487498d89ce005c0ae498b8ab2155410c43a18742262615182c8930f09541d847df8fbe0c4a01fc45308b600fc22049858e922082374c0bd02650e46389894507221ba24c1c4ef11c920ae41584a093030074072497f86aa0a4a3ebc8870fad1cde4438736922b16642ca846b09ae245440d497d81ea04ba301c2dd054e180a00fc5cf02de070c00f85ce87c70f741f1831a8857114c215845892f7120c24285cb04b217b62f6829492f307340ba878a8857008421549778b360f5407a821c92db08141018023114d1ed644287b492c325cc2e248cd88b2116c30c86010bcd21be25e86aa8fa321bc3e8464f8e66157432786fb119a0b341678025051a25dc166855d0df60b3c012828d12bf1a8420348cd8aba193c2e286fb12be25cc005809b051a08a2327c55d0ad615bc4b682cf0452257c46682010572178c327849100522582100c00b015202942478491040212f430084fb085125de4af855d059e25b42e283910e8525b62b5856f01b5257e352864912da15ac2b780db0aba257c1c6874292db157435586fb0b8a25cc005809b015225dc114856d04ce25b24bbc973014a03241024975917e08024b9c64d072a0ae24b8c0c901aa003a4b1c0c912c501ee01d807a92df0eec3a147ef8fe21fba4b6c491097a25ae27c842892d302ac16749658d420f84200496385660b3a146c5ff051925861378331040d1d2e3a5818292bf0ae40528204919b0e4c102482381ee127a009c01309c224223e2c8470f511dc634688d28edb1a6c254470791221f12301c2a50fa9146e0c5822e890f035c00744518812122a227c7fd0ee204ba226c5370a76020214ec2070132080a134c1dd040501163b687250d56233418a88ef0d4a1a6c451868512c21acc13486030dee121c279870b0e0e133426d844f08a2113414e851b008a0a2a3b6c7250eda258240bc6af0dad1db639286ab096a12fc26588cd12be15742c088e112c602ec27f806306d614f44ae87690eda1dac448886f110a208c3c688170366223c0a689650d49259e35d86ad0dad259625a84bf114617a435982690c06172c204847e92c715e42be837909961a9445186b304d2180c14f8021084d258637d86b31219257e1288241049a09242dc858112b7226c2e94959913617624abc0f9025d25562c284da92a312cc355493b8cca1a92466c8cd060d248e284846e819f0314067800e924305840de49198eb20b72486c8a30d49241627882069207157410348f783ba08c2466c73309910a7614c832b053922d604d82cc916712e435548b18c06179a457c68b0d4922ae242840b1155011e2168046915b1bac37b47d991121f6418947038e060c4a455c485090610342e548a983361a8a453c33509fa05b2452c0ab017a02e42c3820491431d0c20383db0d4122764b3889c913f2594453489b9136258c457484992c222ba39ec8a7116a22cc4af889a8e3322b4459871911691b2e44d88b3115222bc4ad88ac8d0722b44598959115d11ce45588b3115e226c49d88a8888722bc42488b2851b0a3439e4073915201cc45041e9913a229c365889e833722b434188b0824f) (ReplayFast.packedGroup 6 0x247c47a892b147a166423484bd0d46199445186890942107422e842d0916150c47444698b32092c07c867d07aa25dc41183d109421f8416d81cd0392141c01a82a708d128f651b820105fe037451a872303730fac25e86a311461a1420e81b9046616f451dc477007d06e60dc84029473213c1b84a37895a1c8c34c48c3885a129a34cc69b0d45191e351848b0d0211c230cc455091618643238698833306fc4618198946b025c08f4a338f5e0a0a518c01d010528ae51587de945f19e44684655854e19541644a2d84b20b2a515c2a51195107e23b841e8403080425f86aa945316e444385d48ea7155c0fc4425800e0aa43ec42998cfa1d4a04ec425013905e63a4817912610a2e14c829f06920a2a513c1470b9d28962bb85b10bad280e401841893ff12fc2eb85d90b6615da4e9c69708b526164ff8280813b124c245809d08e121be2a585d8908b1d84422404385c6010c1704201840221ba4b7c2a5120d1c0e0c183a507361c0a4a5c295052609643ea49438dea234441c81d5119522b63eb877302b520de12b8255118d06e60dd81b908b51d4e16782a105b5160e3a788f9000210cc3ff894289871d2c40f89d312350fc61b0898487df1e5c41042018e6608021f0c3ef07e20c6a100c4c30402018c03289c68403130c501894b0d5612b429b84c30b06166407b872b144a214403f812b01560b3c114820100ea0ac43a183e907c222b4199831a8403130c35584ad0b0603dc29b894b0b321cac512885100fe04ac055878f0f46289c3a98173040202d44cf896f1079080611482cf0b0e080441b4a278986252c1ed4a258e46172432788ae944724ec25049f793ee060a50fc9ff0505160e39586ab129612b450f80ab059e08a44fc82531346130c07c85830c6a0db40988a21852a1ed43b545838246099c1f184010d420e542e286f70b061ae250fc9f912961aac25685370986193c07c812b11fe21342e4859710f92876133890c92971ccc4a54965928e04c24a5c6ab095a14dc261894b0172092c4b2859901ee2844031812b0ed21d9c3b588ff0e0e247c47587b5126e213419c899f111e1c8c2e484050ad218d41b684490d9e27241498433108217cc39a82829437178448649658986252c12580b90d5612b429b89651346018c478863502660db43b588eb0f6a24dc0d981b113920a54149888f089611240a68259006e0d0c50cc2830832200c3d849658986252c12580b90d5612b429b80f9025e1dac47587b5126e268c03188f10c6a0db4225844903660a4c0d889c90bda10bc21989649297130c4a58a038486280a4a5c4c30d5612b450c80f70a6e1c8c202806502621dac47587b5126e252c42b4a1993f2130c47880650d5612b429b80f902621dac47587b5126e252c4d14a1780c6042450ac76b11d61ed449b894a8be71584224844b085e210447c89310ffe17cc4c4494b8c6a0db422581b3052a17b4273801704aa252a509c85100fe24ca508c72310ad283e3918404941b0a9c37a4a0b8e4621f2504c7230d15281e0c585bb046528162dd84da9407093c4d14a018bc6178434c4287850e0454172499784660e3c11640af81da02bc1528997025d27fe00387ac8be717cc20c49fd82c20c6a4fdc42f0b6d27e61f3874293ef1ebc3c140bf817e27024fac66505b52596139814d12c927ce0a6856903f527c60ec843910161e4a4f7c0fd13db072410e48818f0e22024e4c14900ba06ca4d4c2a501660b224cfc365130b052c0d949698b7217524b2c419030a1e1c40249619262220435f495f883a228a449c06703620a4c1a182770d7d224634d88d29113095c14a44c389861aaa443c5770b6222162a085d690fb0fac3a144ed89b213b42e185d090cf20743e0486392b217542ec85b109da0aea430c41b0d2e136c2d885d090bf018c29e885d8c5e112a42ac66d0cd22342429c6fb0b8a100437086ed0d66179a427c6e30b89211e1f48400908315a42b084d681bb002400680dc907f1a7c36c87cb8f9621ca41ec21d043e07240e58175118d1f3e16e82930f6a1f3a41dc6970ba120de4b082ce906b20e426b89070f0e03ac0e4812f0ece247c10e821907a6060a417c079001d209605a81490252267c0fd45e5903e20e4468825f120d036623b845a819b033406c800e8a9313b424944778a9225a211cc23908ed0e462f2839081df1ca407747f185de25923f4c7f10fd11dee3f8877a8f571fc43d547c38fe21f0a3c3c7f10f0d207e42389a8903b211c40f480f908e203a401c84710051e164238784901b219c40e480b90ce20323d3c8670f4d1efe43387be8f5f219c3d742b590fa0ad23b0c87d0ec10c4e43e83128e7f21f439f480790fa202a3b2c8890ec91d7e444875e800f2224003477591121dd23b1c8870ec51ff6443880680371ff400d4095909e02523f2c84f10491f8e427882e89d322142744329910a0ca201cc88500711cee442873a8eb722443ad474d91221d323edc8930fb51d5e44987568ea3224c3a8464390c6190a3edc8610c8517ee42f85fa8bbf21742ef476590aa177a3b1c8530bbd156e420855a89d320fc27444d7907a135a3b0c83709ad1d7e41a84d687171f941c543298fc60ca2189c7db062502563b280948eb71d8c04a47578ec2025201cc75f00711d463ad803880371d5c00d474d8e9a006a39dc7510035)))) (q (q (ReplayFast.packedGroup 6 0x1bac11940d78e5e16041f389f905de0bcc201888102d6081c06b81190dd71c842dc41198466174c2ea8119099e1a5a0b5c88503be1604196837d069a0d2c452816b1326136c11982df08aa171437585e3114f22fc37d48a5914e1bea442c58112da1bea440c3e706e2077c101815f036a12fc115458788ee07121a4c2710b06229420183490b0d1c6e1a180330e3507060d8818f068600cc0e0482586da2092431c4f50d712186025805711952096030824f0a7604cc3dcc1b111d61daa2c3c0ab017202f40ef858706360cb4103458386da01842c182928f530d441b880610529099e13382cc8dff0bac4fc45838f721dbc09940f382ea05cc0e040ed81e602f4374839b025e016c07687dc89db18d4032844a897f04444f144bd812e28d400480e0865307fc04b803c8403016412b8a21025902d620f86c0810702d44e0403f89da020c25f84bd040200fc2c1420184020ca439283088a93226c2eb44ed810612fc4e184bd84020ca425e8308816702cc0e481f88653152404184bf09da00fc194858390c6124a2b4c28103b21e543d845618baa15144c943298e4a0ca22a4c32909da1c9401f8083097e218424940418082003a2a1c97305a113b619484bd81061cb42be44ad8b662212246c8810309116e0c287850f510ca604184bf007e080418282f50652116c4ac8061091a03e44b4823b0926102425686350a7a259422544ad810612fc023448d810612fc234c5b50ba9116e1948083097e00fc22d8469092617642ea84ed11c911a61948083097e00fc4ff85d50a92264a22dc3290e3a12b2194c20105ea0c1404182ff097e15742be857f0aee0ed405c84ff08b616c423480f9008e18d4032812d0ed21dac3cc87070f6a195420f8329046e07e451281cb0392226c1b686c0865318d403280f9017204b43b587b5083e24dc47587690f3228a44e2824506da209419481f9039e252a234c54308b7020c38e857c88ab0fcc22d441d87d6116a041c201010615a2194c1b3036205342c141b98292241a065c58f0ac2172204cc3c104e60b72041c733010614dc391872b0a8600fc10082ff060a0bd403280f90132161c053824f142a04c2053c9df0dda106a04cc7230e56150c10082f501f2020c182806505fe026412580b902621da43b3876b11fe1c1c48f88eb0f6a24dc426845506520fac20d83eb11d21cf428940998e661c8c34088a30d1608042a6872b0a86020c01f82ff060a02642c386fb0bfa124a04cc63500ca03e429b824b017204c43b487670ed623fc383891f11d61ed449b884d08aa112c19484090926123447484710dfe062c2de80a681071c8c041868b0195020e3998201061211a407c872b04020c2423483050e460bfc25e803f0d4619944518681083a124c246858708ba11c405c86ff0016003404c8083009206e42cc86a68a27125c289871488d31c8c2344103820609d416e48a986e2100a443c92b085a1282256c4ad007e124c37d85fd115103ce02780f30261210612c8294907b1994351482f80da20ba3cec81d11a1029e053822c8327281408b819304651b0614a829304ea20da243c42f0a4e112206ec1cb0792087204ec3b50caa15942db404793861e742d88576807f011c25f86c101ba15f4351869b11461a0404e803f08a325642ea85d90b620aea06ec0dd04021cb418440dd807e1b0402384bf0a861a8c39688a30bd21a2c07c82010cca011c25f80ab05fe0c1406e863500ca121c0968451076a1da43b588870e0e23ac49b836d0a7a091432a89c90366223c22588d1029a280a01fc047097e1a8c3608543008e12fc4518685083a1e742d88697007d1b0602384bf0e3a15f437d85d513061762323c57d1385186628e85d081bb08043328047097e02ac17f830505ea0374032863501f215fc228c12d0baa17643b5858d0a3a24dc353844b08ba11422f9c25506c60a522cbc0f301db03b448340478402011c2b4c7330611011e10080470e660bd205fc1f90392073403089f3017e14ec3a045438d3612b435140478e66011a245c21f02e620f2234c69b019712f435140478156080417f8305008e093c0658539142e011c06580ab04020c1412782ff146e03e44cd88ff109a1dac49b87b511d61da4383806108a9116e2de894488ab14e41f8863506da112c22481b313920a4c2f6842f029a106413985f30ffe17242c788f8819728dc39584bd08aa161c06587230c8e257c3514455808e080418282ff146e03745188723013312f435188a30d0a107422a845b0a161102023c72b04020c1417f80ab146e03e40238065025a1d9c48f87230132161c2e286e306e2100c1f582430b32247204cc72301f202ac032812d11fe21343b3891f0ed603741258a3501320ca62cc89370f6a14dc31a84490b9210bc219855d0ad2158442086fb0d5a0ca43a5841f86ae1b02194c21f04320f3c1c381c903da07bc498883706c60ca204cc3eb01320fac2de88e9083728e42014099846608c438b809902430e5c0f2407186a20eec20140478e5612f42348587090e032c03885c5008e1b8420f40478e5611a42c386fb090e01c451b80f9015619f42cb841b048604844be83d50ece247c47a892b0fc20b74250817104e2011a20dc071030e12f435186191402106c45f86b906ee06f2234ca3701f21cac100830505fe02ac125812f0ece) (ReplayFast.packedGroup 6 0x2ec12181a50a3a004c182837b0d5614dc22684b301d61aa414f88ef0d4a2434300897d0cca115c4438766847f10ec206844684331e1c0c189310396085a009c1a5020200fc05d856d048614dc290852d00261aac259859901ee22bc097872b0ed21d9c03f891f1256037424a8799043204040d2853700261aac25980f70b3214b405f803f017615b4121812f0e561d9c3b5891f0f6a1b4436a83b706fe072c1b8823f08010ede3f48455052a013402c8749039207e40fb8323076d11563f4877b12a607ec19083b6843304040d2853700261aac25980f70b3214b429080bf007e02ec2b68243025e1cac3b487670ed601fc3cc88d512561ed41b186d10daa080410c84cd009a17cc14982791261086605d888d09ae073422f88230ab6120c31b86dc802706942968521017e040401f80bb0ada090c17f82f5043203d43b487670ed61e643da86d108aa013402c84cd09ae07340fc81f7075e004c15284650ead13363bd8749039207e40fb83af02b5125644684d7039a117c411855b0cee1b7222ac24306c603d42968521083e17cc49887df09ae253c0e681f70daa08040ad43638396260a0d2c0bf020200fc05d856d048606941b18495060a0bd410c87690ed623fc3cc87b5126e21342e484550b2218d4276840b1066133224ac4950d361a92266c40b00ca02ec14a829312a609d442c81f6892b0d8c080803f099a1aaa1b1c101007e02ec2b6824306c61aac2598599142617221b1c101007e02ec2b68243043223fc42683578b920ba62cc84e8834b02fc080803f017615b412181a50b9216442ca8599092a0c1410c87690ed61e6449b84e9007e02ec1b1835709da102c20784d705d224c40e581f6892b00fc2b681010486069418fc5c907da1a92174c31f125d0696080803f0176090c428807f034a08664be82f4834b214403f8101007e02ec121897d06a2211a0cfc0bb00b6013c39b873f0ee6206c2358880817f067c2cd80bf06da083a0cfc0bf020200fc05d856d0486067c18282f505d20d541b080f50ed21d9c47f8799123e213406e85c90fbe14bc0d2852303ee073440f419f941e0db405fc723092a040401f856d048602fc0cf874307d225dc29d899c833f1254080803f017615b412182ff05ea0ba407a87690ece1dac47f8799123e23ac42680dd0b9214bc291819f03f607dc0d483af12f1067e06e814b033e086410f81cd079e1e2a274c69b097d02fe05f859907da12fe25986a2892b04040308239860a283a107c305080903ae182859912a102fe080803f017e14e403180bb0ada090c3c4878d11d61e6447f884b01d604ac2e4845501e2083c2c888db03ed02fe080803f017e1cac24a40bf8202090c29c80630366052c4e481b102ea05cc44b803f017615b418282ff05ea0ba431a80f50dfe1da43b3876b11fe160c3cc870711ea1ed449b884d04ee02fc11c8294892b1d0c20384950e461bb41f484b986560cbc04dc2cd04521bdc04d8972892b090c29c80630366052c4e481b102ea05cc44b80bb0ada125418b83750c6a04cc39187690ece1dac47f858307d21e6438388f50f6a24dc42680f504ee1bfc05f87a9047313b41cf8837058608e43ad44958e461bb20a1c6f70b8a13d42c440418dee171419985ff10c5008e0e281c3012e008c02041018e460402036c143028201b4067423f877612fc1f4410186121a941848857114617a430784950d1604143328309116614dc30484b9007e08fc3098851109a212c3c7882d0eaa040424f86f108c611842b3840b0bbe1d240a8805d09d21b340d94613847e1cac2e4855d0e861c342e2460f86121aaa304c3090c1112e625c8309142118262cc83ed092a234a25cc72b047e14ec18489c10b32214c35d860f0d7a184c304871513be1aac35284b90d16019c08288128e2b16642e2855d0b92213441684a1020a0fa4345871490a71c8c42983090809277e37186a108021c343524853861227042cc823f0a76181439189df0b92157437d8853065e1bb43a149df8612188c1b687230a76212c44186d70d5a1bdc35283090e1a1d0a4e0c4950d550406416810093070e7c0fc48a583f222940fd41018866040451140eb81d602c4095497781ea04c24b2c3cd0fbd257e17f88568fdb0f5c18987ec91d30d4420147cb8cbe1f2a472c40313be1bb2463c3eb0805229618f88968f97030c2ce87cb0595078e00781e3030d22160c584da91031e6446a81fb08fe102c0ad46ff854628aa28fc3890122231a25fc105043911562ca851f0b910fb62cd85990d350d262a784e309ad0b9e2608451008d09a6134803c85bf228c37d86b109b5065e25a844282d703ac48341198e2a144c36440d787d20bbc20040a587ce029406b8119097e08ca08cc72f0dd5045627e86fa81af1cbc375800b014a27e406b872f07ce08cc11782df0e4204842d140a593f2035c39783e708060bbc1a580a50012002c375811106fa065c1a7831703ca08c416f872108a904460c581bb11c2174a052c72f0dd61cbc1f384030696035c4fc82ef0c620bcc37f8115001a04441f6823106e202940308245032e143c2e9857d0cbe1ba41a4876f05ce21c4332869e822b0d2c0078115030e08c41be831703c9035e39783e7080627e417785811102035c1a5837d065e1bea06bc72f0b020f9c2018881110a077406b800f022a)) (q (ReplayFast.packedGroup 6 0x16a439084cb007e0f5432780491092175c2e1867f8a221162327c0f512ee24a43b3808d123e23d4495821d043e040c16e882309420e2413b845f0a0e27c2229c45312a118de0e181c502c6057c26d818d001d184e4f081988c17058c0e24601842e180410f46098fa61dbc09746078afa1bea18ac41708fd08260c784490eca202421d4169862a05a410446018b4207622f7c1cd0b4208720aac1550ae207da2f5c641055a219c235408d811a02443be812e8b831f8c250459b8bfe22fa199c3330d7116662198431143d16560a68894885302ec01f8731085114be1df83c30fb91246398803e891f05cc10f44718b4a10bc4094429817614bc05580b9085200a2146c7ad050100a62be828d005110a605d80a98e5200fa023c4bb008d01d613287ab0bbd00a603a80a900510ece16b82dd0c7e0ab21cac03f0ce216ba054c57d0df617141ca831b06661ad4359822905d625cc00580a9091e124421484ba851b1bec2e2802912e6002c054848f092212ec2fe896a805315f42e286fb059e0b4417c828d001600a424884930c9611c203ac2eb00ea0b3a1d1c3a307661f7a03ac07505660bac2be82290df61fc414680290922124c238c471095516461ce83a70fbd161631d82ac8a8b08741a081828a73185401b894c8a5f02ec296c72f007d14ae0c182168a430fa4175874289eb1a2c17688d289a7139c00b892e898707e410b81f50ae21d2c000892e897f16940c144b38ca6199c34f44a58cb628b224ac5b90ba5115621889fa8843108422b422388060f8c0b08921038a143c1118955040509b6005826d01c600aa089c11311ed114e17f84bf0e4a1a6a227c30511e10fd641c8801082d0fbe242840901b10f4e4d4898903b500861e98021087a136c25f8021094a12cc2a285d687db07f42eb43e587de11aa010c4b300421a5c1e9c4bf0e461a6a1ccc56d1205008622c802108a50e362ff8974870b1c9c009435780aa26fa080c059016e04ca009c013020203d407b868d05ea1a9218fc2f5115d004e009820b85ea282435240138202090c01f8013017a0bfc1e9820b06ae14e4031897711fe213418f43578416040401f8013017a02ac17f822907a6090c39189510b3214ec2e4885100fe287414fc06112ed082e080803f002602f405582ff059e257c017c743080e0d1c14f4013820200fc391802f0026134c2b3820b0a56102c1ab8065041d0d5e121812b0ed21dac47f88d5126e213423f8485088a112c2e486390bd6182c2cc88d1103a203c4ee846a841700bc009872304150ca64418966841700fc2b38101048625f447f884d0a5a0d5a017c7230202090c2ca802f071a04041218900805f13fc0808243007e15742b583290b8a1bec42782df025e1b843b584db11d61ac435a85e70dda0c6c36189450b8213a403186cf06a20db4182840080271c8c0808243007e00bc1058013070a0184031804b00ae0c1435584b30d4a0e6441c890708c61a242278830873300fc2af845f0b9224b434443858026082c0178101048600fc09587690ece1dac47f8707123e23d4475884d067217242af83d31072135c3d7839912620f24151821d043e0b6c16b838503a605cc3088281058a095c483439986ca06cc191814f064a0b1415287408027082c01787230026040412185910b320fb441c84d707320c1435243998ef6202c03089770ed623ac3da893707320db40d981b1131a05cc3f384e887330d840d98325052a18d427442e986aa2692105c02f0e46004c0808243007e257c107897d0ed21d9c47f8707123e23d4426820b05d2164426b83e512620f3c1cc43e5841e257c01f831d130e1bb439e88f287331c8c194803f0202090c009802f12be25f43b3891f11fe2134174859110722194400859911ea1da446a820f04e60b7416b82a5054e0fd448a867f042e11fc2ed860702fa0cf446c8201082d0ca6009803f0aba15ac053c84f014e106c3768161135a080a174c5c90aba15ac48e841a84170c4418783c90416087410f81d70985082e1e482a305ae0b6c308830f062200fc2c885991072130c43282170cfe0e1432b82c8805f1c8c10783290a6e0404121853b0e46257c4be876b0f6a1d9c49588f5123e082c28e82e907761b4401742e980260ba439587430836100c2c2895506e20ddc37186f70a261ae4332869b0a9a17f44ec84a0805f087410b859109861d2c01785f286530404121853b0e46257c4be876711ea247c10583cf043a085c107859102fa0cf41a188390da20b5c100896e84230a4c14785ef04aa24fa105c20b038e147439180130202090c01f853b0a6e25f43b3891f11ea24ac42b832906e20ffc1bf872b07321b8c427821112aa144c34d898f0d110ca600981010486100c1dd83e50dda087c0b0858d0b320ca410484b3087a1db2105c1c70a3a1c8c0098101048605c4105853b12fa1d9c39588f50732173c226c40302c21bb21ccc85706e20ffc371884f0732255415089f50a250fd60488389121d0f4e17f864e876f0244162421b8cca19f425f416b8a2a115a0adc15b129e0edc3bb816b043e08740e481cb121205fc10d43b787a625920b5c0f102d50e3629085c88437056c49787730eee07343eb83d3043608740be816a8663134420587e6853f0e341fa41a5881e112a075c33102dd02fe02082cc80271c8c05f8101007e) (q (ReplayFast.packedGroup 6 0xf4422f8461085e0e2446c82ad0f7a1e043b083130e7e060c0a8825b016e1cea017c03500b21c8401f83d501ea090c11d82370482193c2d4803905fe00bc20382cf059a0ddc06a826f14021a9201cc67d00ca02f409686a70ce61da43b3876b00fe118c22f8461086610bc218870711aa23d449588d9113e0f4441b80390c5a19844d788ab0bf602462ae86ad0de61bea01cc6030de2177c39d8159126100d602c8721006a018c35d83850072016401a80630e4202442d4864e81231c8402c803500c6024401c864f00b2013c02d8721007e0f5407a867d011a232c0ab87c10f4223fc41687d1025e208c16d80bd08c20e0c156408d81ea0234058860905b5024601c8059006a018c39083d501ea193c2d4867d02b604bc3b3891f11ea08740ab809105b5056e33e85a90072016401a804f00c6016c390803f07aa03d405880bd02ae1e8448f88ff105a1f443f983db09420b741fe8431067626120abc059009e016c48387930f0619f42d480630e4200fc1ea80f50fc208740ab81d909aa117c0c1882306862464418415786220e240c182db085e17043e9403980b200d4027806300b61c841ea80f508520e1409787690ece1e6446a891f11ea24ac2f7820d043a087c0e488cb0f62056c01c815682b719f425082dd08620d0c14041578e4201641c2803500c61b743908385096a016401a804f00b603d401f8429025e1d9c48f83d500c61da43cc88d50bde083410e81c9120e1ddc38381fb02ae13440ad895310860ec44ed415788521c8401f805901ea04bc3b4879903f61d9c48f83d5043a07242f788d5009e018c02d883510b2055c242847f0c72067a106c03f0b4e16a436e803903f2072442c8749090a11fc410852a80731aa41d48842806b1c8401f805907aa03d42298237085204c43b487670ed61e6448f88f5126e17bc01a8311061e072c06e82170b4e16a401c84c3073a1aa201cc1cb007e05cc0f680391072202c106853d0fcd083620688d90f8e024e33a8a2e807315c40a681f6806b03d41ea8453046e1c8401f805902621d9c48f85ef0ed624dc47a876911aa0e1421485c3006a024c21585a70072085c0b981750fbe07b640786888073169c2c684b511d600fc1ea81c9041a1b0c3ef81ed0c32103442c827d00720b7421b867511a1186601f86cd090907b62ae81ed0c3206aa215c21d043e07240ba817705831b0c3ef40938e42114c1c28035096a170c07a83d5046e00fc02c81310ece247c2f7876b126e23d43b488d50f3210a42158093043a087c0e4818102fa0d0c36188d905ba0b5c3e086750cf20ab44688661090a15744ac4093807e24dc21583d50bde16342d386dd0e2a08341a181f903ee0b5c269848508fe0b0404985ea8e2b00fc49b842b07aa17bc10b81c90e2a120c242840b10b220e413e880d05ba19d42354715807e072436187c10d9a2164269827d03f60b5c16083b28d9b00fc23f86390d991b7625a803f0aea276a366c4b508ba11ac40d86cd04fa0b7401c866511851b363b08807126e14c43f346c3903a207c2b8840b090a11fc295c63908d510ae1ea85ef0fbe24c43ee881d0f0a1ebc3df842b0b4e207c2b8840b090a11fc31c846b000a0724295442b87aa17bc10e821f039210ac16e83b30cea19e423585df0d7b10343308480885700cc14081830a02063a01ac0f507aa114c11b872100b204c43b3891f0bde23d42d4867d0fc2087416e842b068600d22e1c0f507aa114c11b872100b204c43b3891f0bde0c342e185a90cfa1f8401a842b0439170e1ea872108a608dc1c280f5026223fc3fc88430b860d7418286bc8b871c841c2830d0b8600d602c80f508a608dc0988767125623d448f83d50b5219f43f084a105ba00d42188281085e27da35ec4b50d55114e390845304761aee12086a9860a271a1aec35d074a0ff20eac80f03aa1a2640f8533066107560ea85530ab2232c207847e88a71c8422987230b8712d42e1464f896a26ca300c1d50ead15a610b83890c0114463068615088d0f961c485590c820f940ec44538e4200fc02c80f502621d9c49588f5123e0f542d4867d0fc2208c250821d12520b74231845f086610c41c483430ad110ae01f8429046e04ac3b3892b094210bc21981c911b210c441184610ed624dc47581750a7a1d144cf893e8827232c3e042618996144202cc0f507aa10ac11b8429025e1d9c48f85ef125623d43b488d5070a1c8401f8413043a087c06e81c900b2114c33e882309420b6c16e8461006a141c3274059885608dc07a8429025e1d9c48f83d50e420e143b488d511ea17bc209821d0392037410f892b0e0e00fc02c867d1046128416e8461006a141c30a8343128210e43308809000e1f64130821b875e0b2a02cc42b046e03d4214812f0ece247c1ea8721070a1da446a88f50bde104c10e81c901ba087c38387990ed6132c01f87250a221a8c10d83d103360b6c16e85e9054e00cc13b86030bbe20dc02c893102a60ebc0fd873b08f626ba209c5a908a61c942d485a7099600fc1ea85110d46086c0cd82db05ba17a415282a704ee1f54468881d103e11ac2b8841308fd193e30a82ad0872203c3e043858e420e12215c721070a1c84265842b0b871c94288c3050d5510ae4ea87210996193c11d854b0bb2175c2bd85c30a22132c01f86a3140210aa327c9d50cfa) (ReplayFast.packedGroup 6 0x207c26687dd02fa262a0cec177006a00f407a89eb033225f43b788710e521d9c495891f0ed223541bd819d0d3e18bc2a580810d9611cc0e281c3033e157447084850a2e102422b419f8ba616342d884a109b610b427d8456833b03d432d865f0ca611cc2be85af113600f42e9858d0b62128441184db086610c421784dd11a211543c2898b0ab215120cdc4b10bad06663978012830718bc40788cb081e111c42e8525087505de17787c4807b090411d803d02ab00bc3e2872105e9054e0f381fe807b08ec121889b0486055411b823b0302054c0bb800d0f9a184c2d8803d0306174a01ec17700160904121823b046e00f41b8885706ee054c0c0815509b216c42e9857f0b02066421384cf0d6e1b9c4af854d04d60e4445841778482090c11d8237007a215c0a981550c6a0d44032818102ee15742bf858102ae13fc0cd80f7099e0bd44af80bd0cc604b43b4876b11aa1ed430d82750525066e0bb8243046e06040c1c18309690666121823b046e09040c081570b0200f41b8885707be144c394854c82ef0904121823b046e00f41b885d30b62136c0b18203040e0e5c2e28177001200740cc417782ee1ca44af417781c202a201ec153046e09040aa823b033a1f3420183df0dda079c0b0803d03fd054e12182370482083c0a9819b09b5054e11d8243046e09041bd819d02a601ba0aac24102ee090c11d82370a9605540ce83710302132c0cd815709b6058c10183970e5217120cec44d0389066e2d885d303071ca42c04181937a17620bbc241048600bc390809282b312c421e845882ab09041218155005e024c0aa8243046e056438f858082ab090c11b81590b02055411d854b0b62175c0adc729099505660aa823b0486152c0ac84cb0e4216c42e94159848608ec4374155846e090c11d815482af15ec26d415580fa136c0a9c57b02c60a7206ac4810906138c20b4039896a00e2048c62d081a096433085fb090a0244165409385ea132c355408d84f21d4202cc257081e1cea01cc2f511a500be07a872100b200d4032802f02620e143b388f501aa00e425a8093011a20f41e84093896a20f424c408d8e42016401a8065005e0e1401c84b501ea0f5406a808d054a20f4494408d8e42016401a8065005e0e1401c84b5007e03d41ea80d5017a04c43b388f50ed22354046858d0b4e16840a986bd012611fc2ae85d482a702342d085a70b1a1c8402c803500ca00bc1c28039096a00fc07a83d501aa04c43b589370ece23d422e81530126055431286a30cca24a4153879d08d5024e207840b0c06207c049415582ee112a0a9c03f0bd218b4206819b1186111a046c721070a00e425a883d07aa03d402c803500ca1c8401f802f02621d9c48f821f043a00e406a80bd0ed624dc47a876911aa1e6449482dd054e09d413b883702a61af430188d102b60564046415391aa1e642ac83e508d6056440d87df11a21cfc20681530e9900e6390803f01ea0f5402c803501aa16a401c408d81ea0f543908059006a00bc032838501aa00fc0988767125623d448f864f0b5219f43f081031046128444f821d011a0f4422f842f03b2060c3c0879081ab035402c803500ca1c8401f80f5005e04c447f87f90ed624dc3b388f5123e1da446a8799070a0f540ab864f085217bc0ac87c103020554002891b04ea067c1d9830f07060e2426141818c9e12d41ea85a7043e03740c081aa82ab0f5401f864f02b21f042f784b5033a067c0aa81cb03571f7c0d589e506b60ff20d5c3a313b5055610b81830e961dfc0aa8006833f0c4413983b2833b0f540ac85ef0392087410b858d02ee06743af874b10120f443f386750cf21034468419d881615c4198844b08fe2024312862d08ce1d920bbc51d0bad05662f7880f02b205dc361881f039215c419884e103ed05de2d3821d043e072428085070e7105662f780050d86169c4e6415781aa016401a80650e4200fc07a802f02621dac49b88eb0ece23d448f83d502ae169c2d0819d02b21e540f6881f123605cc2998569029a06aa0acc19d02ae16842d3858d0e42016401a8065005e0e1406a84b5007e03d4098876b126e1ed43b388f5123e1da446a83d502ee24a416e827504ee23640ac863b0c8211f4240855d016e174429c851d088905663e088d1055a0564316825f0712112c14a81a1042d06760ab85a10b4e035402c803500ca1c8401f80f5005e04c43b589370f6a1d9c47a83d5000a07b40bb892905ba1f1c155827711a218b40ce83d10fbd06761b0825d052905de3908059006a0194017803f01ea04c43b589370cea19e440c88d082af035402c803500ca1c8401f80f5005e04c43b589370f6a1d9c48f876911aa0f5410e821f02ea05cc0bb81570cea19e40ad81590162074c0ea87df11a20d8412e84c482b705dc0b9893700ca02dc20781d511a218b412f819d0e750566465874911a22044316823e82af0f5407a8059006a0194390803f005e04c43b3891f043e05dc0b98175043a03543b5893711d61da446a8929011a0e240ab81590aa6056c0ea84830f8216120adc065016e07ac28f83610f65056610e81570712087c0bb817303da23643e082ad0c76120421480b70d0d055e1c485590bd5035602c803500ca1c8401f80f5005e04c43b3892b11ea247c3b583d50b5219f43f081031046128410e8929011a))))) (q (q (q (ReplayFast.packedGroup 6 0x57a0dac7cd07dd057e20181bb0ba5050e1ee822f0316007c470857701de007c1ee8743026a100c0dd85d68047007c1ee81df01d207a4118818b02ae074c10281b5036e008a074c9930b66058c0e9401f803e1cbc03ec3091345007e296872b01d201f400f83dd02861cbc4d182f50386058c502815f040a2554391851a8387050c0ff820312aa062c2dd84bd0455057e25e88850455050e118822f03162554101820502be025c07040e98e5e1c8c39586e3028501f61ee807d0e8502e622f84631191007e4d0801f00fb1cbc17f4027892e1c5c47381bf0c2e1b2426c802705a10086332866f092d007e18b81df03c2124c00f837b134200842b7856d091600fa010c72f03be02e418b81e10926007c4d0837b08ee01f41258397038e0f7417a802109b6062c0df814703ee1e6c47f812f12ae03a4503402188ee01f401081e3037e13dc27e872b0df1008626c803f0012059c211826d0bc210842208020803f11dc03e8413003e070c26d816703c5050e0a1803e8947198c32e803e89270f743a181df072e0f74125840306f614dc03284930e461cbc000803f05fe125c374858d1339124e2ae856f0b89122e18580a4882701f42c343ef8076047a00fc4d90316007a1ebc9a30e3e0bfa1c0c9a30e420bfa0c6c18d023d0cfe2a385790ba504564c9889b0af2176408a837104371bec10d840285bf104c157428f8636078403781c484df1c841f542238c62222208ac1fd07ba1d0c4c9857909ba16e42c681150d6213f42e286e50bce1814375803f05ea0bfc265845701f219f4032812d0ce61a9c3b4807f085e1c1c04885ca822b264c2bc86fa8203264c2bc810103be04541014101932615e437d810104371ad41f14101932615e42dc86fb09de176410d84dd03fa1634201874306a21a841b8813b00c204043b487670ed601fc383892b0f6a1c8401f82f505fe132c07c867d057e0244378421b822a081a080c6eb05ea0c1407c80610259023e1178233013e0792026c03d01720d8c0fd804d0ed21c1c165821b04ae22b2026c03d016602e40fd83630dd204bc0808065009a22b426688370436201413787c9082e1f942ed85dd011e120a0a7c4b10ba10366101829d086d000601f869b11461a14345854d0cca0c2417f8013060a122c3cc870711aa088c3b3876b11fe23d447587b5109a1cac00083eb029e03e405e85e90836100c1a8837106fe1b8c37b85fd0d620fbc1478603040218d42c480d8851f02f425d80f907d60afc2ef87ef051e0f5c125841f0c6a036215fc2770c460a4a147c3eb0f2e1fbc1eb833f083e0b641478635057a0afc06c825f07a607e20a7c55d0835000634d868b01f200fc05e8013114617a4332824f00c2053c2ae856d0abe159c42782df0df613fc35984d710720c6c412836d0a761dec3f7835b066e1d3c0d983d70002244a0a7c061049e235438380f9017a17a424984bb029e0a8c49482d907020e1c13a8277058a177c12b874908c61d6a0a7c061049e17a40a782dd05b212bc1b084a2829f09d413b8273136223442ef83610f0a1fbc0c283d70352053c30144bb8cae118424144af85ba0b6425183550fd9128e03080bd051e0a4c15e82bf104a188c1a086d88927164c29185c881b3036403e81dd0a3628ea1f7c04900ca0362111c0f9007e02f40098957025a092c127804900ca088c331856b07dd088e1f58222891703e401f80bd00260fac3b48957025a092c12780490e56088e111841b06e2255437181df0b7a237c4734055886601543a843ed8de216942cf881e874712d41f640e78c6a0e8a071c1f7029a07e4191878a8017038c00580e68123209c04840ed874a03b2047c0f7011d11f617686a488e708d4245446b8e121cf20c6c0090319016602f805888cb12ec323416989b205a222cc50b12450a7e01e829e88af02ec49a42e78afa0b9a041c2450105114e01e8976889b00f44be443f885224ca198c03d124901ee2558330804701ec011419389b2064a077c72b01dd03ae0098260804f009c07543338bfe0cca21bc39703cd10ae206862d0895109e2308480831b13640c6816f037d10561e28105043d0f96283849a87b7196443b4255931210fc1b1421b84aa086a0dcc9310fba135c0d5846503710ec604589b88747019c1b686cf04120a4a1cac49309f21bea1c8c533029a06ca1c4c6ff130a0b5a1c2c57d0ba90d6e16e82db04ee283219dc52d095e00fc3948721066315f4234430f850601d639a85de802b0a4c14a8277064a005403a42b7908a16aa156c78f10e5049630f812484fb05cc47e426f85962664242426b84e609dc4b0425f8abe117c241425d88c219dc24f424380c61ba44a38448848312cc22a423f856e0b8211dc3c90fbd083612a820c846f09cc1aa88fb05d108361b083f10f6e0a520e2c1ed03aa226c26d81c50386059c0c481e303c20c6a0f6c1d51136182c26d41eb83fa0f8c4ed81d9894608ca0eac18b0a82070a0e9c1570405024e0098092835715442ac81f6833f0bbc202419d858e0b241908262811f023c23584150f3905f615787c30bbd05de004800d01bd00d60bb8035041e00f40bb80f5006a27ac4be8767123e1da446a879903320dec394819d0d3a19c42da895b0ce21b2c3368669072a15742c088e106c6121424184ff0806103c205840d0dda21542ef86f5063a) (ReplayFast.packedGroup 6 0x16d403885b1020a19c426084c709b6030c32f84dd0d3e21ac43988690e0e2354495849f04ba128422f8463085e10cc218845511b2186c05c85e5094a017c0f9801a808f036437c4043802e215c184872f113500e632584a6806b0a9c33482da804f072c0fa4017802e0664004402385ca028417040178012005c1bd8035015610a4011802f13d602f42bf88e48047228400bc0170a96009c01185b50335008e0138017008e002401e80390852008c2ba872912be024c26584a3076a11344ac87690f321c1c46a858b03f60b2c24284dd12a6095c12c8949082d008e01c8027002e011c2a5800910ae10fc3b7887100860dc41ff83770dc6021c31880710b8a23842bc85cd00fa239c33286170d3e008c37b82d50bc61ae2038c07112b1021e265884f00e3175c2d888e0808700240138039087e1dbc438876711ea247c07b8017008e152c01e840307760fa4376831d0086132c35187110bad010e31886710b3a040c16e86590ca209dc13989b10bbe08642d280dc807300e400b854b004e215c2c081068073005c013854b02b60602013c009002e00bc39080928047197c0d14017801205540328009007a010c04580390852008c038803f12be15d41da813309461da43b387990e0e23541b1856503f6261c2428027002e139c484817f115a03c421a808c80e31ca4011c039010e008a01cc039001101362c080968087002402180398072160405340398c6a00e4394800901ee019401e803f12be02f409984a30ed21d9c3b5807f0e0e23543da8091130e01341d080af00e20af415389b1052101c625183a1130e23d4163807104ee09cc13a89b10bf220dc33b84670dde1f6a038c2d700e20a4a057c0bd00ca002401e81330ed21c1c25183a1130e1dac3da876711ea03dc16582570caa02bc4d8894b02160eec301867b0db2177c19e80550e91042e474894a809b0bd43e24043801200e407b8065007a10a409587690ed61dbc3cc8707126e21c402681a307d2021c25183b505960b2412b82590542042c34582f505c6010c08e410b876a1594251863309661a7c3358763056a1ffc3de810b06c602cc157410b8aea15cc22a8419088d021e44d804d10ae0bd408585b1010d042e2eb85d3099e15f2043c04d07d2238420d404d809a021c04b41078ba616c426d841b00121bb41ff8168812f171420d870f12b5021e394800901ee019401e842902561da446a87070f3201fc3b3803f12be15d404884a3076a0d8c25d8987090a02bc2b281fb1362103c2058909004e05fc02a404d9136157400480f700ca00f4214812b0ed61ed43b388f50ed22354383879900fe013442b88e10afa16c42eb84cf0a9a257c0488363097601f41dd86ed063a18d420f89310fba177c33d835a80fb16c4289846b128901362ae800901ee019401e842902561da446a879900fa021c1e78729007e257c25183b5090a1594205804c810f002407b8065007a10a40958767123e1da446a87070f32021c10e81f70b4a167c3948026810f002407b8065007a10a4095876b0f6a072c0e4840306a218d439480b512bd009e01f895f0946261c013407d80120f7c376837102d201a6394858b007d00e62da889b0bae12d439480238b6a226c2eb84b50c66174c2ae80390dda0c741ef837107760194004802308a61dac3da8767123e1da446a879901ea16bc01e88e10b0213fc20f842900d2072c0e481cd058101a610b81f702e2289a01cc89b00ca002401184530ede21c43b587b50ed223543cc85af0b6a00f42e985d70aba12d4319872910ae1604185842908060f6c1a8837105260a541bf86e300421a7c328801513620c840fd40238b6a0fa434a88bd128a00e4394846a8033016c00c844a801f07740ff80970461002600483710806008c1f5871f001d00ee405843a80571b1420e40238046003c077803e804f134c2424023801e1ca403e400f80120dc40078402803b0074070401f81f204b2007c3eb0e46268c0048371001e008c4c9801f027a075426d402380120dc4011400f80120dc40078993004715e410d400f801e00241b8840311e209bc182401f895a110a007c00906e2231c007800906e2100c1f183e7003e1c84011833502ca009c0ea84ad0076021c265402791c21bea011c8b70b9e06f40cb81b50a95003e0048371001e0f8c00f822d0e420cfc26d81d5116e12b426587cd03ca058200fc33f1109003e454800987ba007c004800f004622641bd8115022208ca011c71d0012007c1ee85b9046608c41cb8716801f007c00785b913461c84184400f8012007c1ee82330316136c19f83dd001208c400f831703c201a40e2837b1136009c31882330316042c26d8187001e059c01189a30ba6175c17e82f309e604ec25b83b50056094c3e54009803e041c112889b0012268c09a85d6804f13242eb4009803e041c44d8221044a07841cb802307ba0c5c2e980090346009c07788e10702168c0f583ef0319009e00f800903460f74083889b044a175c2e9839303c20e5c01183190b5e15f424483ef07ae009a004c3dd08060dec00489a30e52122a004c107044a007c44d85d3134608840f08023062e0e8c17a83ef023e06fc00484f702dd042e2bb84c10ba1041e00f81430b72264c44d8227020e0f74201837b0e3a0452083c107021601a40b381be8287007c1ee822f0286)) (q (ReplayFast.packedGroup 6 0x7b2094c205040e077c4fe412186e60de418d41178cd219b42ef4029807e1cc401440db91361252066c3f707f20a541498321125217d431d8383136100a601480a90a5a15f426085d50012176428482bb09de181a014c02900120db429e8067007e18cc01e80cd04fa0a7c11b87670ed623d447587b5126e06cc14a885f00320c942f684e708321ffc40187370fae21543e340cd805200f401f800906da14f40338633019a03dc098876b11d61ed449b82e903660a54149885f111e0d5c00c85ed09ce2862066c52d022e02a403d4029815200fc014872f0e4215f42608968805302a401f80a50a5a045c1f585b900520c2c3a140298afa002437d80290b8a100c19780cd01b603440c8837c822f1c8401f411581a2239a089c27312fd042e1f382f30e85041e1f485128207093c128800881e32634273883280a309d4028829281cf0fc4174893080431ca400486650ce219bc010872f01a6018421480f502521dac49b87b511d616d4078857d0956174434b851d0ce212ac030866f0b6a19a433286330896112421684a7095211b408d802d06da17b407340f180421994338866f0e5e034c21480090cd2040c31980f08207008439786650ce219bc06980090d2e19c4258866f0b6a1994067843d02b2216c25440f180c203d4094876b126e23ac29e836d0d9e160c215827d0411034e2da833b096e175c2ea80d311c2116428686e10e25034e275858b06750086004866f001b0fac33786710b7e1994010894501a20d3c0068117024208c2068c22f072e023a067c8e1029d03163cc870703ea0b2c0a482628183169424f40b5895a23844ac40a1807e02f412681330ed624dc4758767125623d43b488d501f21c04050840f016a030422f8557093a10cc21885df0e920a943ad40c1925623d401f8455093a0304293850506d606c2060c5ad0b9602e41e3827f05b902d607c80bd02661d9c495876911aa12ec23082a70a9e1274494842f078e16b2050c0b50142195c21340b588be153c23f40a188aa111424e84470a4e172c30685ad078e0b7204fc2110bbe0a0c206862d012f10cc223405981820162046c79911aa07e423f855903b5022e02e81a480fb1ccc00940798fb21fac1ec40778fae0ee2038c75d02b901b637a876310721ffc2aa83148037200c40f801b082d01ae46887df054e09cc16c405f8cd6199c468405584be0fd4242404d81220a54046829280870bfc3a1403587d616fc089401b829206aa00bc1990086005c01a804d05fa04f409b8055002e013417e8035003619c40248105001202d443987bb0eb218c404b404d806a005c004804d105e131c03c806d018a027c10281ff0af605b41968406806b005c0358077019e0c0c02f401b806a006c03840358036005c026882f098e01b4062809f006a15fc10240358036005c026882f018a131c03680a1059e022c3388049020a002403e88730f761d640538034809b005c0048089009a04e42038743068e0df418b832d02a5013600b8009011226540a080d1009a034a00dc01706060bf409e8137003621cc05a8055809a15fc3908054816b0bf4181807d015f1ca4232407d8cbe18c42ce401b802e04dc09e82fd060619c4024810500121eec3ac80a7003620bc045803586da18c405a401b8ce2012408280090c6601342bf85d50bb2163428e8813086201541ea801b006a167432d85de80ab17644828450809b01f40044017820a002400b84c90982131c338804d06060bf403386330cbe1674439886910da1eec3ac892b126e0154043809709ae14cc4db4097814e024404b83551261029e1e488ce812f0a54149825904ae09cc30183c9126102461b089ce810f117c2cf849e80fb197c319859d10da24dc434892b10e61d643dd80670ce204141b6853d0be6107c15f82230856021c42e404d802e132433884c709820414004804d0cbe024403386330b3a21b449b853d085601f2048c0710991013600b84c901a204fc02680718e42101202fc009080e1d0c350837513960e3c2bd816d03fd01360688009080e1d0c1a3837d062e0cb40ff809f03cd005e00b82fd01a2051200bc01700be01c4026408d84b226c2038c0cf005a034c05580090a7a18d4038860e810f102c30183ed047501f6004836d10e61eec3ac829504ae1d0c1dd860280e3002403381050ce2197c238859d10d621a443688d5125624dc30d844b0aba11d42ea858d093d017e00b800906da04140a283090ce218c4026853d00ce11c4390805f10e621b43dd8759126e220c2f9841f04460a54149835708961bfc12c82db079209ac49886d710f21ca427286ae80bf1674394865f113a0e54173404d9386055c29f867f0bad006e1ea863300ce19c4082887310da1e8c3dd8759126e12641e8810305ba0b6c01a82a50d820d844d886ff0fbe10443ca844b034e06842b440178606101439083030d5500260048017009a1ca400d40558b4a065200dc01b0e42002400b804d8026010e18484c90d55006e00b885706121cbc026801710ae017c021830900120c0c31882f305fa006c19f85d70ba6136c17384c7096e157427f80c30cbe0414338859d10d621cc434886d11aa1d6449589370c3612141ed827502060d5c26f882b042a015202fc0170e5e0c2200dc01710ae0c24397858d0086005c42b830900120c0c31882f305fa) (q (ReplayFast.packedGroup 6 0x1a8c3328681119a0b7413886fc80531c1c3cc81fb029605341318417058a0a8c01440c589961a8a060c02701d6113a039c02700e61ccc26589e680e7009c17880eb11e1009e398872102d606b403981b7034615740be873100120914390872f0852067c33889570ed21d9c3b5876f0f321c1c49588eb10e2167430e86270da21b4c0b287ab0f2e009c4f483d303ea052c062402791aa1e6407c82450852009c02b804b0e9207240cd875b093a03041558940804f267c0d981b10d9e05240b98175004e02e440080d4835b01cc2ae817d0e62002412287210e5e10a40f981ef033e05ac4ab876f10e21dac475876712561da407c86710e6200242ce861d0c4e1b443698165036606b402b804b0e92066c3ad849f093a0aac2828940833f12c423440738e421cc4039816b82fe27aa039c17d0e62002412287210e5e10a4039812707d616e4478895708061da4350836f052e2354371816d0b46239c20486170d9214fc0b5407382fa1cc40048245085203d422687690ece1dac3b788d511ea23ac438816d02b2102422e80730b3a06940ca819b0c3a189c36886d311a221840d981b102921652039c73100121c8439784b1033e199434f861d0da21b4c4e9804900e6267c0d981b106220f240a4817302a5067e2da84b1094e10f4221417d8e621c840cf40d78e621c8406780a50e5e041c21f876f10e21dac475876911aa1c1c3cc817f07d20bbc004824508520d8c0ac82210336100406b83510cca1a4434f85e90c3a1b443b1817d13721e9402b819c811b16d4258808c824f12c40fe81198d2e175a083c69501af035c35086e3020e23842e240cf8fe20bbc1f480d70d420ac437182670d220a2408c408d8e321a5c0b3843d019d0216042812680530234014406d80da00a202cc0590051027e04f802880ab01540144087810e00a2072c0e50051022e0458028844f10ac014401d803a00a205cc0b9005108961f68028837306e40144221897600a20bbc1770051002e00580288437097401440d581aa00a20c1c1830051085612180288413116401441ff873200a20f6c457005107ae261802883cb12f401441e3930200a20f0c9870051077e374802883b725ec01441d5902a00a206fc0df0051049e0938028839f133c01441cb915600a2070c0e10051071642c80288387172c01441bf85a600a20dec701005102f605e8028837711ec01441b78ae200a20dac40b005106ae2b38028834f11e401441a588be00a20d1c563005106862af80288337118c01440b1816200a20ccc40d005106562308028816f02dc0144191881e00a2061c0c3005106362b680288317198401441898cb200a20c3c65700510606328802882ff197c014416f88fe00a20b6c4850051059e237802882b3120c014414391b200a2088c231046604440c4828e82730bec09180c90df617144b984ef04ce1ae2074c2f10d160fcc02285a3050e1b8c370897102860c6a03ac58112b616044c9889b02c603a40ac8268801b00343978166801b00a403a8009027227a405e81670cbe05b44ae876f10e200243178721001a1a7a0b6c16700ea1ca43908581040a05a63bc88c682cf113c03ac73300e903b6014839b074a03b43ec87dd0dfe1d9c3d6859711ea17da0b2c0f902bf00a43b3892b0ed223542ef846104ba1204241849d0a060d2203ac73100e905660ef812080eb03bc09c807503fa12d442180bb04920ea405a8129078e1a62094c13706d623b205dc5810ba901d601480ef027202ec05e812904920ea44ab87690f321c942dc807507760f041de814f12b605562ae88e103f2071c28d414f84920dac0af4075805202f4124895711fe1fe43b589370ece23d43b48707075203e41fe835f0daa1b4c1a9814f009e016c37f82db05ae0b2433b867b0502198403a414f8052223c2258449081a103c205842f0866172c37f8153071219dc3ad81cf029d04a605d80ef0b021c942dc85d30a3a04a4031824d026e0dac3b588eb127902ee01480ef02720bec0aa80bb049205640b0ca1b02b5057e014876b11d61d9c49587690f3202ec07c80630a7a267c1c881b112621f643bf815f09ae061422f856308661d4c24d415f805214f43b58937111e1d9c49584870a0a18a412e85de82b722e416782290bce1934020415992ae1d9c47a80f9078e0a620aac5811172229c103415385b60b74212828c829f00a4206840b0b6d04e609c82ef11e104fe46887630f0a21d40c2830d068a205a077c0ef005104e609c873105e104a62c0812882731cc435287250d1504de0148063049a1ba2039c049076201ca057c1cb03920b7a01fc39d074e1f62014c03f0a5a00a405741319272127a03dc0dd126100c640586f5087218ec01880370262249c16c4029807e00a409c8491001204fc09b814f00f6054c181840482a719c4082853d0c5e00f4031845308e21d9c3b5876f11ea23ac49b888310e2029c447859d0966196c2ef876510f6269c054c9310d7e0d940d983270dad01ee0a780a90a5a01ea0a7c52d026e02a409c802f067613040a789b50709053e054852d0afa13042ec414582a2232a0a1c285047d04fe01f8721092200a44f5402790721f740a68026827b014c4df4137892204da094c20503ba01bc0944139805200fc248852d015215f413784030d421c84427413780522282094c12906e6) (ReplayFast.packedGroup 6 0xb42013c72f0e52006c00380090b021c840b488c712da275c350401b8e52001c0528001011a003400589e8800f0004004853d00c61ca4317803d02661dac47587b5126e217c04581b5000e006c1b682e903660a543978147064a1604101829d02ba079c485877280371ca400d802f000e00040048063007a04cc3b5893710be0664317853d0892022c3b78871110623ac3b487070e5e16044f5802902fe1a7c336866910aa045c37a87ab10fe067415282a3030605cc21a81b106b202a200dc729000e00040048063007a04cc3b589370f6a23ac29e862f11421cbc1b685830b0206cc0d88295031e051c19280f304060a741bf81e6800f00040048063007a04cc3b5893710be0664317853d0892022c3b7887111d6006c046858305d2063c01b830f050606043d6869f000e18fc31e80ac8037002400d802f02d603d4017800100c600f429e81330ed623ac4cf893710be06d40cc862f08921dbc4388767123e1da446a869f0e5e167408b8027067201ea013c503056e068c2aa8158803700040048063007a04cc3b5893710be06d40cc862f0a7a11243b788710e520004317872f0e42035c06781a30482041a000c0010e5a1cac07787290012024c265803d01d60db403080f513ca02f4251899b0ed21dac3cc870711d61ed40f083a1057e017c013801b13a9009e36780b30139006e41e836d0ed61ed415f88eb0d9e017c3b3892b11ea021c0af806b1262207c29a82e88003006c00080550e661c9426585810b8a1a5c2e8870b0d45004e345847c801f06240c088d08003006c0008103007a160402b87210b72012a000c02700620024030836d0036015402b853b00261c8c1f58043017a042441287690ece1dac47f88d5125623ac3da884d03660afc0a380010aba06842e381ab03fe0a74070801109d203e410d805f11a2003c40f81a707c9017e3158840801f23442ef8803103e03540bd819b0e9100060a3805700260fac0b887430002010c05e88c7001214ec2e4858d0a0a07a44a28233001e0d3418d84e9063a08842c7811f01e200b40b7816d0336062c0e1814511a1015e2c084cb13850156397801b0b021c842e286fb0d2e174c2dc89bb09fa0362018c01b0062040c01e858113d202f4080804b8d2e174a018c0310e5e08e2018c027003627542c08261005303e400486710e4227ac05e817f025e1da43b5876f0e0e23ac438869f0c3a189c36986d102ca1eac01481b30362051c0b88207053a07940708011033a0a943a4817307d616e411940298f5602f402580570e920a940ce4027804e00f40528080804f009c397820a804f0024450806106da006c4ea8581010218c405283310ed21dac3b788d511d61ed443886cf052a1c8429080bd02fe088c12c805f0d3e200c33580d503861a5c26e89bb0ba5006e00d8733003606340818029004e10a4004853b06da01843978099104a04cc3b487670ed623fc46a892b11d61ed442680b303660afc2e481490a0a01b4332869b114603e406585e9107201540e18031093901b6274806d05fe1a92036c22103b6062c03640998052006c397831e803700a401384290036029c124836901821cc426580b500c202bc07c89570ed21d9c3b588ff0f3223d449588eb0f6a1fe405982bf018a199445180990bd204641fe83bd024e065410d849d0a0616b40d18752824f0afc3b286f50efe1f741f8814b0da214a40d4805103090466124842912ae1d9c49580f9074e0e743ee89310dea057c0ca821b093a140c01840c5814e1cc406240af8b7202ba060c027014e0da4124801b005210a407a83c50e6213a44ab876711fe23d43fc83fd074e0e7406286651146026416e82db0bd224c413b89b10c76057a057c4cb015d029e00d8029004e023426580a70b720462053c0270036023426589e5001201841b68245005210a407a899b0ece1dac3b788f5125623ac3da86cf057e13a435186651146029c04385e90166207c0e1888b11a21b7c0c382a70c8502ce0a68535036502be0cb853f0d050236004806106da09142148631004204cc2c187690ed61dbc13a827304ee1e6447587b510e21a7c0c4817f0302005437a88d1036606a43c185350a52061440f81cd034607da041c1f90166088441b80af0589006e014801b0d16031200dc7310052009c214800901020fa4122836d00c218c405281330ed61dbc47587b510e21b3c14a80830036068c0db881f0a42017e0bf825900be1a7a00dc0290852009c0048081048a018405281330ed21e6446a876b11d61dbc438863106da1ed414a83e9010614841b686cf0c6205fc1b1825902b205b434f805f0336006c29a89b881071a5404640298e461c94041802f004e0024093872109962794060855d00510306122842912ae1d9c47a889f00c20db43b587b5057e03e433e83d10ed223543cc82210182084402681fb0c56052c4d840c180c20db4122842912ae1dac3da82bf01f219f43b388f507a21da446a8221113e0ebc108804d0c5626c2041c7210e4a0206049807385ea27e2014c5610bb1009e060873300e6030412480270852132c392869309d20ea44ab876901020f141e083bd016a16e406288a30bd200a42ae883a80531c1c3cc842903f607e4041814b0fba0c4c3d388010f22098c1db8028810313a44ab88ff0ff21d9c47a80f909960ff41b5854b0102)))) (q (q (ReplayFast.packedGroup 6 0xa41e283fd0da60d7c1a986d5004e1dac49b8767123e1da43838799005e001c01f84b50b6a1a6c01a8449089610b40c884a9094e028c08d802d114a1bfc0dd82c8806b0f1407a803d0002013c02d88a5112e068c36382170a0a07aa014c023005e001c1074005804600bc0038035000a02ac014402780460f1407a803d0002018c1b58916800b008c01a83c5000e00bc4218003007a255c396876711fe247c3fc83fd06d600fc2c08027000a04e42e9403f804600f40008003078a255c47f87f907fa1b4c1af83530daa0dac3b589370ece23d448f80f5007e223c224844b085e10cc0cc81910432054c33b85de807f00f41e2895711fe1fe41fe8767123e1da43cc80f50002013c02d88a5112e068c36385a503d500d60038023005e0bec2024003800602f40558023005e001c10780298e5a009e17d81608007001c03e802301ea00bc01e8007004e00240978767123e000c01483ab006716044ad8005801200bc2c685b113761b1c0b181c703a5000e01180f5007a009c004812f0ed624dc3b388f5123e00bc00382fb1086000c39685811436213c0ad8121019204e403786368007001c17d802300120f1407a802f00020eb41d3839d0246286c0ad8177006a010418d83370b2200fc3ee89310f0a1eb43df80050066000c0c883b30a220a02002c023078a03d401e80010866001420a859f0b4a135c0da8531088900ce00483c501ea00f444b803280830bec50d815b0dc600c402088b500dd00d600382fb00120eb4011802f1436056c0bb8123074e0f1407a803d00020124027805b00620c6c19b8591112e1e14019c6c7097e085a018c2fb14361b8c020828a800b001401983b2804f008c07a802f007a001c00080630a7a04ac3b3876b125623ac49b8027041e0dac1e2839b074a06cc36781b102ea05cc3ee87df126203b44058191011605443a287e70c42177c33b822480530ea41074027800200f401180f500c604ac3b588eb0a7a00bc00382fb004e10141b583c5036606c4396832302ea01dc1c1893b1251009e0038023005e210c17d8001007a03d4031812b0ed623ac3b3891f0ed21e6429e899f080a0dac1e2839d137206cc36781b1139211cc0e481f302ea167c0714023804e00240038023085200a4399864e8053001c013800900620da4000863500ca008c05e82ed06621dac3da829504a606fa011c02700121ccc01e8027001200c4000806502661c9400380290c6a0da43b587b5052624dc3b3892b0046160432780f7006a245c1df83c31136174c2c689bb09ba004c02f85f3037a14bc49886110f5e027c141819511c500d601e8027001200c4000806502661c9400380290046193c07b85810c6a0da43b587b5052624dc3b3891f00260fdc01a821f0b1a256a01ac00900020d0c41480330e05008e01380090e66009c004803d000e000401880650c6a0da409987690ed623fc3cc870711aa1ed449b87f9052a0a4c3968725006a008c1d4805f0be6095c1fe83bf078624c43ef804b06ae09ec29885250bbe207c0d18220809700241d48083112e06dc45681f48047001c01e8027001200c40008065026623fc3fc87250d160da439680350c6a1dac3da829304e20a5449b8767123e0bb402583fd07760f0c01182e5023a00b402a819104b61444519852e80ab001c01e8027001200c40008065026623fc3fc87250d160bb431a83690ed61ed414982710ece247c49b82950e5a00d402583fd0776008c172811d005a0b8415083c301ee1da43cc8055064a07d40fd81cd039206dc3a4859909ae14942244055878614bc44b890703361d5a025c00705da09c412980010c6a0194013800904520b340bb82b301be047400882e50776012c01f88d70f5a176c0cc80970505012e07b803d00020d0c13c8217043e07340e485a50e92135c0a1853109d900d6004868d096a13d42da83a907fa0eec38c89451136059c2e8851511c100c600382f1115e009c39280088053009c3968008804f001c03e8007004e02f41768429015600a42c089630df617140df8437071900a60148027000e02f4176872d005706fc203874306560d1c1be40299142001c01380bd0e4a004a013c00700fa00a41b680010c6a14f4031803d004e04cc2c1876b11d61ed449b82e9036606c414a84ed031e05cc1928283131a1dd43d6402780520db400086350a7a018c01e80270266160c3b588ff11d61ed449b87f905d2267c4e48295044e070446b88dc804f00a41b6800100c600f400382f50ee203dc09587670ed601fc48f892b11d622bc01e80010a7a2724031899f01ee16a401383cd08e500a600388a10e4a23ba013c03d000214f407b80630b520ce44cf87df0722272436789b9103e11cc0e4819b0346021c382855a800f1cc4397800708521ca43908027118e0fac0148009000216042dc81ed12d2125419681cf09e20df426d834b03b200aa013c00900520db401380010a7a018c0038429016e02c4317803d08a609f43b5890711d61ed449b877703660a5442e8325131900a60138007017a02ac000800d05f200bc2024027800e10a439480bd01560bac3978581080e272c3a140078e62001a00dc5b9067e168c4a280d10a32136a003c72f004e1ca400d8007014a00240008581020202ec2e981cf0e420fac01a87430916171437d897309de0aec199819312e2) (q (ReplayFast.packedGroup 6 0x220c49b87b50ed223540018009000a18d41b682bf044e13b44128113042a01440da85070e9e061409f81a10f06088401d4007801a002c001800705fe282a009c00b0002018c39980088023002c3998014801b1ccc005c0030036004c0088581092a226c000800b0026000c008801b0b02125428e8019003a019400680bd000e16e405d84b5003e1dac49b84ed036a18d41ab802706d21ed415f805f110623ac12681b1014219dc09f4011801600741b48019001a02f4000863500ca004412483a90ed21dac47f87070f6a1fe402f841f057e17cc14983fd0db20ef40c389b0803b0064003801b000616e4005800d017a000431a806500120fac29e836d002600742c080bb096a1d0c07c854d025a251437d83290ed50076004800b06da000429e801b00060fac2dc800d017a18d40328011048a1dac10682150b0623ac0d881710a0e1c6c1bf808e8033001c00d80030b72002c00680bd000218d4032868b07e6251418f8369002600642c084950a3a226c286824d026e007415d82150b061dac26e8615006e23ac3da8937050606cc048808b0f5a1dd40ae40198026002c0038003001a006c18f8369017a000431a80650032004412483a90a7a00743b4876b041a04a410a858300f21e644758387006e02cc0d881f90a0e068c3a7401b8e4a006c005800d017a000431a80650006001c004836d0046009400985810202175425a80f90cfa04b43b487670ed61c1c47a87b507a2227c15f804d030e1b62012c0090046002c1b68003000e006c00680bd000218d40328013020202ec25a80f90cfa04b43b3876b11ea1ed41e8889f052a024402f82bf12620b0c0b2402380160db4000853d0036003405e863500ca000c00882450ed623fc10682150b0623ac01b8273016627240d886ff0a0e1d3c38d86db07960e7c0e8838a80371c9400ac007000601ca009c00301dd004605e800112ba077c1248008801b000c009800d015610a4012858103da1bec10285c50b3607742a1400d8036004c005800d06d2000431a80650006008c00f876b11d61ed449b88830526107c13a8027004a00442c086fb092a1ab428e889b0dae09340d8848d11250046012801500260034000800b00ca008c00f88ff0ff21da43cc801b00060da4124801107fa0eec0aa80da802b004c005800100ca003431a8023003e1dac3da841f06d20a5449b88eb0ece23d407c801b00060c8401283f707f600a42c08077092a0e0c28e889b05b6089c0d98677002900a600683fb00160da400080650c6a004c011801f0ed61ed414a8321126e009c15f82930ed2235407c801b000600441ce889b092a15740e580cd0bea00a2013c0010c6a0194292842f08910096396800c8047001c00684b50e5a006c00185b90026002c05a80110175004e00d80070025007612680010a7a0da431a80650b0604cc1a187b880371c9400640198d160fcc00d400d8016000c003800905fe101c00680110e860f8c1ee832b04520b3406482b90c921a92008c36d000214f431a8065000610a4122895d0b061dac139827511d61ed449b899f0362272414a822708920994283845a801b001c00183e70085002e001800700020034002872d0e4a16e400c800b01d2160403a80bb00c614f4126836b026e12d43b3876b11fe079407c88f511d624dc3fc81b1111e05c4119822d07760f840ee891706ba038400e839b0022009437d832f053609c416b82a7054a05e42ef81990e89006600180050002001c39285b90e5a003405582fb108601141f088ef01f2008c12481770032255c51a876b022223ac031853d06d606c448b8341077a053a011c5810272125200cc007000a000c000872d0e4a0bec02283e111de210c00680ab07f6255c3b588eb07f216e40bb8a350222018c29e8085036200c40b8808e800b000c003844e8007001c03e80010006019401184530ed61ed43b388f50c6a03d401e8007000a02f42f98027001200641e283690c9e245c100829300be0e6c30180298cee26c2013c001000618d4032802308a61dac3da85f3017a107c49b88eb0ed21c1c3cc876701ea00f429e836d0116014410a86cf0366112c15f86ff036a00a444b802703f206ec36c402982ba03c43b987fd0e6e10ec0cd8600804f02f401e839f037202b44dc400580460004001806508a61d9c48f80050e5a009c01980198006008c00080650c6a114c3b587b506d20a4c13a8295007a03d41e289170642107c49b8767123e16443c28029039a225c00c8525135500a61e280f5007a1b1c4608216804f008c001800100ca114c3b587b50c6a0da414a803d01ea0f1448b8321083e24dc475853d011606cc2258227036a235c03840058046000c00080650c6a114c3b587b5083e24dc475876701ea00f4003800905fe14f41b6808b00a200ac225822708920afc36781b3052a06d419282650f4a1ff439b88f90fae10ec0cd82a903ae1d5a001c00700fa000c01180f5007a001c0008005017a11343b3876b11fe23d449b87f900520f1401383fd0daa0d4c1af86d3005a193c017888f0892112c2178433033206440da80b90dfe054c1c4867712861d5a017c023000600a40008005017a113447f87f9007a0f141fe835f06a61d9c47a87690e0e03d4024804f00b61bfc16282d704a609c445d402d8046000400280bd089a23fc3fc8003007a) (ReplayFast.packedGroup 5 0x81c28789d0801f013400185b9006a00bc0168007004e002400280670c6a009400883eb06da003c00f800d018605fc119859d02e221cc3c787bb036206bc092811303e220fa007c04d10f9001e02683eb0b7225a405d85d711c2143c2868114800b00a401f4003801200b41b680250006009c014862f0a7a019c0098017020a08d40028237000e007c0bf820d0b3a21ac439870711aa1e3c0598044800f0134017802d0012009400180270052004c00b82350c5e019c29e8237020a0db4203874307761bb43e7831d065e0cac13b809b018605fc41f859d073e21c400382a50392066c04a4003807a00240128013002e08d4017803f005a18d40828067000a14f41b680030aba068c0db85d509ae207c2c68813006610c41e4800f01ce0ab42ce4003802600bc016803f0c6a002429e8025002e08d41b6827d020a019c0028023003e030c0bf820d04aa0754001859c80470134009802f005a00fc0128023080e1d0c25c86ec807f01344e185790d2e26ec2eb4031809a0fac2dc89690bae13ac03484db0a1e14340f48644805f1ca40244013809a0fa40098742804b01342da802b0baa175c027858111c2143c0178001004a1a6a017c04d07d600bc4cb808e804b0134027803f005616d42eb85d511c2142c012802d09fe002403386350b020db42ae8011000208d413e803102fe030c106869f03aa0954001c1b5000500c6026868f005616d42eb85d511c2142c012801f00621d0c1ef870d057202fa027c04d00561ca400c8890805b01340168404809b1c8c0264037847a0d9c1d480c307fa1fd43f987f70e0e247c3da804b008600da026c7250e420126013803d80321aaa01bc067007a00dc024894a8097052402c40498c5a18943a34045818626243c581a3034a0562021c2a7030e0b22020c18b04b217c40cc85fa807f00a434b8682800f001c3ef403d81f627b201dc0270d5500ce082853d102610cc11a803300761e843cf882d0eaa23ac043808b01661d0201dc235043a03740e289b908961d543c6403781fe123a019c19b13de03f40984007800e26e43c68755027a022c46540238012005c0198089132a078c01140018002034a01ac0010215005e00080168067000407240318002031a017c001021900b600083028057000425b40298002131a013c00109910096000810e804700040a0401f80020bf200ec00105ed006e000830080330004184401580020c1a009c00105e5004600088c4801b000409a400b800204ea003c05d00a6232a002c52708e1000e11a886b10e61e6446a878f02b20ba40dc400180161ccc0058103000214dc0098011000e02f4099872b0ed6))) (q (ReplayFast.packedGroup 3 0x44002800b001e0da431a80150b720034013801b003a02d422180bb138a175c033824709fe143c28683a9018600941dd83fd0fea1fdc3fd870711d61ed444180410086008c1c88051057e04fa00ac04d000a003c31a800306d2002c008800d004e006c00e80150a7a007c11e8067078a005a002c00b00090096026811480470da4123853d1221007e2c084510bb213c42778046802f030c1d4803707fa1fd43f987f70ff61c1c47a88eb009601040d882130c05005602689590af226ec2a44011801a00ea007c00d004e0052006c7310005002e3968003809a00bc00185b907d6001c00785810e861254006800b0466) (q (ReplayFast.packedGroup 2 0x643a14001800201f4002c72f0001000e39980018002009c41e80028003000439880088003000c0008731006a19c40158031000d000602680030cca000439880130ce216d401589910baa055c286850b041200e43894001800608d400087310042004a000c04d0006199400080030ce205f2001c04d0006) (ReplayFast.packedGroup 0 0x9a000400183eb000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688399 : (runProg 6 (evenMask 217) (s688399,get4 s688399 0) p688399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h40 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z719 u80 80),(R (R Z1654 u94 94) u128 128),(R u113 Z2558 113)⟩,⟨⟨Z187,Z3857,Z187,Z187⟩,(R Z960 u17 17),(R Z1947 u40 40),Z2815⟩,⟨Z318,Z1243,(R u41 Z2174 41),(R u64 Z3217 64)⟩,⟨Z531,(R u25 Z1448 25),Z2371,Z3425⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,Z761,Z1752,(R u60 Z2636 60)⟩,⟨⟨(R u65 Z232 65),Z3901,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1042,(R Z2002 u40 40),Z2876⟩,⟨Z350,(R u25 Z1293 25),(R u60 Z2229 60),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z575,Z1509,Z2398,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,Z785,(R Z1817 u97 97),(R u49 Z2700 49)⟩,⟨Z266,Z1104,Z2071,Z3042⟩,⟨(R Z403 u80 80),(R u25 Z1353 25),Z2256,Z3323⟩,⟨(R Z614 u80 80),Z1558,(R Z2430 u109 109),Z3524⟩⟩,⟨⟨⟨Z158,Z3801,Z158,Z158⟩,Z902,Z1874,Z2753⟩,⟨Z296,Z1196,(R u41 Z2121 41),Z3133⟩,⟨Z497,Z1408,Z2333,Z3361⟩,⟨Z658,Z1584,(R u113 Z2506 113),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,Z724,Z1712,(R u49 Z2577 49)⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,Z969,Z1965,Z2821⟩,⟨Z330,Z1247,(R u105 Z2197 105),Z3250⟩,⟨Z544,(R u25 Z1464 25),(R Z2377 u109 109),Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,Z769,(R Z1762 u97 97),(R u60 Z2642 60)⟩,⟨⟨(R u65 Z239 65),Z3907,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1056,Z2028,(R (R Z2891 u116 116) u128 128)⟩,⟨(R Z374 u24 24),Z1314,(R u60 Z2233 60),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z586,Z1514,Z2402,Z3495⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,Z791,(R Z1843 u40 40),(R u113 Z2720 113)⟩,⟨Z281,(R Z1119 u24 24),Z2075,(R (R Z3049 u121 121) u124 124)⟩,⟨Z470,(R u89 Z1369 89),Z2264,Z3327⟩,⟨Z620,Z1567,(R Z2457 u40 40),Z3533⟩⟩,⟨⟨⟨Z172,Z3826,Z172,Z172⟩,Z924,(R Z1896 u33 33),Z2791⟩,⟨Z300,Z1228,Z2143,(R (R Z3156 u109 109) u121 121)⟩,⟨Z501,(R u60 Z1412 60),Z2342,Z3393⟩,⟨Z671,Z1588,Z2522,Z3604⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,Z740,Z1728,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1012 u24 24),(R Z1975 u118 118),Z2828⟩,⟨Z340,(R u25 Z1261 25),(R u105 Z2207 105),Z3257⟩,⟨Z555,(R u89 Z1486 89),Z2386,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z774 u80 80),Z1771,(R u60 Z2646 60)⟩,⟨⟨Z251,Z3911,Z251,Z251⟩,Z1070,Z2061,Z2989⟩,⟨(R (R Z378 u24 24) u40 40),(R u89 Z1322 89),(R u60 Z2237 60),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z590,Z1518,Z2414,Z3505⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,Z797,Z1857,Z2737⟩,⟨Z287,(R (R Z1146 u94 94) u118 118),(R u41 Z2085 41),(R u64 (R u60 Z3069 60) 64)⟩,⟨Z474,Z1394,(R u41 Z2281 41),Z3332⟩,⟨Z628,Z1571,(R Z2482 u128 128),Z3540⟩⟩,⟨⟨⟨Z176,Z3831,Z176,Z176⟩,Z936,(R (R Z1923 u97 97) u109 109),Z2797⟩,⟨Z305,Z1234,(R u105 Z2147 105),(R u64 Z3170 64)⟩,⟨Z512,Z1426,Z2347,Z3399⟩,⟨Z683,Z1598,(R u49 Z2527 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3656,(R u1 Z45 1),(R u1 Z45 1)⟩,Z746,(R Z1737 u33 33),(R u113 Z2613 113)⟩,⟨⟨(R u65 Z225 65),Z3893,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1038 u116 116),Z1994,Z2839⟩,⟨Z346,(R u89 Z1277 89),(R u105 Z2212 105),(R Z3261 u128 128)⟩,⟨(R Z564 u73 73),(R Z1497 u94 94),Z2391,Z3452⟩⟩,⟨⟨⟨Z113,Z3703,Z113,Z113⟩,Z781,(R Z1789 u33 33),(R u49 Z2687 49)⟩,⟨Z261,(R Z1094 u81 81),Z2066,(R (R Z2996 u121 121) u124 124)⟩,⟨Z392,(R u25 Z1342 25),Z2241,Z3318⟩,⟨Z599,Z1525,Z2418,Z3514⟩⟩,⟨⟨⟨Z153,Z3771,Z153,Z153⟩,Z896,(R Z1869 u116 116),Z2746⟩,⟨Z292,(R Z1171 u24 24),(R u105 Z2101 105),Z3105⟩,⟨Z479,(R u60 Z1404 60),(R u41 Z2294 41),Z3339⟩,⟨(R Z643 u9 9),Z1579,(R (R Z2487 u80 80) u128 128),Z3555⟩⟩,⟨⟨⟨Z180,Z3849,Z180,Z180⟩,Z944,Z1932,Z2805⟩,⟨Z310,Z1238,(R u105 Z2151 105),(R (R Z3207 u94 94) u128 128)⟩,⟨Z520,Z1434,Z2367,Z3418⟩,⟨Z695,(R u64 Z1619 64),(R u49 Z2532 49),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z720 u80 80) u94 94),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z188,Z3860,Z188,Z188⟩,(R Z962 u17 17),(R Z1948 u40 40),Z2816⟩,⟨Z319,Z1244,(R u41 Z2181 41),(R u64 Z3221 64)⟩,⟨(R Z536 u9 9),(R u25 Z1452 25),Z2372,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,Z762,Z1753,(R u60 Z2637 60)⟩,⟨⟨(R u65 Z233 65),Z3902,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1044,Z2013,(R (R (R Z2887 u116 116) u118 118) u128 128)⟩,⟨Z351,(R u25 Z1294 25),Z2230,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z580,Z1510,Z2399,Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3752,(R u65 Z126 65),(R u65 Z126 65)⟩,Z786,Z1818,Z2705⟩,⟨Z267,Z1113,Z2072,Z3043⟩,⟨(R Z404 u80 80),(R u25 Z1355 25),Z2258,Z3324⟩,⟨(R Z616 u80 80),Z1559,(R Z2434 u109 109),Z3525⟩⟩,⟨⟨⟨Z159,Z3808,Z159,Z159⟩,(R Z907 u17 17),Z1875,Z2754⟩,⟨Z297,Z1198,(R u41 Z2122 41),Z3135⟩,⟨Z498,(R u60 Z1409 60),Z2338,Z3363⟩,⟨(R (R Z666 u73 73) u109 109),Z1585,(R u113 Z2507 113),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,Z736,Z1723,(R u49 Z2578 49)⟩,⟨⟨Z194,Z3871,Z194,Z194⟩,(R Z988 u81 81),(R Z1971 u118 118),Z2822⟩,⟨Z331,Z1250,(R u105 Z2198 105),Z3251⟩,⟨Z545,Z1471,(R Z2380 u109 109),Z3434⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,(R Z771 u80 80),(R Z1763 u97 97),(R u60 Z2643 60)⟩,⟨⟨Z247,Z3908,Z247,Z247⟩,Z1058,Z2058,(R (R (R Z2892 u116 116) u118 118) u128 128)⟩,⟨(R Z375 u40 40),(R u89 Z1316 89),Z2234,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z587,Z1515,Z2403,Z3496⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,Z792,(R Z1844 u40 40),(R u113 Z2724 113)⟩,⟨Z282,(R Z1121 u24 24),Z2076,(R u64 (R u60 Z3064 60) 64)⟩,⟨Z471,(R u89 Z1370 89),Z2267,Z3328⟩,⟨Z621,Z1568,Z2462,Z3534⟩⟩,⟨⟨⟨Z173,Z3827,Z173,Z173⟩,(R Z930 u81 81),(R Z1897 u33 33),Z2793⟩,⟨Z302,Z1229,(R u105 Z2144 105),(R (R Z3157 u109 109) u121 121)⟩,⟨Z503,(R u60 Z1413 60),Z2343,Z3394⟩,⟨Z676,Z1589,(R u49 Z2523 49),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,Z742,Z1730,(R u49 Z2589 49)⟩,⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1014 u24 24),(R Z1976 u118 118),Z2831⟩,⟨Z341,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u105 Z2208 105),(R Z3258 u128 128)⟩,⟨Z556,(R u89 Z1490 89),Z2387,Z3446⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3697,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z775 u80 80),Z1772,Z2647⟩,⟨⟨Z255,Z3915,Z255,Z255⟩,Z1071,Z2062,Z2990⟩,⟨(R (R Z379 u24 24) u40 40),(R u89 Z1323 89),Z2238,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z591,Z1519,Z2415,Z3506⟩⟩,⟨⟨⟨Z150,Z3765,Z150,Z150⟩,Z883,(R Z1865 u116 116),Z2738⟩,⟨Z288,(R (R Z1147 u94 94) u118 118),(R u41 Z2086 41),(R u64 (R u60 Z3070 60) 64)⟩,⟨Z476,(R u60 Z1401 60),(R u41 Z2283 41),Z3333⟩,⟨Z632,Z1572,(R (R Z2484 u80 80) u128 128),Z3542⟩⟩,⟨⟨⟨Z177,Z3832,Z177,Z177⟩,Z941,Z1924,Z2801⟩,⟨Z306,Z1235,(R u105 Z2148 105),Z3177⟩,⟨Z517,Z1428,Z2348,Z3412⟩,⟨Z690,Z1599,(R u49 Z2528 49),Z3614⟩⟩⟩,⟨⟨⟨⟨Z61,Z3665,Z61,Z61⟩,Z747,Z1749,(R Z2626 u116 116)⟩,⟨⟨(R u65 Z226 65),Z3896,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1039 u116 116),(R Z1999 u40 40),Z2840⟩,⟨Z347,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2221,(R Z3262 u128 128)⟩,⟨Z565,Z1502,Z2392,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R u65 Z115 65),(R u65 Z115 65)⟩,Z782,(R Z1791 u33 33),(R u49 Z2688 49)⟩,⟨Z262,Z1095,Z2067,Z2999⟩,⟨Z395,(R u25 Z1343 25),(R u60 Z2242 60),Z3319⟩,⟨Z601,Z1553,Z2426,Z3515⟩⟩,⟨⟨⟨Z154,Z3773,Z154,Z154⟩,Z897,(R Z1870 u116 116),Z2747⟩,⟨Z293,(R Z1172 u24 24),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3121⟩,⟨(R Z483 u9 9),Z1405,Z2300,Z3340⟩,⟨(R Z644 u9 9),Z1581,(R u49 Z2490 49),Z3557⟩⟩,⟨⟨⟨Z181,Z3852,Z181,Z181⟩,Z946,Z1941,Z2806⟩,⟨Z314,Z1240,(R u105 Z2152 105),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩,⟨Z521,Z1437,Z2368,Z3420⟩,⟨Z697,(R u64 Z1622 64),Z2548,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z721 u80 80) u94 94),(R (R (R Z1656 u80 80) u94 94) u128 128),Z2575⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,Z967,(R Z1950 u40 40),Z2818⟩,⟨Z320,Z1245,(R u41 Z2183 41),Z3226⟩,⟨(R Z538 u9 9),(R u25 Z1453 25),Z2374,Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,Z765,Z1755,Z2638⟩,⟨⟨(R u65 Z237 65),Z3903,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1045,Z2020,(R (R (R Z2888 u116 116) u118 118) u128 128)⟩,⟨Z352,(R u25 Z1296 25),(R u60 Z2231 60),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z581,Z1511,Z2400,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3753,(R u65 Z128 65),(R u65 Z128 65)⟩,Z788,(R Z1840 u40 40),(R u113 Z2718 113)⟩,⟨Z275,(R Z1116 u24 24),Z2073,Z3044⟩,⟨(R Z405 u80 80),(R u25 Z1357 25),Z2260,Z3325⟩,⟨(R Z617 u80 80),Z1561,Z2435,Z3528⟩⟩,⟨⟨⟨Z160,Z3822,Z160,Z160⟩,(R Z908 u17 17),Z1880,Z2787⟩,⟨Z298,Z1199,(R u41 Z2125 41),Z3140⟩,⟨Z499,(R u60 Z1410 60),Z2339,Z3368⟩,⟨(R (R Z669 u73 73) u109 109),Z1586,(R u113 Z2511 113),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R u65 Z24 65),(R u65 Z24 65)⟩,Z737,Z1724,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z200 1),Z3872,(R u1 Z200 1),(R u1 Z200 1)⟩,Z989,(R Z1973 u118 118),Z2823⟩,⟨Z335,(R u25 Z1256 25),(R u105 Z2199 105),Z3252⟩,⟨Z547,(R u89 Z1484 89),Z2382,Z3436⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,(R Z772 u80 80),Z1765,Z2644⟩,⟨⟨Z249,Z3909,Z249,Z249⟩,(R Z1067 u17 17),Z2059,Z2946⟩,⟨(R (R Z376 u24 24) u40 40),(R u89 Z1317 89),(R u60 Z2235 60),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z588,Z1516,Z2405,Z3500⟩⟩,⟨⟨⟨Z147,Z3761,Z147,Z147⟩,Z794,Z1845,(R u113 Z2725 113)⟩,⟨Z283,(R (R Z1143 u94 94) u118 118),Z2078,(R u60 Z3067 60)⟩,⟨Z472,(R u89 Z1371 89),(R Z2273 u124 124),Z3330⟩,⟨Z622,Z1569,Z2463,Z3536⟩⟩,⟨⟨⟨Z174,Z3828,Z174,Z174⟩,(R Z931 u81 81),Z1901,Z2794⟩,⟨Z303,Z1231,(R u105 Z2145 105),Z3158⟩,⟨(R Z509 u73 73),(R u60 Z1414 60),Z2344,Z3395⟩,⟨Z678,Z1593,(R u49 Z2525 49),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3653,(R u1 Z43 1),(R u1 Z43 1)⟩,Z743,Z1731,(R u49 Z2591 49)⟩,⟨⟨Z218,Z3887,Z218,Z218⟩,(R Z1015 u24 24),Z1977,Z2833⟩,⟨Z343,(R u89 Z1272 89),(R u105 Z2210 105),(R Z3259 u128 128)⟩,⟨Z557,(R u89 Z1491 89),Z2389,Z3447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,(R u1 Z103 1),(R u1 Z103 1)⟩,Z778,Z1774,(R u60 Z2648 60)⟩,⟨⟨Z258,Z3916,Z258,Z258⟩,Z1072,Z2064,Z2991⟩,⟨Z389,(R u89 Z1324 89),(R u60 Z2239 60),(R u64 Z3288 64)⟩,⟨Z594,Z1520,Z2416,Z3510⟩⟩,⟨⟨⟨Z151,Z3767,Z151,Z151⟩,Z894,(R Z1867 u116 116),Z2743⟩,⟨Z290,Z1148,(R u41 Z2090 41),(R u64 (R u60 Z3071 60) 64)⟩,⟨Z477,Z1402,(R u41 Z2287 41),Z3335⟩,⟨Z633,Z1573,(R (R Z2485 u80 80) u128 128),Z3543⟩⟩,⟨⟨⟨Z178,Z3842,Z178,Z178⟩,Z942,Z1929,Z2802⟩,⟨Z308,Z1236,(R u105 Z2149 105),Z3183⟩,⟨Z518,Z1431,Z2349,Z3413⟩,⟨Z692,Z1605,(R u49 Z2529 49),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,Z748,Z1750,(R u60 Z2633 60)⟩,⟨⟨(R u65 Z227 65),Z3897,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1040 u116 116),(R Z2000 u40 40),(R u64 Z2842 64)⟩,⟨Z348,Z1288,Z2223,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z567,Z1503,Z2396,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R u65 Z116 65),(R u65 Z116 65)⟩,Z783,Z1796,(R u49 Z2693 49)⟩,⟨Z263,Z1100,Z2068,(R u60 Z3004 60)⟩,⟨Z398,(R u25 Z1344 25),(R u60 Z2243 60),Z3320⟩,⟨(R Z612 u80 80),Z1555,Z2427,Z3521⟩⟩,⟨⟨⟨Z156,Z3774,Z156,Z156⟩,Z898,Z1871,Z2749⟩,⟨Z294,(R Z1173 u24 24),Z2117,(R Z3127 u57 57)⟩,⟨(R Z484 u9 9),Z1406,Z2329,Z3341⟩,⟨Z646,Z1582,(R u49 Z2491 49),Z3559⟩⟩,⟨⟨⟨Z182,Z3854,Z182,Z182⟩,Z953,(R Z1945 u40 40),Z2807⟩,⟨Z315,Z1241,(R u105 Z2153 105),(R (R (R Z3210 u94 94) u118 118) u128 128)⟩,⟨Z529,(R Z1444 u124 124),Z2369,Z3422⟩,⟨Z704,(R Z1627 u24 24),(R u113 Z2556 113),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3642,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R (R Z723 u80 80) u94 94),(R (R (R Z1658 u80 80) u94 94) u128 128),(R u49 Z2576 49)⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,Z968,Z1961,Z2819⟩,⟨Z328,Z1246,(R u41 Z2185 41),Z3248⟩,⟨Z543,(R u25 Z1459 25),Z2375,Z3430⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,Z768,(R Z1760 u97 97),(R u60 Z2639 60)⟩,⟨⟨(R u65 Z238 65),Z3904,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1046,Z2024,(R (R Z2890 u118 118) u128 128)⟩,⟨Z353,(R u25 Z1298 25),Z2232,(R u64 Z3274 64)⟩,⟨Z584,Z1512,Z2401,Z3493⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,Z789,(R Z1841 u40 40),(R u113 Z2719 113)⟩,⟨Z276,(R Z1118 u24 24),Z2074,(R (R Z3048 u121 121) u124 124)⟩,⟨Z459,(R u89 Z1368 89),Z2262,Z3326⟩,⟨Z618,Z1562,(R u64 Z2438 64),Z3531⟩⟩,⟨⟨⟨Z161,Z3823,Z161,Z161⟩,Z922,Z1881,Z2790⟩,⟨Z299,Z1200,(R u41 Z2126 41),Z3146⟩,⟨Z500,Z1411,Z2340,Z3392⟩,⟨(R (R Z670 u73 73) u109 109),Z1587,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3598⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3649,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z739,Z1725,(R u49 Z2586 49)⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1010 u24 24),(R Z1974 u118 118),Z2827⟩,⟨Z336,(R u25 Z1257 25),(R u105 Z2200 105),Z3253⟩,⟨Z548,(R u89 Z1485 89),Z2384,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z773 u80 80),Z1770,(R u60 Z2645 60)⟩,⟨⟨Z250,Z3910,Z250,Z250⟩,(R Z1068 u17 17),Z2060,(R Z2971 u57 57)⟩,⟨(R (R Z377 u24 24) u40 40),(R u89 Z1318 89),Z2236,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z589,Z1517,Z2413,Z3503⟩⟩,⟨⟨⟨Z148,Z3763,Z148,Z148⟩,Z795,Z1855,(R u113 Z2726 113)⟩,⟨Z284,(R (R Z1145 u94 94) u118 118),Z2079,(R u60 Z3068 60)⟩,⟨Z473,(R u89 Z1383 89),(R u41 Z2277 41),Z3331⟩,⟨Z627,Z1570,Z2472,Z3539⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,(R Z933 u81 81),(R (R Z1922 u97 97) u109 109),Z2796⟩,⟨Z304,Z1232,(R u105 Z2146 105),Z3168⟩,⟨(R Z510 u73 73),Z1425,Z2345,Z3397⟩,⟨Z681,Z1595,(R u49 Z2526 49),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3654,(R u1 Z44 1),(R u1 Z44 1)⟩,Z745,(R Z1736 u33 33),(R u113 Z2612 113)⟩,⟨⟨(R u65 Z221 65),Z3888,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1032,Z1988,Z2836⟩,⟨Z344,(R u89 Z1273 89),(R u105 Z2211 105),(R Z3260 u128 128)⟩,⟨(R Z562 u73 73),(R u89 Z1492 89),Z2390,Z3449⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R u1 Z104 1),(R u1 Z104 1)⟩,Z779,Z1775,(R u49 Z2682 49)⟩,⟨Z260,(R Z1093 u81 81),Z2065,(R (R Z2995 u121 121) u124 124)⟩,⟨Z391,Z1341,(R u60 Z2240 60),Z3317⟩,⟨Z595,Z1522,Z2417,Z3512⟩⟩,⟨⟨⟨Z152,Z3769,Z152,Z152⟩,Z895,(R Z1868 u116 116),Z2744⟩,⟨Z291,(R Z1169 u24 24),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u60 Z3076 60)⟩,⟨Z478,(R u60 Z1403 60),(R u41 Z2289 41),Z3338⟩,⟨Z634,Z1576,(R (R Z2486 u80 80) u128 128),Z3553⟩⟩,⟨⟨⟨Z179,Z3843,Z179,Z179⟩,Z943,Z1931,Z2803⟩,⟨Z309,Z1237,(R u105 Z2150 105),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩,⟨Z519,Z1432,Z2366,Z3417⟩,⟨Z693,(R u64 Z1610 64),(R u49 Z2531 49),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,Z749,Z1751,Z2635⟩,⟨⟨(R u65 Z231 65),Z3898,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1041 u116 116),(R Z2001 u40 40),(R (R Z2863 u24 24) u40 40)⟩,⟨Z349,(R u25 Z1291 25),Z2228,(R u64 Z3266 64)⟩,⟨Z569,Z1508,Z2397,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,Z784,Z1801,(R u49 Z2694 49)⟩,⟨Z264,Z1102,Z2070,(R Z3025 u57 57)⟩,⟨(R Z400 u80 80),(R u25 Z1352 25),Z2254,Z3321⟩,⟨(R Z613 u80 80),Z1556,Z2428,Z3522⟩⟩,⟨⟨⟨Z157,Z3783,Z157,Z157⟩,Z899,Z1873,Z2750⟩,⟨Z295,Z1184,(R u41 Z2119 41),(R Z3128 u57 57)⟩,⟨Z496,(R u60 Z1407 60),Z2331,Z3343⟩,⟨Z647,Z1583,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z3560⟩⟩,⟨⟨⟨Z183,Z3855,Z183,Z183⟩,Z955,(R Z1946 u40 40),Z2808⟩,⟨Z317,Z1242,Z2170,Z3211⟩,⟨Z530,Z1447,Z2370,Z3424⟩,⟨(R (R Z718 u80 80) u94 94),Z1637,(R u113 Z2557 113),Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688399 ok688399)
