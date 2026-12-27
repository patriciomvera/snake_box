import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 69826438094895) (lf 90117) (lf 90117)) (node (lf 48929945346069) (lf 3342667) (lf 48929945346069) (lf 48929945346069)) (lf 1080961228892078224) (lf 16443416773)) (node (node (lf 11342520455) (lf 66528440148023) (lf 11342520455) (lf 11342520455)) (node (lf 14832345237) (lf 2080894) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 4501428942933745811482)) (node (node (lf 112709673787525) (lf 68727664967788) (lf 112709673787525) (lf 112709673787525)) (lf 1026919682631049348) (lf 1144019321196298398) (lf 1144037465621446814)) (node (node (lf 88520417992845) (lf 3326211) (lf 88520417992845) (lf 88520417992845)) (lf 129205167055019) (lf 3984911093423145517068) (lf 66528037642343))) (node (node (node (lf 4630814725) (lf 131407143362735) (lf 4630814725) (lf 4630814725)) (node (lf 6789122479188201341064) (lf 3293535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 522448346657619988) (lf 14564384967)) (node (node (lf 5033271307) (lf 135805189939383) (lf 5033271307) (lf 5033271307)) (lf 88521357582479) (lf 8254873643) (lf 68725718556701)) (node (node (lf 43431850270731) (lf 572024230805094494) (lf 43431850270731) (lf 43431850270731)) (lf 100616656707719) (lf 1468229559387799623) (lf 141302345474209)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 52232104501263) (lf 7449960523))) (node (node (node (lf 1543626759) (lf 16175186096) (lf 1543626759) (lf 1543626759)) (node (lf 10404368998033204142090) (lf 3285391) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 7986405415) (lf 66526426865689)) (node (node (lf 13624369291) (lf 544999333566283832) (lf 13624369291) (lf 13624369291)) (lf 88521223381137) (lf 16980025517) (lf 1135028616360984732)) (node (node (lf 81605370723245044522893318) (lf 140204310257855) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 468405150323884068) (lf 14564253833) (lf 1876069)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (lf 105015240155307) (lf 131405532684431) (lf 68726792478797))) (node (node (node (lf 7305658333200028598407) (lf 139104933028053) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15944663597068) (lf 3277179) (lf 15944663597068) (lf 15944663597068)) (lf 3825655833) (lf 136903762026649)) (node (node (lf 24740957888517) (lf 69827243630683) (lf 24740957888517) (lf 24740957888517)) (lf 55528357404677) (lf 8523341871) (lf 69825364418591)) (node (node (lf 113811198828687) (lf 141304224686305) (lf 113811198828687) (lf 113811198828687)) (lf 828759099802157192) (lf 113813212455051) (lf 7449944167)) (node (node (lf 10256777044239291965446) (lf 3277107) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8781505959783715618958) (lf 5973385285) (lf 1957999)))) (node (node (node (node (lf 1138823) (lf 132507192090799) (lf 1138823) (lf 1138823)) (node (lf 252215324504653832) (lf 3277139) (lf 252215324504653832) (lf 252215324504653832)) (lf 168229171806260) (lf 1761367)) (node (node (lf 92919001325701) (lf 65427854778423) (lf 92919001325701) (lf 92919001325701)) (lf 34636696870935) (lf 136901614280873) (lf 53332555816989)) (node (node (lf 95118293049477) (lf 141304224768245) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 14295867589) (lf 53332622934104)) (node (node (lf 88520417976457) (lf 3293449) (lf 88520417976457) (lf 88520417976457)) (lf 1417261) (lf 121509793849485) (lf 62129454227497))) (node (node (node (lf 13221568645) (lf 8855513644349823500462) (lf 13221568645) (lf 13221568645)) (node (lf 7969822190145161576584) (lf 3228003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 16577716439)) (node (node (lf 2885902347) (lf 1144050110474928310) (lf 2885902347) (lf 2885902347)) (lf 7010483411371519295630) (lf 1532075) (lf 139103322218709)) (node (node (lf 25840603766799) (lf 572022031244836926) (lf 25840603766799) (lf 25840603766799)) (lf 127005338427527) (lf 15503843527) (lf 9445746397716005191840)) (node (node (lf 29139004465157) (lf 3211543) (lf 29139004465157) (lf 29139004465157)) (lf 11879686285) (lf 495439394686681102) (lf 7181262891))) (node (node (node (lf 4765048839) (lf 2007157) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3277173) (lf 87421711769739) (lf 87421711769739)) (lf 12416639143) (lf 12691900403601495457816)) (node (node (lf 15944059559947) (lf 141303956283577) (lf 15944059559947) (lf 15944059559947)) (lf 725166411895472272) (lf 138550948823212) (lf 53332690034719)) (node (node (lf 87420906365063) (lf 9445881521099733975230) (lf 87420906365063) (lf 87420906365063)) (lf 97318121824421) (lf 13289160840) (lf 7047258149)) (node (node (lf 954862087250813060) (lf 3211559) (lf 954862087250813060) (lf 954862087250813060)) (lf 131404458762415) (lf 1071970524325265550) (lf 62129722662989))) (node (node (node (lf 22541666164743) (lf 139104664461525) (lf 22541666164743) (lf 22541666164743)) (node (lf 50579481198604) (lf 1245208) (lf 50579481198604) (lf 50579481198604)) (lf 66524279136281) (lf 16711884953)) (node (node (lf 80999653353768227677749252) (lf 140204713140459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 10773348927599370608644) (lf 34638307647519) (lf 123710025162959)) (node (node (lf 7600842271574581174410) (lf 1157564759124345056) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 58827026571307) (lf 128656552321162) (lf 7986864231)) (node (node (lf 118207768879239) (lf 3350935) (lf 118207768879239) (lf 118207768879239)) (lf 132503030849709) (lf 7852499029) (lf 69826572574823)))) (node (node (node (node (lf 1409359877) (lf 140203907735759) (lf 1409359877) (lf 1409359877)) (node (lf 396347555212066824) (lf 3211609) (lf 396347555212066824) (lf 396347555212066824)) (lf 12483739828) (lf 5973401623)) (node (node (lf 10268844169) (lf 140204444672215) (lf 10268844169) (lf 10268844169)) (lf 52231030431771) (lf 1116994424628740264) (lf 53332555767885)) (node (node (lf 6346382602072256233604) (lf 17249050869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 56628540203047) (lf 14295801989) (lf 6510329944)) (node (node (lf 6493974569610265067656) (lf 3260685) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 59926403915789) (lf 112713499443340) (lf 13282160193960349040680))) (node (node (node (lf 13221666949) (lf 62129789829224) (lf 13221666949) (lf 13221666949)) (node (lf 32437673631771) (lf 3178857) (lf 32437673631771) (lf 32437673631771)) (lf 16443154597) (lf 16577650839)) (node (node (lf 9597722763) (lf 66528440295513) (lf 9597722763) (lf 9597722763)) (lf 8191210140627843072142) (lf 12819325083) (lf 139103322218653)) (node (node (lf 43432789794827) (lf 141304358887647) (lf 43432789794827) (lf 43432789794827)) (lf 1035927981531652230) (lf 15503777927) (lf 843877)) (node (node (lf 10182981046451145187332) (lf 3326231) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 25841409253391) (lf 122609439695047) (lf 16040943787))) (node (node (node (lf 11208302727) (lf 66528306045013) (lf 11208302727) (lf 11208302727)) (node (lf 102265185861787) (lf 3252619) (lf 102265185861787) (lf 102265185861787)) (lf 12819292311) (lf 16711885015)) (node (node (lf 42333143932939) (lf 9445854497302812229816) (lf 42333143932939) (lf 42333143932939)) (lf 1008894837687255184) (lf 1564735) (lf 69825498701903)) (node (node (lf 113810124972175) (lf 141304359002361) (lf 113810124972175) (lf 113810124972175)) (lf 97318121824393) (lf 1663051) (lf 7852564517)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (lf 105015105904783) (lf 712789) (lf 62129722466349))) (node (node (node (lf 22541666230281) (lf 1135043461982748852) (lf 22541666230281) (lf 22541666230281)) (node (lf 10537361557) (lf 1409068) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 8255152219)) (node (node (lf 86321394720907) (lf 139654890217658) (lf 86321394720907) (lf 86321394720907)) (lf 99517145063557) (lf 140200551866543) (lf 123710025097375)) (node (node (lf 9346855575561) (lf 3195139) (lf 9346855575561) (lf 9346855575561)) (lf 10994736874783114616842) (lf 51132458688525) (lf 4353927054535982366758)) (node (node (lf 118209782210711) (lf 3293509) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 7852433429) (lf 69826572574767)))) (node (node (node (node (lf 2483134469) (lf 140203773485231) (lf 2483134469) (lf 2483134469)) (node (lf 88520954912905) (lf 3178845) (lf 88520954912905) (lf 88520954912905)) (lf 7852204085) (lf 7986667591)) (node (node (lf 1138699) (lf 136905775308983) (lf 1138699) (lf 1138699)) (lf 423372451913875478) (lf 4228341803) (lf 53332555702301)) (node (node (lf 7527046286980976582788) (lf 2089087) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 10847144912193109417990) (lf 125907840311429) (lf 141302345490649)) (node (node (lf 792721505079378056) (lf 3293455) (lf 792721505079378056) (lf 792721505079378056)) (lf 59376648142860) (lf 52232104534087) (lf 8255283307))) (node (node (node (lf 1006706695) (lf 7584202856) (lf 1006706695) (lf 1006706695)) (node (lf 50031738724379) (lf 3342697) (lf 50031738724379) (lf 50031738724379)) (lf 3825655847) (lf 53332287348761)) (node (node (lf 10403045515) (lf 545000433883349080) (lf 10403045515) (lf 10403045515)) (lf 123705863954589) (lf 12550774941) (lf 139103053652125)) (node (node (lf 43433863536647) (lf 140204578889919) (lf 43433863536647) (lf 43433863536647)) (lf 57727112241161) (lf 127008023044231) (lf 1892581)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (lf 495430047025676326) (lf 122609439694991) (lf 1126030764498567338))) (node (node (node (lf 13355835527) (lf 64328208916533) (lf 13355835527) (lf 13355835527)) (node (lf 15944730714125) (lf 3187075) (lf 15944730714125) (lf 15944730714125)) (lf 16577388695) (lf 136904298930389)) (node (node (lf 42332338626565) (lf 2056315) (lf 42332338626565) (lf 42332338626565)) (lf 55528357437477) (lf 4228309039) (lf 52232909873183)) (node (node (lf 113811198697611) (lf 141304358969569) (lf 113811198697611) (lf 113811198697611)) (lf 828759099802173604) (lf 12175328513094859710474) (lf 16443547813)) (node (node (lf 47832447000599) (lf 3326251) (lf 47832447000599) (lf 47832447000599)) (lf 7010555477762724118670) (lf 1761493) (lf 68726792233005))) (node (node (node (lf 92918464454791) (lf 2023543) (lf 92918464454791) (lf 92918464454791)) (node (lf 10805813397) (lf 1835104) (lf 10805813397) (lf 10805813397)) (lf 8120639529) (lf 6376087579)) (node (node (lf 112710479093899) (lf 68727732084845) (lf 112710479093899) (lf 112710479093899)) (lf 125906229502117) (lf 140200551833759) (lf 140202699579551)) (node (node (lf 1140965388) (lf 3260675) (lf 1140965388) (lf 1140965388)) (lf 96218878664843) (lf 486439342458880068) (lf 16577781959)) (node (node (lf 963870386419851398) (lf 3293511) (lf 963870386419851398) (lf 963870386419851398)) (lf 797232803100295312) (lf 16443449557) (lf 61030076637231))))) (node (node (node (node (node (lf 141837671120900) (lf 110621361574202983892762670) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346057) (lf 3162451) (lf 48929945346057) (lf 48929945346057)) (lf 450613) (lf 14295802005)) (node (node (lf 84122371432581) (lf 69826975162455) (lf 84122371432581) (lf 84122371432581)) (lf 8117288054694580748428) (lf 136901614297257) (lf 1810525)) (node (node (lf 95118293082253) (lf 68727664967772) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 1613893) (lf 1144036915261587614)) (node (node (lf 97316511015053) (lf 3350935) (lf 97316511015053) (lf 97316511015053)) (lf 129204361715851) (lf 486439342458830860) (lf 62129454243881))) (node (node (node (lf 9463472261) (lf 140203773255855) (lf 9463472261) (lf 9463472261)) (node (lf 7969714099905612644488) (lf 3318163) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515701) (lf 16577667287)) (node (node (lf 1812062219) (lf 1144050661371723990) (lf 1812062219) (lf 1812062219)) (lf 87421577519247) (lf 8254873627) (lf 68725718491165)) (node (node (lf 17043571204103) (lf 572024230805094462) (lf 17043571204103) (lf 17043571204103)) (lf 127005875314855) (lf 1468229558850871302) (lf 141302345441441)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (lf 95119232770189) (lf 61029271330831) (lf 7449960491))) (node (node (node (lf 4764852231) (lf 140753663541424) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426501156891) (lf 3309935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7986405399) (lf 66526963769369)) (node (node (lf 13624500363) (lf 136905775554745) (lf 13624500363) (lf 13624500363)) (lf 123705863938201) (lf 16980025501) (lf 1826911)) (node (node (lf 87420906365067) (lf 140203773386943) (lf 87420906365067) (lf 87420906365067)) (lf 468396903785332744) (lf 14564237449) (lf 7315726437)) (node (node (lf 117108525670533) (lf 3260709) (lf 117108525670533) (lf 117108525670533)) (lf 105015240155303) (lf 131406606491791) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 139104933028021) (lf 1122313) (lf 1122313)) (node (lf 414347110381682700) (lf 3309947) (lf 414347110381682700) (lf 414347110381682700)) (lf 8120639543) (lf 16711950553)) (node (node (lf 42333143932933) (lf 69827243499579) (lf 42333143932933) (lf 42333143932933)) (lf 55528894275589) (lf 8523341855) (lf 69825364353055)) (node (node (lf 6420178585566483398790) (lf 141303956250849) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1400875) (lf 129206375243915) (lf 7986815079)) (node (node (lf 87421443301511) (lf 3309875) (lf 87421443301511) (lf 87421443301511)) (lf 8781505959233624260750) (lf 7852466261) (lf 69826572574827)))) (node (node (node (node (lf 9262121092) (lf 140203907735783) (lf 9262121092) (lf 9262121092)) (node (lf 396330512580509704) (lf 3293523) (lf 396330512580509704) (lf 396330512580509704)) (lf 1499317) (lf 6376071255)) (node (node (lf 10268778629) (lf 13798705064517816729654) (lf 10268778629) (lf 10268778629)) (lf 52228882915351) (lf 136901614280857) (lf 68725718605901)) (node (node (lf 112710479093893) (lf 139105067245789) (lf 112710479093893) (lf 112710479093893)) (lf 56628540153895) (lf 15369609413) (lf 53332622934104)) (node (node (lf 97316510998665) (lf 3326217) (lf 97316510998665) (lf 97316510998665)) (lf 24741897609229) (lf 121509793800333) (lf 66527500738601))) (node (node (node (lf 10000375941) (lf 9372022478413690945710) (lf 10000375941) (lf 10000375941)) (node (lf 7969822190145161560200) (lf 3260771) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482917) (lf 14967038103)) (node (node (lf 5033385995) (lf 2039929) (lf 5033385995) (lf 5033385995)) (lf 8191075032088930599054) (lf 1532059) (lf 123709890928797)) (node (node (lf 43432789811215) (lf 141304358985951) (lf 43432789811215) (lf 43432789811215)) (lf 819750800968704134) (lf 13893165191) (lf 1153045214564941984)) (node (node (lf 46731190509573) (lf 3227927) (lf 46731190509573) (lf 46731190509573)) (lf 11611185293) (lf 495447641359466510) (lf 4501501009324950503466))) (node (node (node (lf 2582715319200744800263) (lf 68727597867109) (lf 2582715319200744800263) (lf 2582715319200744800263)) (node (lf 102815008792731) (lf 3309941) (lf 102815008792731) (lf 102815008792731)) (lf 12416639127) (lf 15101272279)) (node (node (lf 24740152582155) (lf 141303956054201) (lf 24740152582155) (lf 24740152582155)) (lf 1008894837821505688) (lf 138550948823196) (lf 53332690001999)) (node (node (lf 96216999387271) (lf 9445881521099197104318) (lf 96216999387271) (lf 96216999387271)) (lf 101716168335525) (lf 118760544960648) (lf 7852630117)) (node (node (lf 954862087519248516) (lf 3260711) (lf 954862087519248516) (lf 954862087519248516)) (lf 105015105904807) (lf 1071978770998050958) (lf 62129722662957))) (node (node (node (lf 13745036271621) (lf 139104664461493) (lf 13745036271621) (lf 13745036271621)) (node (lf 88521223397517) (lf 1277980) (lf 88521223397517) (lf 88521223397517)) (lf 3825639465) (lf 9150593986187843240088)) (node (node (lf 81000833945388945089052676) (lf 140204713140411) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 99517413531813) (lf 69823216672815) (lf 140202833862871)) (node (node (lf 7600842271574581174406) (lf 1157563659344281824) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 58827831877675) (lf 128656686538890) (lf 7449927719)) (node (node (lf 118209782161559) (lf 3178821) (lf 118209782161559) (lf 118209782161559)) (lf 97318524493969) (lf 6241820693) (lf 62129856897103)))) (node (node (node (node (lf 2483101701) (lf 140203907735727) (lf 2483101701) (lf 2483101701)) (node (lf 101715094462613) (lf 3277145) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 6376054855)) (node (node (lf 11342585993) (lf 140204444672183) (lf 11342585993) (lf 11342585993)) (lf 52228882882575) (lf 1116994424628740248) (lf 68725987057749)) (node (node (lf 7526974222789667537028) (lf 17249050845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 56628003266567) (lf 15369543813) (lf 6510313560)) (node (node (lf 720655664502898824) (lf 3326221) (lf 720655664502898824) (lf 720655664502898824)) (lf 24741830492172) (lf 120960038027404) (lf 13282196222757368004648))) (node (node (node (lf 13221798021) (lf 62129789829224) (lf 13221798021) (lf 13221798021)) (node (lf 50029859676187) (lf 3211625) (lf 50029859676187) (lf 50029859676187)) (lf 16443154581) (lf 9076798002144061472918)) (node (node (lf 10403029131) (lf 66528306077785) (lf 10403029131) (lf 10403029131)) (lf 8191210140077751713934) (lf 16845889723) (lf 139103053717709)) (node (node (lf 43433863536651) (lf 141304358887615) (lf 43433863536651) (lf 43433863536651)) (lf 1384489) (lf 127008023109831) (lf 876645)) (node (node (lf 10182981059645284720644) (lf 3162395) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 61026049810471) (lf 131405532717255) (lf 16846250187))) (node (node (node (lf 13355786375) (lf 66528305913909) (lf 13355786375) (lf 13355786375)) (node (lf 102265051635850) (lf 3277175) (lf 102265051635850) (lf 102265051635850)) (lf 16577454263) (lf 14564384921)) (node (node (lf 42334217674763) (lf 1121531563521802424) (lf 42334217674763) (lf 42334217674763)) (lf 1351717) (lf 4228341807) (lf 53332689936415)) (node (node (lf 113811198713999) (lf 141304359002353) (lf 113811198713999) (lf 113811198713999)) (lf 101716168319113) (lf 50033081294923) (lf 6778560549)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (lf 105015105872015) (lf 745557) (lf 68726792429645))) (node (node (node (lf 9740061023700435124228) (lf 1135043461982617780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 121506572230805) (lf 1425454) (lf 121506572230805) (lf 121506572230805)) (lf 66524279119913) (lf 6241869851)) (node (node (lf 95117487743115) (lf 138555311341754) (lf 95117487743115) (lf 95117487743115)) (lf 125906229469349) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 9346788458504) (lf 3219847) (lf 9346788458504) (lf 9346788458504)) (lf 10994736881380184383498) (lf 59928551710733) (lf 16577847527)) (node (node (lf 118209782145159) (lf 3342661) (lf 118209782145159) (lf 118209782145159)) (lf 132503030833321) (lf 4280059004650550493204) (lf 62129856700463)))) (node (node (node (node (lf 4630618117) (lf 131407411798191) (lf 4630618117) (lf 4630618117)) (node (lf 101715631349909) (lf 3244381) (lf 101715631349909) (lf 101715631349909)) (lf 3557072917) (lf 7986667543)) (node (node (lf 1006739467) (lf 140204310323415) (lf 1006739467) (lf 1006739467)) (lf 423372451913875470) (lf 4228341787) (lf 68725987057693)) (node (node (lf 1171471) (lf 69827243728991) (lf 1171471) (lf 1171471)) (lf 100617059377319) (lf 1026937276964839556) (lf 141302345490593)) (node (node (lf 792721505079361672) (lf 3326223) (lf 792721505079361672) (lf 792721505079361672)) (lf 59376648093708) (lf 61029271330891) (lf 7315742795))) (node (node (node (lf 1543577607) (lf 7584186472) (lf 1543577607) (lf 1543577607)) (node (lf 32437673615371) (lf 3178861) (lf 32437673615371) (lf 32437673615371)) (lf 7986421815) (lf 66526426882073)) (node (node (lf 11476787339) (lf 545000433883349048) (lf 11476787339) (lf 11476787339)) (lf 88521357598865) (lf 16980074669) (lf 1135030266232471756)) (node (node (lf 43433863667727) (lf 140204578824415) (lf 43433863667727) (lf 43433863667727)) (lf 57728185999397) (lf 1035945575865442438) (lf 1925349)) (node (node (lf 117108525703317) (lf 3293467) (lf 117108525703317) (lf 117108525703317)) (lf 495421800352890894) (lf 131405532717199) (lf 68727060930667))) (node (node (node (lf 11208417415) (lf 13724918087123332661300) (lf 11208417415) (lf 11208417415)) (node (lf 51129237069845) (lf 3195259) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651826838) (lf 123709622493337)) (node (node (lf 24740957921293) (lf 69827377979499) (lf 24740957921293) (lf 24740957921293)) (lf 55528894308389) (lf 4228309023) (lf 69825364451359)) (node (node (lf 96217938911367) (lf 141304358904033) (lf 96217938911367) (lf 96217938911367)) (lf 792726454291169416) (lf 12175328519691929477130) (lf 15369543845)) (node (node (lf 30238650327047) (lf 3162419) (lf 30238650327047) (lf 30238650327047)) (lf 8781505959783715651750) (lf 1753300) (lf 110016824881924623630630988))) (node (node (node (lf 9731907719) (lf 69827109511271) (lf 9731907719) (lf 9731907719)) (node (lf 10805813389) (lf 1966192) (lf 10805813389) (lf 10805813389)) (lf 8120639513) (lf 8255135819)) (node (node (lf 112711552835723) (lf 68727732019293) (lf 112711552835723) (lf 112711552835723)) (lf 125905692565637) (lf 140200551768223) (lf 140202699514015)) (node (node (lf 1140965384) (lf 3285391) (lf 1140965384) (lf 1140965384)) (lf 129204361732267) (lf 414373501882368012) (lf 16577781927)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (lf 1080961229026328744) (lf 14564368533) (lf 69826438291535))))) (node (node (node (node (node (lf 1106053) (lf 140203907735787) (lf 1106053) (lf 1106053)) (node (lf 31337759285257) (lf 3195219) (lf 31337759285257) (lf 31337759285257)) (lf 483381) (lf 16443416725)) (node (node (lf 92918464454789) (lf 69826975162423) (lf 92918464454789) (lf 92918464454789)) (lf 1302559) (lf 136901614297241) (lf 53332555817037)) (node (node (lf 112710479126669) (lf 68727664902236) (lf 112710479126669) (lf 112710479126669)) (lf 30239724216359) (lf 1459212463857246212) (lf 1843297)) (node (node (lf 88520417992841) (lf 3178761) (lf 88520417992841) (lf 88520417992841)) (lf 1053944578930204810) (lf 121509793849541) (lf 66527500754985))) (node (node (node (lf 10000343173) (lf 9372026984762366017742) (lf 10000343173) (lf 10000343173)) (node (lf 7969822190145161576596) (lf 3162467) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622757) (lf 14564384919)) (node (node (lf 2885804043) (lf 1144050661371592886) (lf 2885804043) (lf 2885804043)) (lf 122606218076311) (lf 549473243359428634) (lf 105181121517887267174711324)) (node (node (lf 25839664226311) (lf 572024230804963390) (lf 25839664226311) (lf 25839664226311)) (lf 127004935774343) (lf 1468229559387742214) (lf 1153045214564942040)) (node (node (lf 46730922074117) (lf 3293461) (lf 46730922074117) (lf 46730922074117)) (lf 11611234445) (lf 495447641359466566) (lf 8255266891))) (node (node (node (lf 2617434119) (lf 140753663541424) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426366930954) (lf 3178869) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4353710855362368028694) (lf 12691900407449987498068)) (node (node (lf 7453250302387237781643) (lf 141303956299961) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 123705863938193) (lf 16979959965) (lf 53332690034767)) (node (node (lf 96216999387275) (lf 9445881521099734106334) (lf 96216999387275) (lf 96216999387275)) (lf 468405150323884040) (lf 14497136836) (lf 7852597349)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (lf 97318524477583) (lf 1071978770998051014) (lf 59930564993069))) (node (node (node (lf 13745036271623) (lf 136905641205973) (lf 13745036271623) (lf 13745036271623)) (node (lf 50579481247764) (lf 3342715) (lf 50579481247764) (lf 50579481247764)) (lf 31339772715033) (lf 15101272217)) (node (node (lf 42334217674757) (lf 13946297033705294348346) (lf 42334217674757) (lf 42334217674757)) (lf 10773132750418941878276) (lf 34638576082975) (lf 105785658228184424664186958)) (node (node (lf 7600770206283894702214) (lf 1157564759124410608) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 32438747504683) (lf 129206509461643) (lf 7047274567)) (node (node (lf 100615985504407) (lf 3326259) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 5973385237) (lf 62129856929871)))) (node (node (node (node (lf 1089541) (lf 132507192058063) (lf 1089541) (lf 1089541)) (node (lf 396347555212083220) (lf 3342675) (lf 396347555212083220) (lf 396347555212083220)) (lf 1532085) (lf 5973401671)) (node (node (lf 11342520453) (lf 13798732086115580952630) (lf 11342520453) (lf 11342520453)) (lf 34636696870927) (lf 136901614182553) (lf 51133398229021)) (node (node (lf 112711552835717) (lf 16980599029) (lf 112711552835717) (lf 112711552835717)) (lf 56627600613383) (lf 13758931077) (lf 53332622934104)) (node (node (lf 97317584773261) (lf 3178765) (lf 97317584773261) (lf 97317584773261)) (lf 59926403964965) (lf 120960038027460) (lf 66528037642281))) (node (node (node (lf 11074117765) (lf 1974385) (lf 11074117765) (lf 11074117765)) (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (lf 1482901) (lf 16577650887)) (node (node (lf 5033517067) (lf 66528440393833) (lf 5033517067) (lf 5033517067)) (lf 8191210140627843104918) (lf 2056379) (lf 139103322218701)) (node (node (lf 43433863553039) (lf 141304358953183) (lf 43433863553039) (lf 43433863553039)) (lf 1035927981531660455) (lf 15503909063) (lf 1153045214564909216)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (lf 792728653582860428) (lf 495447641359433742) (lf 16846282987))) (node (node (node (lf 9597689991) (lf 68727597867093) (lf 9597689991) (lf 9597689991)) (node (lf 102815008776331) (lf 3342709) (lf 102815008776331) (lf 102815008776331)) (lf 16577405111) (lf 136904298930391)) (node (node (lf 42332338626571) (lf 1153058410315284696) (lf 42332338626571) (lf 42332338626571)) (lf 1008894837821505680) (lf 138550948757660) (lf 69825498701911)) (node (node (lf 113809185431687) (lf 9445881518900173848766) (lf 113809185431687) (lf 113809185431687)) (lf 92919941079177) (lf 14497136776) (lf 7315693605)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (lf 96218744414351) (lf 1071978770998018190) (lf 68727060930637))) (node (node (node (lf 22541129293829) (lf 139104664330421) (lf 22541129293829) (lf 22541129293829)) (node (lf 10805813403) (lf 1294366) (lf 10805813403) (lf 10805813403)) (lf 3825639449) (lf 6376104027)) (node (node (lf 81000834017446539126980612) (lf 139105067163835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 95119098552453) (lf 69823216607263) (lf 123710025162911)) (node (node (lf 7600842271574514024582) (lf 3162371) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 32438747488267) (lf 1679437) (lf 7986798663)) (node (node (lf 100615985488007) (lf 3227973) (lf 100615985488007) (lf 100615985488007)) (lf 132503030849705) (lf 7852433477) (lf 62129856897071)))) (node (node (node (node (lf 4630585349) (lf 132507191861423) (lf 4630585349) (lf 4630585349)) (node (lf 101715631349911) (lf 3293529) (lf 101715631349911) (lf 101715631349911)) (lf 3825639461) (lf 7986733143)) (node (node (lf 11342651529) (lf 136905775440087) (lf 11342651529) (lf 11342651529)) (lf 279240221072211982) (lf 1116994424494424216) (lf 53332555767837)) (node (node (lf 7527046280383705464964) (lf 16980549853) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 56628540137479) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 792713258540826760) (lf 3211535) (lf 792713258540826760) (lf 792713258540826760)) (lf 59376648142884) (lf 120960037978252) (lf 1925227))) (node (node (node (lf 7231862348606289805445) (lf 62129789829224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 32437539397643) (lf 3260777) (lf 32437539397643) (lf 32437539397643)) (lf 1499191) (lf 1777753)) (node (node (lf 11476770955) (lf 66528306077753) (lf 11476770955) (lf 11476770955)) (lf 88521357631641) (lf 12550758555) (lf 121510330736797)) (node (node (lf 25840603750407) (lf 141304358756543) (lf 25840603750407) (lf 25840603750407)) (lf 22542605918217) (lf 118211393151111) (lf 876647)) (node (node (lf 10182981059645553156100) (lf 3195163) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 61026049810447) (lf 113813078204559) (lf 16846250155))) (node (node (node (lf 10134610055) (lf 68727329300533) (lf 10134610055) (lf 10134610055)) (node (lf 102265185853578) (lf 3309943) (lf 102265185853578) (lf 102265185853578)) (lf 12282290327) (lf 136903762043033)) (node (node (lf 15944059559941) (lf 1153058410315055288) (lf 15944059559941) (lf 15944059559941)) (lf 29140078370853) (lf 4228341791) (lf 69825498701855)) (node (node (lf 96217938911371) (lf 141304359002337) (lf 96217938911371) (lf 96217938911371)) (lf 101716705222793) (lf 58829174317131) (lf 4280131071041755185188)) (node (node (lf 30238247673863) (lf 3260715) (lf 30238247673863) (lf 30238247673863)) (lf 131404458746023) (lf 745559) (lf 68726792429613))) (node (node (node (lf 9740061028098481635332) (lf 1117027413064843444) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10537361549) (lf 1671244) (lf 10537361549) (lf 10537361549)) (lf 66524279119897) (lf 6376087627)) (node (node (lf 112709673787531) (lf 139654822969530) (lf 112709673787531) (lf 112709673787531)) (lf 125905424130181) (lf 105015642808479) (lf 140202699579599)) (node (node (lf 9346788458504) (lf 3227907) (lf 9346788458504) (lf 9346788458504)) (lf 10994736881380318601226) (lf 59928551661581) (lf 16040911047)) (node (node (lf 819742003801809030) (lf 3211591) (lf 819742003801809030) (lf 819742003801809030)) (lf 132503030833297) (lf 14832836821) (lf 69826438324303)))) (node (node (node (node (lf 2483200005) (lf 140203773452495) (lf 2483200005) (lf 2483200005)) (node (lf 101715631349897) (lf 3342685) (lf 101715631349897) (lf 101715631349897)) (lf 7852171301) (lf 4353854988144777674774)) (node (node (lf 1812045835) (lf 140204310323383) (lf 1812045835) (lf 1812045835)) (lf 423372451913842702) (lf 8254906427) (lf 68725718556749)) (node (node (lf 17043571204107) (lf 69827243663455) (lf 17043571204107) (lf 17043571204107)) (lf 96218610196615) (lf 1630279) (lf 141302345474265)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (lf 11879686315) (lf 52232104534031) (lf 7315742763))) (node (node (node (lf 2617319431) (lf 141303419363505) (lf 2617319431) (lf 2617319431)) (node (lf 50031738740763) (lf 3244397) (lf 50031738740763) (lf 50031738740763)) (lf 4228309031) (lf 66526963769429)) (node (node (lf 13624270987) (lf 545000433883217976) (lf 13624270987) (lf 13624270987)) (lf 123705863954585) (lf 16980074653) (lf 1008927826794610844)) (node (node (lf 81605370651179753903570950) (lf 140204578693311) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 57727112224777) (lf 14564253893) (lf 1925351)) (node (node (lf 99516071190661) (lf 3326235) (lf 99516071190661) (lf 99516071190661)) (lf 495430047025676302) (lf 131406606491847) (lf 62129722712141))) (node (node (node (lf 13355901063) (lf 13724936101521842143284) (lf 13355901063) (lf 13355901063)) (node (lf 51129237069837) (lf 3219847) (lf 51129237069837) (lf 51129237069837)) (lf 1515577) (lf 16711885013)) (node (node (lf 42333143965709) (lf 69827377979483) (lf 42333143965709) (lf 42333143965709)) (lf 55528088969221) (lf 8523341879) (lf 69825364418639)) (node (node (lf 113810124955783) (lf 141304224751857) (lf 113810124955783) (lf 113810124955783)) (lf 828755251310133384) (lf 12175328519692063694858) (lf 134155788124324)) (node (node (lf 47830836371463) (lf 3195187) (lf 47830836371463) (lf 47830836371463)) (lf 8781442908838841073806) (lf 1744981) (lf 110016382146554406048989228))) (node (node (node (lf 92919001325703) (lf 69827109511255) (lf 92919001325703) (lf 92919001325703)) (node (lf 14832378013) (lf 2031736) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 6107521051)) (node (node (lf 86321394720901) (lf 68727329366109) (lf 86321394720901) (lf 86321394720901)) (lf 810742502202318980) (lf 860289795624386718) (lf 1144037465621446862)) (node (node (lf 1140949000) (lf 3293443) (lf 1140949000) (lf 1140949000)) (lf 129204227498123) (lf 486431095920295948) (lf 15503777959)) (node (node (lf 13745439023113) (lf 3244363) (lf 13745439023113) (lf 13745439023113)) (lf 1080961229026328720) (lf 14832804037) (lf 69826438291503))))) (node (node (node (node (node (lf 1138821) (lf 132507192090831) (lf 1138821) (lf 1138821)) (node (lf 48929945329673) (lf 3227987) (lf 48929945329673) (lf 48929945329673)) (lf 483383) (lf 9003002018649834291348)) (node (node (lf 9731907717) (lf 69826975031351) (lf 9731907717) (lf 9731907717)) (lf 17044242358287) (lf 101716973658265) (lf 68725987057755)) (node (node (lf 112711552868493) (lf 68727262249052) (lf 112711552868493) (lf 112711552868493)) (lf 25841275035655) (lf 1459221260487139332) (lf 53332690051161)) (node (node (lf 97316511015049) (lf 3211529) (lf 97316511015049) (lf 97316511015049)) (lf 1053944579064422538) (lf 112713566560397) (lf 66528037642341))) (node (node (node (lf 11074084997) (lf 9372026984762366017710) (lf 11074084997) (lf 11074084997)) (node (lf 7969822186296669536392) (lf 3195235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 14967038151)) (node (node (lf 5033287691) (lf 1117028512710705334) (lf 5033287691) (lf 5033287691)) (lf 122608365592731) (lf 1564859) (lf 123709890928845)) (node (node (lf 43431850270727) (lf 572024230268092478) (lf 43431850270727) (lf 43431850270727)) (lf 127005875364007) (lf 14430101703) (lf 1013431976714764448)) (node (node (lf 46732801155093) (lf 3326229) (lf 46732801155093) (lf 46732801155093)) (lf 11879686309) (lf 423381800648753166) (lf 8255266859))) (node (node (node (lf 4764917767) (lf 17181843632) (lf 4764917767) (lf 4764917767)) (node (lf 10404369013426501148682) (lf 3228021) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 12819308727) (lf 12691792317210438565912)) (node (node (lf 1155085) (lf 141303956283609) (lf 1155085) (lf 1155085)) (lf 123705863905425) (lf 102266662387868) (lf 69825498701915)) (node (node (lf 113809185431691) (lf 9445881521099734106302) (lf 113809185431691) (lf 113809185431691)) (lf 468405150323867656) (lf 118760544960648) (lf 7047258181)) (node (node (lf 810733705035423876) (lf 3326245) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015240155279) (lf 999912930287337614) (lf 68727060930661))) (node (node (node (lf 22541129293831) (lf 136905641074869) (lf 22541129293831) (lf 22541129293831)) (node (lf 50579481247756) (lf 1179664) (lf 50579481247756) (lf 50579481247756)) (lf 66524279136297) (lf 136904298930329)) (node (node (lf 42334217805837) (lf 13946306040904549089338) (lf 42334217805837) (lf 42334217805837)) (lf 10773348927599102173188) (lf 69823216705583) (lf 105785658223678075989245982)) (node (node (lf 7600842263877932630150) (lf 1157564759124410592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 25841543503883) (lf 128656686547147) (lf 7047274535)) (node (node (lf 118208171548823) (lf 3178809) (lf 118208171548823) (lf 118208171548823)) (lf 97318524526737) (lf 6241820741) (lf 62129856929839)))) (node (node (node (node (lf 872488965) (lf 132507192058031) (lf 872488965) (lf 872488965)) (node (lf 396347555212083208) (lf 3178841) (lf 396347555212083208) (lf 396347555212083208)) (lf 1532087) (lf 7986683991)) (node (node (lf 92919001391241) (lf 140204444672231) (lf 92919001391241) (lf 92919001391241)) (lf 52228882915343) (lf 833265998702641304) (lf 68725718605853)) (node (node (lf 112711552966797) (lf 16980599005) (lf 112711552966797) (lf 112711552966797)) (lf 30239724199943) (lf 15369674949) (lf 6510329948)) (node (node (lf 97317584773257) (lf 3244301) (lf 97317584773257) (lf 97317584773257)) (lf 59926403964941) (lf 990904631520952460) (lf 13282196226605860044900))) (node (node (node (lf 13221601413) (lf 62129856946281) (lf 13221601413) (lf 13221601413)) (node (lf 17044376608779) (lf 3342691) (lf 17044376608779) (lf 17044376608779)) (lf 2007221) (lf 14430036119)) (node (node (lf 2730307288387953983499) (lf 66528440393817) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 8191210140627843104910) (lf 12819325099) (lf 123709890863261)) (node (node (lf 25840603750411) (lf 141304358953151) (lf 25840603750411) (lf 25840603750411)) (lf 1035927981128999046) (lf 14430036103) (lf 1153045214430691488)) (node (node (lf 10182836931263069331460) (lf 3293463) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1433647) (lf 4058707078016750108686) (lf 16040943819))) (node (node (node (lf 10134560903) (lf 68727597867061) (lf 10134560903) (lf 10134560903)) (node (lf 86871888846986) (lf 3211639) (lf 86871888846986) (lf 86871888846986)) (lf 12819292327) (lf 123709622509721)) (node (node (lf 24740957888523) (lf 1153058410315284664) (lf 24740957888523) (lf 24740957888523)) (lf 1008894837821472912) (lf 138550546104476) (lf 53332690001951)) (node (node (lf 96217938927759) (lf 9408965512754617893054) (lf 96217938927759) (lf 96217938927759)) (lf 101716705222823) (lf 14497120392) (lf 7852564549)) (node (node (lf 17044108140551) (lf 3326247) (lf 17044108140551) (lf 17044108140551)) (lf 131403384971431) (lf 8781650092016033906830) (lf 68727060930605))) (node (node (node (lf 22541666164741) (lf 134705544077493) (lf 22541666164741) (lf 22541666164741)) (node (lf 86322065875085) (lf 1376296) (lf 86322065875085) (lf 86322065875085)) (lf 8120639541) (lf 6241869899)) (node (node (lf 81000834017453136196747268) (lf 140204578791611) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 125905692598437) (lf 105015911243935) (lf 140202833862863)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 10994520702001000833034) (lf 59929625469003) (lf 7986798631)) (node (node (lf 118208171532423) (lf 3260741) (lf 118208171532423) (lf 118208171532423)) (lf 132503030849681) (lf 5704818709) (lf 69826572574799)))) (node (node (node (node (lf 1409392645) (lf 140203773485263) (lf 1409392645) (lf 1409392645)) (node (lf 101715094462601) (lf 3342681) (lf 101715094462601) (lf 101715094462601)) (lf 3825639445) (lf 6376054807)) (node (node (lf 6198790635083801870468) (lf 136905775440055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 423355409148067854) (lf 1531963) (lf 68725987057741)) (node (node (lf 7527046286980775231620) (lf 1153060609606975708) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 10847144912192706764806) (lf 117111747289221) (lf 123710025212065)) (node (node (lf 792721505079378060) (lf 3244303) (lf 792721505079378060) (lf 792721505079378060)) (lf 486413501586505740) (lf 1695823) (lf 7449976939))) (node (node (node (lf 1105927) (lf 7584202860) (lf 1105927) (lf 1105927)) (node (lf 50029725442059) (lf 3309929) (lf 50029725442059) (lf 50029725442059)) (lf 4228325431) (lf 66526963769431)) (node (node (lf 13624254603) (lf 66528305946681) (lf 13624254603) (lf 13624254603)) (lf 88521357631633) (lf 16845856923) (lf 139103053717661)) (node (node (lf 43432789794823) (lf 140204578889967) (lf 43432789794823) (lf 43432789794823)) (lf 57727112241189) (lf 127007486173319) (lf 194620672491620)) (node (node (lf 86321931657349) (lf 3244315) (lf 86321931657349) (lf 86321931657349)) (lf 279249018239107086) (lf 131406606491851) (lf 15772246187))) (node (node (node (lf 11208351879) (lf 68727329169461) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 3162491) (lf 1286173) (lf 1286173)) (lf 16577388711) (lf 15101272277)) (node (node (lf 24740152582149) (lf 1153058410180837560) (lf 24740152582149) (lf 24740152582149)) (lf 24741763391493) (lf 8523341883) (lf 69825364451407)) (node (node (lf 113810124955787) (lf 141304358969585) (lf 113810124955787) (lf 113810124955787)) (lf 6789194545579406164104) (lf 43435877294091) (lf 16443547845)) (node (node (lf 47830433718279) (lf 3309867) (lf 47830433718279) (lf 47830433718279)) (lf 131403384938639) (lf 185823505596500) (lf 59930162339885))) (node (node (node (lf 84122371432583) (lf 1135041811574325428) (lf 84122371432583) (lf 84122371432583)) (node (lf 14832345243) (lf 1687630) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 8255168603)) (node (node (lf 95118293049483) (lf 2072701) (lf 95118293049483) (lf 95118293049483)) (lf 99517413499013) (lf 140200551833775) (lf 122609976598687)) (node (node (lf 9346788458504) (lf 3252619) (lf 9346788458504) (lf 9346788458504)) (lf 102816082665643) (lf 59929625468941) (lf 16040911015)) (node (node (lf 963870386017198214) (lf 3260743) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030800529) (lf 14564368581) (lf 69826438324271)))) (node (node (node (node (lf 4630683653) (lf 140203773452463) (lf 4630683653) (lf 4630683653)) (node (lf 119309428072601) (lf 3244383) (lf 119309428072601) (lf 119309428072601)) (lf 7852171285) (lf 14967054551)) (node (node (lf 2885787659) (lf 140204310192311) (lf 2885787659) (lf 2885787659)) (lf 122606352326811) (lf 3959775259) (lf 51132995575837)) (node (node (lf 25839664226315) (lf 69827243532351) (lf 25839664226315) (lf 25839664226315)) (lf 127005338443943) (lf 56630151012359) (lf 123709890961569)) (node (node (lf 15944596496389) (lf 3195157) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292621) (lf 61028197556239) (lf 8255299691))) (node (node (node (lf 4764803079) (lf 17181843694) (lf 4764803079) (lf 4764803079)) (node (lf 10404224882845128286218) (lf 3244399) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 3691307031) (lf 53332287332377)) (node (node (lf 11476885643) (lf 545000433077911608) (lf 11476885643) (lf 11476885643)) (lf 123705863954577) (lf 12148121757) (lf 1135030266232471708)) (node (node (lf 81605370723237347941498886) (lf 140204310388927) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 252224121671548936) (lf 13356277897) (lf 15705358564)) (node (node (lf 117108257235077) (lf 3178789) (lf 117108257235077) (lf 117108257235077)) (lf 495430047025643534) (lf 122609439662223) (lf 62129722712109))) (node (node (node (lf 13356032135) (lf 139104933028069) (lf 13356032135) (lf 13356032135)) (node (lf 51129237020685) (lf 3244411) (lf 51129237020685) (lf 51129237020685)) (lf 3825655849) (lf 14564368537)) (node (node (lf 42334217707533) (lf 69827377979451) (lf 42334217707533) (lf 42334217707533)) (lf 55528894341157) (lf 4228243487) (lf 52232641437727)) (node (node (lf 113811198697607) (lf 141304224751841) (lf 113811198697607) (lf 113811198697607)) (lf 828759099802173576) (lf 129206509478091) (lf 1892455)) (node (node (lf 10256777044238889312262) (lf 3227955) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8781505959783715651726) (lf 6241853525) (lf 110016824868412175078228012))) (node (node (node (lf 10268778631) (lf 69827109511223) (lf 10268778631) (lf 10268778631)) (node (lf 10537312397) (lf 2064508) (lf 10537312397) (lf 10537312397)) (lf 94300641405253634983526424) (lf 8255135771)) (node (node (lf 95117487743109) (lf 563017031416119388) (lf 95117487743109) (lf 95117487743109)) (lf 1026919682362613892) (lf 1144019321196298414) (lf 1008928926440472734)) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (lf 102816082649227) (lf 486439342458880012) (lf 1108016365720617126)) (node (node (lf 31337759301653) (lf 3293515) (lf 31337759301653) (lf 31337759301653)) (lf 1080961229026295952) (lf 16443482325) (lf 61029808201775))))))
set_option maxRecDepth 524288 in
private def p700597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c1568b538d861c3a58fc56d0d75263e46a8a7c922b25bc50185d681d7299c0ce80c704b229ac116828314f2027400b80eb0816103c21a898f14fe1adc489890f122a2c7c2ed4b2b8fa220da593c8050e7d2c7e0ce8a6b045a0a0c3418b1f164e2cac22687130c6a190c59ec8cd14f92cae38986350c862ca646b8a7c964f18240ce8a6903d62c9c53e8b29165612042238a6f167a06c44ce896f1406175c364870d0c6a02441114b3d8bca17c43868aab16631b0c5a98a7a96572cf43894b1f845a29b40f88b2b09a20ab415486f9029e2c7c5404b2b833a08b45368b2b14d2182421a8b63136626d44db896f12e625dc4ce8a4f13be281c5988409034e2d842eb4b31833a08b45958a6903e2182420284a3036a18fc59882ad0d861c32598c4f916be2a0436186d116620aaa5b1c24116c319e43874b5f886a13e427a8a8114e62494493870d0ffa190c445498f833a031c12c8a6b045a0a0c341809d002e23dc264838901d226344c78b5112de25dc4d989db13422d7a042c08500152d7e5ab8b5d88122d6e0da84a30be2240a5abc405048a255e364870e81d70674063825914d608b41418683013a005c57a8a7f1666255c21184c9092e2d5c2ec86bb0ada03ac4c6898f12de25dc4d989a1048a174c59dc67f167606d25abc19d018e0964535822d15ea2ccc21184c9092e29c453f82830d06027400b8b130fb229d435a85da964b26dc52889de96272d344828b13120d255e53c819d018e0964535822d15ea29fc1418683013a005c59285d90d7615b4075898d12de26cc4ed8b5112ae126c26d8b45848a102433f8b3b883e240a4abc09d002e09642b680eb131a25bc4b6800316762d444c78977134226cc535819d018e08b45998a7115ea29fc53382830d062d0c53e8b57168a1f3c53d895715022d6636a870e968b2d345a24b5784b229ac0ce80c7045a2ccc5388af514fe0a0c341809d002e2d5c3e7838f14f6211c41f83ef0fc229cc09a83bc96af29ac57a8a7f169a2c540da8a810ba6224412288cf092e10bc2084b51931e25dc4d0898d12de26cc11f8241080a174c0da4b2584b2031c04e801716a22c925aac6830e1d2d4653c8b510bb52d4e36a86d3150229dc408894a96a30674535822d05061a0c57a8a7f166629c42fa85ff0d6a29d43ec8b51169a2d1c5a2cb4514f6255c58a8a8096a3235c5a34b4f94ee204453d4b33897e12e42084b25833a031c12c8a6b045a2bd453f8283013a005c5348b3b164a0a145998b4a969b107c4834b4b844a08ac02781f89693255c53e4b47968629f25a2c7cf120a241c2518b138cfe2c4a5a1c6430e251eb63758949129a1eb44794b4191be19fc12289b712ee277c5038409034e175a59fc64f04492cf631a809104552cee4c6898f12de25dc4d989a1035f06bc0d884051673174c1224b378d56176c0f886ed05592cd64a48a80966717d42ed4b3182a229da597c5f50c3e176a595c1e5165601dc0a482230c3e0aaa595c1e51656187c15682ab088e050c1108b2d8106002a595c1e5044a088c22380830552050c0054b2988ba11e458d8220964f2264242865511a12c9647b819d018e0964535822d0506027400b80eb01d215b4592896f133a06c42ee86ba964b1f6434189b3047e2c8e251890496432494493876911152c7e2708a72963b111c2084b1b811e29ba58cc903120a1d2c42d4b17912223524c8c97b13212c56482890711be237420f8b138be209140da8b11936629644ce4b0f8a1a153a586c44d088e2522585c40d081e123a584cb090dda196457f872e961319643964b078dde208c0a985cc95cf1f843f78ae707bd2c16163822895f3224c57c841096072184431885f0bb6104456986eb112213dc4a64aed89e22bb2580ca850ad6030c1f14aff8d52176a57ec6eb1122252257bc85f15ee2b4c448894695331ac41628a9895f7198c2a64af98846235a57bc8610bb52bd626184bd08212bce1108a6895e3217c46746598c9a1962577c945129a23ac576c4f708212bae0cf81a3156b000c55a85d695d322443194ae782a629da572c72b0e5e187c32cc6590bb52b8e0a5814500152b8608d815305361b8c53b4adf881227744ef897312ee27244e98adf07720ef418b82930ede24a256fc3730e6a1e9c18b892705260efa56ec07115b729bc56cc3f3108d2b5e1fb884695ab230c1b04ad39032207c39f4ad190262112567c84b11812b362a7854d0a16143439f853100152b2e552854f0a9a1c942848ac98c4e176a563c15303292b1646088bd0f022232561c84314f52b065168736957f0d941de4aa38d362a8c54d8a0314b2291255ec6ef0e492aee3a5875107352ae6001897f12f92ade0018ab594122ace5208978956325145404aaf901229ca556c48909061042555c78d11812aa62848594954f15342a785090a16176c296850d0a5e1cfc005856301892a9632586570bb52a8e34486950bad2a8615f8a66953f1a6c3894a8d8e261c4434a8a8c953b051c0a68181001614342c74a9b8bd2217254cc66312be1cba54bc0f306f20eb254ac7810f0e1cda549c55f0b250c7e537831f14e52a4628685c5151f15840054a8d8d8a1b2c2eb435d86ba29ba545c5270a1e176a544c50b0b292a1e3f287eb0e6d2a1605e856a950717142e680bd0ad122e63e8883a8877230445c843b1119) (q (ReplayFast.packedGroup 6 0xa74591c60b041d2c5e0d780eb176e117423d8a7d1646193458b4bb792322d445368259013a005c5db825914d6252413e8b5114da06bc07480eb013a005c0eb8bbd17730a1c0958bb9041d2ef60d88bad8c6a2eb45ddc6c30e4906c6107828b0361075e12c809d002e01940b881fd00060a744b689750cf225bc4bb899d136e075c1224bb994ee18d455e4bb78936136c59c841f176b240c483867f0f32239c1228bb394c62ec651189ba96470964535894904fa031c5918baf94ea16545b4c5090bb52d76230846d1672128c16781d70ba2269c58c898314992c8e074825914d6027400b80df14e22ccc21a8b5d14f61f345a68b2316712d7612c8a6b01d2037c5388b33086a252413e8b5114da06bc06f8a7101d6096404e801715ba2cfc53b86ef0e4a18d45ae4b3f825605ea4a4cb5114da06bc07480eb04b229ac04e822d002e067406382830d061ac435786ab0bb629fc53a860901be29c45998435170225245ca8a8092930964535819d018e08b407480eb05061abc53a80df14e22ccc25f86ab0bb618243588a7f0d062d4453681af013a005c44f894915da29cc58981290f9a2cfc0bd4b51835e03a4075825914d602741168017033a031c15c82830d061ac435786ab0bb629fc53a86ed01be29c45998b3709f22a0458a87cd16d22cfe56e8a7a835f03a4075825914d602741168017033a031c53481af0586000c14186af0d56176c53a864f01be29c459981eb16ea2cfc0318447166e29b44edc12302f503a65a8825914d603ac0ce80c7045a299c16282830d56176c30486af14ea1ac453f8683013a005c58987d914e203a4599898d086a25bc16789da96270b3c58948d58cb2224446a8949163b108c2538b1c92931bac4a484ad0f592d4612c8a6b01d60674063822d14ce0b1414186af14ea1ac453f8683013a005c5a880e90fb22c8c58949b389c62eb44d98b8117292eb6100829c9757046c09d819707de29ca5d4ca4f11152e9e1228b8d971a175a5d2ca6f063629ca5d1c3450e8a216a5cccaf509862e625d0c307076d06be4b6897512de25dc4ce89b7035d2e7e4ba8002973b2e4c0014b9b8f32239a167c407173506c64d981b112de26740eb82cf082e107c1078903039e19fc5c5c003048a2dde5c5897496b7201c406873e96af211c53d49bd930626f24d9c1d1053a10dc10742cf881206d44ef85d312ee07764db824483af10145ad41b192da276c001849b039e048c14e40eb96ae05bc0758a7904b2027400b81b103f60b3c14289b30bd6075a0d8c25914d629e45ab81dd14fe03ac00b8a69056a29b45bb85eb0ce606c426289a114e225dc06f8b4594361a924d9c70f0e2619e41208b8d16d908fe5288a0683bb03ac5ab816f03ba07ec167828514f2096404e8017047e1a4c0ebc67314062e4c2eb824116da000c0eb89b300ca25bc4ce8b44847f03ac5ab816f03ba07ec167828514f2096404e8017047e1c4a5a2c1b5082e083a11fc643047d276e4d989db16892e6e2518b811205077612c8a6b01d629a415a8a6d002e02745ab8a7916ee1a4c3398a03172606c42eb8003133a1b3c09181dd12de0a744d9849b04892dde5bb86cf0e1d2e4e33985eb12da2e4c4ba4b9991262bba5abc25914d629e40758a67058229a415b8a6d013a005c5ab85eb0ce6280c5b685d7172f1b3c3884a038ce617ac5018a07172725bc4bb899d136e2e4a5abca6b056e29b41608b5714d12e565a089029727091420281b49723189c3bf4b2790162c9a5c7cb6d048a2e365038b8b94a226da408c81110892e2623d847714fa29bc4ae8ad694af296452b4b878cfe2c625c1c9db08112d5e5ab8712967310244ed89df12de25dc4ce89b716712d5e31f8b831406281c4b78977133a26dc5ab81b496732ce40da4b858c7e1c4a5c1c95716d92e0620f85f1036a26744b789db1406102411e85d696bb05ec09182870006083c4b68979082e25bc4bd899d13c22d725bfc4a312052df60da806516f7268c5bccab300051aee328854484431bd440885c481d729e40ce80c704b229ac116828301d6088435d868316f1225e18d8aad11a60d64229889705de0e8439f880907b52de6389820702f60a3c38746bb844229e412c8a6b033a031c11682830d06005c35d8a750d6a176c3048b7683b7136c0ed829c96ef1c4c38785e50d9206c45b5c5d7133a296450146bb84420964535819d018e08b414180eb16d6027400b856d01be29c459986bb14d206742ee85f5036226744b7896d0006048c5b88b758446112c1154b7394b2276a5b8c06302f52dbe40788090e7d2d1e52c89b2812b0254537422194f20964535819d018e08b414180eb16d61a0c1108b4714f20964535819d018e08b414180eb16d629fc1108017013a1a0c4558713047f18fc5b78405083e08fc48189b70cfe25dc5038b6c96df06d44ce89a512de25fc4d98a4b047e128c58c4b6d8c7218fc2eb4b6988a22da25b5c4c50d7229c406f8a7496c707341074b5f92321bf2110c017013a09645a88a6d033a031c535822d05061a0c53c8a6916c608842118b1f01de0e242ed84c903ce2d7a110ca7901d62d8c5348a6d033a08b42ed81e7044a088430f806316d30aac5b3c11b02f52d8e0ce80c704b229ac11682830d06027400b85dd036226744b789b316c52cee59d85d696cb233c31188d696bf) (ReplayFast.packedGroup 6 0x252c5404c0b8fb20e6a604c30509d60efa603c36509ce0ef2602ca2b0e6d300e51487369803153c2a288cd00a61de429d4bff8de229da5fec3030efd2fee0cb819b028602125fcc8371076241c48287610f3e1d1429c4bf78d66176a5fac6d509c60a6a4d2c07f0116002a4bfc97f13492fc6094812b17e12fce0968a7307d22b425f8ca7714e620541f4884293cb27942eb898314192fbe40a884297db25ec5f5c9e108112fa6001814112e229744ca4be787da2b424d0ca5113412ee61f983791012203c5dc4be594ee2a3e2ca859300522a3a4a6c94d1501204653b881115012ace559840897c7131453f4be1856a2eb2563c3eb158d2f7e3f087ef16ba13ec5404bdd82a206525edc593178b2f142b0855f0ca22b325b9c3eb16e52f661c7883696d72dac0da4bd78fe620da0ffc14303fd2f5640d8a72956f175c09c8ab69303000c4c1898097a715842c94bd18da61c4240ec81d15012f3e3f0883692e725cc4fa4bcd8eee1cfa59bc34d05d62cda5e5c4f508212f26204873713c22f1e5208a2a978b15842af8acd0cba176a5e1c6970e2514e642d87370a7229125e0c4fb0df60ac25dfc2b717592ace0018ab313c12eee1ef8a7295af29bc56b8a6697731cfc17783ac976b11640fb4bad84920a0a5cec7f31071023e04783eb16f5251e4a38a80972b25f45118a2c92df25bc53a4b938cc2218446b4a9d828e053454e800b0b6a14342a44b81857605440c94b7d8bca2c4a5bdc2bb16e7053c0c841af857606ba5aec3e507c20f7c18d837708211afe12b86be9123224454049e78da224a223fc47f08122dcc4f34b51824e05ea59dcb7b03652ce62af8590966f104427a83d8965b10244c189e4962f1f8441c4b158bca18dc589cb6b03652a4e1fa8810936703b44c6c003131a29644b649498bca1c32450c7950e6d133e3f78838835f06bc03b819a899b133c20684cc86f70dec539453994b22892167c5c714ed0a3636a870c84b301dc59641b1836229a2102c7f1106d07fe0a4800a810b01e404241f389f21be40f882ac83af1a0c38941b18caa079c11241af832e066c0a18b2c81d71e3441940e981d6096453580c701d208140d78b1705721c8c38d872114da06c453f84c515ea25545388a8101be138c53a859303ae05ec03181fd053a1b8c53b8a930ac22b320ebc0c70b2a164c0958a7715261584286850b0a12002c39f85db03e614e4450863283630964535819d045a08140758b17057229b40d780e903fe29f458a809d002e252454084e303ae0a345db8a0313660b3c0d886790c822e9a4a4c25914d60674116820501d62c5c15c8a6d035e03a40ff8a7d162a027400b89191626126c14484db1672107c5da8b931406000c31d8948962708140ce822d04b229ac07580e903fe29f458a8b1712b629ec1468919057229b40d7809d002e075c5db8a03059e2c4c5da87cf170229c421a8b32851b096453580eb162e0ae453681af033a08b4074820503fe29f458a809d002e048c14381710006083c5c9863b05192c5e0d7819d045a096453580eb01d2081404e8017018e0a0c34186b10d5e1aac53f8a750bb6037c3048a71166610d458b8b81172a2a044ad8a7b0f9a241a58bc25914d60674063822d01d203ac14186af14ea037c5388b33086a1aac2ed86090d6229fc10287150d0606bc04e801714da07c459b82ab09f2046c5408b411206107c2f88b7d02f52c56063845d08f629a416182830d5e1aac38e8a750bb6089406f81eb12ef2ccc53841ff840a03a4075825914d622ac4af895914fe2a0458a82c3057229a453684e303ae07fc4bb817a83ff081412c8a6b01d62c544ac8a81057229b41618a6912be29fc455809d002e2c5c0ff4b1581d608144b18a7b12b22a044af8a7f04b229ac04e822d002e067406382830d061abc53a87cd162925be5498a7692930194107428d81d2096404e801702460a1c0b8800312da25e44b7897b133a282410785e5167508164a48b5114da06bc07480eb04b229ac13e828d1502138c1028a7d08f62d740bd81fd053a1b0c552872496d320fc53d4b5d81d60964535809d002e031c0918287025605c4001820f14ee25b44bc8b930c6a18ec320896f12f626745048b3b0e4a29fc37484c50bb629c406f8663955229d2102cb5114da0a3454084e304b229ac4a4827d035e03a407588ab040a25dc0bd81fd053a198c5dd41d784b2027400b8065173a075a501c5eb0ce6280a4bbc259013a005c091828702e20a3c001820f12da25c44ba85e512de25cc4bb899d149e26dc0da8403080a09142ea867f164108164558b5114da0a3454084e304b206bc074809d002e1184236820502f62ce42518123051e000c492892712da25c43b4896f12e6267452781b50ba2222a0ffc46108da2ce411e81ff09c60a745ae86e10bd6280e50185d6962f03a412c809d002e048c0018b9316b90a3612c8a6b129209f45a88a6d01d203ac58b8a7f098a29c406f8a7516d20a345dc817a96d303a412c8a6b162e29fc2628a7101be29d457a894904fa2d4453681af01d6027400b80c7086a16545b48a7d175a2ee60318aca975b11ec48c8bb9176e2e045d688bd041e23040e78763000622344b88a5d149d2da65b486590e492da63758b68962f2d4453680e9013a005c12c8b171726000c09181af177b01940bd4bb783a6))) (q (ReplayFast.packedGroup 6 0xfa60e38a8f00a62a94284854487bf0eb4254838687bb071c404826d14d6018c1fa83e9107a299c53982f914ea2a3c02985cd0de229b40948173018e2aa217cc0631855071e4048c5504da29ac4ad8063000e00245e98a7507ba29cc17c81c707ea299c552809701ba30640b9812914d90be608d814704330f7c53341c79012256c62a8bd307ba29cc53a826d14d6018c62d88411012258c53e8c5514de11e44ad8a8117a60f7453984e104da29ac4b08a7f14ea1a8c00385dd0fc22d6c2de85b30e8230746138aa50e4e071c3ae88491206246c45d88bd0f0a182c62941c7901209b443882f90c0e08640e34c5b92c629f44ad8a8109c2258453f85dd18b61f845ad8741184e1b0c2e380b701860eb43ad8aa50a89316e2e685c90e361bc405b819714da299c09483df81ba05ca1eec00907d220540ac837907be0f74227832f0e7a1df454186f1094e140262acc5514ee316c53a8bd3139d31863478c5f8466099a547cc1b151d317642087e116b61d046134897912e091a62dc26d14d6018c0498c2b14cd31660d0821098af2414483884b184e1b746294c5598aa165c1f985d9154a02042a2853b0eea210262ac3f300c6024c2878a67185a29cc5b7884098a7236c46e8c12964b1024592824698a304ec627c6e30b5531262708926986b175c61f89c890cb219453e480990122a943974c338bae282452081cf12f2000a41fc1070b292026404883e9797165453a4809986a2a945338bcb04da29ac0318c4914da1c9437988090a1230ca404ca77189a202441583e9108d31363ba85449893299c53b8c4780c62cfa1f0c3e114e530de4b6800297972f2c61ac18f108d2f4e07d8bd297972a943928a6704da29ac61a8bcb0752211a61ac063186729d4615c0dd02f92f2e2c985b7107d2e2e53984ef17952dde242848b082109b65bb8ad914ce09b40638b3380c605f227ac0c702f909e627a8a7284db09e41f9826d108d273e0468b328b870f74539426d84f2311413c826d0b86273c38c8b8b0c0e00a45994b8b83862cce040800a939f2ccc5bb8ad914ce29dc5c58063101320244e74b8b966629dc13c8b7715b2299c2e1806317161cfc40789ce97171f844ad8a8112c229fc4b18a7d14ee17743a082ef0eba17dc3938c2f0572309c2718a6c966709e41f9826d1082201c40a8b5b05de0eb425c83869147258c23d8a7c892b171c2e687af0ad109e61368aa504f2070c3018c3284f32ddc56c8aa514ce09b42e180630c0e00a4005804f00a201fc13c8a77092a256c39782b9186d0f8e1f18a72892b29dc56c8a670bb212540bd42798a1e09b4014800b00a62ddc5ad85cd0de220fc38d8278892b2b64533812b025a29b453982b907d2211c141872712c62ccc25f82a7092a0f8422d880f11452b660818ad896ef09b42e1804d001600a40128845954a181a262c17b14cd09e614184b904a909b62ec800701ee09b413c82c515b20a0c0ff81470bf61cbc393895b0e0509e607b826d188e29a404c8009000e170c2ee806314ce025c61a8aa507e602f42c98a7518920ae413c86070a1e14fc2628b5b108a1c6c2e2497b853a0a6c0e78b8a912f2ddc00144c5898a29fc25c8b3314da046c1f98a6714ee05ac44b884714fa256c23d8a8109c630bc5db829d053605d40e780e901b2000c108897912f628242eb88dd185622bc4924c4b9096241a624caa50bb20a0c39787270c06256c2a285bf14ee1c0c0aa89ce988f0b0c0dd8282986b002400385c3012e30d41be8c470e7e0bbc287875c988f001c0048097186a0de45398a6700c631144068c2d14ed31161f98840986b0fcc552826d01ee031461a86030a12143c29f82831872159c39f880d108a1c6c5414c398f5e210261ac3f30a8a0eb442082ef0eea1ebc39f426d817203042e18aa504da30741388606983b143c29f8b5b0b912b661fa8c3884db09242ec8ad912b61c0c1368726982f1dfc39f4ad98012001c39782c505862b6404b45c3983a18142e185f90c02305a602c97b1809305e161872f12b62a0439386c310e20a0c116809100fe022c5338c35001629b405f84e3075a0fa453981290535170e2fc86010bb2170c4b187250a8a014c41f85bd0eea14ea4e7cc2d14e5170e2fc86010b860fcc1fa83e914ce29cc4e78c31012d273e30085f90bb2018c00289cf0e72151429d8c3d14da0ae460b4c3d825205ea2e1cc1d0972273c39c873b0eb20eb42e18005000e30f41c34c4383c231062eb89a9187f29745024b958e6e2e540014c3d8bf218042ec8841102a30ee29d854498730b140cb45c3983a17e42ec8c39058a065c3978727108207fc4ad85c30e0530e63028c1d139e1d641d683630bf218045338841108e1f844ad8a81187229dc40a8a7309c230d45368129077930e65338c1d0c0a17e43008063186a30de59f8a6c986b0ae45d68c33801630c60298544985f1b0c3718727057229b2616c12d02f530ae34588dd120521c63ac843112c625844384c2988620bfa4e7c42f098a21c24c1c983139d309e493892911b62374612c87d10f6304a611c37707b1307608180631839308626f829a983f0fa453d4c1d818e05f45334c1b8046002a044c07d0112002a112c22514d1306615e8c178de21c9a60ac5530aaa304e2eb8737178f2f1c50448cd92c62332608c849120d303e379894a981b) (q (ReplayFast.packedGroup 6 0x29ca1b0c36114dd23464688a7c845708ac5344227844e29a2114c22914d12c165348a79160a299a469c8d314f9233e4678a7c95f729f457d8a78875b0eb45384081810229ba049ca67012629ba1a9c35314dd022e0458a688123299c0488a68810f021c533408394ce020c534408d811a29ba0c5c18b14cd06160c28a6680f3299c03c8a6e831f063c5334097866607ec0b7809687f70ccc1d78389105a0fea17fc33305fd16162c28a748b0f161c53a45658aca29da2b1c56314e915a62b685689603165c5808a728ad7165c2b545678b2e15b42b3456194ea158453b41178712095c2b681168223095c1c4816f022104561c4856d02de04520b2c59702de0a140b24163875e0a140b7816282cf0ebc2cb816f02cd05a61d7828502de165c0b441918322299a157c2af14d90ace1598a6c85630ac453641938326299a0ccc19914cd172e2e58a768a3715b428d41cb84ae072a0e4c1fb039119463288a7c8c9b29e43268a7c83df07bc53641f183e229b20f3ca6d03ce29a21cfc39f14e10ea61d48a70897f29ac25f8a7097c729ac5f18a70873b0e74538410994e204245354103820629aa083ca7514ce041c53843a5874a29c21f8ca7114de0fc453343e594e629c41f28a6e821b29c40868a7481ff299c07f8a7087cf29c453383e714e51c0e2cb8919050a1c0a0b6c3af0b2e0a140b6416b875e0a142cb816f02d50ff61d7882d02de0e241fe43f9875e0ccc0b7838907f10ffe1d7833302de20b41ff4197832e299a0cac19514cd066e0cd8a66821729d40858a6a81f729d407d8a7081eb29d407a8a66820329d40808a668cb329f432c8a788d731ae453545898b1229d22c5c58b14e91aa653c86a914fd1ade53f86b714d51ac65358a7f0d6229e257fca7f15fe29e235aca750d6a29aa359ca750d6629fa353ca750d4e29e238ac71514f11ab653a8a790d5a29fa35ec2570ada1c1435e46bf8e0a23dc35f427d84fa29aa357ca7514d61abc53c4b1f91ee1c1458f4913922629fa390c72114f11bd654086f514ed1ba653b86e914f11bae54086eb14f11be654086f914d91c5e38b8a788dff1c1414285970dfd2d7e382859716bd1c063828919050a1c0237bca6d0dee29da37dca7715021bec5364935926a2a0214fc29f14d91c6e38d8a788de729e454086f314d92c2653c8bff14d91bb653686ed14f11cbe3978a788e4f1c9c53c47258e4a29e2396c72d14f12a5e5398a67152e29c2420c84114f51b0647b82570ada1b02264c8f7071213224b4c8f70e0a20b448c896892cb23dc4558919105a25924b3c8f712321c144558966929729b453e8a7f161229e240dc81b10421cfa37ec6fd0561040e533810314e1235e4a8886311ad251646f840888a7252c2298944990f1f3c3e886b994fe1ae453a4c858daa1c42156c2ad04520ac405c89a4990701c4332c66514d132064748817129531fe396872f0dd22bfa63ec41b036531ee095817898f304b46034c3f90fa21ec29285d7187e27d218dc1e50636120422d4c77890e06e41154c75909a212c6124c7392c22bfc3954c71834631be320821098db175c6298a09061a2de2635c309060e2e522e3c5610b8d151e2c5810101ea002c03d852f0a8d31a60d1826898cf138c09586e3053931962af85c698c7149c2e34c5d82e609a4038819d0447088c5344c5b920a241c62bc8df11ba3156426884f13c9306e0588c1a989b1a9c2ed4c4b954a1cb261dc19b020207fc0cc49e593ca1022154c2a9055e18ac0fb4c238d2e1c3a60ec31b08162d741ed804d0176002a600c06306bd2f4e321871095530e641cd836506d20b5416c8bc890e3142428585db0e7e18a43bf486f8b1a14fc2e4484789a2137c422c2a914d9210e0aa824d09de0aba404cc2314e51bc6118822f156516560e98c3287bf28242eb43dd98a6241217cc42505fd0aae1558a6c857f0ab4536426d85a60d1a0e3c22d04cd05fe0bf86a714ea1aac53581c705f2299a04ac09514d1071e0bf807b010e002c13681c714ed09b607983f5028e065c3908846838f176457f8a7f07ea1a9c53a85fd0bea17fc2ee859704da2a040e38a7d12c63002136c95b1086313461d41c787ea03cc10c8a6d0d06071c37184e3184e1cc43e98c5684330afc0a18196838f03cc1fa87e11002210c5398721028a065a0bfc5dd04da29ac404896312c2256c53e8a7f1502071c53b817f04320fd41ee8197057e29b437184e307be165453a86a307d11656284883e898b074c31d820e87d31f4c62543df984e1f8442043dd8432008c079807b001508661368a6b00c6299c6158a7509ea2aa20bfc06302360864262804d02fe20fc2c98029017a002a10cc1c7101209b4535895b00c629d4615821914cd06be0d78a6c843306142ec8aa5010e1c9c0ff8702838f09b45358063038e0f7408d804d001600a4011859514ea08641ef8b5b10810f7e031826d14d620244b083dd0236071c026800b0052008c2ca8a750432009401383df075a12a4208886f108908661fa821887bf102c20784ca87bb0f7c539881507ba21021efc3dd038e20241368a6b07d229d44388bd314ce03741d7806302e604a453686f1092a014c0058841004e201c1ef4bd3832e1c6c24a8053010e002a438c3e91012258c53e896114fe256c54084e107ba071c2ee80230016014c24a86c318b9) (ReplayFast.packedGroup 6 0x29f42428a68891329f42448a6e890f29a42438a6e891729f42458a68891b29f4537848d14d1085e10b8a688427084c53444c194fe13045384ad794d62bd453f490f921e29fa13bc27714d512e653584b914e112f653f84bd14d52a6653e8a7f14d6299c54c8a78954f2a9c53a466994fa19a453442fb85f629c2177ca7105de29ba17ac2f514dd0bce1798a6e87430e8453842f785ee29c21d3c3a714e12ab653f8af114f90d661ac8a6e86b70d6c537435786ae29ba175ca6f05d629c2176ca7105da29ba1afc35f14dd0bc61788a6e915729f45568a6e914b29a458d8a6690c32b5c53d45918b2229d20f4c1e914d114de29b8a7680f701ec533407f80fe29a203eca6900fa29ba03bca6900ee299a126c24d14d90926535824914d916d62da8a768b7f16fc53b414594e60514533414b94e6052c533414d94ee0534533414794ee051c533415f94ee057c539415994e6056453b414394ce050c536415594e60554536415b94e6056c536414994ce0524536415d94ee0574536415794da055c53b42a1854229b20a7ca6d14e6053c53346ab94f21aac535466194fa218453f465f8cbe29a232dca7d0cc229a2263ca690cb629e21c4c8ab1232229212bc2570712131a377ca7915021bbc53b45278a4e29da2afca770abe29d22d9c5b314ed16c62d88a768b6f16dc53b45b98b7229da2ddc5bb14ed2a2e5458a768a5714ac53b45358a6a29da0a9ca7714e6054c533480d94ee203453d4ae9969e2a0240aca7714f62054539416194ee29cc0b08a6c82a329dc533815114d9204e5408a73102629ea1e4c3c914e50d561aa8a6e830f061c53343eb94e629bc1f58a6687eb29c453383f514f52b965388c1f14e50fb65398a7b07da29ba1fbca7b14de0fdc533483d907a29ea1f7ca7314f60fbc53343f394e229ec1f98a6e8b27164c53a458d8b1a29d22c7c58f14e92a265448a74959729d45658a78957b29e45408abd14ed2b8e53e8ae514f12a9653e8ae915011ca63948a788e571cac53c46658cca29e210fc21f14d1194e3298a688cab29a432a8a7c8c9f29e43278a688c97192c53c4aa1954a29e2333ca7d14f2199c534465d8cba29f232bc65714f119ae0fd8705115619aa463c8c714f9232e4658a7c821f29ac53a810f14e104165358a75020a299a1d1c3a314e109fe13f8a6a87570eac538427584ea29aa07bca7101ee29aa079ca7101e6299a137c26f14d503f653580fd14cd060e0c18a66831b063453340f194d603c453340f994ea03e453542bd94da29a415e8a78857729b453382bb14d10ae65368a6b057229e215bca6b14da0adc53342b594d629b415a8a688e3f1c7c53c496b94f22a84536421b843629a20c4c18914cd06060c08a6684d709ac535421d843a29a213dc27b14d50b0e5358a69058629e2160ca6b14d20b0453342c794f229a41638a66858b29e453582c514cd24be4978a80925b24b4540492b92562a0238cc71914f124464888a7e8e3b1c7453c493192622a024b1ca7b16922a024acca7d14f22564540495f94fa29fc4af8a7892ab2a0453c895514fd258653d8a7d12c629e24aeca7b14fa257453f4951950229f44a88a7e92a729ec540895314fd23264648a7c918b231453e495b94f62a044ad8a78905b29ec53c896114fd1c8e3918a78860322ac47b882d0e0a25aa17ec33307120bf20b7c389060104661c4825702de15b408c411384ae15b40b78112915329cc5718a6688030e24199816f105a1002166c2570e0a0a140b782cc85a3095c382816f03f60b42412c597105a24644124829923222a229dc5970a750ebe1d7882d0b2e20a2413c3af105a24644134ad395022b4c539487791ee21da43ac8ab10e917262e48a7687b70f6c5394acd959a29d2541c56d150629da57cca7d15f22a02479c8f711e52a162cb8a8490570ebc2cb8919105523d648c88f4929f253c5404afd94fa2a0457e8a7884a7095c12944cb91ee095c265425184ae0a14128424f850a095c12742cb8e0a095c0fd828505952bbe53f8a8115de29ca141c28314d50e061c08a72870b0e241c2437b86f629c21e0c3c114e50df61be8a7086f329c41bc8a7286ff0dfc5394383870629ca1c3c3af070d245e48b8a7e87af0f5c53943d587aa29ca1e6c3cd14e50f3e1e78a7287970f2c539434b869629ba1a6c34d14dd0c76539831d14dd0cbe199832e86930d2453743c5878a29ca194c32914e50c961928a6e87870f0c5394331875e0cc2193c32714e50c8e1918a6e86430c84537435186a229ba1a7c34f14dd0cb619983af06590cae1d783330655229e45588a683f30a140fc41f783f607da0fac1fb050a07d2576ca8115da29ca266c8f704ae0e24266448f83f60ccc247487391ee22ac4394493915607ec249449191560ccc24844bb94fe12ec538437794e60ddc53842a7854e29b2278ca8109e229ca280c919050a14021e8c3d114e50f4e1e98a72878f0f1c539493392662a0227fc3af123213fa27ec3af050a13f227dca8114da13ec539427984f229b2279ca8109e629b2277ca6d09de29ca164c25703f605bc14282c88b8b171453b45cd8b9a29da2e7c5cf14ed2c1e53c8a8114ce29cc5838a768a33146453a450b8a1629d2548ca75152229da28ac51514e914262848a748a2f145c53a450d8a1a29d2570ca6715c229ca573ca6715ce)))) (q (q (ReplayFast.packedGroup 6 0x190c23d88bf195a230254acc2f0a92142c2c3873f059e1e5454a8bc7151932b665687129963161c2a44caf985e03d2656c0c70d32041c55d8aa30c2a1c42655c8dd120932a637d85cc994f2dbc4204ca5919a2102651c6fb0b95328605b85ca8a6f14dc39f4c9f86ce31aa639c6d10a5631ca64ec95d1585326e6178643192e0aec01781190981325e31a854e9923079c15f4c818cce2ca2156c1e705593136281858280f33134179806300f10bce5ab882d1082254c4ae82f31932325a179cc190eee102c3218c65090e017c1b0833105e62dba626cb57108220b44a9895d192231345ab882d1082254c4ae8c91192e1ce42058c8099330bcc6254c97985221c264ac86b05e6324e285875c9923102c31a8c8718ca153c60c87750a16017c1988b6e991f042c005407980f232242604c8d816a002a645c2eb06b1322606f817c990f190c04a4c83825a05e2640c2f3084624641b08c7f80a20cc235bc6b70bb524662118918989b30a440a407981263064430840b12ba20b44a98c4d00f2229442087770662205463bc6d117a531ce36886d502a2318a632c6350a99318e36186d10b9931362158c4b88460d82624c6830e19311607880fd001530ee2af85ca987320046244c2f8d321c4a614c6d10e21307e4668ac2983b09241574c1986b610941af4bed81fe22a2540c2bb033129fe4e7836094fb14ac2e64a298e6e28f45288a2894f721ec4944a778a6a2c1a539c0ff010a002c18e835a93bb29744ee840894db1f5c39b8c25145608e45f64a6b92a62e0248cc42b06b1206e328865d0bb51c164388b68886710cc30281c88dfb29dc40d8a728b2f24642cb87050dfa29b246bca7d14fe235c540445388a62a02534cc8714d50ab653482ad14d929e66418a7894eb29dc53f8c81150129be53b8a7f18fe29e218dca6914de29cc18d8a6c94e329ac5348c7714dd299e53d8a7918e629fa2e3ca750b8e29da2a3ca670a8e29d2199c33318510be619982f882ff29ec538817f14f1228e53d88a314f12dbe53d8b6f14e52dde5348b7714f9273e4e78a6e96b729ac6178a7895b329e45358a7114ce2b6453d4b2798c629da547ca75151e29da437ca7510de29da438ca7716b629ea2b6c87114e9125653b856d092923365408b2714f50aa653c8a7b119a29f20fdc1fb055229b25c5cb8b14d920264048a70981f29bc5398c1d14e130066008a6e95b729ec56d8a70907f29d4533883f14e12ffe53d8a6f188a29c25fdca6d14f2303c540484394e6210c536421994f229b410c8a66934b26945344bf794da29d461d8a66811329a40448a6e97e729e45368a69183229da5f8ca7518ca29da5f7ca75189a29e25f3cc3914f52f966258a78977329c45398a7b177229ba5aeca7114e62d745374be194f62a045f98a7097bf29c45f88a7a978329dc5408a73178229b25eecbe514e90216533808514dd0966533825914d12f6e53a8a7d17b629da5d6ca6d175a29aa5eaca6b14d22f845364bbf94da29ac5df8a66978b299c5378bfb14d907ce53681f315012ce653b8b3914e92ed653b8a6d17ba299a5d5ca7b14e62fbc53b4b9394fa29fc5c98a68835f29a40d78a66953b29dc53a8a9d14cd2e6653e8a75178a29da5c4c1fb17692b1e53b8a6f14ce2b1c539408f94d229cc5378a67011e29b25c0ca7b14e62a045f38a6e96e729bc5398a6716e629b25bdca6914ce29cc5bd8a6c96eb29a453b8a67170229b25b2ca7114de29b45ef8a72836329f40d88a6c966f29bc5398a71166e29b25a5ca7517ee29fa0ffca6703fe29b2549ca8114ee29ec5338a9314e10a1653482851695088653d8a81044229da35dc6bb14f92d3e53d8bab14cd2c3e53d8a67171229fa47bcb0f14e9235653e88f71502235453c47ad950223dc3d68a78969329ac53f8a8114e62e6453e4ad1950229cc5688a7a96372dd45344811902229ea4bbc97714d52c365b28a7c96172c345404b03866607ec5854add94f62b74538481d903a29da410ca77104229ca40fca81103e29ca405ca7b10162a02407ca7b101e29ca57bcbd514ed205e53b881715012066539881915012abe5578a7a900f29dc4038a7a900b2a044028a7a91df23bc54048ed91da29fa49dc93b150123a653f88e9150109c61388a6a85030a04535427384e629aa0e2c1c514d5070e0e18a6a926f24dc5404895912a29f244dc89b150124fe49f8a80927324e4540489d913a2a02447ca81111e29f2125ca6b049629b2434c86914fd2b5653e8ad514dd230e4618a7c90d721ac53f485f94fa217c53f490d921a29fa485c90b14fd24264848a7e85470a8c53642a5854a29b21ecc3d914e5227e44f8a809133226453e489394fa224c54041ed83da29b2261ca6b098629fa431ca7d10c629fa436c86d14fd219e4338a7c91e323dc48c88f084ab0a1412a41bf837e29a20dbca69036e29aa0ddca69037629aa0dcca6b037229a20e0c1c114d106f60de8a6883d707ac5344215842a29a20f1ca6903c629b20f2ca6903ca29b2240ca6f090229a22e0c5c114ed16f62de8a768a5314a453b45338a6629da448c89114f92bd65408a7f14fa2bdc539482394ee29cc4118a8095e329f45408a7314f22c0c53f494392862a0249ec93d150125064a08a8091d72a044758a7e89f32a0427c8a6c89ef2a0427b8a72890729f42418a6e890b) (q (ReplayFast.packedGroup 6 0xb541a34d8183a61b3c14e4d7f90fa24a26bec16f06b535ee3218c849af3018c0ba4d778c4215224e8ca5d13a135d6134829d03fa35926b9caa10a9535c6550872e9adf0b5c1cd4d6d833e09a26b5c72d0d5635a637585da9acf17ec0e44d65841e08440e881cf0342067c5594d63909a2cea6b0c87f117d357e6ae810101ea22a412c81989abb066c0cb814504b1356e5f7858e9ab301ec0438543001603d42c74d578cca1cba6aac6d31845354e332872d19fe189c2a249ab94a226aa6a8c1590015353e03e8d4d863a0d7a6a5c8db0fee249a6a4c5611349351e286854892e71cdc2928973144d35164fc8a231399350e3b287370f22289452c8a309a830c241828bc89a7f14742a449ef948227ba69ecc09155134ee2a4835b183214340b74cfd8256048c67e855c97fb21e45fe4d398c3e19aa69bc84d18a534d646c89049a5f0664697819a9a6701ec04381ff001603cc0cb4d31978a3494697c0ff03fd349e69582590332349c0cd4d2d81fe002a695c0f3028e065a505ca0b0bad34a637785cc9a4f03fc0a6800a9a4b06640cb80f30109348e0e8820e9a4315242a685f71a3f194c2ed4ce3961230060ae85cc959f1e2c567496d841e131410881d1039e000c4b6897114b229744ce8a4f111a22f4427884d03692f1e0388c0093c31d4c671497985d62f1a4a2c1d1039e074c001897112f229745208a4f13c225145904c8b863e322a4ddc24706ea26ec51189d69a3b21dc59e4d1b80e205ca68cc2d90735345e18483449a2b066c0cc80b1022e00140b64c9f993e0ef2689c6591a231cbc39686ab1a1f1bb42ed4d0d8cb2342e397872d0d56342637485da9a0f154c2ab8ba69a0b19642a74d038cfa19d414b4d0186ca0e62605c2d51815278e4f1840899ff15142a780530a7533f64c08a0096db018c5b64cfb8a4e1512259cab1129a12cc4794cf98342068c42d4cf78046045a5c1ca59170530de52c8c3699eb1bdc679c81b0bb633c6284854499df157411fc5d7047e27f2676ca57133933ae0948178993f0efc1b48c9e99d308940e58229004a0892673c1570b95089e0e5822699cb199c3974ccf8a8a333c2a64ce38e8e0d1a66fc5f50d79333e014851a92230b541cd43a592220e9466789110d06337c34c85930f6e030c25d838699bf333c5f14cd78a9a153c3ba875b0e7d333e666869712221a0c2c987b70186324e25483869223335c66f8be30d321a0c5ab884112a624443f08c9310e2333c09686d1018e33862d585510b25324e1778c9299bf335c34186970d36333425c84bf075a0bbc2c98bcb16ae21045f38509119a1cfc43b89670eee1dcc455835f0a86234a66ec8711081336e13882be983f258c60f4cd78d06335c34b869b199a12fc1d68cdb05fe1d6c5e54cdb80662f2a66bcbe30d321a0c66b873b17ce2104438859319b3031c6414cd797c61a643418b571082254c4888cd710e2142c5e583ab0eb9335e616882b1852018c3ba8c6499ab0b4c1d64cd38abe1ee2668c48106bd333e6418870999b1a5c34d810e999710c43ac816e999315a42e44cc7939e0d6a257c5c307c212bc1c24cc58d32330e34b8be2821303dc084800a9983094c4224c1b809a306a65ac37b0e7d0cce3ac8332988331040ef4cb38ee60d7c027845a989b04ac2d54b6d80e22b9e3348228951b018c03888a0945706ec113497d8f9a20da450c6690a9921ae27d83e285e700442f28b3a846f1ddc197423580e205f2100c0c7082606244b582bb040221ac11a84c10d321f446178635189a153a11ac41312d60aec179820103fe062408380f5001608d434488a112fa08da504c7f115cd08de41c87e10e221b0c11b8a2b148228245468a7c92fb1e243c6878312fa1cdc5158a4114122a34543c52b145b206c2a6497d8f2a25d640d8acc914318d45b68a0b144628b411b87890f0622845664237907620e43df87cb0fc22a1c39b852b0fd232a211ac477006e031c1348267033e25d43df87cb12fa08d411b8713040e2db45058a23145a278c39b84090f0632ca4bec269033e099c001897912fa290451189e1141228b439b8783196a2db43894cb58cf208e43868409040e32ce185834492eb00dc0638399093e02a4001897514a226dc5b08246912f14ac2a6486b818e1a6c1348267033e068c435810701ea1f3c0058399120a00dc24f80a90cfe225a435c69b185e1f343218bf884030aec179818d12d60624209886b1966080465a4cbf92ce2d5a100c201153d2d1e5a38a44997b1f4c3a789069977205442042018d3618d431c863f0a9e1534281820101e6002c2958c6d8da21c3a100c477018e045c3ec809904d2099c1cd83990b0224140cf8201040e0b6424f867d18da0d146298b250ec613742224cb599361a6c5a14cb3899a041a64dc96316ad21ae15d82f308ee10ac0c6896b018e32cc65a895d0c86326c083884112ba1f84435887116de1b4461c84e10e1a24a453d86890d2a21fc5548799184a2aec3a188c090d721ac6494cb98d8e1c3264dc96b196a25740c48c9a996f14ac2e44cb5831a2d5a659c95316ad32be2a4854d0bee146a179c18912d60aec0c6842b05e52a563218bc685e707fc2068c19152a0bcc34d8b43178d32b657485cc952b104c2068a95178f22ac1b04a958c8632bc005832500be2f1c54a85490a9a187c2fb866a978f) (ReplayFast.packedGroup 6 0x40470d807b16ae254c34d8e7703320b2c70f86d3194a394a70fcae91c3d39de06381811c1e015436982690e1a067431a8643044532962858ca49ceb10ac17f4e73835e2a246524e7189be36041ef8c051cdf0da43fc83bc9afb30646be4e6d836a0832735c05317b939a64fc8a549ccf1644732ce290759397616580909927137c14d829d046608bc11883df13aa0dcc5b1cba1076e0c14620493399260eb2498c151194506be64d8e5d1cc21a0c5ab895b1cb221044668805126224cc2858e5f035e031c08281011c36099c0ff807b045a0acc02e8548835f06bc2c8856b150a03040ca82b300c62d8a731c22d0555398623d8479057622945fb4e5f8c86024464b4e5d96ae256c72c86d30d06326c38686430122210464b850b1199396e29d85d90d7d396657488408f3f1e7c4824e579026210272ac19b032e05140424e5396ae256c728cc970e19393e16b83469c9b2fbc3758e4b8c9e1cb2724c9ef17d5391e3e788369c8b17642fb8e438e061c9a720c9ff13ad38fe4c08a010ab5147e517851f144d38f6449898e9c7714245508e398bb638de37587249c6b1e34267445b80ae015422d4e338e2218d44c74e318a9a38be005852f0bb537f60268dfc9c5b0f645dd8777104938ae5dd80c3177638a63db856a9c4f1fb43f38ac09c13190c0388e089c4b1a5434485d69c47142c2c6486f934a02dc4374e2182be01fc70fc52b1b81387600280090221386e08080f5001538660af831d07c12ab65568e17128e24344674e17903a205c39f4e15941629544454e138a8a15342c38c1b10dd29ce14d829d045e08c40e88ab294832f2c6fc8a410a1a383c5394e118f9620ca707c14d028e002a706cdcb1c172a8439248f5922e12b447a4e0988fa382251fc803145e28fa704c20f02f60a4c5e94e0782523816038817a9bbb164c2b08deb1b96273c6ee8dce9b1f17142e68561139e363a701c5db0d671acc3314e0191221bd45584dff8f7e379e3f388369bc31b3c1ef4dd18e5e37443964a418b2625bc52085b30ac237846f34dfd8052002a6fdc5910bfa1afa6fcc197033605340a38df7810e002a6fac5931bc22f6a5e6cbcd179537ce2d985271bb137c62d98cb09bdf16146f14ded81aa05ca6f5c5931bc237a62c9896f0ac22a845664bcd86c20d7c3ad8bcc9bcf2f2c2a6850d0a16142468f866b1bcb002c39f86250eee01826f1c81b0a8937862db85b30f5e2f2c5ee850b0a12150c027873f0bb6376e3b986328b7316e46ed8ddd0b8a149c5f785930b1a02c4017800a9bbb376c2da8aa11522152a6edc0591bb916e637485b91bb5377e284858c9bbb2a842a64d739ae614ac2938ddb016e002c55088f69bb72fbc6eccd8b0b1935ce2e485871ae5375e4d280b70b961c544374dd58c7621f445f42dd94160f7c56082dd16f1374e2c985cb1ba31ba45f74dcf9b9617342e5852b0a4e15840058bef1b9b14345e54dcb8dd22fbc5d74dc98a1a16445e585b51b8f1afc2fa854a9b8b161c6e1cd1f0a9d37062e48dbf8b0e347c2a5410d81f604340054dbd996217226c7c5b50b72363c54885489a3f197c68f4d8f80ae14ac6c78dbb8a1615226c7c55f0e7e15342a4877f0a12188c2ed4c038a12197c2a54be18b22164c28486be973f17c45fc4a9d829a01ec2958b990b9129ce0ca808700f6002c2b085910a7e172252ec65d19e1296e2c985cb0b92189c6d24a598f1a20ea528c20f02f60a4c3884a4792c62f82520c1851539288e39e8d8e91ab256446a49e981e629ca4cdc9e91335264e4f48992931727a44c549a793d2269a4e3c9e9138d27664f489d8936327a44d84a0b9446282a510ca23144128565118a1493ff288c4ff49f9944627e24f8ca2313e1266651189989313288c4c449af944626ba51aca41146927de52089f6938729044e149d5948227524e5ca41139528be5288c0293bf29444ef440994a21022513ca51173d28965288a4693db29444f649c194a22702503ca5d140d25c652e8970800729740014a0d94ba296a4daca5d1369267e52e899e940b29645024737945e1cda503ca270e6d281651287368baf28342eb49df940e175a4b8ca050bad10264ef8408800725c4001416b835e03cc15d82591a5d05a60b5800902d12b7e2768ade9967254448b4b3787ca2cda578c95115e12d264a88b4886470c8c6594c79900231e257ac95115e929ce1f58a72981f0f946074b658fe62d92570cae1029d33f60538cfc9a6734cc6974c8b87ca322a408c96310212d3e0958b4e984304a46104b5b8da22d6a58ac64316292aae23c8aaa9a630fc46984d2587e23492689c2b91a25344615c8d1085e7081c179494b92be252a18dc27906352f060b08bc09b7325645714db795ca2d5a5dfc3ed16ad21864a98860940703c45df425b84b6280a57ec95915f92a5e1f38a9698fb007463e4b898c622e226dac1af01ea09626d9c1d9041d36c61258c918df232426d7c9a5159936b60ad800a9b57194c2a24c8f81f2323a6d4c1bb0bb5369e06d817c9b4b1ad42ed4da38492002a6d0c1570015367e2fa86be9b3b15842e44d9b860a310a6ccc84f1179365e1d983409b2b140c64b4d93860a0d126c8c6e90e59363e375889b0965363632f8cf09b1714242ed4d0b9542342a6c4c04d02c530ce2628c33041d361e1b289e29b0b0f8405d83849b07))) (q (ReplayFast.packedGroup 6 0x1a6c36884e11d963a441338c3912521c3446e860f0c6a0f7c2a68b790a3a04cc05585ae9cb7011c13e8bf7056e3a140a78b57032a257403d88411cfe20545b7880f0a16164472d8dee9d0b011c0d7827d17ee0adc6da84e116ae3a14420895d0fc23ab40ca807b0126021c00580991d821b4461c89290e1a237446f863f0c1e282c4ef83df136e091c1338265002e06845bc89e302723022756c1ff02a205240c2850d11ee15243288e8b8eea14ea6bfc561101a14a42e4404784fa2fdc15b8db5035e011c5ab89671afe040407a81071c363b140c4820105fa21045578b6f159a142c2a4875d0a5e21a43354e61924e3a2c4944d7f835e011c7564bf797ee01ec0438e1b03fe065a023cd7f020e011a6bfc1af09c209f47308db50c86011c06381051c3632e47488d7f1dae1b44400870d187229ec494869b10fe21f45548a0b0f32298c4728c2506ca0b641c94ed780f63b565da88409aff01ec01b81af04fa36d43218cb910821f845da86d1125221fc43e89711886261c107820d002201ca5dac52b1afd011e13e8047056e2fdc0cb808703fd011e0d784e104fa39846da864319722ed4031807b010e083c108800b034621043f08ec10da21c34494868310fe21f42c98c430aa204e40234bb584fa36d432181af032a2ed40ff86d10a1a1c34769c68317953b465718bef0c9a3b3e376872c9d9b1abc5e54ecb81c235b2764c40b09953b1e15b81969d8b09f40a78e1b020e03d408081051b6a021418e8bf704022e2c1f083d9155e0e142078ec389260d7a6dac2bb1b6a2fda65cc68919713a460d1869504d121463448a0a84fb06bc42884e304fa031c0828e1b006e2d5c420896112ba1f84520c69b0daa318413489290e1a179430789711d2228b6508864884fb21447508a2d1d56290404882cb04fa39fa655c687195529064288a2d10363aea516c851145a024433488a1033606542a788f700b20b04284800b017a2d5c2c986bf12b928b60d784e30daa214451682cb1bf2066c0cb8b4f100239dc031807b0126002c23b809917ea36041df8c09125208c4119876f1c2a18fc6b24a2d835e138c36a885116ae21044ae87e1145a018c03d8093010e002c23b8099124e237446f8ec102762fd46c08c0914813b062b088711d7b142c2c84a2d8336065475e8ec102da01645164ec1817a09f42c94ebd9c1e17046a34a4196822e3c1084851948221445ab8ebd020203d470d88a900f606643918eb29d7f2b043fdc7fb14f53af6520885116ae3aac3908e7e9d770654649c8f7115121460d784e31482324c08281071c3600dc75d86e30276200414e829b125229ec1df83bd180e186c119822f06d216b42928c3f12e627d44fd8851000626c41708ebd087e077a75ec47b03a2068c21089dc9d77386c03d810116ae383c75bc52b03321c8c2a64c9394823adc1638c929d6f290475b8e99035e138c23d8ebb00c601ec04980870016026426288410fc23af4371813b053a0a6c61c892914f6073c118823311b6359432088b105ba0d1a75ecb5700f637e43908bdc9d7729040ca819b16ae1c843918bcb0b2623dc2848eb9817a38c275bc2c50d5e37e40cd819700f60244043816d017a02e42c782830a123ac621681c89d5f237c4934a4194823abc082810101ea386c454807b03320b2c7584eb58606170a759c841155e2b32758c07b10822abc68f8acc9d1730943d38e8a9d5f06bc5208ead96ae259c4898e7e9d57066c0cb8087115139fe5448ca69c3f245c2c68601194b10bc43a4a419482386c03d8105020e04040d78ca51c3e32fc7544e1f9c3601ec0808e0f1b9314ac6e08d7f9b7621c2652c4ed0daa0b2c32181991cfe1c3408d8e0f0d2a1a245fa8d81100230e45058231077a298c1b488e4992702440cd4bcd9b92383a520c1af09da1b54520813b1002329470f80910336065465f8ea9179a35fc31b863d077a30e43d38c92979b2f345ab4d7f900213b436a8d7f1d552f3648988410b2602f45f38acd043e2f32755c801027613b436a8bf5053a30e4494870d0cfe21fc34186950b2631042a88047808e16ba754c801027613b436a8bf5053a0ef41df8c07187224a433f861b008a0da421f88e503be26c45324e1f8596190c0cd819700f605b405e8c490b25329670f80911949387e5208e1f0d72164c2a881af17c6200409d84ed0daa2fd414e8d81077a0efc60385af187229ec33f804506ce3a9e122852513ee26e2520c1af1bf229045ab89671c061ae429382cb0122194c0ca854b0a1a383a752c29b053a08cc1178231039e07444c08d6518aa175c0fe86a10be53a8e1638d5c826304c4117829a9d4325845ab4d7584ce08c41178d749d3f1f543aa4e9d8d1e32aa74dc2c700ee066274cc82d16ad3a5e4608c75117d3a561b380cf07313a4e42686a1120d3a4634d826704d208cc747c22f15d539fe36a8e7e9d1b260461387fd0e6d3a2e3cc83989d131b547434e839252249c613887f11be068c7418bea9d0f1a6c3874e8596ae1a6c4ae4e8388ea0842740cc530ec6345a73fc69b0e1939f625182449cf70bb41b04e798e761ce441588409cef0014003816c9ce71f844204e538ffa301270fccbf035d3296160819a835f06bc5ab895b194a39cc08080f51c3607fc53e8841119a2014285856b0b1929f657486fb14f9329664d8e73020a) (q (ReplayFast.packedGroup 6 0x35ce0b9834701ae1e2c64f45b98b7235cc6e74faf954215127d6cb57070e2104438850b1f5a3d3c5f7871d19f53eb6023838710823ebc438850b1f5a3ec60318a790a9d3ebe06380db0d5e37aa7d6c17d008d3eae5e884fb16ce2eea7b4ce571ed21b2c784cee91f3a3c2272bcfa91cae019c03689809f53032c7d3c12102f13c267b486c50bad395e0be817b0196035c0938980870f0e1c7848e569f4b0a0c12ac4ab04a932a60b08ca89f47073406d869b05a205cc386829317813e860b08ca29f3f046c0948ca29e133c244204f9d8c7a1c4a7cdc6e7143f277c50f4f09808e0e1c5ab895319362ba4466850b1e123e6c0d7c643035d3e6e023838715d223342858f9a9e133e6c3218c2d00d601947844f9b9a3e153c0318c2c9f3338840864cbf889e0cba2f5c0c7022205f4006806702f21c3c38881210d2a1a2431b8ab4870f2d5c65f895d0bd61b445e98387197e21045b7850b16ae011c6e18063134a3e6407d891317953e6627a8bcb1b4e1ae27cbc6350e213e565dd805707b53e4e07d89ce9f23001c00480969f1b14346a8c15f1aa132fe4208387197e32ec3688b6f0a163e3c7438f8d16ae011c0638c8f01f208d44e7831d1d66232c1af4f8f8da219a42a2854f00a63e2c6478f8d96aa2f2a7c5c6d11d0d3d6e61288ba8bd732ec1c3c0470bd60e946368f5b0bd62d5c4ae804710820e944388f5f0a1628f42b085b70b7615142a486351a3e018c23d820f0e1a073436a8f89021e1ae41c34f8985a20aac15884b104a53d6e02385eb074a31b47ad4dc7818e05e24fdc9fb0a492ce62af8b390b1a043c086852b0b92306c6e34f5b9f1217ac023884110e2142c65f8f5b1f0f16442d98de29eb7031c086852b1eb62a340b94f5f90e2142c7118591021a14ac5da8f5f0a8a306c2fa8d391f0d3e260238129023617ac5ab884110e2142c7b68f870b66259c6f14f878b220b3c295810c9f0b13b44944f83868e0d1416c8c6a9f032e0c4ce81b29eff18dc7bec63d07bd2c5631e8637162a175c16a8f2313012ace16b82d515653dee16b8ab89ef3212c3ea890697fb0efc5fe89288a73036c34d8399073609a44838369083a1d442f885389eeb046c0948ef30b9917ae2f5804716ae21044ae87e109c23d44368812d0b5a3dbe0bd87110a3a3d860318c649ea33dd47bb8f511ec23dbc0638d1a9eef036c0bc4f7590e2142c3f08d9b1ede323c7b9c52b1bc53dbe438850b1bea16446d285b30d753d867aa8f5b191d366e08f81250252036c34d826904ce366c49489270e1a237c46e85e50c1e2e365c682469b371a6c13382690d8e1b347ab86690a9e02543ed89b7048e237c1b28d011246240c1dc83930f861dbc2f882dc8fb7277c0d58a268bd7011c42087e1197e17ac368812d1906031c06d86b919c117ae27087e110e2142c51e85490a8a018c31a87db0d723d447a78bcb08f6031c6478037041e08440b98129023e366c49489270e1a21fc43e85eb0ce2310a6cdc6c70d9a366c4c08b790bae26b42f88f608fb721c42858a3d0a92018c06d87db02e928f629385b31696388a3edc0db10e2142c3a084e10fc2046c0948f711ede29ec494892710fe2aa43cc8a2f147a1f6a7b8c8711eaa3d3c6f88f5916953dbe366811f024a036c0be806300da325c4c08e250e253db628585bd1de616dc2a285f51c453dae217842b0eb93da638787110c6e3ba27b3cb79162626e44268f0d048d3d46438850b1ebe323c7608591134a3d427b2c6930e193d8e23e8211041e366c4c08b790bae26b44268f6183c221fc45e4d9b85ae06946cd833e9ebf01fc5da4f5d8a4e176a7adc08117693d6637b8b269eaf3a447658ab49eab21c42858ec10b223d4e4e78f518b6615227a7c50b1c462f2c6f8cdf11e9b15844e74f4b97162d727a4c0d515713d1e1b183bc9e8b237474e874b12050e1e40388711796164c3ad8561075a12e41c34f4389ae278a7a0c561095d3cfe37c8b4b0bb6198448b4d879882282c6c38ba098b311c462c4f3d848a3cee4de8a009e733ba43874f37971605545dd4f35856a0abc4228f3383ce2d7a798c96317013cbe044800b036e08aa796c24901893cae4498ad69e53079456b4f278d8e1c3a792c5610b2108fe11f855a9e470d9c1c94f2187460d6a78fc2ed1e3b0eb425483cd1832132a78dc80908213c661d18b8b07b13c5e0018ab91352278c0ef88df10fa249278ac4f309f21042789c22f04cd3c461d58360931b26340774f0f938e27ca786c8df12053c2e00580891cf5082e4c08b790bae26b40d1820a9e131c4c783cc8301963c164c08f039dd21b2c3884f0181b6320a77fc36307253bee4278efa9dfb2cb47124efb88e6230277cc36918093bde28c800a9deb078c0054ef38dee176a778c1e705613bbe2a885909ddb213c46f88db17913bae39d873910553ba634986870bad082e108846903c2082a773c6cd0bad3b964f783de9dc70c740ad83e09dc3092c2084edf843e3b7615884b105553b6e5f589c305cd3b6606b817c9daf1b2c1ef4ec5800627226b1c903109e358a756c5630015396e4208361118f0bbc438427d94be23920d7c3a50e25011e13e8bf712d609f45fb82b71b6a06bc0238e5b018e040407a81071c3606241008037150e2d5c420895d0fc23a147598b6f118e232c285875d0a920bf402f835e9d0b) (ReplayFast.packedGroup 6 0x9a4779865d0a12153c6cd80950ffa0ed476581a10a720e4c61b87d5137e0b9a7fbc11b02f13fae4b38047107a031c2f983f91ff23fac6c786f50bb614246bc85489fd7259c023883d0be60fe47fc8ff7018e14ac7e68c8f0d363fac16684df04d20a740b9870d033a073403181fd0c6a088a7f5cc8f0df6328c6738fea9ff3011c41e85f302523e7c37d8fcd1b1d3fde023883d0be60fe43618d8f0a56323c7e685cb01623fae60d81110a1a23dc6cf858c9e47239c481499f80ea261c4cf800318fa3c8a7ebc3690f860e627e6c52b191e149c2948047107a17cc2c485870abe158439f85db02222a3c47b802d0fbb17e43ae45f38306062c70d852b1b790e1e3fb8fcc86db21342f9416786ce2ae2023cb57070e011c4ad816706da3f5c371812b0fba1abc2c9855110821f842d54d459a8a149263cc665012a15323eec841008e31e41c3896112b620b40b38fd713562dbc3a087e10dc6138c613884d0d42240c48387fb11b628a43ee49ab82561b8c271880118ce0a6c1de83bf187224a4022843f046208bc46d887d06e6274c4d58a2703be01ac6f64ec99d9214027ebc36d1fd63f5a7f8c6a70e421c741118229084e072a7f1c089063a0bbc1ad4ed58dd239fe0bf85da98632fbc38a85350b992f1e02e822286db011c0b38bc702560e1c4ad86e306da20b463c810f018e138c4b088410fc22dbc3a0850b186218d4332847b184e1a846ba4bc799760db61c3882d18f2043c08680c7008e059c4ad84e3025231840b980631daa2004371816918ce0efc1de829b187207341818231045e236c03083730a3a275c2d789ff0ab5059e1b68167178e39fa759c493081e132a653c44709252f1e1b68387178e1c8c618850b194d30c663c810d01f630c47594bc786da31e407d8167070e2f1c39386ed0bb605fc7594bc7870e2a821b6c167070e31e41b6810f17960f462848aa11d990db663c8167070e0db42c98bcb105a011c4b083d108f6256c270850b0a1a3f5c0968801077e0ef41818363075a10ac26582ff081e125c25584a709262f1c1af81730102273c06480d5017a07ec38d82b3039a082412f8ff09faf0e1c6f5884086db0e1c023896107a211ec4ad84e118f2031c08680371fc63f5c3918ff7025a20041df8173077a0c0c031807100d630641af854d0926017402c8435088e0acc11682610342081c1b64ff7870e3f8c7eb872318f23f940864ff58c2e0f7c3478ff38cf2099a7f2c52b1fd2338a7f1c38718f21c6437685db02fe3f6e284854e9faf0e1c0b38dd395421c9a1b6c36d13920c5c43d8767117d0db6001836d13b9059e63c83870d5e2fbc390871502ce3f5c6e9871d105a3f8c7ed837906f60ddc2b582530b222b346fe82aa9fc7059c1c3871d17de18bc4208fe316dd3f5e08681ef1fc9374e0b383870e2a1c845f786af105a31e40b088151fae374c2e685610c5e3f6c1558fd986ee094a0b3c387105a1abc38a871d0e422fbc341896107a211ec023895b18f213847ec8feb025a20041df83bd06060d8c1d68fdb085607340f781f10996124c24b84ab094e07ec0b38007013202f42c8850b05fe0d7c0318ded04123fc60d08fef06e6274c513830f08113fbe46d8fed8f3a24127f5c3870e3a2fbc29388411fd321c47f1c50b0a893f6634180c7021a162c13381ef045a0aac02680590a950f461c3882d18f20af47ec83d11fc6043c3328fbd0e4e05fc7f3c1bb04460a941414fe3870e3f6463c882d07a23f8c1c38fd918f220b41e88fc9057a03ec08681e31fce1c647de817f044607043018b8b0b1a15ac1bd8aaf1f293f9e63c810d03c63f641c382bd1fc90f4615e86af17de1c540f38fe51fb60de41bb825305560f4415f4fe581f604340ad82b1055613bc1294fd9870e31e47ec86af021e3f8e5e58fdf8cca14247de4fd9870e256c0238fd91f9204b44008fde9fc31b0c3934fdf870e0af463c86651f7a1c9c0bf85090d86300c2c6851d1fbb15442d74fd990820e1c5f781e70e2a256c2708047105a0af463c87e11fb204b41de83631b8e3f6e1d6842b099612ac25382be9fb30e1c5f78fd510e13f5e086858902ba14d41674fd58a4e142c6d54fb78a2a3eda7e9c1bb050507564c081d516593f4617a83609f9f046c0948b090b953f361b487c311b61eaa7e1c2ab056212c47e14fcb86b60d8422483309f9319945f94f419e82172a7e3c317130628027e2c8db12093f0e15585c704a53f067de85090376153c7dfc07f134a323c5ea4fbd857a34ea7d8c8dd0ce624127d6ca2703b61022766c2b91a77343c3934c799f5a011c1c3884116ae25844ad8c791a762dbc2858ecd1f62018c7ddcaa10a9d3ec60b9811b02562a842a789cf1ae62f2c05b858c9a771f84270812d1dd60efc1de830306ce3ec40b980631a7630641ad877502de001447b8fb98c9614ea7d8c3031dd604b43f080c701b6035c76686af0b2615443d7882b0ebe1dd469d854316b624a42d7887f00923b16762831698f30e1c5ab882d12b6258442087e11f5a011c63c8b6f155e142c7668fb11f713b3606380db1d993ee60b9811b025635cc7dbcbcb1f6b16347d9c0b70ad53a7e0e682aa9ae71a0c3578bef0e421c7438a82670a8a08b431782aa98f311e4270812d18f20efc1de8c09060e0d9c5598d7300c629e403683390a9e327c281884b1d3d))))) (q (q (q (ReplayFast.packedGroup 6 0x204c5b44bdf809e20544cf486f920622ec43d8c5290cf09bc57945319122224c2ed88670821013e0d480c7008e013c0878c8f07f202045b48c831769013e66c81a91c86138443782d1009e2b6c0638b6910e23d3c3418ecb04d2068429881290daa29ce14e81cf14e514c6721886f05a2013c0d48b690a62402c60d8f708a6306a472184e110de0b440278adb018e2da44388f4f0d0609a43a087e11d223d443218531184e32e403189cf0d9a05cc04c812515d5013e0d480c7008e0fe4038810d0a5605cc08d8bdf16d221c45da8f6d009e3f0a721cae9133f06a45b4486f835221bc56d809520161a6c063826904ce13845b487e110e23d442858c9719721c3436a86cd1c8605cc1df83bd002200f41b3899f035a3d9a721c125023e1f6c4db8247080a0d947b3801d072521be0d4804707f203ec08689a51c8621bc5ef86d5059a015480580c7199a36f462e50118df22532734c5251cd2222a807cb69119a202c2858549201b153c310853aa0172da4438850b147a1522804c6551f9b22444c74d9388ce364a7b1c85f11e936364388a3d1faa36342ed4eff95d22da2746cb690b1a20142b54e518df2176a721c15d10dd384e2858de29bb301fc4504dd784462c6c0fc4dc9908a09bc68f822293973edc2ed486f80fe3722298c1a916d221c4285854f0a92188433585f51be509e64e583188353011c0d48ae510de20b41f6895b04f20fbc06384cd0d5e323c298812b02ea346c53c82c31862390a298c04703522b9413c886f105a133464786af15423b342ec850919e214c467f4a8f8046025a437c04703520fbc13c8ae507da031c437895312ba1b442f58a8f191d30c603f86530a5e1532547c6d1046a01fc0bc8711023604ac31a8c6503c614bc2d045eb818e17ac0be809900ce01b44c0870f0e2218dc712486f808e06a41f7827915ca0fb406382351ed2258c7c58669191e01fc450805900ba14bc63d85a1856a088c2cb838983722e2a13cc04703520fbc1f6883d04f216e460d80231bae025c2958c311542384a13cc04703522b941f6883d0b42254c4ae8dd910de1ae40858c8f01f2384c0af85cd0b92187c2c3855f0bb6152438085f900a20bf43ae873f0efe0e242078279070a0f8a17ec42b05f921be02381a915ca16841f78dd9107a387443785c902b2306c6a3811090df011c0d48ae50b4237642c485870ac22a3c2a445a18b42258c02381a907de2b94437815f02b2058460d8c8f02221b5434d88f71b7b18d4386486f8b42011c41e886f1aff323c2958c338b92161c6f1486f8b42258c02381a907de2b941f6883d1c3a30cc0118097134a21bc3348561016a02cc6bf85c90b96149c35f85ff0e0236f44698217043a122c6e0cb8b108936f6414827908ae0f8a669c457065d30ce5cc85c90a4e206c2f9cd8b0a9d168602381a915ca0fbc1f6883d018e17cc68d81731c42018c64785a102b20444495cd1f11ed1686063804703520fb41f78ae5107a17cc68d8e21191e1a6c0b980631b823f3429385cb0d8616822f9c5f3191e046c02381a915ca0fbc1f6847912ce20f40638e210a5629f432180710b9a172408e86c3126a161c38685490d261a1c0288c3307c60b5c77f45f3808e06a457283ef1c3a046c1f6847912ce20f42f980630046044404b8561016a35fc43785cb0b161afc2ff893512560f8c66983030e7e0cfc6b9c2d30eb917ce08d8047107a36f402381a915ca031c34d826712ce20f47e685271f420a3c2d0cd8b1ca106a60d483a9008d14e608d812914f906a602380c70a7225844ad882d09c217cc4008cd903060fdc0c5818d020a040470d8479006e3f5c2d08c09077e0ef4603830906ce2acc69e87d5193e30145f5884f035210822d0c1330276031c27084791fae00dc40090091ae616843fd8c39125221fc55487d511f63a3413445a1826604ec40086c30dae1b742d087270c6a2b3c7b1806f157231ac560878510f61dc26b9c0c70b1635ca804c1e30cca3fc4803cfdf0a9d4016096880109c20efc1de87fb125205cc1b3887f00d63b120b3c16713c52f1e270847b077e0ef40b9836700d62ae45bc89cd07be213445e887b10fe0c5a2f9c047107a17cc6e38539008e20f408d81291f9e2c245e34e8d8346067c7465003984e3ff63fe8ac0978f3f342e64539808e031c29c8ffd03060fdc0c5818d020a386c5e3895312ba1384368880108f2249c49487fb10fe21f4554879905ba301c1d886950d1240065058f5794c623921d8c6d104d21c340ce86350c863aa47ff42dd8da22004493892910fe2aa43cc887d006e04cc80086950d12398416e878b07260ec41a04bc78d362c546368962962b1a6c23c8269033a400458a870d0c6a190c5e38c64962b099c1168269006e1b0c36986c51eae0aac157800106ce07340f184d1162a0edc1c98335041d4006134819d027604cc7ab870d0c6a190c7ffc1e304453d5e133822d006e1b0c36586c505563d5c0f14ffd99b214e27fdc78b05b21d527fcc5970c3e0ac27f5c6c30e21366e38886cd07bd14e629c8047107a17cc1fc8dd91b1e366c60d854d1e9b152430f85f70bb537662938fcd169637626cdcdbd1e9a172229cc047107a031c2f98179008e20f42f98feb0a7229747ba4539808e20f42f9811f024a04a408d8feb12c60fe427080c70a563f3464785cb0d36) (q (ReplayFast.packedGroup 6 0x14cc29a8ef70e7d244e2708967008e20f401186b31226164c2a88c010da220047b683f507ee176c3048f8f02760a6c14e83bd077e301c2d78c390ff619fc02287a70a4a239450689f49f1f1acc2c98bcb0a1a142c60085db03fe3e3c15b819300f602440058a03098607227c7c1ff1d5a200436884e1125221e44428c170ad6002c39e807b03de0cb40304c178012158c1958c16910b103c4424ead8a5a14bc756873e9edb2004368812d0b5530065e5850b0a1a164c359896f1c061584293800b1862190c23d8f8f1f5e01c47b6821102e603a45fa8ef318013ebe2938e0f00f6173430f854c9f1f142c39f8d8f064a15b27bac8f703fd244e4b389129ee3190c0488c649edb04b47b3855f0a521cfa7b3c12d1ee93d8e46f88dd13c93bf642587d51ff5058e29385cd0b8a02f40b18585009a1522757c8ad1205139e2738eae9d1b0d1c1a2830715650ab632982ac9d17008c35f85090cbe33c42d885909d0b347c6d74e438cc2176a70fc23109ca0a6a6decbef0e2e354e448894c978f35c45f286eb17dd272e43d887f0631267e5f7871f1f990b766dc8bef0dd606a6326872c831b031c63d404f8cb21c92011c9cb009e06a402382dd133e2da40118d530d5a3d8c1d4818d07f22f1c70e827a978f19643568725191e2f1c1648d0f0dda3a2c52e4bc78d5a025456540238352013c5b482dd13961964466880b0a1634145e385450e4a014c011810c9aa7011c4e5899f031a0b7402786590352031c3f08d5307e62b9408780fb021a04b4270803702e6018c56e806d0a9a2b3415e851d0f2a1b8c630829b0b5e08bc71f4d5385ba008c6de804f0352272c32c80230e4a1b0c02382dd133e1f840c680c71dd604b427083f9125205cc43c80630552263c68284890a1221da011c0471396267c0c6804f0cb206a43578bef0b16387435d8d050c5a008c4c7800b06aa3e4410e4b918c5a14ea4cfc04f0cb206a45f2872f17de162c31386ba85bb013c4cf887117220b7470d49cb8352272c5b44b0d9572298c56088e7109624024e5c9cb1c86013c0d48047119a202c2858bc717ca063402789cb1c86201440980c7008e04b458683f301f605cc0318a7915992c36023804f1396390c40588cd0a1606a4409812d018e0fe45868e1d01021abc5654b0d9af22c325e3c6eb154233fa4e5c04f0352011c4e58bc7031a30d25e3c1a9009e272c5e38b690d5a354c6decaaf16de142c7da4d53825a1ab40638d4b82e6018c5654c358d5a35c25e3c1a9009e2da44388b9105b9272e0d489cb16d129064008bc71481272e02781a9018e011c3f089cb07ea0fbc1fb818d020a2f945efc4e11fae1b0c4948a7b10fe2aa43ea862093971f844e58bdf186a013c0d480c7008e352c572810f025a26ac15e8add02e5352e01b80c71c3a0ae41618bc70256346c80283ec986b2f7c4e5804f0352011c5f28c3515ca043c4d58d0f02fe1a9c5654c35809e06a470e86af1ae12f7e4e58b9190e2013c295850b1f5d11ce16a8473068d272e4e58c8f021a1f8402780c7008e2e445e38a4107da203c5b7850b161a018c547817502560af25e3c6e30dae1b7415e8bc7046a0fb25e3c12d09c20fe41de83bf02e60d9c01e806b178e260432085d69723272c647810d0fc2013c0d480c7008e2f943618a4107da203c5b7850b1aa62a3c586c54f1f721522520c12d09c20fe46a583bf124e24a453d862102e6237443f887d0faa00f418b8e931869272e02782dd10e118866138927125229ec35088df10fe1cdc13481ad165917ae092811f16f10b76647810d0a163eec60d8023022215847118bef03071ba4593404f94820b740278e1b008e062c1fb818307de06a45b485eb15d22334402880b10be272c4488b0d167a1884312806108920cb24e5cb4b1395221620582568bd7011c02783ef020a0fd42708a4103522da43f082dd1c3603d40c6818b07ee060c063900b0da230e42f5892911b2245c2178257092e12ac2538b910d2a1a24442813b1d5230241df8d8106123852442c6890d2a13843688929187200dc42281cd03c60174587854d0c6a08340d08bb51106221477e4bb583422ed444384091552297c3cc88e4976b2bac70a813318112e4613382690e1a19fc31a85e50c1e2b3450587951ead2906520804f020a1a6c02380f5031606a45b48805159a2c5631a87129483011c02783f5020a1a6c06383ef04d2067427082dd1c3600dc0c6818b03522da43f08bb514823a143348ffe8bd71a0c5a58dbd0a8d0ec60f7806085bb17ac023804f1c3603d40c581a905ba2da44668ae90a1615242978b4b1d190b76023804f07de13842f581a916d21f8408283f507ee11e470d8037031a062c0c180c720161b4461c8eeb07621fec49488d90ce21a0c34a82dd187e3f7470f45eb809e011c0c58e1b020a06341fb818307de0fd40d480c7162a2ed45b4404f809e2f7c02781a917223d9c2f586b91ec72da45578f6316dd3d9e0278bdf018e013c5c8899f008e0fb440a8b6f046a142c7c74b91809e06a47a885eb009e323c0d48b69102a2dbc63b850b00fe370a193c66110c6217c29885db08221cfc5778327172117ae02785eb17bf204c4cf45eb8bd62f7c023804f07da06a406382351f1619a45b4880f16de142c42f854519fe18b459e45eb97be011c0278ae507da06a42f586d11ea3) (ReplayFast.packedGroup 6 0x25da4f7c68307f22d0c04a81e70ca60ad44f78273044527be15a8a711e2a0afa439cc8301b6032406a83f3185a019c4c08f088657097c0118047107a2334402850b0b2215ac0048b71201d088612f8ae906562da44a9825f15d2008c5ed82211796142428685db1f5e002a110c25f1a6e258c11086c30dea369462486431d15088612f804710e636942938221195a16140c3854890e7008c12f8ae917b6011c4398cad0a561afc00585f5010e23da439c18717990cae12f8ae916d2254c12f8ae900460cac2c98bcb12de1584284850d0a1614542ed800b0e7e1bd444d877f00ae32b2195c25f00460cac37a85db0a1217d4219c5910b621512195c25f15d2008c219832b139e363c293852b1b4a002c6cf88f68657008c12f8ae908662da44b1804707f227bc6d286b502c6149c1108cad0b0a157c0ae85490a8a002c013862310e61cfc3bf832b081e13e4587c8f3129d21ce3ae8f6b10e527be12f8ae9167217142c286bf0bea1512219c5611e6a058c6734389981a18a44a3425f8046097c21986d107122d545e5882b8a162dbc5b44535902a2da2282c24b16ed10ce12f881507122da212fc9ef004637ec80985930aa22f2c282804709c20fdc29a88010da20e245b4850d0f5e20ac3af877504be186c8058c391252236448b843315ae10d4587813b1b0239a42d74b0f940615aa30dc0911141097e1c4850513de2da429a80231bf6404c2c987af10561dcc3af804709c20fdc1fa88010da2402c61c892911b2245c4318257092e3fec5878b03131e18d43868cb90d2a097c10684430c36385212fc80104be2ed27fdc9ef0a0a011c6fd83f51ff614d2809cfdd0a69402e09c8307077d3fee75482bb1ff540160c38be103fd3ffe25384fe9ff7008c04886691ecb3dd40c949ef93de141429a88010da2011c6fd84e1125221e461c88dd07ee0e240118b691512164c5e587af10561544284850d0ebe3d9431a898f167a3e2621488769ecb2004368870d0d361a4c7b285af1812186470a4f65823604ec15b819300c601ec048800b1dd711dc1088ca5833a280a4f7c5050a6a200436884e1125221e41c486830e1a18d44c78b3d085217fc43b8eeb16d114160238dfb07ee0fd429a8389004614123eac193179614340ff45058a0a1acc3688c3911b21f545448ca5122d1f5636884e11872141440086830d722d2c62486350c86024475482bb03ce064c111811b03fe067460383bf077a003413283070f4e0d9c513867f04f9141623c84e110021b4461c892911ba236c63a8f650a091d5608d8c9e8a0b24a443e88c10c7a0f7c61389ef0faa0b643aa8347002a14127b2c78b11623d946134dfb8a6a008c6fd4f5f90ee2ca27aac51d0b593ce621788f49d83321c63245358a6a0e24757c02317962da428588709bef0b641a34d8d84920aaa29ac3890a6a34da6b9c7e116d134de5b4802310e23b0428585910b66152460bc07b1bed14d61c485351225246e25d8b768a6b14d45a586b90d060e245b48527004621c46c68ec11f1e142c2c885450b6e16ec312828d1f1114d61c485351227008c5b488710a1616442d98dee8a6b1a0c1c48b6909c2011c1c4853507f211e401187e110e23b047af87410a1616cc7c785490e1a018c36685370f0a244c48d8eae922722f469b89228adb078462189a9034a000a29bc8c1068e21246b9453580463d545b4451793fe2b021c4c023008e20f4489895d0ada0fb457283ef182e3f745e585931fba1b44284850d0712002c01b85db0c1230c411a80cb01ae260479c4389801202f406180c110362a9c03180971f160e2228ac5350bb6145c28a853700152f8615a8be09f1b3bcc2e54c17912a296c2c2855f0ac22e6440d85451f722694294852b0bb6025c39f85ff004e1d7252dc5911f1a296a55bc15f001515b602380231ff62f2c2868509122625742b68dfb1512164c1fa83f710021b44270883d187224a446e8ab70d26305c40d8bfc982f21e42b185db0e7e1824756875f182e10d470a4ab78a1a1424368870d0c6a2ff405e80c301822adc5538091031e3ac41414bfd801601ec7184ab790021b44494860f0c6a026405e856301860304553873f012214fc5fe863f1d962ada7fdc56d1fbb1b445aa4fcd8326088c0db81fe9ecf14bc03d854c9bf72004368812d18da1a0c6704cf3839a088a5f0c1b704451a0646e82330d012a767b3817a8adb244c4ae8047107a008c44a856d153a2f6c005850d010e2e642c84bdb828e158452dcbe114b522565ed8bcb12de2f7402985090a161cfc02885db112a1dfa2b6c91312ba011c41e80230ada3ee46d28cf307f2273c5cc8dfa9f73194429385450a9a16146fe85c899e736946798b398a5214ac005850d16721cfc17d86bf1edb17fc3ae456d800e00242b085910bfa142c79a86510a4e1afc2a68a910b9218a405d8f6d06a20d542b688d30f7221dc20688f09edb0fe404b8f6d11a63ed624289769edb12fc43b4f358ac216442fe85da9227011c41e802312ce244c57283ef0d663db43688c7716aa2f2c2c9850d0a163cd44d28f971c613cd63688b55017a03042ed8d1f1d5a15340318da707132cfc5ea83891e693db670185271b3a3db47c78c49179625bc286850b0e7e002c194815f0ada17327c7c643134a31927b6c6d502c2318a6cec1591b39300616081928a6b))) (q (ReplayFast.packedGroup 6 0x1544416895b107a290423c8e9f15ca0f4409584e30dc6319c14d87fb03ba01c42628d1b039e074406b80cb01d22ae45bc8211139a190418c83df067e0e447d841dd8dc604ac271829b045a11e416186650e4e0a0c38181b91d5a30c4264854d0016125c25380630132158c58081750606035c19f82d507223eb47d881dc9d3f04b4270880107a21b8c610900b077a16bc4948c3909ce1fec054861911ba3a9a741ca41008e3dbc0f9882d0046058c0238bcb0a161434284859312b629044d58ae501b63fa47ef8665025605d4031854d1d5a176a706c47918b208440d1819f184e2ae426e8f42935711e409684e1100226ac4b6900b1fbe01c40b980c901aa2de470686410c760f7c3478eb09c1b26b4567820f1d06185c0f04ded8abe158428a8bca948307cc01181631c1a07cc0118163008e164c2b0896f179620f428a8dcb1542373c566804d15211f0e15c8dd282c707cc02386af14823a7c0958fcd14823a7c09581f317de182435786ad0d06011c0b18ae501b63de468d817518c2099c134806700da08bc6cf8ff11572241c27186e30f863afa0b1c1f317de011c35686af14823a7c4d586eb09be04ac0b186090d062f941648fed00ce01b47f880c91bd93fc6630826704d208c41178d9f15722e6e483890314c62e6a7f6c0471482137c0f986ad0d5e3a7c4d5812b02c61a0c0b980c901aa37b65b487e1119a0efc1de874118d61e9c7f643c783e60f1c5f74a4182c607cc35786ad17de011c3768e9f1bda0fb41f9812d01b605cc0318be5154229042a6852f201d37b602381f30d5e2fbc0b18e4b1bda3fa45724e4b8dda0af47254fe981b608d27f2c631056537b602383f91d3e04b40f986af0d5a2fbc37681630c121a0c5f282bd15ba37b47588fa383e62a840118b69119a201428585910a9e3e442b54eb1825a05cc064847909c220044b6900b077e0ef462d8ab906123fbc758878b15813a7e0f98bef02c60f1a6d0c2cf1af305746d043c783e62a842938fe916d1058e0f986af0d5a1a0c023895b0e421c741e381631f46319c09581cd13562b9406d8d7918b926ae1fc89aa82c7011c0f983c70e2a20f45f781631d3d3f367bb83f29d3f07cc38e8047107a2fbc01185271b9e16e46ce8dfd0a890f1e74f83c71f4707cc35780471edf0fb478083f2878f3a7c0f987150e3a1c844ad80470d5e2fbc3418f6f15ca036c133822d078e07bc0f3862f13de15342868096878f0afc1e382aa9edf1abc356847917de182434184e1100204b44b683bd077e316c7f78fa300e237b40b98eb101923dba7d1cbef0d5e079c7838063134a05cc758809901aa3dbe3c58c6a9e0f1c7435788f71fe13ac60b98347019203543a68c6a9d3f07cc38a871d17de011c41e81f31fca149c54885449d1738ec5e546818d1e1b6c3404e71a016077a734c4fb202137ee0c981b71c1d368e1a2834706120b645604d9f8be2107c5894d87803e2cea6c0c94d1aef13e456b4bdb911e1cfa5e6cb932012176a5dac6c50d121c2a4b6c4d9060a0efa423cf15129914de2a8858e8877032c4c0425f90ca176a11ec84d087507ce12f81f3102608f44a98b68847b011c0f9825f10260fbc57283ed00462da44b18f6914b6157c2b0823d17961424286850b0a2a176c005873f0652226c3bf423d84be011c0f983ef15ca0fb44098b6912c63da40118a5b0abe158474280710c8611e41078fa30b0a31246d286c30a4e32a4656854505260f143118d1b0efe035c065873f12da1e1429b42218c4e18b455841f384be08f44a9804703e60fdc1fa822100462da43f088cd100a1d04544850b0d061ae45a585910ad634dc54280c10122063c4f788471d96327c09d86f9055527be31786250a8921ce04886690a9d08f602381f307ee0fd4110825f004621cc5da8b6912c611e411e85931796142428689ef0276137c3698bcd0c861c3456786930d0e39c43ff8309077d2f3604882c1032602f468f8bfc93df0adc0ff832b032601ec0058eb1140508f602381f307ee097c5da8b6912c621cc1fa822100461a0c6d2860913de04ec26f86d3189218d472f8f710c8618f47b385850a1a142c28e852d0c5e14fc1608f7905360a74005873f0452088c0c98795037202ec24887b9086a2364481884f1b0e08f433e8beb0b5e1ffc60249ef90e6369402381f307ee097c5da8b6912c611e41108023056e2f343218bdb0a1a07fc0c9806300f6368c4f74bdb83e60884011859117b6158c60b8d379aee153a5edc25f12c6190c02383f708f2008c542856b0326030403189ee979b0adc0488d1f03ce3f325dac873008e07cc1fa83f70442097c011883d119a2014544850b1b4a1644542856b0012030480780630122063c23b89ef0c6a397c448898f167a10a458184c893df312410786c30da63a7a439c04703e613341fa432b83fe024415d819283e7097c0f98953044204b41958b6884e7206c59e41f3844204b412f802304e6164c5e585510a12143428588cd16d207cc7b785a683e7011c110825f12c621cc36989ef07e62ce42ed8c311b4607ca59cc071185927be1fc85db1d5a3b0461680630a9a194c032806b1e0e2d0a439c8730c6e2a7a139c221025a097c341832b16d2258c38786830442097c02386c30da61b2c4398da513de2d0c0f38653056a07cc1398249134a088a0f9c2b503e6) (q (ReplayFast.packedGroup 6 0x1cba696c0f31a5940463f983bea01f12ec2084ffb85f624ca7f6c1e512ed059e1b281669fcb217c48b4fcd8376196c1154fad89be04ec14d4fa38daa1b4c5744b7d84ca2df43894f898f52157472083749edf1b5464286370e1e1a142eb4f45823a2de27a1c78d10711466215810d075a0de41bd800b0e7e14647b54f418fe21fbc0b04f3995fe1ca2109c1b7042629044224f1382aa002a77ec7cb1da31e2441d4ebf8fc63ae63df8836970b1a545c24eb18c523f92757c6290c620ac232ec65d0cc22ca2752cb3d0efe217c39f4e9f8bb6393632e8661167908de207840d001205541bf8f37046e0f62706c17902fa00e40a0806b144e265a6c6c52b0015352e4e382e698ff01940358ab8989f07dc1584c3b80c60d6a618cc3b1e81308632081b497fb1b1c3668a0a97bf31fc1ac4bb7879e0d6a5c3cda7169f01b4033826702f21c3c38980a30d8e1b3431e8ab4948305546d6480582ae36323aac0dd02f205f408f812513021aee008826888cf019c55c44298a560d56040854c83e7140c2a741698bea19aa0b1c467060a21fc22240479de616f468f850f0a89008e01184290ea9008e0f9816312c205a4489804707de0d5409d880108520e1c011435586aa10a60f9816902c6258435d82dd058e2fbc37588910c9a1ab402383f7133e0aa45b484291606123c40288f31615244e4b58ed08d7707cc023816907de1a9c0b189611226082c35d880102761b8c5f2818f1eaa2bea47ac477068d0f1e4668b6882d30f1c0b4875583e6058c4b088f4878f011c1e3875507da29040958e05008e1d5457281f302c625840b48ce50586036c1e38a410256352a520c0470eaa2b941f681f302c625840b48d1315c63fa415e4755878e1d543718801025a05a4011c02319c11d560f9816312c205a43aa88758cb2142468787248eab05a443a43c782d20d560f9816312c2013c0f9816312c2008c2c985b716d105a60f986af008e05a457280db0d5a058c1f683c717de182434183551d96099c1348d1b0146068c0d081270ea90d56023816903e61abc57280db02c625841e38bef18f6392a0b4ca4103e6058c4b0816905ba0f1c0238b69133e3e8c46683550a163412520c1f302d20f1c5f781f302c6258416e8c3120120874807416983e61abc0b48a41059207cc3578169078e20040968bef0c121ab4341804709c20ef45a783f301b60d9c0b9826704d2019457586d70cfe30e25a7c4e1025a20041de8fef077e158c03884771812402c0b980c918d62de47a289ad15d607841044a4183e6058c5f7864d12c21cb435dc1f317de18a431381630c9a1a9c35689610d760aa44c7850b1f1105a61e381f317de058c4b08e4b0dc613b40b48801025a19340118a4117ca30841de8929045a0d8c43c8aa7043a263a520c16303e62fbc32686a70d5a258431386290d760aa44c7850b091621da415c9610a690f1e0f9816312c20f1a3aacb7915d629245c3456381aa35b21c3c6c30dc625ac39541dd92d6082c32b872e82c7058c0f981dd070e008c2c98bcb0aa214241058e3b03ba0e1c757804702c60fbc09d8801189d0f461638d56870f0774023816307ee0fbc1fa81f30d061ab435786a7078e082c26f813b1ef20e1c1e840cf819e3c4a1e8c6830d5a1abc353820b1ef204ec26f82c71c9a2f944008bdf01c2327a1c3cecb1ae6327a105c96b1a1e2f920eec04702c60fdc1f783f503e6008c41e895b105a13840ee82c50d5e164c5e5855107a2140c28683871dfa158c4008b4f0dc6402c49487fb0b5e21f44b941dd808e058c1f781f312b613841fb83f5105a20f401181dd0b262f2c2a885030a1a082c2b1880114823bf4415806300de1d540c94a419002063c4b587230a9a1b8c09d851d0b5d20ae023816307de07cc4ad8023107a07745e5850d0ac62004105882d09c20fdc23c83f50b2615441c385090a0620ac3938bfd0d862f7c6878099125203845a78bb71d4a22c47c1482b808e058c1f781f312b6008c41e81dd179614342b18801041613841fb847907ea20b431a854304222b3c0c9819f0ea9158e7078dce841707cc0118bcb0a1a14242c982c70122199475c819283bb07cc0b1804710562fbc38e8f670c120fd441683ef12b613841fb86831ef21c5439086a7107a008c0ee850d001602642b1880120163b2c64f8981023604ec0c980630416190461386d70bad082e70686d7041520ae38e8bef01223c1c317854c8ac7149c54841dd8b2234dc4f785450122021c0c385271d962ff440080c1193e04ec1554163808e29040f981dd0ac60fb41f98e9f02c635147418ea710552c367eb8d0107320d9c5864ea789be04b440086e318ce0a6c60383bf077a30e43fd81cf03a20d9c33f8317048a2ec44e64e9f808e158c1f980db14820fb409681f303ba058c6a54e838586355a6a2c2b91a221cac4d5c6571a1d20ae71d89aa8ac7158c0ee882b1357058c43ac0231795158e0f981dd1482058c011804707f22f2c2c985090a16154447a887507a23a7c371856311b230e247ac02303e63a2a43ac50b0a120fe44d585630f6623d479c88748ac7245c260887483bb07cc0118163008e164c2a88bcb12b6290474181dd07da04b4270880107a21b8c63383bf0b5e1fec4948045087e0c5c30c8d448723015400541dd9d0607cc0118163008e2f2c285850d0b26) (ReplayFast.packedGroup 6 0x11ec2ee8b5707de0fdc84b87d91956075284dd091010e1f74293906d0a9e18d482190790bb6206c2ee90998046259c84b8b7d902a2df284bc47b01ce1a6413382690e1a32e40d086cd17fa175c52589bd212a1f5c3e2885d184a22f284ace951a02091a4f6d079208642443ee8527001a2ba44b189531262190c2ed855100461f6407386990bba21041f782671a023a542c083e90e1a19e44f65043a122021c8218b75005e370a821d091212a0fdc1f7907904b7096c8215095a0f2424404387dd0a52001c5409093212a0654017802d0a9e087c53f801b15862ba412d8814a12b17044205093800a06640cd85c102a600b4561801b1f952a060a88a80a12341e401180072122269434c87dd0a4e41b484650918fba149c01190790d32039c8368007211a08d44e7508f97fa292c828508d962a153a845c3ed1081422648b84ad04ad421e550907fa0fe176a842c9a50cca153a841cb3d165242062268828a0fb2bfc39250798fba149c0038aa120f2176c288854f011641f44e7507f85721aac393507d8a9e05fc831d06300453cee1238f3b0ab941ee572884093db091c28389ed136d41e655087dd0a4e021c83bd06d0a9d41ce1638dd69b33008c06f820d042200ec03883ed1fae0d9c74b8ab90e9236620eacacf0fb2302c7eb83991a020e6c74b83670f0a0cf439b81d5041d36664e28ac105ce21ec6cc42879146008c3518267041e05cc1168287039a046c15547dd80521f74550506f905a2da2617c0df02e91f760148c2f10e2144c2a48063010e009c3ee8b670046001c24a4fe592ba3f9212dc4df04b51f7630f87dd0bb530be0148c2f010e41cc2a4906f0b9930be0148c2f0b9a1b0c7cb507382a221045b4801b07ed30be01180290c6a2da468f881b185e41cc83ac9530d2e2d0a839c0230236259c0bc907181be2f8a837c61f20db14442ed506b856a0a0a834c3ed20cf0c7c1ad506381be08d2014c54d005215121e3c9531dfd095600d802304aa0f1c0388e07191236da1e3c01b04b61c4431a80870a9e144c1e3504380363bfa12ac00700461c3c3418699208609548325043801a006c82190618046418414e4b2187ea2d5a12dc023001a1b5412d8bf5053a4184831822d0daa00340118c230e221c3c31a86110d061a4434286991416298c52a906503a2073c3218b2116f2021c25180ab013a153c47285030f3215f2832c005188a06dc1608282a0c71c4438786110d221a141ef50618e221c3c30886910d0a0f7c82fc17902f603340338b789edf008c36a817902f61c4406680670c7a26047b7425b84b6006c36a80070046308c388870f0c6a1a640db904304b20b04824cb1b15ad410e094812b0a6930066228c00a05314447ae425b80361b54006802304b601040e987110e1e18fc34285d707be26047a2812f18830fbc5ab425b88ee1b5400680230532028c388870f0c7e18e4342825b0bae31041045027825e260272ec1951cba065a5d4c1d103a627745d44d7b86f215a200dd0452092006c4a986d51af60fbc1fa90272052410c388505d8046064c0c580f1188a416e295905aa08718d43218f71058237ee048852b0a4e375c6228dfaa0531b542718c291f5a30e409d88010c7a18dc33f8ba7077935ee824801b12a6410c6bd90278daa138c0118699204e039c3fa86430c7a18dc1348267046608bc50585d707be275c4d38c7d07360e4c3eb87c51cc230143fe83749af7412400d89530daa41146bd82c120521c426bdd049003635ec4a9505b8a9215342fb866b0c3e1252821c01b12a62f8c736c6d5207536560378e6c8037008c34b870f208a008c34b801b120a1f641fa8fa31081006e011801b17853106034898096fb0fbc420401ba0863e8c36986cf0d921b0c0118697209211e41f48967208a190c31e80911416245453189eb16fa241c6ca801b1166239c203905b18812df601186970f821f6447383f51a4e101425182c104ce038c5be401b8c7a008c6ca88e709aa128c14a811b0b9615442bc857f0036141a6cac0230f4a36542bc505b807601141a250599416415e53188e6a093412401150558046249c48287e10fb20fd44205053839e0a62828cc0b1576216a827c0c701ce3002826c9e315662ae4072839aa0970fd4693504580464114824c95d12c6411e34b8b58a08b008c822895309c61b5481f870f190a1a44342863707be175c7a2829d02f205ec01d80cd1301411601190430d921b3c822903f17863d147be504580462f0c31e85d702f205ec0668067207e2602821cc23004541060668ab8a07f01b481ec0d902f9348e5d2835e88cb11946914bc9868a0cfc3a482d517912e9e054849f174d40de5bc8981135a280481b81de9e8b048c7a24a2d92e228b281dc02320731a643875037981220042ae50358efa017c29d503390be307a7c4c0ad1f1140c6369870e8feb08c41334391845608a4058802b07211eae46d87c10aaa1fd43d5502f8332065c03d8c44a05b37e4622807b029a0662815c7f7184d40a632190289ddb0fa44828eed120d40a6048819b0332311402c8f70a04f1a6438650258ffa3e123e9c7d30f821cda811c13b193d4086063839aa03f059c1ca501d8832241a127c00b049e078a80dc1e70bb540660f585da9e73257c79c50179f7a079c5f7501589c613840a74ce592be1ab4672501392c2)))) (q (q (ReplayFast.packedGroup 6 0x1384011882d15b21a8c2fd809901e6086454684c5060a316c3e08c6b01c635b22fdce0f0016305c75b41af84be09d412a80231c0e06bc58485fb001614ac0ae84948bf709d412f81af10e23e44550839da0da153212fc27516ae0954011896112ba138400d8697073a11dc2fd852b001602640ab88410fc221c43a08bc500e205ec81f812516f2097a5e2c0991a6603cc15b819500c61f7431f863913da1b1c5468307060a2bac6218208951b0ee419f836319a927b64948e81124d1f763868cb90422083c3668aeb060e01041df45fb903609d45ab8961073a006c2a6854519ba1cec287875b1de617ec60b81511a6606243ee45fb80c63e440be80c712650e7613a8b5712c2006c4ae8255004619a40b5839d1bb22a342a285fb001630ac438804702ae04243ad87dd859e030c1d6439d84ea2d5c4b08023003605ac33482550a56149c005884110e2176c287854f00c630ac12482b513da25da13ac275073a14e43ee8871101a20f45e2906d0cd222842a2875719020aa4242821d1b2220a25e2c7dd107a2034438839d04ea19a429c83f500462f1442f8b3d1652121441485271ac52f161ce82750cd214e41fa80230fba20f4406887104aa2f1460e80471bb22a344508545001630ac3ab82b51652085c4024c1d8cd2149c2ed886521052f1682380228fbb0e7413a86690a720fd412a802316d2258400d895d0bf614ac293800b0bb614a4295903d0a9e018c61582b51da917ee33482551bb2151400581570b9a17246318ef3016e180c2fe8e8717a914e65748bc4873b17ec1fa802304ea0e7406e8ae904aa05e40be811b025214e47cf80630df6002c2b28cad1a3e149c294854f0bb6143c39f439d95d20fd4849839d208a2da21cecae921260e743ee4a7d82ba29f25d6c15718390e7615a86fb15d2424c12a8f6f175a055c1ce8cac975b2eb40054f6f81ee04245d6c52b1f1d1f760118bc3078d17ee13a83f504aa008c3ee903f0bf61d5468f82b51ede15342a28d63134a146c30185fd01ee2eb27b7c2b50a56002c76ac10907391d5634c870f0e261b1c366863d0eaa175a2fdc1291edd0e760ab824912ee0e742fd80c49ac715342a28063134a143c0be8c3d1de6037415a8fed10091f7613a866520ea3b543ee906f04ea424c1fa802301ba1a8c134866504aa1cfc1d3852b001602641be85651f9e1ee40b988d900da019c6b150938cca09541618ed5074e14ac293800b0212176c0dd817f0d56375c5ea43a7874e008a76ac0230e7641b42a68ed5150541b62938e7f20d941d613a883d20ea41de1618d0aa0eb0fd413a8665107a3fec0948871004603740b9806320da15327fdcb09057a1cb213ac3f504aa008c03882751ff621c4403883d20ea41dc06e8e07161205cc08d82cf154215347c88568a1231134846c423091d41de6858e07057141d6295809720db2a84545854e9ff709d41fa825516d220b44ad87dd1ff614ac293800b012e2a842ed854f207b143c39f837d0aca1ee425688f09ff70fd413a8aa10a9a15147c8817f1bfa176c37485cc8fbb008c39c852915420e9e2a6817f199d09d63ee83f5004611dc0388275207a0e9a5e2c96316d10e9e1d383f484eb0fd401186970d221a145b4895d0c8605f406c82748fbb0fd4011807115d205f406e80d9019a05ec0928b791986097e389870f0c7e18e436383de84ab008c3ee852904aa097c6e18bc520da3fec1fa80dd04693fee3ee852904aa370c8368bc51ff6031c11a80fea0db001c00289cf07e640a61768fca9b87205483d4bc58fba149c836825f004641e400389a50d32423212fc7dd000e097c4d290291b85097e12a8bc504be2f8a5e2c255000a04247fd83f520f200340118cc317893fee0038841102a21c44038ffa978b0fcc41e83a780e22f1212fd07900461a5c3ee82550a4e2d5c5b483a7168621c4289825f0eb909d6066820f02f62f4c30b8274978b008c5b4907b0e26190c31f863912c605f4066817b0e1e04943638ab493db16f42e090908bf716c42da909084eb049455a4255800e075412a8bc504ea022c83189ce84eb1f7429390770fba09540ea8bc520f2008c06f89ed0a4e09d415a800d0c6a14f438986910d0a09ec2fd895312ba19ac0e1803520ea210411a83ed02fa01940bc8bd3023e1b3455a507590e208d417a45fb96ae2da440a887107f20bd43ae886920e909d60ea8255178a008c06f8ff720f2075412a8bc513da1f74293906d0a9e17ec68f881b04ea2b5c5e986c321230aac22882aea0870aac157845103ed17ee2a78d1f0a9e18d483c81d504aa2f144f687dd0a4e008c06f87130d221a1411a904316d221c417a80350eba17ec83ac66b10bd410e01180df001a254c4ae866b038600d41698bd302fa1b3403283df16f20e4c0528178978b001404382b7188a05440c949ed93da008c06f87dd0a4e001c11a89a520ee008c4f680df046a347a4f6c007139e27b42a7863520f22f0c01149eda0521f7212dc2b707ee2f1212ac00720f2096c27186d504aa273c3ee8527190a18d483b425b8fba149c003825b134a41b46e1425ba0f2008c77f907512c5012e0e78069060e04d402541d5a0f21f742949091010e410c0ea82cb21260fbc12d83f683ab075457489ed16d1075684880870fba149c836854f20f2410c84d881b0c6a008c073800d0cd6) (q (ReplayFast.packedGroup 6 0x26044fe85590bad37a62938bef1bd13b563dd87e31065272e1a289cb11753b4e286808b0a9515662ac86809d6f0ba44e387369d3f05646e74def9b961c9a690c5271bdd2f165028c6b137e0d0a51dc8d517dd0ede1db83bf0f460dca20acbc5082a04a426f829b04ba1c3a20aceb70fc23a7c5e280dd0046035406d80c9082a04ac0918d210dfa30dc27187411476249c41b87990fbd105620a8bf504ba2d6220aceb7082a036c74f83e5097613042088ba515a60bbc61d817a9d6f036c74f84c1178a035475b84d115da32145ac869504ba1a245fa82991e8a18441ef4eb781b6105474f83e509762f142088ba507b60de44e7835f09062f4c2404e9f978a3a1a742c5910a16385a740c765007e2e5268cc7bb1f891e7e3cb879e879b0f341d64415978a3a1c68c4343868a0d0c20a82e89c671e24704c7c71075364644989469a3303746c88023018e38cc7a18d191c121fc470185271b3a3e3c6424e099a3238cc06e8d91018e382470185270dea13a42e24e339c66346606a80c91d0226040958bc51a321c3c12e82970c221c42740c067167d2ade2e48d9d156d38ce06e80c71c6605ec03180711c0619a472cc5270a9938ce06e8d91018e046c70185270b92378c2c288949b232f1406e80230fc23d0c7438d91025604a46e6c6fd147a384a6c8cbc51b221c3c12e8bf49b232f147438d2101ba008c5e287e11e86036c2608d911b47224c8074d9192a2130425d817b082201c42428e329adb254474f4d63903632aa690c12b0252208a68cce250e1d3376033817a9957217c59e4c818b5a16ac3cd8e3f0baa30dc0018a3b13ea1f7c3988524978b037406386d30daa2f1470b850b0b222f2c76985610b6637bc5a18d1f134a152a60ece170a1616442b08f52978b037406d80c717671b4c3618b7d0ac2157c5d98e84952317342a5815f15212ece36986c316fa157c2b08bb31b1e17347048b991bfa378a5d9c6d3170f14ac29385290a2a002c2ed873f17960bec7b64b7d8b8a14ac29385910b26143479a800a96db14fc2c844e98ac2157c74241ab84d2099c119822f04620f7c0d681ab17d631ac27483be951b1fbc37185ac94db204c51acae5158527b63df87e5106923c63e58d188ffb0af43c7c6f30e5116de0808dcc8b6318543b48c1285fb0ad480d82b0854f172c2e685651b190a7e7798f5d0b9906be7e5805b06b5046612a801b1af204640d78c1d0306008c06f83f9108205f42d9806300e234820d7c29f04aa006c6bc8119151a060c01182a705fa06bc073895d12a6190c7489096854f35e41958091150202dc41e85ca835f008c3ec86970036241417e80e704ce06bc6808fd70cfe239c5d99094835f008c0738e910d2e1f644838967054e06ba17ec009056e097c4028bad107a11442e6852703ed0a9e0738e91211d0a7e14f801b1de6177437d86c304aa35e408c8a8d0306008c15386970fb2259c40d89051956241c38688d911b60bf42fd854f0a5216f42d88a8b0bfa180c39f8a030f7206bc05a832a85fb1384031809108ee18e41ef8a0b146a368c3a2878f0ffa27b2153c01b0df6046414f8ef30bba1b0c12a8d79151a060c011895d08f20a9c03180910c861c3484b82110d063292153c29f00363bcc2ee86fb0d8609546bc8119151a060c01185fb0b7a16c442082a70c86426415b905c854f17ec29484e10bba00246bc832b05763004827865f016a1a642a782671516180c39f8b1b0456088c3ca87b90922073446c841302c6249c49287fd14da2aa214fc01b0232060c12a8d79183a16dc640411984aa006c6bc8023102a2df465d8ae501be04645998cd482332df465d802315ca037c59982550a56002c2948cbb15ca205400d8d7902320e0c061873f0b960bf4779411984aa14ac005852916fa32ec0118ae501be205400d8d79054e0f0c197844908aa23c437d85b1053e03144228119046a0ad214fc0df053e092434c8b8716da3222478cce701820aca153c2550a56002c294852719762b9440a801b054e339c2b28bc50e7d0a9e00d82551af220541f184ef171621ac295800b0a522df40118cbb15ca3bcc2d882a7018a046466e873f0f7223c42614cdd8a1e3daa66ac5cd199317ec7794cad801214ac6644c1d83063074640c3f91081307600d8f590046060c06f825510e205f40318bc585fa176a5a3c6970fb2160a17ec50f0a9e17e417e875c951b006c12a800b0a562a344388b47059e1b0c0238ef317a6143c6f14b4780462a344038568951b006c12a800b0a56060c42085cd1de617ec1fc8c168bf715342fb8548873b0244540425f988a3b1a0d7c0230d2e006c07381af04ce32ac4839095168e414210cc5410a7e181a0d7c6970c861c320c1c2751cb2097c13a8b57004606bc10c8275108206bc0c1806310e219941ce4183835e09d412a85fb0cca1f740c182c71a4d1f760058755934a225a0c1c2750bf621040d788710306031c05b80b102e604a4584906d059d060e332887120da15143ad850f075a176c06180bb030517ee13a8b5704be06bc01182198036259c0b5875517c506be13a825f10822d5c12a8023035e018c0388e0f032a03cc005905b0bf506be3f0825f08f2138413a8b5704aa008c0d78e0f0432006c3218d33056e1a643ee80990016305c82d421984aa383c438874104ea2d5c3f0825f08f2) (ReplayFast.packedGroup 6 0x2a84011812920f2060c06f8c2f1a36018c3ee88c78a9a002484d48a3861e13b409488a31542008c2a6806302e630bc06383f3074e210417787e11e8e0eb2451c30f211e258484e88a320f220b401181290a56149c0058099118e018c6178e7e918f14ac29484ed061e008c09488c701be1f646178d0107320e6c035806505a6289c7e589b71ba207440e981fd0406316c3458d98918f14ac29483f31082231c7e5509d8cca025463c852b2137149c6f5508f861e008c0948d0b0586381c56d80df02f1409656d827516ad3ee63e687d117c538f6114822b037606dc2ed81e900150c3e3f884ed02520c3c1de436d8d420db26fac7871c2137ae1618da99b52375a187cc3d062641d4187878d1bea3a7c3f884ed025230d64c2803d077d11d60dd822a86231abc6ee430f9bea30d41b283691bd60c4427687f106263af474f87810f0e423c5608737157201941878b2d08ea082410781a71162282c36d89289ba30a547dc829c86230c443f88065186a04a4419838f02e50c4661a83690fe237d474f8ab906222ae47088ac0862337ac61a836906ca0c4c398876f0622298c3f884ed204a248c36d88e49b9f19045054c35986a04a427687f1062637d484b8e9f1b9e11ec1df8e3d1ba205cc0b8898d008a0a5484cc0e9041138f66fa87f109da1b8c71e8fac9ba301c44b28dd105921abc0878ddc9ba32a846e84c35825211a661a8178862311a456083110ede278c42788ba9bd314ac0868de8a12f04a40bc87f1106e037c3e68c34a1271ef4560508f8ece073c0e88ab91d8a420e3c48ac0862704a40bc8dcf062605c44af8c3d00c641c43588aca93cb068c0d089e4a0eb1fc441c4de38e4a1ba468485091bc619747268529210136362c68545016e3632519ca0714661e4a836c659021a14ac52e854d0a8a342460d8587059d0c4e3f88839106e1d0c3dd87cf1d3e1fc42768129077a0efc3b387371bea0efc1de89810626011424f82949beb04a46fa505d82e205e2822c17119d53f862ec87029f731b6c12246578e4e195c6844f8f9a121c9a32bc5dd0cae3f846134f6d84661b6c14d4ebd90fa3db221cc439087e0822720c7a906e639042ae4e3d893e249c41c88371a3a19fc3d38743180a28bc53089d311ca1f3c1b94dcf9c7a373c74fc12902f2003c61e4e3d8fe213b409483bd1beb027c0bc4dcf8fe237ac6e78839067230f26f5c7f109da04a41df4dcf8daa1fc42768d1d1b9e3b1401e8c3c9b9f11044944d1d8ece20e261ac17117c522566fa8894927724ec31949db9c7a10422accad3103e0bbc28c4415875a0ddc265425d85d61224645851882e3097406e8415018e05c42ac8b3f0e2d22d63f7905c8e2f1c5c6f586fd17de348475e4717912a3a7c7dc8bee8ab304a42ac451987ca0eb41bb88ab06b22e9418e8519082115660bd8171882a097432c817100c6037401180c70a9a14746f48a8d0cb2018c2a7850b0a1215344ac82dd15960b2438b899f0d5a3e3c2458d1c84bb15640b88063018e0374064841513b619940118c351f9e147412e87e1107220dc2d685a90f021e1c36c87978f36145e28b855a84bb031c06e80db082a008c06480d513b619942ac8063186a05c47e7851d151a1e5c3c688f70a9e26142858037007600f40058dcf19021a0c5f785850c121bac296862d0c5e1cfc783837d0f72253446c84d112060a5445688b50462111412e4797804619947e78063186a2e7441d88390f2e1fac47b904507ca261401b800b19020de45f783ad0dd618b431782eb1e0e2bb44a64985986e261403a504588f2019c001898113921cdc3a5874d11760d0422083189f9f018c2a64f0d95da0f6a2acc0dd018e032406d80d5082a276c59f86651f9e156400280090fb9156651389d31b96199401190450d061ab45f786090a4e3b4c00585610b8e16442e2811b02b2142c3f084df1c2e0ef468c855906e621347864fcf81ba008c06380c901b6035420a89db167e372c33280370246411434186ad17de18242938ed3001615842e385910b8a056428587e109be0efc1878e17008a34647e7829504620c4a822cdeb17ba16e2704c8ef0f71373e3568c818a9e164c286800b0182030c05e8aa6986b37a42a649db8592037420a80c70192036c06a802313b6018c0b8806513022ae46e78c350fca1fbc3f58bc712aa1cdc3c38e08986b2604011883710721d0c3c087370f7630d44aa86e31901373e0118dcf0b721f8441b883920da1eec82249db818e037406480d5082a276a836c0230f0e20cc3e38dce9bdf135426d8bea9b9f372c3568e030c961c9a4edc2c90046373c3c687810f0e276c6f788370f761e6c3568c351bba255482ec6e3189937be01187e10fc61f9c3f286ef1d3e363c4e78de89b9f11ec1648023107620e43cb8dcf13b61f1c3a586ad186a23044aa8635099e37ba4edcac113b62ae26e7c7e100461fac5b38dcea0b70f9426084bb08222e942408356913b2bb45698b5d07ca3e541bd83770e7e104444e848108b51a3e34786a114150976119825d18aa240a234c46908ea278a822c781158140f60e7829c9f9f1f1c62d4fc58f0e20c2189c3bd077e0dcc4e98a2f0626289a7c7c62d17de1c947b7c53d17953db637089289ed7165414a43dd9d260f727a9c7bb106d148639b8ac1130227e4290804a9e6b14342c74559944e))) (q (q (ReplayFast.packedGroup 6 0x2df2885c8570b29356e2dc808700f6305c7078e1b0ac21724293853f1ab532de0808e1b0b12383c65b510985b20e526cbc3951b2e20ca883c693120d4416119868904cd220e4ef8883145d44060488d1f2202440e2848e590bb54406048854ea1ff14242c285db0a4e1722847c5090b0a423a11ecac1180a282c529823ca1fb3de464f50fb89d2172287cc3e702a60642877c8eb16ed43ae5bb88d08107383c36982c1023643ac0db808321de29a45f189770f9a2c6c32a8da4a1df020c0db82c120ca08b42558b7715e6073414b50eb82361b4c45487f30b56154481886830ade04142c947018b5615440f5cb550b2501de0f58701110e054c45182c11f7204146af819307ce01dc5348bdc9147228c0f5888702a643aa443d0ef0e02221c08287d10205221e38087ef0daa138c5ac86950d121a6c34c81070f7e279c49388390e2243e430788870f06385287cc1eb091a0fac6a790ef188a228c70d50ef8fde1c0436a861b0a3a16945ac85510ade1a0c2c9470199c207ac38082c121de054c0488192a1df1c046228ce11bb314ac6ec470183d633840a988370fc2228c0488b990e0143ae04890f917322bdc380c5c90b96149c3804ce18fde20da0f5c1eb0fe21b545ac86830d361a648758ea90276041c67050eb83d62d6434c869b21dd3e5e1f8819483d70b0487588a50daa07ac4b48f9708b13d7e1f8819a88b312347e68a710452263c318845910521ce47af41eba1d6123416088a51f9a1b547cb82290bb607ac56b50f98c3621cc294850b0e7d43de1848305111543d64838849167943be877861aa1e7117c1828340a1e319fc13350ef8a56149c70d8e02a1d743bc875500f906e20e471987bb201d43be3f886d509c620dc5ac90ed91f6249a875c7f10daa138c41b88390f062d643888929124e177c338860f0f32221c70a500f8f061cda800c0c70236064a443c407110e400276dc44f065932ce49c8cb29cdf1ea41b3855a979306ec0dc8f1505f9276e42e8a0b1495252637c8d6c91af254472644db91ae276a00fc0e704d2039c00f840709b6099c1cd83990b0615fc41b8233045e1e8c3a98f89067715744ff8e26803f039c2c1857f0fea0e6c1cc883b003e1ea419b833d0f060cec5e444db81ce100c26d82670736160c2bf8837045e00742f7859b0b3e29cc0ed8b3a803f007c20d87531db51ffe40987f987da3272385c4df21da04ec737869901ce1ffc38586d304ce08bc11887f9060e2acc184823321d6403a3ffc69901ce25223fcc69901ce1b4c09d826704661fe43ff894984d21b4c34c89488e171a6407386d30276099c11983050ff209a414e870b0bca1ffa876c13b0da60a723ffc13b0da6039c34c8289077e1ffc80782d921d71f5c1cd500f980a0f7c308870a8ff315543fc85aa966322444498f2b12a2337c48b8aff0822125c870900f1dfe2cc44094b8d8a76016402e82b2835b09a41338247164a26dc0d689de9663039c48b868304d2099c5c685030af6155c5984b8d922e1a0c3ae82d307260d9c598c7130e1e17943058b310d8a2e32807c7d1201e43a65e78c0ca01f1a0c5a94cdf8982403a659c95121c222446598aff0d6e337c58e8b28a1c3254440d90e11679439e4748817128d43961bc80fb075936166c283daa1c70b1416e50e192a222445a5891711d62be286fc9511679437647b8b29131e15346658893111e0d7402f8330908f1bcc42350db88ea193c15e86650bb608ac11481bf03ca093c1268410a1b31de44a742f585ea0d7223ac64f057a199423a85daa1af1ce4413464f857a079c3278228a1ab2eec1a783e2837b08ac11481bd1de93b865c582b1055e079477050d3837206ec5c590d19de60bf2867c7e9215943360368ab8a1971fa441c50c98f96431e3c3883aa18b363c2e5852b191e42fa861c12300ca05d2860c17902fa01ac7a250bf82b216d479a800aa17b1cdc43f8b2ca1770dd44ec8736a1731c44387863d0d120f7a85bc02d0b1d42d60028009022542ce5948531131d0a163348284a163224c59a460580ba01542e74285965240244c78893050a18142ed43af8e761ce41d750af9bfe0f7c50590ab0f96389c60290ad8f0220e2855c83b106e1e1c7134b978c6e2e5a854c68712ad321e6438710a14f02541b050a58fc62b02851c75d0e7d428606c806d02ed37ae33288c7918e39643aa8dea918f1994463509f9cb237aa84dc6ab0bb5423e59385daa0f320ec75f8efd0f062b022f3c57d0afe179c28350618bda141a81bc407060a0eda16dc47105b60d1a720c49f0cfa390278bc407080a3c5a7fec7f71ff93d1e34f81a304c53a9e55c89d69cff25848124e6d95d6374600889849b331a8c3ec8904985f1a8c134470382524174381497b861e39b2451c6d520711c0e451830f0e061b542768129187a01b483048a3861e1c0c01186d5114633ac06f8adb18462572451c703061e04a40bc802301be2b6c4b38be28e07228c381865910021b8c0948c3d00c63d542a64703861e1c0c45188010dc6008c0948c4d0b5a155c2a9851d18f23a9c4bd8add02f525ee40086e3061e13b4094882d167e01ac273897a8e07228c1878c3d185e258432c806300e22284161872d0c4e1c0a617c8010dc60c3c01184ed0252381c59f806700da0a6c14e83bd189a3af405487a90aa640da451c30f1146) (ReplayFast.packedGroup 6 0x1fc46a8507386660eb280cc2ab03763bca02ec09100b9136e4a884da9df3199c3964e4587ce357258ac95f14dd246e0ff884483230f6c7ca888f065d017602e83f503222c840b586038036258202ec05d0c060b1c3338d0515f614ac2938d2d16ea064c83980311c1d017602e8603058e2ddc58a891b020e2fb40c984b919e70b1c6dc866719e63dd47228d049237246c77c90118fde25f258acb150c062fb477c87ef00ba246c30182c712fa1a9c083819319e70b1c333848b1eea1b8c73b8f3f039633ca77cc91b0c060b1c77c8bed87ce0b1c7518bed03313be63f9897d05b9246e48d805c9bcf17640f481cb0445180e02e8b770c0612ea6ecc7bd1bcd2c567da805c8c0701745bb84b900ba06445bb84970d361c4c74386350cb6180c50a87cd020e23dc1954a158cb638cc41d8837120a1e0c48e8677114b239c451cc0514c1196e3dd879f106d01760c888a50cb6017480888a3162a25446ec8603a1d22854858860310752856719869b0f062b0450a87131d0e178c36786489bb3229432d901100ba228c58a89510f7620dc3f287e71bb234b46ad4b1580ba4044452865b20322c5477c90e98d36241c3e6843321631b4c743503b8f0640ea58ac69b162940ee3f58838a033229432d901100ba228c5e6501180ba196c0c8801b16413cfe26f813b05390176163866704562c1432d805d1149180e3e6843280bb21cc30d80310c06017431781cb03f3102c0fc4f1187ea066a6a6c9590de61cb20e0c1c10455196e6a682bb0cb610b432a465b83fe0aec452865b03c6002c07981929a9b0aec334822b045206fc80d4ae78d361a6425d84c112a2438478a8411121a3cfc858409d84d2099404e8246914b25dc1608fcd20322b9a32ac669045506461f888a5091a35341af836105da0bbc1758f1102060b047e6819103fe19545734f1187e222942468d4d1d420d8417582ed1e220aec0ff81910cb603cc77a465580b611540fc86310caa234c4c7887712b93c46452848d1a9a3c44369903a9e230fc472d4d4d914a0fc46a6848d1e21196e57982290cb6072a77cc849165135361f888a5032a3be41f888a5091a0d7c1818d4d023607fc70784df20213be624688a507e239ea6a6c48d114a0fc473d83f1114a123487482c71df23534454800b01e60de48948aed17762b4c896c2ef075944a6175848d114a0fc41b050e9891a22941f890e9032239ec45450e9891a0fc407980ff1a9e002a30cc76d0c32304a6a8c7e10fde35442e150df8aa2172a299d129086614cc86f912d0e7610cc894853312a2224c874893711d62a0c40d841121662a2c212c4250eb943a621991290a6632cc4a887d121d144b621991290a662f6c65990de8a672544431885f0cc22f6c78a801f1e56206c2994bdb9c2e25444a68a7517b544ae4758b348a67385c4a68ab115de23a447584fd0e7e176c2288532a25310cc37d86f50bb6198400f8f2b21bf206c86f401f8fa21a6400f5127834209a2892c693141514ce2998632a247218c8704d538dea354a890c6f51c86438288fc303068944763778959009d446e3e38904a2331f9c3dd8832876711dc3e78399068a20cc1b183030766170a347c2950d1e185c14d511782a60fac0cc511590963de4480867111cd444e6fa8e60a2231fc4723510f8efa0d6a0fac44b03e944364428492a203120c4bb50ff8cc243827cbcc1915d93be603b82ba9d6f041c7cb4e15804629a45e540438092010c1df4ded877e0ef41848ef89bcb08cc33882669ab7054c1f3819483570efc1de830918d6301404f81aa85bb256416e43198632260c39b4d59868a0d1c184841b003a3ada50fca1f0dc9351e58b80229a2f1b0c1674cb78f9e20ca026c04d00a60b3a2fac85f21c112c61f5835a886710cc25885f50a5617042de8e1b0b26423c2c8444f8662113c22a82b298931434285800b0e7e1ec406249dd88ee0842470cc530f0620ca30fc7a711cd17d625888e11c1e187c2fd8cf10bea3562470c0871a8d187e2ed84b1059e342477986c308661bd430f85450a9a3d9c2858093182e386c37e84ed13ba1ec44b780c5045a312465b82991a12440431f84330c3e151428586fd004615340498063171e238265bc47722012e3e3c18d1693bb12c416786f50866187c2a2850b0dfa153404980630046342488086c3104e1d7c6ad8de513ba23848808477041123863418d090d861c348808ef30dea10cc30f85450a161bf4011854d0126018c68486090d861f847b881d109da3e14493888b1c2a293c47088e3140e32dc5d449dda20210cc3f084b1059e1b0c6848ef30c121bd430f85450a9a305c28586fd0046209c3af8d5b1bca1a0c2768099124e27740e8870d053a04d414c867f09462e3a4eec68309da3e14493870d1ee2222c70a8a4f11ba238c35c81a113b93796341863f0e19356e25882cf0c3e3d9c6f64b8f95d62e3a65bc78905b512c6219855f0b7615842d98c170a922b342fd850d0a1637942ed4433a202356c886843321fe157c2b084b1196e305c2e68acd0bf634e287fc433221a17242958ded9c36164a65bc52b1c3637b2258c561182e2e62219d10d1ab6440465b910f21fe44442194251818a0944258840f065e0f8a888c61f02d2206a887d10d0b9a172c293855f0ac2176c60b85f5159944367078087020214342a485bf0b6a)) (q (ReplayFast.packedGroup 6 0x10cc5cc856100c6273c5478da723ed2976321863514ba151454e85450a163c94189c4330046385c18986fc9e4b1534031843316ce172252ec6430c6a00a62a2802914ba35e477982cf153b16142c38894904318d47928a9d10413f3e77982ce953b14242858433021a161c295854d183601342e48ef31c2e1c0c37e48219e4a1434284850b0866190c31a88950d061614903873f0a5215347e79205139e47944108a9d1b3947960ab91e4a40f3c9432188950a123d7479285850d061434284850b086618d42a68063240a273c9038ef302f604a437e8d9ca40f143428584330046363c5f891dd1c2e0c3c6bc5205812e2d4c0264f258c6a15142a792050a56273c0868f24a40b10cc32186350a8a153c29585270a523e44086800b112a1644013919f1b4a157c35f873f10ca1d72901c1ef0c6530563e688371c661fac3f28c15140a15fc2bc89eb01c6141a900c891166907ee004814303f525d660b8974a3ff161c2a2455b8b4a16b4053855aa3fb02842ad51fb9eb247e66d28592a3ef149c29f91f59b4a2f2a012c0250c0d47ce41b91f18fd61f9456051ef991e2252841c783210547b641b8e3321961eec56051eb9152061447b51ab973215342a7852b0a161bf48d551e9980a476c1ef4cd380a2334a81ac35f206a152a8f3c0fb0b21479667a85c6a3c70cc446951e1923a23fa8efc0f90ac236942c751dd8e761bf40ac85650b9d476e36286870e1d47668eb80cb01ae2ef62f58bbd16f1475e0be817900d617aa8eacc1b11ee35e2688cd111a8a192c84d4177824e05da60fc3f305de307a8e9cc9b23a31b4461151cfa3962b028e6c0e501a62ae28bcc40522f1472e31f8639141545e616a890522f20e5268bc5511a2d472637d8bac8663115c3bd8330a38f3f2c29485489bf337e469580ff182e383c0cc51c58f061e2439b4499877e12641dd51c38fe647043429152a38318e431f83df237f20dc41c8dd90f921e0c602476d8b5616943b681390a4946f60ff81fb03e2246a6c1c5ab106e15445348592957f04140cd44e589ca2afa238c4711b0539de07e8e77032546ee3e786a301ce0e642bf915d1b3202b4250855311ce46b68d68374a3730b5c1a047a58f4a19ec6094d5d8296066224ec907120a213c4258c0517d608c424e829a84b335745f680f304b146de0568372a36b1f1c7e251b38f1a41d28d8c63d0d221c22708c78d11ca297c7088a2e827f0a6414e822f027d46be1b991ad93b229928d5c10d14b546a638787130da62ecc31a8754a34f306c2a551a58f6617128d1c3690fce0ef28d0c17902fa01b47a24f7d972e1c3c38986c91ef9467e293852b021a380a8cec23104c141760b88efd1d7e432c560905d233601b40be519b8246047455c50cb8f06432a6a4cd490b2543ee6ce800b02be43ea5a2c9df168910ee033843a81770f8405d83daa3331bac57f51978a12163a3aac0fb0eaa04328cac6af1d05461e57f86eb0e590706114864f03ca070420841bd845206f48c351938006260455c89950e6e389c3f58140a32305541bc83d89e9303247a4518d804246328c7c84d120d463606b839aa057336c1124d8784d2160c7498907083e361a801d02b2005462e0bc903f0bd5462611582290372461e0f28410a30b1be417e4cc181ea386c0f181491981460e363867b124d46063d288e4a2ff092448d517d8c6e175a8bdc2251bcf067413445979bce165a8bcc36911cd45de5af82aea2eb28547435173836e29028b8c22b0a9e23dc28481caa2df142432f854e99d3160c47f884b0a0d1f6631b863d1415155e2a985571569093e3f087f1181906fe68f89a522da33a411485db037e093a3e7c7d90f9e008a8b6c9a51a3e08aa674c5d903ce33a2354c4c70d521ca2753cea706e907062ed86650381436e208824d0112436a727c55d05ce27044fe4a0f8f1a393a323c647122a283a8b5c89f166902e615f82b10172094a4f2c7f504ce09a411989e4a2d334243924821903a1c0c4105167841a084401d81e0a2cb0e2c1c68582a2c70d9426983bca2c3217c594515f86121e141a2515d8f8a15542bf515b8dbe456636c8a0aa2af0fbc56188130da220528aac3f51a650e96011863f0c7245440968c8302f60364066807100ca0fcc5bc83a507be454e362870ea2a32d5c13ac27507e5453e58d8410908f22444234cc399861c3a598c9371661453640089e6a2970fcc64d5149974a10428a3c48319bd451602c853a879f0f3c18e83ad018e449c08450a7891a429a8a1c8ab06b144d62098aed208e2e2a128c00904a10a1e143882c9b93075c5f7432792a20c9a57cc2b51b9114c62988af8a17f0ad489a505fa142417a556c9511559396e1f98e5a9c6323dc7184de7800a379a10dc059217d084e10d82129f5f00147d74fe380123f8a4cfc959133d36f64ac8dbca2830fdc7504ee1856a3b8289fc12b151944f63f88d72a09f037c827507181ba41c2275c9371ad909d613a8ae482c713ac0b14c3b80e230ea89dc78d16ad44e63c68a7e870f1b441c34fb78e763eda7cfc12d1f3d44de0b88c7aa1c7256487150d382c2434a1c8cc1b072108de27782369f43208c7d04ca9904632a272ac3eb1ca9080610082b69c8302a4720513584923fb442251338fc21fcc898c379177544be41d88390f9a1fcc219512988560eb2874c3031aa3) (ReplayFast.packedGroup 6 0xdf63e686430c7e2fe450a870e821314a4293835504da0454321863502122a2c39f85bd00660ccc17f800b05f2102c2b2837d1652234c19788291c2e24b44978ce71c0e0f6a2dec52915161cfc1368355022a16f4038837b0f620df4703800b0a222d9c14f45bd875a09360638234821314a4476810915161cfa084c5bd0b66170429f85290a4e113c1aa826d022a208432186350e76205c57b87b11f96425c17582ed0016146c30091c1225a093476e80c505a20422476c53f0a52149c2278355022a2084321863520ae1cfc84982eb05da002c28d856506fa18043dc912d081e23bc476882912d22cf2896c8ab08220d7c22b88d2a12704541aa90570e7e09b44108fcb152a0dec1d68109005e12b408985650f71415e17785131f960d84005837902b22c7486a444f86aa045431a827509d6113c6d0c54d132b153c29492091081113e1aa864304aa002c08a915109d609d4136882100c62654294853f1b8630f44208d79185621c42de824905de113c3ae88c906b126561aa864304aa002c410811522a2257427582751936308c36186d5105e35e405b80c30b9a44b4438482f8d861b546d04355822a18d4295882f09d60d52417c1150c8620844178081198a37644ca4cc587ca057c18e835f06b622ac17783770dfa170a4cad2050e0e18d4321882f0a5602042a5850304da00dc08a88210c7e18e460889950f9233147b0c4bb1b4722ac26d4cc58c7e1b1c5fe87f114c62b0441c8cc389c21d9c3b1892311ca12841dc49958a0600dc4ca4c118e0e09b4410863f0c721f344ca4b0f906e20ec3f68745146529768e59056932b160c2bc80d9019a2972417c82f04da20840388c2b022a330a417c82104da00dc768807108ee18fc31c8b0f105e05ec81f8b79000626041ef89950e6e1b246ec8140961f03340be482f8f060d143b588388a671e0c3f6883884db18d460881150c6a14cc13684eb823245421a1c4c11b4509b6662826d104218d432181150a6634b42758d5b161e05440c982b701a2038c5a9863f0c721c3c6ec8f610d8e19d47688343106e1f342a7854d12a240a45458b29163a2f6a1a1cc6b0fda389c39b89f11572271c2838069068620bc2bc4ed18f923b427b0c3df1f361fc48df4b0f90421c3c3648f610f922c3a275ccc504da045431a86430a66018c0438c171c1e02648498b5309d617342e582a70a4e14a406085db0e7e21943a091c1240e1c3c3648f60a40f208423b8b53022a0acc15582b70e1e038c5c78f611bb21b1c39b8c6b1e2a271c19f841305d147065c481f70896234a275c635022a14cc662909316a648143f081150c6a190c41091c1106e1b1c3e68e1712a245846558b031122254427584db1616337a902ccc50e1d424e0438e0f182e331408a86350a66208431f83e706f21c3c36190910fc2208c37e883721962ff43a09092a1232eec2e185cd0efa32fa662c115198a2082587c83b0f123d82136c1150c6a14cc23b8821161e1ef43e487cd0e1e42440318c17240a472c56087831ec209b454b5205822a19e41338be2a1232c3c41087c90f9a1c3c08a8d2d0c6a14cc6ad8be304ce19e47b0502990c6217c78a8bda9ec3208431f863923960f7c71391be961f1c3c31a88210d86160c2bf85030aa2153c0438e0f179e172a299cd2d07e2024c563854d032a14a48148e0e82df23145818b0e822b208431f86390a66031c0b787d1022a3d8462286991dcb099c765839b0b0615fc3a985070cfa3b927b0c1150c6a304603d8896822b20842998c11240a0014004811498233224410416f8c6a20842998f61182218d4410853304aa3d84295800b016202d429481192122153c90383f7188a0664165820124123cdc545816f1f95482643888150eb63f2a903c635104214cc7b0852b018e48140be5091823214cc063806302fa024a7b0c54d00c6485c03180c716ae05f40c54d178126153a299c8211ec232247b08d170a66208431f86390c8618d404992068a6720843e8863f0c72190c9048c89241614ca68bcf61104218d412a92110a9a15142819217242a424406f8e0f24261f3c34b8c231a2e15e2909c6430c6a484c41050918c8618d42a2850310422d1c3829161212232aa90ad2150a99485e08c9214a423190c12a8f61104218d42958529001630444b1895d02321a5c9088a8b0a9e48566448092a42321c439f85650e1e1b0c36a8ce69823208431a864321021a5c6088b2924222cf2608c7cf1821484632185290a4e4842840c5270a5214e43829161210232aa909c2550a9a151404992130cc2217c28d521392ba2ca48488b3c9adf03946b75211889a20a429c520f8b0615f40bc8685014e2ad2906c6970b053d86906852b1ec148360318635240a483412a854d0a9e383c0ca83f702322a2c382520d80c6208431f86390c8618d490392090a661f44905d07914162ff4342870ea4131f4431f864318461a5c5fc8a15880a2852903c7d1158e153c28182050a661a5c2bc8907120a22e441b87450ec21e92902c063104218fc31c863500ca01ac90251cf8ec2473a902c0df02f2481434285d713020264052800b07321f4412a52058e1e47dc0f9857aa3ef029c52ec6751569208631a8a5d0a4e10cc41080c7166617ca410c6350c86208452e85271e4a47dc03185f2a3ef369c2194f258a4e369444a4a9d8a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42431f892f0fe604ec26f85ab053620dc3cd80ab047d24be11b86872396042449787cf106e20ec51b87e5210528de08487cf046e20dc3f5883b19c21a1c8e58a370c86304452e89010e8a1e4a608c7cf0fca20da497c109125e2fe63f28f52925f08dc3838109125e1fbc67084e321d924be08482370d0e472c5de8ccd0c7218fc1ef869b0d2e190c52e892e977b38cc81d8ac0925f1d3c41b883b12021fac3a28c048e9f097457683e50f8e2b043af851905de2b4c39f837b07b6173e5d28976846f042481882368b7b14942d342378212476c08482370fe61d3c41b87990f9e20e44be86352396420c4778109025a1fcc3a788370f8e1e643e7897d0b9e05e211bc92f046e104c3a781090c7e190c5fc865b23b61c3c3e687c723961b442e78a631582239c3af903b0946099c2de492f821218fc32187cf17f2241c32d883b106e476c42a91ce86fb0bb48334237846e0f943218b8b0e9e236408486350cb6476c38791cb0d861b4453188e7092e22ac2088893174a253c46983590eb22b4a11bc23706fa38cc11a865b0b9d08de084863f0c7218d44978237020e30540814237829e0f9c5c58195010e305c1bc823707b210442658455056e45fa497c14f11de24bc7a54b6785da0bbc005873f0f5e03125a8caed16b92a5631782b293d334b44f4831d07460f62103c093040e2a540ca8d25020634b44f482cb063a3c6254ac093029e22a407f82ed1caa2a5416584b89487024c6498eb68e9f446c3a748ef81263dd475b474f821218fc31c89050f761d3c8f4482184da05f40bc806b1007048455c47b187ce0adc699474f82121fac41c81090ebe190c31f890518da1d3c3e7816f0f061c3c36286d32396292c2de826903422c622dec10f0b7a05e415b8d308e9f24143dd87cf02de173a399c7370fd6403a2e7c1090c7e18e432191db0e1e472c4ef86d10da62b044fe87eb23fa20e43f5875f018e420c3b285bd0b51113e28c844f05da36b22dec11b089e04b40498eb6889f097428c8f4b05de2b4a1e7c99301da09b44c0435585da3c4a136c06516a105be3e68904822b1fac3f28c048213190c410826d089e0f3c3e6883710761d8447785cf021218e431f83df148628dc0e188030e6616f43c9410990420f3c34b81090cee1c3a084c8ef10420f3c34b844f02120d5408a86350c861c3c85486c30cea1d3c4f587cd107620dc3b0816f182228123a7c821079e1a5c136844f0f9a18fc3a745cf90420f3c22787cd0b9e20da3a7c57f0af21d3c5b345cf8c7e18e450588ef10420f3c34b8109022a1f8438790a90d8619d433b87b1177a13ec0b083e51776173c1bd8d7a977b20841e78697089e1f343a78bbc98231d1c2bc474f8af21d3c47f4bbd90420f3c22787cd0c8623b20b7c7e10f2a1f9c27d81610b9e15a40608379056621ac5dd8b8908aa0f94259894f03ee0cbc0b788f30bb21ce4469840d10ed2d9e06c850691df20841e7844f0c7e23bc5b387e9177a2b045fe8c22977b2d9c41083cf089e1a5c3e6883b18461d148f04b67889e20844be83ce91df1f3460843cf889e190c41088ef239628dc5de83cf0e6a1ccc3de879310750f3e3218821089e23bc8e58b67022a2ef466183cf09760f9445584c108222e941af8a15939e02341bc8d50879f190c410826d089e23bc8e58b67022a2ef466183e5021220dc41c87c915821d7c3b183cf092e135c4558929142a1b0c36a873f0dfa05848ee8f4b139e081a1e7c643104223bc8e58a6316ce0454136844f177a20e441b87c915821d8c7968cc307ca278c47284131242248c38386d509a205845ae86fd142a0bbc45583cf10113cb620384dd1e4f23944914cc394c61fc46ec883710721f246618ac0977b2d9c2278821177a1ef4608c7e3106d2ef65b386390c7e23bc1ef844f1042432c7688c0496cf208413688ef0c7218fc1ef81c3104209b431a8643021223bc31c863f07be2d9c5de8f2b01ba0b441aa8b8921822f02607caed17b52ef64a88cab131e1cfc58e90e696cf254439e881d111e263c59e8ea50892218c24781c3063d2ab64a888eb09b62cf422688ab151713042474a1587ca0bbc1b080630b8124b666f8cab089a4582477c7b10c86208434281150c6a12ec4558f2709b51596449848315590ea63428f2685f3385c4a88e00853f0de47964207881a0bac54a41c3a3ae03640668bbc821309b422786351042070c03180650a9e140c084869718221c3a084c109022a2f8a084c7b10386081c08a810907ca208413680dd0d3218fc31c91d704c61c3c33c83de83870454227882103861f341d48be283870be408a81090f620f94321852904da113c41083a911da1d0439f88370fc21fc40bd8c3d02363e7c14f86fb0aca0a9c4e782ed0a22070c01a48ed9bb220ec41b87ed14650ea61368c2b10410be608a83a90211025e2948527012e153c019875b00160ccc17f82f90e7e15940ac840b1652234c2e588291259025e0138096821323b431a81090a9e018c227882111de24be3f0897c91df09b408a85c1104123b631a81090a9e018c1368115104223b42e0c5c102f913d603183790b860d3427a83ac91db208434b844f0f9a18d4084854f0f620234031826d022a190c31f817d01ba25dc483865b17f22c3c89a8c0e8f6309b408a8821046a16f42e0c0dd17c516f64108697089e) (q (ReplayFast.packedGroup 6 0x22ac24186bd1906037c25d46bd87da32744ae802316de203c7f28cab1052176435e8ad68b8308dc011819100e21c042e0477f8846042410386d111b230e43bf82370c8618d424783ed193a25743f08b6f195621e4490477f846e190c4ae8635089a243459e4701a0c60642103c2370c86257431a82071956235c4c78b3d119a218c38088eb11d2176c208873f0a5a11247524701846e190c4ae8635040e32ac466898f084b2c744a34207846e190c4488e430c6a190c11b895d165206440118f2b01ba224c0848423091e320c3ff4191846e190c31a820712a206442128b69119a24fc42f916109ef108c5984425840e190c0c88893112208dc3804327812643720c8c643046e081c46b85db046e190c10389510c6a263c19381910c4e2c7459a41918c6a04240c88643046e081c4a8898f064e3d9c59e886311ae32ac2a68ccf0126008c70d848f1616186437c43278c8608dc10389510c6a23ac47484db064e235c6558b3d0bb61cfc431852d08221124225893b0efd0c9e31a8643046e081c4748109111e224439f85db0a1e33fa0c8c643046e081c4a88635032223ac47484db04820c9c59e888f1122224c39f85db0822143c212424192a22b4c49b8caa8323190c11b88fb040e254431a819115a6217c6558893048106463218237040e064447d8aa715da13dc27d9123003e2b5a553c643046e23ec1038951128e0e2444987019c8609060c88643046e081c31f863921c22b5c3e8869901ce3b920c8c643046e081c31a824107ce1c044a8819109b6214447488ef19562cf4569832691df230c556485192a224b456984c115da3644208419192a2103c581837709e245844c78ad303211c063218237040e18d47b042418c8608dc60882070c6a09043808f608edb0014176910f1f951c068e181088483190c11b8c11040e2544084912321c2041c30c8f1504822d2c48586f92401090611b8643040e448c0848c11020e090430c8f1521fe438431a85b70b2607fc38086c30eda38c406180c1154d1db60ff8c1701860304839818f055d1c0608382370b26154432182070b6e448c87f81c90212304430c87f30c6a169428e870f0a9a305c5738a028c331fcc369813b0e01090608382370c6a024c1f888ef1d6e066c2a6805905961ae46404207821218d43b680230482041c1038619012623bc2a6851d18291866270802302121fbc368863f0e1e20e434187890b26154461c8929106e169433887990c31081e3b68241020e08dc08480230fde1b441f3820710a2046c45485ab0a1a3bba428c3e7020e008c0ca8087182e0de4872912917c60bfc72e873b0e72209479b424182121db401187ef0da208dc31c8635180e214467087cb0f7e090435c81050b6e164c4548551198616942d5813710721e0c4b94851980e1db401181090fde1b4431f86390c6a053c6618b551a0e3afc41c870f10a2420a683c14f0eda08dc08482b71882021c60b82491406130c0e48b8b0bb245da661c09307d6345c47b81950a16386c18e8d7c980f1db401181090fde18d460383fb0126153447b851d182a07fc6208241106d310608282b7032530563f786d1027616b2603c76d004604243f786d1046e2e8c12086b9020a164c2a88bbd027616aa5dec2b717ed090601187bf0f960424368863f0c7231b434491cb13be27f41204ba399c2008a52ec4bb13eb10444558d228edb042436882370c7e18e438786990d0a472c4b88a6313ea2e8c5de82b714ba138440091551252249c3b685710ade34048c04bbd9746042440086d10e1e1a6411b863f0c72190c09d8bbd18223eb46038d070b5530464ae8b20977b1b44670856f0b552e8e08486d10e1e1a6411b864311f629763a78be291f72574620474f8fde2caa383c3ef205d156e1af8371898212ec8a442378212190c11b80230d2e0dc42ad83f318da326a2dec0d92081156e1b8823700461a5c084863f0c72190c3e7855b01be05f403580650aae15fa2adc02307ee474a1b8c23700461a5c08486430c7e18e423b83710f9e308c36886c512c6472c2eb8a63149635bc4838e5720a2034c8ab898122f201a41838ba286e308dc32183710ab60fd464d455b8c8608dc1b884a516720422252c96314d90dc611b802323a2042211dc31d01020d7a11bc639046e08ec31f868713be27f48e586970e0e04245fc82410f8e20ec41b87450fde2974480423b8c7e18e411b868713be27f48e586970e0e04245fc823b0f8e090656087eb0ab61d9441c423b821208dc34391cb0c7e2fe45de823b0c72277c4fe897113ea0f7c34b87070c6a20dc3f587f3180a20ec3a48745120212841ca8a4302f209b48fe85bc847730447a98c11047608dc34391cb0d2e042431a8bbd048204b472388ee8483190c08482370d0e472c5de8c11023608ec31c8ee9137a276434d8697125e048412088370f9e23ec66683710e9e135c2524c11823608ec31c82370d0e472c34d8ee90d2e042432187e10fe61f945de892f0242049c4c0806b1db23d2c666825c925f04141f58ec6847708dc34391cb0d361a5c38381090c7e18e431a892f09aa08ec08d812b0276041460887e5177a024c1f58194982320dc3e787bb177a290a11dc97113ea0a6c14e823b039e30443f587e50a4a08fc2d34c11906e16ac3dd823e946f1fcc1de492f846e1a1c31c86970e0e) (ReplayFast.packedGroup 6 0x5e47a2801102f922be34186af02e209a40d1866517de31ec0be806310df149c2dc854b10b3142c37e483584ce09a46308e8e861711f44198ed5068a11f43e78c7110de23e44278563068e0ba44df8a0510f60c2c49184d717051ed65f7864b19f5126644a86690932157c2b08dae893319a42c885090a1a1f7424c85271e4a2d2c35f8bee893310cc01487031b3911be75f90cf21921cda236c7e30fd23012235c6f51549118e205840d129e23cc3da873d07c60144197446187ce02141bc8a97069a170a21ec8eb086f2ddc26d42e5950e1bec47b854f021a35e484788948523275c483865b0f8e2b0471388390ece12641b983ba835b1a6c389870f0c16042426881ad04ca099c2f280d501ba008c32d82910d8e19dc48189050e96107c0d98f81133a134c50282e50ed63472148c9df1626367c52f84051206247c47341ad8c160a4433c849b035a03a40648437013a2c9448f89b71206215c4ef41ad82f2028c0d643158d361c4c387860b0806101c18a84d109b2137421e82e50cf210dc0bc826902fa028c01c82f2886f03740748023013a196c4db89bd13be29942f18f2285cb1a6c389870f0c161b0c084863504ca099c2f280c701aa037406d81b31626008c4d189a70d8a19dc4e18a4d1046240c1728b19060222cc6068a5b06821ecc2b08419812a2b3218ac40708061a6c389870f0c16042420c826504ce179406a80dd019206cc58980231676268c4d386770cb62934481890516321d2c4578c05062a111401d804102f5106620c80c9014605e220cc69b0e1e19e4389860b0212091c4db89b9137a2ec44ef89d514ca17942f1863d04d2241c48180dd01b61e64473802306e624743e391ed083108e634d826901ba008c06480db04ca08e4203843708be1184231865b153e1c3c3058679013a26dc4dc89bd13be275453285e306e6241c48187c711ce106642c8a2e84731a6c13480dd0046099406480db04721014235846d203a106423788350f761f1c48189d5180a0dcc33f809d137a29944738859123e1c3a42cc0230fd21a6c6368839153e1d9c31a8095077246aa11cc69b10b208e42518903153e1c3c45b85e30c1624545228b1890b32d84592483593722fac12384190cfe240a172c2e51c660ba216dd1210bea2f6a14ac7c90fa20ba20fec41b003a2daa027c4df1a9e2ae44e2804f04660a6c14a86d90cea19b4132826717be06840fe8433068e039c17489e10f9215e2027c4df1a9e0b6c14d82950d86074c2ca8aeb04ca2f7c34186a10d2a1a7c2f485df08662aac3718951009d0b6e26f8d4f15720b6c71383bf077a31ac3ce883485b7137c5ef82311a9e2ae44eb82db1aa20c1419a86f1034221643e58d969aa30d0416c83b69a9f0c1c034834497bf01c40b8817285b70d1416d830517d5216623b84df046208bc0348ab91302275c81b83b70de20cd421088590bae16545ef829c8dcb0a6c14a81d30dc9348e4aa88e920fa2ac422988a70cb1341e15f84b7017114ce34d865b0a6638cc5608c1f82f205f408f812521990d6639c83e505de0d841ac851900a20432603c2610736067c1734bdf8c16185c5a382310dbe10cc36786e10baa18245968a65180e2bfc5ef847b2239305632c8abc980f05bc6ec88e697bf083c1068011007a1bc25a3c1a108da08320b7c6a302dd2c463e780e70d4609a4133839b1b32241c33f85f1212a2c4463e4aef8f9e3402556c82d1c962bfc6ab4aa7893e02a45924a3989c2453250ccbdf06c128260848bc2927f0ad48c4493b9af22f2203ec3f3183e24ec4c7835900fa0cc249dc3f3183e0d8246bc3e51a9e3c2a3ffce7b00151fe63f883eb14111e4e4b08d128ecb01f40f182288ec73b840ad81551e5d1cd63e7839a8d7b05845848ee08cf7199c809464381c2244231fc2670af619f41234639924e1da4492423784aa1f72103c6970f9e037c0bc8039168e15fc6118bc30bc2005430591f68323046c0bc81528213042410386bd0fde1b440c8863f0c72190c39a823700e201ac03289811472175c41b88390e861e4c3b287630b4a19ec49047358212081c35e87ef0da20644380c1210b5617060508178846f08dc08481910e02048409385c1157205f406b80d517c517060c88109040e1af43f786d10e6a1dfc2e0817c8eff1c3c33889268b83190c39a8a55032204243808121040e1af43f786d10c7e18e426e883710721c3c2bb85c10ce2222c490473583220424380812702421af436882370c7e18e42eb8915130228640be80d501b21a94387470182f6064235ec191046e0424321863512a21cd465586bd167a218c0bd8951025604b44a48ad315dd1af631a8643046e06440388da3081e2b5c0c881090c7e18e435e85d700ca01ac4c081210e011cd632188910c7e18e435e85d7046e064408487350efe390c61590e08eff190c11b8f2a8e6b224c03580651302048456b8701819205e235ec191046e190c35e80710e0222442ed90ff18563caa380c643046e35b4321823712a218d465581910d7a01c4084817b025604b45698e688d7b04243628643046e18d46d1840f0e1e1a2456b45c18e6a1d942d2866f047d0e965b787f8840f08dc321895d0046064408482071906037c1d242078c8608dc31a895d040e45845b78ac315ca1c041f642078efe04241038023032208dc32186350b82))) (q (ReplayFast.packedGroup 6 0xe6441b83630fc2170a69ac23111cd347609b8ab897472e8c21944cb820a34d20c2c1071a6a0fc468e81071caa34d41f88085030a0de454b9129069a132c25383d89a6b0b1472a4d1d9d6e3c7c4544cfb82121c4262ed19b02f10d5e1f2817d02f2018c08d8c5d06ad24361ef8beb034646721c4d0ff0bea4384891895115da2b4c2ed890d071133968cd817a981f17d48918c0e991704245e84c0fa242303a62ec3a10b85227656983e515da22740b28379017a02ec18f8ba50e7e3824208437f95da2eec1f0837f22912f7e3d391ac973f043c1f2825d097227d25c1cee9231e175a17bc95105ee22aa5b5d1231e2a43fc728895121c224347958b3496cf1f3c8b190011a012d8641c883b17f21fac3e38ac0964b2594514c2bd1c962fbc6ab4a2387ca28a20dec10d091a199c1f288d704ba05541bc8b8b07b206f418f834d0a3106f615e88c3021a123411481e5038227542068377063e436c0de8a2307ae2d9a58cc0d502f92c4e411816116a12bc62608f4a954f02a44dd4a6587ca130452e435987ca13ec246835915a628a67718a23821a09741aac3e51e960d5420a491984d22d3448c49e182122a7a3efc67523f913e615a81e509f219a411287df205527561f2835e92eb30a41e045f792ee17dc18d889f1b4917de15a810f12ee0c6c0f2889f0bb62f2c0dd85f70449247e3e78ce092332e7c48349039362078247cc10918512386137822291871234333876490df1204243841090af042438887130d0e1a4c6d98f9a90971f9c3f687368ffb25a422c47df837639423dcc9550ff91e3e3e78a588eb7223445d475994521f7a390caed181a0e2437f471f858e33922c2c9590f1d118658487268863257c48942dba2463c5416d43c192a243fc2fa90e109f63944569890d1819038655c8ab301c20e6a052c2fd1dc2122c7e6409b814a026c1cc43338cd23ed415a84fb06661ad46d28e5103ce40aa199c10f056a0ccc72881bb20d60a941124333856a13ec4bb81e520550bee0b082b50d6a434c6d28ef30362122c77042f7918644aa0c7c8eb15e100ce0648268804f1ab4353825104422fbc30486af0d06008c4578433109600cc27186e311e61fbc550818f0e42395442b83e7032e066c01388a8831f249c46f8d1910f20b4c0c787c711f22cf423d8c2714f621fc0d18c0508422faa110c4310eb221da0c7c30b21e900ce34186af0d5a2fbc3048251115e212c16986eb07821c8438f82f70066063c110875b1a6d088638f872117de1ab43418ad314461cfc1ca890506c623643dc82210b0a152a0c7c71f0e422fbc0c7833301250bde3e7803387ce00cc0ca833305de2b4c2304033886622a417d82f700662b4c5768591181a1ecc542433385a6018c01388f5066644ec4488b3c8783212c0118e5507820b743e7878d07ce066c03188f4909710cc01182c71c8a39543e78857078119360b884aba18620d2217c7e10fde3d042e5430b920e3a74749884b07be0f74236830a8783008c72a8a5905b90c2e3c0883284a31abc35684cd04a1071e0e382be84a31a9c1288d0f0d5e2fbc18582bd03ce0f045c582bf095602e21e0c42303ce0af4332842d044906f61f2841521ca1034243808903790c2e1e086ad0d5e2fbc341842f06160f948728aa1139e21ba185c3c104a201c40b086a71a1e2fbc30486ad0d5e1a0c0118b270a4e34842e68ca90f1a1f8437e8741061510be01185630cb610bc11a8e3301920f3c399442f87ca105487283ad085e108c1bd8c8b12321cfc18e8ef70eb90f4e3568bef0c121abc34180db07a60af411a864c88c71f3c1338399120a19fc55343d381b6008c30483d308c6193606d87cf04ce09a44828fa904da05f433f8e6c88c7199472581e722f6123424389651716071c64843d381b61f3c11a866503ce05f4031806700da3174478865b1f52464c41b43c180461ab435382511a1e1abc5f7868312d610cc0a78e55032e064c1f387cf182e210c1e084fb055e3abc15880c103e21644208850b15a6118a1e0c6090fde0e0e68c8905120e3a7441988df238a1e0c3c489bd18a617c404e4251915e1abc3568bef0d060f4c32688e10f9e09441c18905120e0f0446c884915422f1c48f818f0442152a1c1c6ad0706008a45bc18711ed0f0601186ad0f9e0e0c2858ad30b0a2fbc3568683178e288c45b873f078234d43dc43838f9e29644ac42518d5a22bc1e9868317de1abc32688e10f9e241448388d91092240c0a281970e4225d42c2850b15a6288c12883830e7d25d600486eb0b22030c48f85c31446114c197491f8eba2b4a481caa108662fbc60b88ad0336152c2c88721044220642b548e188660f9c54b83ad06f615ac2c888ad982e143445481948c9b008c219860909c61b8c3f788f310f2346449388dd10ae0f9c54b84151d460eb4217842306f622b43e388f90c9a30943208aaa8c9b193446948ad8046241c41988ad12e9215e3f784e30dc6249c46f8d1911e61f3c65b80cf120e47143c1878911c230142f8885717d609a422180e1053a04dc4c043d3915e024c1e948f389c61b8c3f7892887a722bc72a83eb1d461ab421986af0d06065408d88a9001a3c743e784b107ae0f4c45b84e30dc6033c4838e9d053a442c53948b78e421ab45f786831a6a0e22457c6af02e21ab45f786090d0609a463088af07be) (q (ReplayFast.packedGroup 6 0x1f3c28c82cd00f6025c09586d300462fe438786871f5205e40bd871101ae261407c803b0b4e0a7414b91fd09aa3cf2166c07b012e0b345f18431804610c428cc519106d156607c870e8a3304ac369802302f205ec71990a90e221c3c007806723e203e455c80a10b4d10c609586d300461f1c3dd84310a322b044ff8c4d02f242a48fe4519a076008a218c0230f761f1c09586d323e227fc0bc90a90e221c3c8fe80f90b4d0b3604a8b9e83f3008c45a913f206219bc64280f98c1a177c516409780f6025c07c8171059a10c4607869b1b4e1aec03181f91d0e019c3678ff083f319a40fc443180f603e4166809702e219a4011817d00c641740fcc48d114208a48b885270a5607e207cc66908622bdc37e8daf0a1603e47c34431886213267108c8e886319a479281c59da643ea04bc669038a303c6bd809715ee03ec6d741c5838a01ec74488231d0e3e645d941c5821e025c0dec8231afa303a04bcd7b0dfa142c7c3407b8046025c03d8659037a053c4b584311a9a2fdc3f783eb07ce1f3c17d81c503f6062c231868317de18241c144638e4e198c68741fb92d619640c98d050a12162c69d41c592d62fdc1f3814f0d5e31047668c170492280c0e284c91716103c0fd42fb81220cca0dec09700f6196401181bd05f60f4c1a5891f12be21d468280631b4d0d2e37989590e490bee0118d1112be247c4ac425d8d5e3f020dec023012e01ec0de82fb04ba0d64356895f10ea09345e5425d80f60974682846306961ab44af887488c701ec682850b0cb213ec6a6895915a636f4565425d87ca273c07d815506f209747a58b8b07b20d343bb85188697025c01183e500f619642a68463091222ac5c58a230eea20943d7834b021a056c18e8808869701ec32c854d0eea22ac1bb8489171623dc1f285190b260d2c5f783d90a5e3c4a231cd050a1219642a683e504760d840868c8104422fbc31688d285f701ec32c810f0d5e198c76641bd80f6025c17d837d03790f0629d8c0286fb0af44a580230cb235343f791ed0666018c0bd817d024e3d22199ca290cb234142848fdf062b405c78341bd80f60bec15e894b118606f217dca29057a196408786af1f7a3f7c0dd860717aa23248b6409da322273a03dc07b0fc2008c04e82fb1c8e0f0217dc09711f20bec04e85970bc90bee011809d012e1ed418a837c813b025c04e87b100ba04243fe409d80f61f84011809705f60f0404e81090666156466687128667042423b8071041e20e45fc87110e26476c30b9125210501ee199809708c6042403d87fd953e25d203dc7b5029e042404b82b7188224bc0318087182e01ec12488f909f646f44ee8da519491ed604b88f9078212d60848fa904da175425a47999e061c4a2eac06b1db112d6782871288c70ccc33485d50b2e13ec18a814f01220aec0c98e1b020233040f1891b081a088c25a81cb10d6017c60143158f32165c1e0869b0f9e036c488846308be0c523ccc597078219a404b87990d36036c6d386bb0e673ea40bc81271309165e33480970e661ed40a780910576064c70d81e30452122c5c585968f6b008c28287ef1cae3ae48e247338cd21ccc3ccc14f19851cce06d8023012e1fbc7d4817902fa049c4c288370022004c3df862984d209841c98689093e26ea2eac333012e008c2f2837d86fa0f042278e571dfa2fe4399444f856a19a404a848d14e23f34728876286fb179404b86d106fa113c614870f1cae177c50b8a1d0c92175435245e5856a0244082814f0325113e48f802286fb0ad43348023012a123449f87fd09790d660388bf9207638cc136817d1e922b02199c2fb06b2046c0ad8155029e0434005809d1c0a0f9422789cf06f9027604e833286b30bec1e0862913c202761e0869b0046025c1ac865b207638cc39991db153e3a1c60289bd0d960f7c2f285e304ca2dfc04e462985f60f04011809706661ec428a8017821211dc038821104da05ec0be8e3317f21ccc00b812113010bee04b88f905f5145625f8f4a85f7025c36886690a2a0bec0ad8155134a002c7438fed17c1145604b8be30a2a0254532451580461fbc41b850500461e0c3c486d10fde1d643cc8c6d0d121a546148a2d0c1e2482282c4cf00450bee01189690cd2025c17d82b5097e2e2c7708b5f03ce18a44c7850510890bee7c5809782c2025c32c8b09004a1bf428587b5005216cc71140258cb2172c2e6855f1732158429385290a5614545f785db0e7e002c4328024812f008c0b082fb19ea025c7238dcd086604246bf80c702fa018c5cc8f590b9637246ef8ef29aff008c2198e471afe036c0be8063173236467ac8e02812f33d417d8109012e05847f587e1004610bc54e85cc99eb33d437e850b1f0e3dcc0864cf582c236448cf8cf50b9936466c882fb85f6025a6cfce230df9365e04a8dc51b2e153a04bc43319523e8441185270a5214ac2af8b990ac21cfc28a881b0bb626944e78865012e1d726cec0c7112935fe35c8d7f112936460848a9f1afb043c52d88951a42369217dc4331b220bec0be8d7d004605840318b991eb2391c5a58e230b1a1bf46cbc5091f190bee6be8433018e036c17d88949b2310cc3f08499018e05f4011866900c62e642178fdb1de535f63348d7b15ee1bf428580291b5e16cc8f34d7b9f3212626b6cab923e1355e47c80769aa3) (ReplayFast.packedGroup 6 0x3e603d80d70046009407c83fd06fa0e0e7a78e1686fb035c03d86fb01f20b340128d8f153a328c6738d790a1a273c85b91c6866714a440e8d8e85f7024c57d41fb939e47940efc56116d901ee03d8683004a008c3f884e1066610cc0fd813b0dc60df45f786af0d5a18244798d191e7e04c470f8a37077e110c022876f1116293c52a89d1000626bc1b98ecb03bd07ee199843300460094270807b0d061fc41be8bef0d5e1ab430486ed1a3212641c1900b0f8e25ac5fb865903f622dc0ff41fb85f6126423b8025004607ec3288063171e2b02328c2fb093211dc4b581fb00c6305c04c8ab9033e08241328519839a398a24cc65901263dd40fd437d8666194421943338046009403d870309321c5c35786ad06fa14641994717893219467ee807a89330094381807b09320e445f74499804a1c0c011807b0fe2126472383911695126603d868309aa01ec17f810d09323e1c284850d0c873bcc6bc908e89ab042438943918ca2149c014407b80f610cc38b86e3004a04ec27680230fe20e4439084d51f5a3cfc272900b146e0efc8d18f85187202a433f81d3061243dc5d48a4f141a26d40018a0711ca09143e3864289ab1c841c8871709aa01ec219802501262bec28e8743020a1c7a3a1c0230dc604ec27687f11e7e3db451b83bf0b5e3e140e881cf1cde1dbc7e3471f8cb2024c57d82c50e3e064a390c7170722008c012807b08661b8c09d84ed0fe21c847d68f3f146e0efc7c28c39093e02a40e990f70f4e293c4e883728e4301ec08384d50cb2024c75b8afb0e3f016464043918e2e135432c807b08660094011805d058e02443938fe10e3e0fec0cd8199157e33cc1c8471f8cb20b1c3938ac918f11c5e26a865900f60094011896b17ee1c9c68785091a2e0fec41f45d18ba2078226ac02300f610cc6ab807b0866009401184d511f21a3e6da83fb0bbd17d63b383b88bbf024c33482bb091a23dc3b28e1b0655135603d843311f201720fcc5cb1be60b3a03dc0250e0601ec0fc812d06fa13547bb85de86fb00940968e050cb20df412e45df83f201ec012870300460ccc26a851912be21d45e58f931a09146609684e10fe241d40bd817900d6019406483bf17f220dc4c087670e861cda26ac0250e0601ec0fc812d0cb2008c3f88b5b1d9a3d546784333812a0cca0fcc07b0cb2009438180230fe22fcc58484610e4a0ae44af84d500e207e406d8fd7196e1f3c0b9908307363a540928f7a89ab0094381807b0cb2118415c802316121c944af80d7005214a40fc83fd1bba036c3e7839b05a63f2c046853f1b1907e6836889480f707e46148109004a04b403d41f98046009438181f90a32225426a80c705fe323c7bb8125023e05f4102907500da1efc55c90828a3301c46ce817c89ab00943818389912a043417fc15d00fe14ac5cc8c031f9d07e6011802501ae07e41fe82cd02120bfc06d8f77024a047c0be806b13021c4438986cd1c490bfe06b91ee859b00943348095091a429c47b835f1996478a0fcc0d701f3043444a40d781022a1a04bc429021901ee01284e10da2008c3f885ad0b5630a4387918301f1009604b865901ae01ec012854717dd0096012809701ae0b7403d818912b22b2a03dc025012e256403d80271d15035e04b80250cb201ec06b88af12b21c9489b86ee81af035c04b802512b2196403d86af1d061c940388b3f0ddd035e04b802505ba256403d80d705920254246899f1595035e04b895900f61abc1c48c4715950096011807b09c6009421986e30fde025c06b82cd03f224a443c8a9912be1c7c32c898f167a2c0c4318256859b025c356810707ce0b3454485b71796130445682ff21c9035e01280d70f9e2e8a0fcc0970cb2024c0fc40d7804a025c03d8107059a009c06b42d587ce041c75d40d787ce041c06b8087182e2a2473a90e4859b025c32c8a42804b008c03d82cd004a04ac37187ef1eee008c6e38d82804b025c32c80250d5a257c6f14025859a008c03d87cf004a1354063839b11e20b5416b8519191e165c3c1833d02e6466c5258ac111b6346448086a110b5165e3e784e307360b5c4788cb71daa1fa439b8ac1233605cc0338981045e1a3c06745198a56057c6198e130df9135603d8097004e2252012c02300f6138c16687cf012e19641c481711d3a0e6c1cc84d5004a32dc3a48519012a273c60d82c9013215842cb8727164e2fba2cbc6c31a12249c49485dd11b6237c44189d306e9146604b8d0510b216e2012c07b012e0e240b880230fc21f8c3f485b900c602544e78c1b02e6026401281230d8614644e98375080a08c414c8261033e251228cca2705c228ba26ac09700f6009c6ee43898cb210a43578c8f1bb90b3604b807b059a311c04b82cd004601ec32c854d0a3a44fa166d06d0e2d035e2198023032a046c0a28a8d115a34fa04bc07b012e10cc645802301ae025c219807b0cd201dc85889510bea448c16641f99926330a06bc07b012e10cc64581050cd202441608c930325025e03d80970212035c5e889e1190a303a06bc09700f6322c04b810900f6035c23b807114a106f60848c8481af035c04b810900f6321441181bd0d86363c2938da5153a43120deccfb012d035e04b810900f632140de409780f6025c89b807b012e07e406b8388859b2b4c21e872081af0b3403d80970046)))) (q (q (ReplayFast.packedGroup 6 0x347c16d802501c2347c21982dd97662f4a070c2a105a215842af80e105ba1424286850b0bb6002c39f86f51136173402a863285bb0a8416885611796152c34184d513490a8615080e181c20b4416e86351a3e321416dc02505b62f2c3418b4285bb008c21982dd061e06f40e242dd8a8a0b6e284850d1de635e42e642d18ac2157c5c340e1804610cc5be85910a121434779830f1eba2ada03dc07b01c2031c08680810a5632c407782cd9b76385a077c52b0866363c2e486fb19d6057a070c07b183a01ec16680ef0ac213a44e780e1047103be5be86f5165e03ba166c07b035a0a865be86f50bb60a46284859080f710cc03d810d010214ac1458cb1059e3d34214428b82be1c0c0ae407b804a01ec101855f0ac213a40d685b30b76273c2fd85490cd6143428582158c4a002c39f832500c1080e21985930b221424286850b0dfa1c0c32140e1804a149c29e8169179501ee03d80e1035a080c27440e188662df42c885930a12143435f8ef3233e25ec55b407b821e01ec10a8e170a163d3c2c88da50ac2038210ac07b021e08542b084e9035a273c1458239804a363c2fd86f50cd508560878b7d03f71bd48fc40efa32e176a03dc07b0866008c18780ef047210cc011807b061e043c10a802503f615844e7828b0bf634e46c7428b8a4e14f48fa4215835a085211cc433004601ec18784e9042b043c07781fb8b26296c35c407b821e01ec37d833306fa157c2b0873f139e142c041cd3723e901ee011808300f60424087802503f6080c38986830b2625bc5e585610b6616ec41385090a1a150c3bb866b00161894030420382121c4c38886830d863dbc6c741fb80f6043c08487130d0610a45ee8c8083e31bdc6c741ad8abe15844e78acc8107020c077c6fd05de142c1f28f4f21ca3694070c9cf1a6d020e0b0851480f7347c2748095021e10a42a788f70a9a002c2848d790a5209247798c4916f9013e83a8022805301ac0328e3e804b01ec041865912b2009487f81f0804b01ec014808321c6013c01289591226137c219813b00461fcc3e78cb7077a0da41b3836501de25b480580e12105013e03d808312b200a4083804f0d5a3a2a027c0250052020c03d89591226137c219813b05ba0b1c871865900461fcc1de83bf01de11dc80581fb0262387c0d68d6500de0ce45bc804e83f710cc36186d90dbe1c943418835013e26cc575800f04ca0a2c10441ad80f600a404190e312b2244c01282dd058e10cc7d68f3f0466074c10181ad0dd6176c2ee8971142219120d6c083005201ec16e82c712b2244c012802321c610cc79f81d3039a04ec70f84df02621fcc077900b077a1964392868317de20d455289b30a3a00642d788f50f5246dc4ec91c481df00a4041807b12b2024c51d8aca810700a421980831916020c0848023004a00a4219807b01de06b454f90ff2246394478a81fb1bfe40ec77e8711170a2ed46028ed683f701ec870881b12a2009417b8326835b03bc04181090e2601ec57340ef8046009401484330fe601ec5de80ef1c8e2daa077c0290106042401283f117c6008c21991db0e221c4c3658693141644bc5fc90828107008c012802908661fcc02e808301de04ec26f86d3106e0ef41c791050b5a156438840ef80520174012868f0045020e01480910cd20174011802508661fcc08282c103262afc1fd85df11ee020c41b402980f600a407781ad19160b74164807b0046009401480ef035a322c4ac86590fe61abc39286eb0bb638ec87f8e47021e2f2a0d6c0ef005244dc0d641f18d5a38e20d6c02501de137c014812d00461fcc0f881ad17c607ec675838f077907ee0128bd7004507c603d8959232906b6011802501de137c01487f3025a10c4675817b077a003c04f81fa81df07c40d680ef004a00a4780807b16d507c60d680ef0046009401487f31c8d077e15a8fcd203608a20d6c02900f60094011865912b20b741a58d1314522fbc35386ad11220d644cf8b3d091221dc1d7884681df06b403d80ef05a227844a890ff2246394478a85db11222cd44758d0703e21042077cbe3035a00940148b39035a00940148c83004a00a4616806b01de027c012812d00461fcc5ce8bf9106e1f1c5198767077503be08480ef13261e620d6c66900f6077c0d6895121fe448c7288f150bb6224421e8b34835b06b40128029190600a4012812d00463a1c36286cb0d360354064817b153e019c5168ab90bc60a420d6c023004a00a409687f3042a136426981ad08fe105c11c421582f605e400780c903f730d40bd41df80f603e64bb80d7890a13e2014c0d7005201ec32c895905ba1bbc3928bef0d5e149c55282c9042a402206bc0f90d06135407c8029004a01ec06b90451b4a34842938dab0a160c4c37a8b7c81f300a4012889501af031c675402980f61bec014865905ba0d2c5f788911a42149c31982a11eb100a603d82db005203e406b8023004a0e446d280db0a6500a607c868309aa0bfc086866900f600a417281df134903e606b807b05b6009407c81fb021211dc0388857041e47640bd87110082185c4d681e083f701ec16d80f90f9e035c011802505fe22540638c8f15de1a6c8ba40f980f60b6c1c4889513c2043a06bc07b05b6009401180d7072203e46d281fb07fa278416641fb80f61bec06b810d03f62e641bece8516f9) (q (ReplayFast.packedGroup 6 0xb541cf886b00be319438842d587c22eec1948cb484f3009413c86370e2109e6011807b022a001c087823fa1720092050c007020e043c03d9137000e041c063807b190601260868081063a0f940ad8c1907ca2e2c79083d8800f008c01280070fc23d0c0248023000e028411f861900f501260508048847f024c75b83d711520bb425840a1800e1f8401180251e86001c01180a10fc20c9401240a18046001c3f0807b004a0b5456986d105b609e467084e3014218dc31e8c4d0e02460c3cd823e85ab0f9417790e5075a273c5db427984f20b547438d1f01c10b5603d800704f202541f286c30da22b4c177828b06b610541eb8ee084f3025426084bb082221bc5d289d481c30254014c9770972120449f40078052038403d86d3000e1c447b8802481c300a403d8023004a01243c68b9d004a008c01480490f1a01ec1f3814f071206545dd8379182d012603d809307e23adc0a181ff0a1a0bb4733402980f6008c0128029025601243c680a10c6e18f441c883b05aa38cc234404980520df403d802902562ecc0118025014201243f983270b5a313441b87810f0e0eba050cbd100f5012604a80291766001c03d8023004a18d405088b10a96142c14f80490fde138c49440a18052009431b863d0046025403d8839099e20ec16a829f0e82012644e8b50805301ec011802500521e345ce802905ca1c4417280e1004a11e4011878d00f618dc31e8e35107240ec41d82d50e9a1d2c45d80a10682294c220804904f10b9601280230f1a20e4012847900461e3403d87e50fd60b94389883b11821d2c47e875885cb01ec01187eb0d8a1b2c368802508f21e3431e83df12e2045452780a11075038601280230f1a20e4388807b004600943c686370c7a0384090812710760b547198be321722de40368b1885ab008c03d87eb0fca47c43ac91db14150386012863d0c6e01ec01187e50e1e169c33785c1047d02863a6874b11762234220834080530bdc070807b025a008c3f98109004a11ec614802905b61b2c3628713173a20dc3c0878700860d2c52983df0bd22b12014c07b00461fcc17f86c505aa20dc03d879b025a320c0bd80a1005107ae0f5802281c30bdc03d82e507ca13ec77182f701c2273c005829f05da0c6c7a542f780f6008c01282f70fe60c9619387810f0e0c9441b8391075f01ec01285990f361c3c3888ac10eb21a1c3ec43918046009403d87f3064a0c9c3c0812d0b561b2c362834b07be18f438986950d262f8a1a5c9f70a4a00fc0bd4325804601ec3f982d506961b14192434b85fe008a021c4d900860ef43ce8972864f01ec5ce802285ef0f9404a829f1e9605540ad800b0a1a0bb401a905b1e3a06da14fc3e50515001e03d80250a3a001c14f82f7064e1b4c5e9807b0da60094011878d173a02442a8807b07ce065408d85a6864f0094011829f0f1a01ec5ce829f004a001c17b80230f1a01ec1f3814f032a305c1c480c317750bde17b8023004a01ec003829f0f1a2e74193810900e230a41d78fab00f6008c012878d173a13ec1d7839106962c04435873d22890e4627d802500460f1402f877d065e14ec22b84550c4e39a4159894f06020304474856a864f009414f80230f1a001c03d8389064e0e441dd8059017a002c4d2850d0ad61cf48064327879a0c9c71483da879b017c3be832f0a76103c0f284490bb2194c31382ad056a0f3405e89a51c610f365dd82b306f2094a1a5c5510a3a01ec316862716021ecc1a5894e87770f8c1d7c3791c510e461e2805f0efa0cbc29d840f081607943138ee1056603041294389899e13ea193c0c302aa170a14fc00700f60a7c04983f11d6e016405e800b05da399214fc0070aa2147403d802303d60f9414f837d000e0c9c4e7815509e90df6645807a864f0f941458f4b00b202f400582ed06370f341ad429f800e154428e807b012a0a7c1f88eb702d6046c36985a6853f0bdc28e80070aa20b5404a807b064e416c25d84c105de0bb42088f4b1d5a0c6c02c829e864f001c28e855105aa0bdc1f2809500f60d2c27d83271c563b8c78e82eb06a90d2e01186d10fde1692193c977090217da17bc0070aa2147403d8bb30256169a16ac02300f607ae3f9812d0b51001e003810903ae164a003c007012201ec01185910a1a14f4195861905a9001e2c885090a1a38bc01281eb00461e3403d8b9d00f607ac2c9868318da164429f853d2352001a14fc7790a75089e6d286b52309001e0aa83790012001c435829f0efa14ec19785d90c5e102c224822683d707ac28e85910b261424286853f1c5e1a0c03d82f71d6e40c40a142f78d0601ec38786d30d8a0bda16ec3e506f2306419340e1804a038416e8154864f0f947864325825a170418942f7804601ec04c82f7023605543f9832485ef0264011807b05ee038409683258b520c4e0118025107220dc3c087870f2d0bfe3f9812d0b5903861f280e106fd0bde3f98b6507ca0de489442e58da20b6e5e9802483d701ec36881ea85170bac62540e185d6439203dc023004a01ec3c680e1021a03ec29582e500fe36fc58b852b05160b6a172c0e1018e01ec11a843285b700942e285c90d861bd460d85db17a6300a145c52b08660a2c2e48c630b0e15240128bd313490386012802300f61e346a380e08543008c012878d162d038615082d101c2) (ReplayFast.packedGroup 6 0x9464286370c7a2d643448a0b1d7e43248678ac080f713a403d8823022213240fd4111a18a363c2938da480f713a40278c850c6a2d6434182f70b25013e02780070046009403d8433022205a45e986cb0d8a2e14857416980f610cc01181110fe6001c0498105188207fc2868e15106d044603d80930866013c0038023004a0fac0a78bf7032a031c08080f51c362f4c100831d04f21b446a88b8b07c21f3c40c8ad316962b347db866a80f7001c03d80db03d6320c027807b03d607c40b481090df6072c6f881110b6a363a0e5c00701b63fdc37d8ca3059e072c70b41f1821200945e98b8519721b3418041eb800e01ec06d804f04a605a403d816103d604460278007004a157c2b08df10b0e06b408889cf19aa34dc335802d0a5217e485141eb80f6013c084802506fa05842e582cf0dfa072e54f8a3c82d3001c03d80db0396320c0e5800700f6036c0f581f1054605f470b80630a1605a20f8c1eb009e042410185931b92149c0f841cb800e01ec06d804f0396094e16d86cb0d8a369c03580651d223ea455a421584a63ac20e5c02503961b0c7798c870a1205a60b4854e8397072c0f5c561035a273c0b441cb82c2056c7d04169809e00940e58bcb1a6e05a20adc2030b9501ee03d80c7191e056c64180810a5605740f5415b80f6323c027802502b6085416d8c770d8613ec13581ed07222b5a135c2b304d60ac213cc0810a5e0ca210ac15b010214ac0f5ccb119920b3a03dc023009e009403d8279070607ac16d86c30d961b1410a86d10fe60ccc2c983010bba19ac3128623073e15ac54282491aee0aca1cfc7af0f6635dc4a743018046001c8578024842b013c16d86c304f2164c012804f00f623e427d838303d60c041c8839f0cd6189410a439f804a04242ee839e860313ec03d804f0212008c0128819064a1ecc3118c0d0cd61774180839f97a61b2c36289df14361a943894391896a001a1c1c07b00c630b44e7824900c6013c03d8109004a23e427d815508f6083c0e682b306fb1b0c5e9434b8f6e0f8a199c0231c8e001a194c31d02b60ec20f5c1eb0a12013c13c8c81064f002471841eb809e09e40f5854a84f304240eb41eb8a3a01ec13c853703d509e603d804f0b1e23e427d82790df218bc3168325042b15ac5428214864b20643d9894e84f309e413f83250eea14ec004856a864b13ec580427f863a0c7c29d42798e7a20643db853b063a056c435421584920aca03dc07b042a02344e785431af215847ac91de842b020c0e5c04f004a1424286850b0a7a3bcc3358d7917e2171c10a407b835a01ec0468d7923f501ee881854e809f013c15d807b04f2040470d8d1f03c602543b28223090e3f6c0e54279809e0254195850d04f216dc69b8dc884f3143472f802480f7013c04a810512560caa027c07b04f2031c6418279012a013c2c58324809f13a40038279009e09fc70e802300f60ff404a83830df60ccc6518d79005a3f2a13fc095056a323c0f18d1f04fe088a13cc07b000e09e4780807b004609e43f9804f000e0ff41948d1f064d0ca601180070902391c56b4327812a0ad45388f1500f60094011893f0eca0d7c11584ad097a0cc40dd83011ca22cd213cc04f00f6025427482790b260a8c70b850b064b34dc64b8dc88637335c2148fca8547001c06d8f9f02f109e637d84e904f2164c70b8fd51b4909e66c785cb0a4e35e46d28f34809f01ec01180070fe2391c0278c2909d20a8c063831b1eee05f408d8039023e26147ac8279001a1c445a58df3105d0c6e0278c290546347c17b404f804601ec3f880071c8e025431a804f09d20a8c17b8f7702363d6413c8c65169637ca17bc429191d013e03d8025009e22c451c42a3804601ec3f880071c8e13a41518f7702363642151c4e9004601ec3f880071c8e028635c859280f7025419282f70142089c063807b0636001a113c4fb191e078c0ad8af881430c9403d80070046009405082a30f021e1c11387110e262ed4365869507be045475c8c04844f0c9415182f709f6025468f82270d860b940eb82d4864b0fac6da42f780f630a401187ef0da2025401286370c7a14143c087871162319428e85a50f4a2482151c025004602843c3807b000e18d431b863d05460bdc06d831b9b4e3ea4399801100260e4c1cd879d0c510bde27d8023000e025411386c30d8a0b941ef82d5022a29a441b42a38142009431b80230f0e1e0403d80070da21fbc5aa82a3106e1efc60290b88547008c3f78635000e025415a8a711716391c25e82d523110286011883900f6008c00387ef01420a8c36185a31eee13ec04a81d705aa347c172c2b514e21d8a16ac86f0496084c83542a38e22028603d8023000e009431b863d01421b141ef90c90229028601286370c6a01ec01187ef0fd61f94003822721920282148c0130735089e04a82b514e2089c0aa815b00162f840db82a316aa41aa113c2b509f6089c7708fe71ca101ee04a84e902c201ec13c86fd0a16152464b852b147a2a7c64742799a3e365a11fcf4f0df9043e7d08023085e45bc77940a1980a08fa03dcfa102c2080c2e582911de5001e03d8007020e043c89b807b000e031c08380a1190608d401280a100461e3441c8007020e031c03d82790b4605e213cc07b00461fbc3f08025000e02843c68389021a056c03f82790e82))) (q (ReplayFast.packedGroup 6 0x164c2af8aa10e4e0b0c0388a89068a1bf439f8303186214a40af8bdd152104460038de90a99040600386af0b2615841688aa10a9a2a245e586fd1bfa173202ac10102ba01540638105191e020463d80071a1214ac55085090a9501560ae86c300aa040401180070d5e044426f81d70fe604ec7d683bd045a06fc0b48093058a39dc141842d0392359c7ed41d7800e10cc38186ee83971bac5d7415d820205740638105191e020463d852b0396363c38182cc83970204295815f19620b3a0aec007154205720b4c7f317b2320a0aec0550202044401184df02ba04ec3f983bd037e001c35787270e4a0b14381816912a906fe00381bf01260fc41628abe837f040402a8c83013e3a7c136898c837305a40c0c9551c1505a601180250baa09b47d490c91ada391a0aec007062104460038aa1000e132c357810f020204ac5b88bcb19021424193410f800e3772080c0070d5e344415c80f50e32343c2848101000e118a085c0071541040664780810a9d03d600382b90d5e374a077c007004a008c3798d0f12ca1aca041caa108c101ee37585f280ab025400386650d5e0b0c3938c790a9e189c6c54035800e199412e4007804a015404186d317a6015404186d30046001c01a80250f1a2d54077807b01ea3bf441c8b97022a42e207ac091020a0b040c98145115206dc7d240ef8106008c0038035004a1e3477e89ed2076395c39b408380aa008c0038035004a1e342198083021211f403888c101de2e5c3898efd18b22a8a077c025004600d43c68083021211f402a800711822f4c5cb871310761b242f487cf1689020e21980550046001c01a80250f1a11e45cb8efd107220ec3f087bf01de020c0b88169147e1da445f863d220a02868d083de8107001c3e780a1010643ea077c023004a001c01a878d10723bf402a884b19d63a7c21d8c3c814314340858e148107149c2958c8f1c0501560508433010600d4012805508fa042401180070f1a0b6c36288bf1dfa20e44f68b850b610286003803500aa3fa4041c035004a008c3c68083173a00d402a810903ae02840a78c4100c63bac60b40a18106015416d86c50d9600d401281090046001c7b48713155617a45a2408380aa020c0128023006a2d0c23e8109000e1e3416d866d1dfa37fc41c8aab117e17a42d84083806a01542198023000e1004126816100aa00d421980710046001c012878d0212075c23e82a10b26157c2b0911f095d01560118007006a00943c680a100aa3bf441c8e270fe610cc06d8c1e80ab00d401180a1004a1e345ce8023004a00d43c680a120ea1bec02a8c8f0a56057403f8dbf059d01560118007006a00943c680551af2143470a883a80ab008c01280350f1a028483a86fb01062f2402a40a1804a00d401180070f1a02841c480ef1dfa40ec4f687371cae024415d814f0326040407a8e1b1982078c206840f123612440df40ef8142001c01a80250bca3da435c810f1f7e01540778226821f02840db81b9037629047708e5101df008c01a8e350049028601280350046001c3c684330142369c031883909d2043a050c161006a434c0418fbf00aa323c0f18e210a5601841ea8c0321a1020e0118007006a00945348a5880ab0ad40128fbf17aa347c8b6804f9636108c2484035809e00d402a807b8866008c3f9813b000e1b4c26f807b106e0ef41b3838f0b564414189407b8866008c3f9813b000e1b4c0828d8280ab013c01a84330da60b6c01a804f08661b4c388803507d6357c1608433012618d402a807b07d6357c04980f51c36060418e808310321062041cf9707c101ee6af91eb03290156012863d0c6e001c0118ce1099e31b43e587bf0f021a246094035809e001c01280350252015436981eb1eee2e5c388870f0c7a2d143398fac80ab00d4027807b208a013c3818055014215844e780ef01061522077c561139e06b4285853d1c2e08e202ac04f0e06001c0118e470fc20444027870300aa1c0c0fd8d8f0a4e47e203dc04f006a04a4381800709d23ddc03d81cb01431ae405080c7191e03bc7118e168397001c0118025172e42a43898693215d01ee02780350252001c7bb84e90c6a01ec17b80a080f7009431e8637000e008c85490ae806b013c01a807b0da60b6a03dc04f004a00d40848c8500f605c45e986cf0d923a4486083de80f7208c03d81118ac206b44e782390a7a020e041852b191d01ee411811103f6015606380ef191d00d6027807b226e013c03d81eb03961b4c0128b970e221c3c31a863d168a19bc0c680a100aa00d43f08c4c80ab02540278025017a2a140b2825300aa07a456b8481113e116a0f4c73d0dfe176c1928a2b0902229a01ac0a10c6a013c01280350dfe189c76040358d72025410180350a1a142c75681e9190100d61018095006a1cec64a856b0a962bb41bf862d04020d244a7894d12121d7201ac203012a07c41018095006a152a129c4c315d900d604a8ead0c5a06dc01a832505e22bb2101c6b9004a176c28481bb0c0e21a44368aed04022e9418f88a7064a1cfa100c34b160107a618e81e900c107c639f852d0a9507ae3698007004600945cb871123b618f41ef90c9022a391a0e5c12b0046001c0128c8519c205a431b863d0f9e2d645a2867317e901ee027807b02e205a40c8882309d202542e586f51a3e17ca0b4c023000e) (q (ReplayFast.packedGroup 6 0x46c5208179001a03241e78f490e6e1e1c5b040fb80920a7c5a840ed806a001c02486f309f600cc0128665057a1c9c3418bef07a6079c15681c7056202e40638a41081a103c128849105d9012607680350092043c01986e300461fbc01284e308f604c453d8df501f605743df8ac102b601a40378ab882b70094011878d006a00cc0988473141e347453940fb804a00d408780ed01f6024c1f5815b032a386c18e835f183244320adc03500660124371810f09c60094098847b01f6046c4548ae11eda0a7400682310b2a073c0018641130e01cc6b240ed81f6001c07686ad020e0f9c2db8a89179622a44568195152e39d4049410f81f600cc02486e3000e03b435680230fde009401a8091058e138c5f68d5f07d61e3423c815d0f961efc2db813114f624a44548ac110fe064c70d8037063246e455c40fb8196012600380ed0d5a01244b5810d02161c9c68786b30316001c3938fdb1a1d01260118025006600d407d80491b4e01ac0328fa9130211ba024c0ed01f6001c356810f046a0f9402484c109762f2c5c584110a1a05f45d28a4100c60f641d0835a821f03b4011802501f600d401980070d5a1fbc0638bcb0a1a29041368e35219e20e47a483e509821e1c5608b8b1e961e5441287771c5a0de41d08cc681f703b400386ad0cca3ef47ef80fb0bb2001c3568033006a1acc2c68e1d1f6602dc39e89a5078103ee00386ad0cca0af43938fdf145203bc07d908481db03b4088810e82af305c6ae4111806a00cc37187cf00461fbc01284e311e632dc43e878706161a84613410f81b603b43e7803300461fbc012810d01d60faa076c03300461fbc0128035000e036c08383e71d46043437184e308f63af4494892710fe237446d800f0c421e1c3e38e9702ba18d4521400f804a315c46e88df006a00cc08686e30262003c6b2864107be3d8c4c881a108420064076400f806a00cc0868131020e018c00781951366046c81e410d800e25ac5fb40db8196036a082c87b2179036e06d80350066008c3f7802504da2fe486791b501eb2b047a4882081b7001c0128b250045032e01a817118f600ca04bc781172901563e783991202213c0b3404d846208bc7534033886600d402a804d012e38740658a8f000e00cc0658d090a121ba45f789a50ac21632065c007006634242848fba812f013401980071a122a84086852b19e101360038dcb0067001c5508035086600cc0b88007009a1a0c5f786ad0c12149c326854d00c626940b9811b0b8d01360268025004601543c68033086600d400387270e4a0b244aa80970eaa1f3c41987e101b615844d285b8812f00cc01a8433009a001c392895502e2008c012805518c21c9c164878d012e10043e78399073620cc1b182d70fc2032c09487ed02e6019c58640cb838a14ac10d9090812f3524088404d804a008c02a878d006a10cc0198171000e1c0c04b8bef0d5a009c2938597021a1624026854c812f00cc2198703006a001c39382c9012e03d42b08587134a032c2a540f59b3e036e00385cb183616e204bc5931512157c37e873f0a52071202ac0071542001c0d680550dd234245f78dde80ab01540d68007012e2fbc2c58527234e2c9a04bc055086600d404b8033000e1c9c39282c9012a036c266895481b700cc21980070e0608fc2dc4055806610cc01a8007021e1a0c5f786ad0c12149c3268c788067001c5508007006601545f785890a4e3d6460d854c813f1f84419405580aa10cc0038bf300e22c2401980c7006a027c70e8a8f0a9a05cc08d81f9019716cc2dc409f800e2c24088810d00a647fc02640558066001c0d6805517de162c29391a71eb101560038b09035a00cc8ea81f88067001c5848023086600d401280550f1a11e404f8bef0d4e1ab4293854d00c60d1c169825107fe2e3c6c9803301963e4407a810501b61f3c5544105800e24cc12840f58abe205c2e240cb800e2c2401a82bd202e26940ab8fc28067009401180550f1a00d42198007013e1ab423c8bef0a4e1534031834705a6094488c8d93171e1824341896518b63fec3a687cf0ac635640198bc4813f009401180550f1a001c5848433006a2fcc3928071013e255406580db08021f3c0b9883302361f841d940cb804a008c02a878d086611e40038bf300e2027c1a382d3022239ac7c88ca907fe25bc499409f80aa10cc0038bf300e22c243928023006a00944b28a89013e036c0b9811b02b6157c39f85290a9a17343b98e0324062f7204fca89000e2c240888e6b1c0625bc5ee8ce30e7e07bc6ed4055800e06b40878bef1eb2055c6bc89cf11ed00d601a809f020a06340654035813e04140638055046a00d2065c0071542027c647852b000e032c6788d088197001c04f86af04f61c9a04fc0cb004a0154011878d099e027c00386af0395032e04f80070d5e198c684409f813e001c07a8aa1000e1abc39380cb0589057601180250f1a1fbc41941018a86064a065c12b00aa001c35787271c0a0b0a04fc0550866001c357810b0e4e0b0c03882b90e4a008c012878d08f20404187812912aa0d1c0b991190032027c0658f82813f001c357810b0e4e10cc08082b90252008c02a82c300e200940b9878d08f20d1c00c8d4f09be04444c68f91013e0ef43f08e6b1b121732080c02300aa10cc0808401004a11e43c680070d5e) (ReplayFast.packedGroup 6 0x6062bc800682e315ec003416d8afa001a0b4c583000d0576351800682b72a0c00341118afe001a086c8b9000d042e28d8006820f1f3400341018dae19fc49340fb85d6121c1b0402796de009a07ac3f31e962eec243837911ad03be76e886e81db12fc5c540e98342425417389c1136d036e2418ad681af10741cd40d581ae2b5a064c0c9000d032e574906e8193037464140bd800e15c42b98c5a81132c2415e8805011211d204fc95b15b501ee5dd83e10702452202fc4c3171501262618ee0808b2c240b082ae80870af4556403592ba2efa019cc89000d009e1ed85c317160bc4520402587ca0bac17680251716290478d4025974a2e2c1f282ef05da29047a583d915a61bf41bc837b104a002c3ba81ed06460d4c030402392c236da00cc29f001e0f945b782ef176e0eb2007cb8b07ca3d2c771835514820bb44bb836108920d6a003c0330046009c3f98007004a010c00780190f1a11e401a86ad12aa07741e8813b09be25b451b804522c637d41b38e8d00de327a022c007001e00d44aa80430d5a017a01ac025003211e4011878d001e009c01987f3000e011401a8bef0c12012409d84df017a25b41df883322320c243e38c05047a294c1ef85e30eb501260038045006a2fbc3048025003211e4011878d004e00cc3f9883322321f1c0248d4f00f6018c5c78d931ab21cdc481820880f7001c021896b008a00d45f7864b020e3d92024c0070086011401a86a704162fbc325809106290116012802300321e3401380330fe632da01ac025004600643c6800f0086009c01987f3020e011409d84df077a02f41df883322320c243e38737180a276402480350dbe08f432083de806b00cc013813b006a387c09883728093010c048807a808b003c02180070de625ac39385b700922f2a00cc00f0032010c049809e803300640118035004e02f401987f30276009426f83bd0086024c02287cf196e468c1b38df51d261e04602810b0a9a147428b83df0dbe16ba05ec035004e00cc11986d91f5901ee0078043000e1994163807b0e4d011601380230066006409d87f309be00d41df8303004a010c049800707e20114163835f18323aca00cc0430126003c003896b178e00645f7871d0a8e3d9200cc043000e25ac00786f31ba5003e0138023004a00cc3f9803509c2003c00c80bd0dc604ec7b681311c3e28dc61c8a7b0f4e38448d788e4817b001c00c86ad001e010c013802312d604340ee83fb020e2f2c07785b70e4e01260ff810080330094007847900461e3401384e1008600cc3f98035000e259441991190f8e01243418bef0d4e182410586e3027623cc7b6829b09ce18840d58c75020a006407484208093008c0138025001e1e3401987f309c211e401a88330f8e44644b28043000e07741e8838702763db461386411d2d003e01384e10046009401987f3006a003c0248df5017a1b8c09d8f6d09ca30e453d91a31146239205ec007001e1ab4021896b017a374a05fc20d0a32098205ec0bd018e00d40138023004a1384003804900661fcc3618d0f18721774889867121e102f6021800f000e25ac35680930fa90126003800f0d5a01240218093004e1384011802500661fcc01a810707e23adc022810d0b26046c16386e30aa202f475e816d006e3cfc70f81311eda28dc1df85af1f0a30e453d81d115be2bac3d38ec512e630fc42980be8093010c0498007004a117423d8665058e2c1439381cd0d86401c0138f3f0065011604981071ebd003e021802709c2008c01280330fe600d40038965001e1a0c3538d1904161b8c09d88f31e7e29ec1df887f008a0c5c24e89c90f8e281a007c0270046009427080350086024c4b2804900661fcc00381dd07a20e1c09d811111e63cfc7b68ebd09ce04c461c8a7b077e0fc443f81cf18aa2bac46d8ec5001e2b7c31080bf85c61082024c043000e009422e847b0cca0b1c1e8872d160a18ac5f740438092001c02180cb0de603ea024c0350066009c0968023004a1fcc6168c83173a46d45fc80d501921e047408ac105fe16a44ff87de8087009c0118025236600cc0138cd9006a00940118033004e04b427080db000e1ab438187f31796164c7ef8551190641d406a80c90f021e1c1df85a90b5609b441b8ec50c26010a013c049000e009c4aa8bc701da02fc0c486ad159502fe00380270d5a01244aa8e8a813f001c4aa86ad154238ec2a7405f820e3a2a013c0250046017c3c7809f00be009423c80ed0092001c08380270b6e2a244548ad301da0f9c083802500461e340ca8063182e0d141bc8eb480bf03b4024803301260fac05f87cf01ea207c569850b1a6e152429d805f02960d6c0ca82d3204103d605f87cf01da0fac07a80c71c36052c18e85c3021f0d8c1cc40f581da0fac049809f000e065401385b7115102fe07680070309027e012802301da04341f583e70f1a11e43e7809f004a008c076810d07d61e341f3804909f6053c00386f312d60ac415780bf0326031c70d839900b60d8c43540bf829e018c60b8345017e0c0c43540ed8196001c02486f3006603b407a83d3037103d600380490de603d407dc6ad030103d601280ed004600d4019826d17f203ec8da88390f0203d207dc023006600d4076835907ca012427d87e10fd6043c89989cf01f5043e0118033004a00d40768bf904da))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc1f4883901ba307c71341af808e06bc1f4878d01ba086c0368067052a47c441c42959f4e2ae20d7c0470f1a20e4023827508f21e340d7876b0ed20d0406e804704ea02e423c878d02fa01b403381af0e6222fc45d86370c7a107442e8a4b149227c44e18507052a10020d7c78d1e860fa451f818d107502e613a804701ba255405c81af190608d410a41afa08a02e613a8955008e10c489b86f309f606bc33282bd0f722bfc0f382ad1a0e02e48b5840d092110c6023827512aa0374377817d00c629e420cce5920f909d602380dd04ea10640e2870f0e261b1c366863d06fa0f7a20cc04704ea037464191b303060fe474c4275808e09d40e280dd169e05f213ac04704ea20b420c804300e2369c6db4419a26e1062215c87b05e622fa20cc275102a41ba1e2c639158109d602380dd012e06bc71a866501ba3f2457f8b331cb106be06e8234812f1e3452c817d107206e40c6806d0fd23174560404781ba025c1e280470197320c1e34047878a03746418097078a032c20c83f3038a2d0c4bd80dd166609546bc8275101a21c4403804705de396c18d81af1dbe21ba20cc1c501ba1c3c7bb817d0d8e1b3408f841884eb0f14065897b012e09546bc80dd038a2ccc66a852b0016210404c82750e1e3ddc0be86c70d9a10660928e6d04d1032e04b83c501ba106464180ca88330f1406e80970e06010c23d8c83161241bc43887410fc220b456d84e102f205f48ec85d5023e049463f89b9149230dc4e289eb08321a0c0ee81fb0e4a39841ef863510fa185c45e8b471535106613481a103460b9c283839306ca0f021e2c09706ae07141e2895318da0d421e2c0971702025c1f68bab06ae0d760e28c6c86af20b45df435187da32ea1a7c74510b90bd63778e0a81771bcc395409781ba025c0e280bb04d2099c0be81790e2600440518125021226120c8c7810f0e2b0205dc097038a037405d8b3303220bd4012c3e506e200941ad42f581ba062c08881790b3e20da0c8c097038a03740c8818b04ce0e64088870f0cf2127c7c4419181ba2ccc1f281910dfa0bbc20c41918176064212bc18b04ce0e64088849f0cfa3e2205dd137012e007c061882308620f9470c83710176002c176842c818707145ac409781ba0d5c06180c904ae1f8417a89551c2e08543a0817d02f20dfc41c806b00ca047c04b42f584ae1f840be817906fe433c41b811f024a06e45608ab900d619945f98c790a4e2bfa12bcb0904ae25540bc811b0866173212bcb090fe205f40bc837f219e20dc08d811f024a06e42e68ac10a4e2ae457f806b1f9108563328ffa81870d5c061809d87ca08541b88025013a0d6a10ac4c11715030e0c58bcf01ba2ccc1ab80c3072213ec4aa86f3031625345fd88eb11d2095c10a82f484af23ac12b842b08460d7210ac0dd06a20f145d2831f069e1044453873f0826193c75882150e8208b404c8da700ca01ac55c89c5180d0bd66c28ba5063e104439f8da700c63262061c35701ba030c1f284410323058457840c38186208c21d40c383162f3c0c583571612058406e85cb0aa2030c5c5841302da4324237839b231a352a061cb0902c2173429585290b96064422a845707c6030c3db89cf00160bd439f44578aa20d44550854f0a0605b222acbbb01861edc4e7800b1fa21cfa1abc0dd19d60d5a217c839107606e44254357a26e037421783e506ae110637e82ef166610661b8835a86af0d5c4aa841908631304576435781ba10c425d8b1d0a022e941ab443181ba13040bc811b16b910be2178431087725543778f77023634a4219c527154241f220cc6ef083110c60c580dd02fa3ddc091811d08de0a444c0442f83162f3a0c8c39903220d8c86a442d8176331a20cca751542056c20bc52720f9001e58880068803483c00343ff9412001a1fecc2f000d0fa676880068387070c0034207840e001a1e9d011000d0ea61d4800682df05bc0034295852a001a1e7c5bd000d0f368e68006878318fc00343bb91da001a1d9cb2b000d0ec69068006875f46fc00343ada362001a1cfd1d1000d0e463a78006871f46ec00343899a2a001a1c3cd6f000d0e0e823800687034594003437f9bb2001a1bed18b000d0dee674800686b3155c00343559b0e001a1a9d15d000d0d2e81c8006869342d4003434792fa001a00fc01f000d0cce7dc80068653428400343279e8e001a192ccaf000d0c8e2f38006862b366400343138e16001a188ccad000d0c3e3d580068603414400342f7a09a001a178d03f000d0b8e5e1800685b7413c00342d1a0e2001a167d05f000d0b3677680068547308c00342a18fa6001a141ccf7000d09ee605800684f3333c003426b9aaa001a12ec569000d044e0898006822f045c0034251997a001a126c567000d08fe58f8006847b1b040034239892a001a113c3e9000d086e6158006841715d400340dd81ba001a06fc0df000d080e2bb8006840315c400341fb8d3e001a0fcc69d000d07c6348800683db15bc00341eb8ae6001a0f4c553000d0776346800683af1a2c00341cb8d0a001a069c0d3000d03460688006819b033400341c98aaa001a072c0e5000d038e071800681b3036400340e781ce001a0e3c697000d071634c8006837f1f5c00341b98f92001a0d6c7c1000d06ae3e28006831b1ef4003418b8fa2001a0c2c581000d) (q (ReplayFast.packedGroup 6 0x13a417883df0bd60b3a01ec03d01ba011c17980c900aa05063e7815d18c2033c3fa8399062a2f7c30f40558f9e057406e8d0104d231841cc839b062a3a4c02a861f19da31f2064c04705e605044ad803d0192204c27d8bfb11b20c52064c14112b600f40648efe87f31f3c0ae80dd000e099c1c383151a3617ac33f89b921290bce0a0803d013e0bcc4ad8a6c85e7037416ecc830305050601e804701ba05040bc817d00721f3c0ae826901362a7c5a682f2828300f406e814119d6204c83d4141808e00f40ae8b43008e00f40a084fb10262b946e182dd1dc6025407a800f14820554016802f11ae41a443784ad02ba2a7c38786350d86152c5c8894e872f03740bc42dd82ba03740be806700da05e438784e923b604843658ab48283057406e81790e1e04b41338a9f09d219e431b8f9a807b011c01e895b1a22043c0a0805510260e5c06f8129846a043a02ac0df0f9e0e6c1cc81291fae34041b381731a3631fc032806b14c6271488a82e70806213c02a89070ce2187a0a0c95b14da256c56e8b3f2049043e33282c31ad63a0a01ec047007a06bc409810f2116037c0a0410f807a037c02387cf02f2046c0d78813038e13ec08786fb0b960a7e2a88110821f037c3e7817902363da41f6810f177506be3e780df038e044464181790aa22ba47cf403d807a370c02381c7206206ba11fc4bf15d905960b28977174a0b720f2cae5012a25dc5d28cd0801f025414f800e835f00f402381af038e2d0a0d7c4fb076e08fc27d82b512ee079466d81ae876f022c4d28a41217d08fe72881bb035e25da01ec047038e00f4094870f1f463df41678bfe807b00f4574818317fd06be15a8d1f163501263b6810a807b011c0e3812d009206bc5a1870f012a1b2c641817b05c611fc78480cd01b218d44eb8981098600f424b83b6835f011c0e384d909a60b8c8ed847f0c6e31545cd40cb929a1de411f8d1f0bfa152a024c12d038e1c3c38986cb0d8a18f402440758c9638da024c2cf07bd011e0238be301be06bc0248075019506be22b804700ea01243818097099606bc08cc3f902322d5a265c0df190506be03a804700921c0c04b80df166605f40bc84e9023e04940d789850026132c388839b072606fc1da84e10d8e2ff453184f587360e4c0d58365184a3c9a274c1f11f39139e15a8d7905622eb477a41af80d62d0c5e98981039602860f88ee6812f1ac44168d448093011c5f1809700ea011c06f80a1035e13ec0be8179078e11d408d8a6b00e2395c024845d0d8617748be8710835f01d4050895301be025c5df8141a34206ba050c09702821b4405087110e1e18dc31e81cb1cae175a050c09702821b4405080df008e2ccc5e98711099718d425e84c3856a21bc8c441418142037c03a804706a205040be82b521a6018c26584bd0985132e0b08ef30091130e32f84c3229d028606f809700ea028463d8350814332145ac86370c7a072c05044c988ea1c4445f88bd0e261b2c3c585e913b51276084820e872f0fb4561434f949a175c43e88bf069e22f20a0c0df0469025e03a8357008e1ac44168e8300e205f406f8db680eb050404b8047090612745f184831312037c0c5803302f220dc52c803900ea0ed40098396896b2e5c231863d1416072c4ab44638e221c4c3648462893b25fc23d810916861c440e581f11416185c30a820d041e22f4035841f883e06d224cc1e70445125637d81b71275120e85581b9055a389c856429185221c42240c47f08b7116c0dc82ad23e242b223fc4750fb211a223ac1cb22a511a638887130d8a1b2c231c1f114151106220837c8283011c0a08be288c320ec41b87810f0e1f9439b444182122f4c148c71303e22ff20a0c291008e037c0c5817902fa043441b80390f1a05042308440828343240c5846f07220df44cd814113e20004053832288831104399859f002a05b2230c18b106e037c04b817905222f4c2d1809b1c19117672882fc88831bec0b08048835f2e5c0d74291808e1104148445b907620dc3c391f085a30f942ad429185a205e40be829108af011c5f141af9efa072c0d74455972e1b545ac837d085f0eb40e58a0a85230474091818b14b20a444c242d1812e0b4420ec10921821c4c38881cb03e23782109cceb187a3a7c066806518fe260485582ad0f0210ba05dcb1b127e09c41094097808e1ac404b8955017611541688178812f107402386b1012e115c71a8fc888af107403882d102f9025e3c6809714b220e406c81b9031a1fa456083cf2336337220ec41d008e02ec22084568177255435882b90175115e20e8955008e1ac40bc845582560bd220ec047083a110606f8be288630df463f8ce486fb433c1be441d808e1ac420e84311f920e445f14431883a011c21887ef1042433c21dc2ad106d10c6358808283c30844104863b03c1020e15c8082883b011c3588b3308021994161817902563e3c2ec84291b5110060be806b02f2433c8cd837d855a20ec41b878721490ab60dc818d15810a563c58df684eb356410841af83e20f7a05cc3670731011e02380b9038a06bc389870f0c6e18f406e837d1fe60f7a0d7c04704ea02e40d782ad00ce01b414a81c501ba05e40908b7904ce1c4c38786791efd0ab640989531b4e28d214ac1c501ba099c0bc87130e1e19e431b863d051e3e6a0d7c0470f1a) (ReplayFast.packedGroup 6 0x2c2415e8495093241fa05dc7f30fde02ea014c003008e00a41a340bb89f60af43328095017500a600782bd0cca019c04a80030fe61fbc27d80290177130c6d880bc8053000c02380dd018a167c1cb400f8e26000c0238635001e00a434181c702ba0b0c83b80b18e4e25943774029800600a4023400f801e000c0338047025609ac0bc817b019a03644c2803f0052075c0fc82010c8e1b7c2d34029820e20ec45980ba801f18d40338095001e037c06e8028801f000c0338095008e041c058800f1f921a0c31a80268193140c0b4400f8006011c083800f107502f684d80c8801f02c431a800300ce011c05e80c50d06075c0fc815d0c8e182400783d30193025426184ef04960af453886f305ca3b8416a8a41095a00bc2a58b8d103e4362062c107022102f600187870f0207246028a6103d222cc0338047017a18d404a815d0986125c08388370fde239c48040bd8006011c05dc107120d02c60018047020e20ec0e381070f021e1c45981110c7a18dc0e387a511fd02365848f59210d019e001804700ab041c52c403d80ce05da007c60b0c1a0bfa001c00f01620d4400780b104aa000c02a803d0e0635e438180470f9e037c1cd808d02ba001c765826904ce3a747bc80e8811b1c0c04640b1817611e4007804700061f3c06f8055007a0e6c1c3839905b202c405e815d04ce033c3fa8fef217601343c28067061a0d1205ec03d008e015400180df0f9e003c23c80bb073202c4271839b05b20e1c13d80c50cca02f2062c0df00e2346c7a2919b1346081c14981d117d6237c1b583c4817b00f402380550006037c3e7800f08f202ec12a83990162138c1cd82d9070e205483b87dd058600240ac909f00c605cc091919b017a17242e680b70182342438a8fd2817b273403182c30a4e426c2ed8657037608643d1884915821e144e540b1816205741338e9d1fde127c55340bb801e011c00187cf01be015401e870307f202c612a8d79011b2a8400cc2b916121c9c83f86830a4e3d642a285510a060612007c00301be015400784cb07da31ec55080470f9e037c00c815d00b72ccc013c1f302d1006615c80470f9e037c599854d0a9e140c1cd816905a61a0c1ad87270dda09fa007c03d0006015406f82350cca011c3e780df02fa018c03680670a9a153c1cd83991f5205e428e850305b20cd419e8ab9070205b40eb81f90392167c5608c250ee1000e01e800f017a003c6e1800f003209546bc80551612009c23d8adb07e6011c001815d01ba00f42708267044e08b404686350c961c8c15582af050e114427f806303ee103402d8ec2811b0374023815d04d2068c2b1826704aa10a400580990076018c0b981250bd62ae480186791fea2c8c575403b88520fcc6d0402787e6199404a8c790852265200cc027001f011c001815d01ba015401e80bb001e138c371812b003211ec6ba863b0955006606e812b04ce08bc1348c6702ea00ec6e8400f807a000c06e80471906015405d815d001e02341348563044e068c00c8063139e05d404c8127130227cc283817102d216743fd82a080330fcc00c8b8b05d62c741b0408d808e003c23d83f302ba134426b84dd0032018c04689cf010205fc520809906f2343c1ec8bbb174a2ee405982b3039a07dc4f7850301ba08240d08409136e0f0200ccdb707e62ffc5b780b105de006432587230e320d6c1a48ba507ae313a058c54f0a9a0fcc5b78aaf19ae144c287801906b62904687811304fe02cc54a400f87e6025400780fb1715003e33280950a9e031400780f5016200bc08940c58cca02542a78c79057a0fcc5b7880f1fc6144c287853b1482343c77840bb808e057406e8479046a086c63d8665057a018c036806704d205e40ce812104562c6c1aa898109220a8420987850855000e001803d017602f63818dc28177000c02a82b91612370c05d83f304aa2a84214907f0016149c5d68805074e2c74228873905de286205dc003004f060c6e14003807a011c001870309c61b8c095802703ca11ec63387fb039e074c0e880bb00c6273c0ba809901b202f44c089fb0b4d02ee3818ae502561b8c02380bb0c6a032442040bb95ca153428e8e730b59009e09586e309c631ec59f80cd01b201c40338a271302319c14d87fb136e0a847d88f170489000e00183f30176009c04689cf148209241bc80f7018a2f9c126402787e625dc5d2835b05de0e8401340bb80060fcc02a803d008e1384400812d1cf203846418c2d019a03640318065077e0c0c1af8c1906b6124c1768435064a3b1428e87fb0b521b7405e400380aa00f40238479050202ec038823502f6033406c8127186e000c4ce89a9059e101c20281e1040e17440da42cf800627244d48c37137e267451389d316f20dbc1878329059e2faa194c403109e07844e5841b0f0a1e2c18c833e81770ae433284bf12ee12e45c580bb02fe022c6878a4105f90a0602a803d008e1384400812d1812402c1df832906122ce415c866508ae25dc58d81bb05023ef222bc66502fe26947de80990d06260415082cc887f2c242a6852720fd0bce0e7820681c3199407042cf840e10fc1a2833f0f160ba2103c2091842083a02ac04700aa00ce103803280ab00f4023896700aa36da064c7e116de1d042d585ad03d207246a18e9680ab00f40238967038e1c3c36386cd15b6))) (q (ReplayFast.packedGroup 6 0x5e40be803900c6046424680bb05a21fc4270811f040a26140dc818d002200541318171107239042fa8a32823b248c33b8928817700e405e81c503161aec05d8984823302f407bc1c509a902f605e80190006257c0138235042a1fbc01ec0f502f20bc401e880281eb432c21d40bd8006196400c895f004e05e40be8063017a04b406dc391004902f65848418804f009c06d81bd017a000c0bc91a1023a26e450984e30daa2d6464281f103961924308860f053239f449240db804e06f405e801902f205f4091811d130a004c5f1818b073502f606180278032000c4af8c7b004e02f411a9076817b000c63d80190cb22c5416480338cb22c544af80331142087432e916104f100ce4af85270a52176c726865d090a20a2013cc7b004e006435880030cb2257c8b480db0cb9009e00c8c7b000619644af8b150592123463c8b931eb900660018027003202f4019896301ee03d468981af05b903de00180190066258c05e802701ea13ec689823501ed03d60018019006603d4135853881eb02f400c80330006258c0138128806703d40198703017a000c00c8027030604643c94033806603d61cf80f48067049405e80270032000c3c9803309d50496092826b01e9049605e80030032180c29a40bd8032000c09280bd02be06bc8a5415f817a000c00c8f30817b04941cf80bc824b02f407ac019004e000c4b08c7b1a2502f60018019004e01ec05e896322a206bc5df40bd8032000c05e80f50f9e0fcc8a8884102fa203440380630636232c72d40f580060064013807b07fe19a404a854f0a060ec205ec0bd004e006403d81c700061c3c07a86c30cd2123404a82e4817b009c00c838300f7000c32c896122a22efc07087cf0e061bbc57487250d06426c48288d91c0100660138003003202f4641826b00f60f4c11a84fb01ef19a40bc811b08ba06ec09286c3054501ee00c80bd04d6320c013800300f60b8c084844e817b006401380030cb203dc05e4155927e3f3411584ef1a1e45cc17e40f7990631ec15c83d312b213ec2c2909b11222bf43d684b7081a103c4c7848f192102f601380bd0572000c32c8019190603dc4ac86f309f6161484d889115fa1eb47348b3d096e210c56982bf139e1d5c089c62f0a9503de1e98018817b31ec00c406595aa019481a4019804e000c00c80bd046a19a407b8113024f1bec24a8125856a05e40be811b00c608ac2458b771e2a092c15741218df60ad40b084fb09ce022c0524113846a041c10290d3056a00cc0be806301f73ed411540f7803202f40e38235020e000c0b487130e1e42a42f086cf145902f600c80270006196411a82c320ee02f4584907f0a4e079c4028633134a231471e40e985861af4869848b036102f60018027003208d432c817d0157018c463401980320b8c08480950c6a071c05e407b838e009c001896907fe19a404a845916b20ad200cc003020e009c00c820512b233ac0704019804e000c32c80670032208c4ac86ef0e4a426c2938e010b8a1ecc0ad4067812a427421f401980061964083802700ce058400c40678006041c0be817900c601ac68288371076140c3f180e902da075c67e405b9d7e1d84033402780b6320c00180ab004e016c1c784a4804f000c01382350cd2016c0558c7b1f16258472582bd15c61cb468785ff0bfa0aa42a2877919fd016e01380ab046a016c82280070305016e05580271b861f3c0ae8003046a19a402d4027800602ac07b8669091a025401387cf07e6429c1af803b18f6320c18f807a804f000c0ae80f7004d01ee1f688d705de0bac0aa807a804f0254334802681ef000c05580f70f9e044c07d8a4702f1044e0ae80031b86135473f40f781ee320c00180ab01ee3cc407dc0030156320c1f68f8b1d4103de055815d000603d40be817900d617ac1fe816904a2241c5248cf881eb000c1f68bab09aa258203dcb6f0e7e2e2c03d40e98f3e1d8403381688157041c0ae80031231019e3a38a3280cb18041104029930227cc50080290ab9011e0ac91308053174c0eb88dd06f5003e4f889ff15720c8c0e78d030ab9000e032800f000600a420080cd01b210c2014c04701ba000c0078065008e084c03380df07ca00a4046811b02b2057c0bd800b05da173c61d408d904612fc5a840478052003c00180650426208c0238107083a1bbc0bc811b024604742e5855102fa01ac4c089f3218e0c8a032c06501ba00a40078047000603a403280dd01be00a4033808d097e2c4a046c003011a05ec0328125079e120a046c029011a019406e8063154210fa046c00f07fe011a020c04109390196007808d008e000c0ae810702fa01ac03282670222089c0bc88370cb602ac8c9408d808e02340e3802916121a0c3e140e992ca0ffc070c2b91a1502ee0538110811b00a400780470006041c0bc811b07fe0a7c04640b183920442014c00f0006116c13683cf1041003e0018047001e1a0c0e3815d0cca0b0c05d80b11a15003e01480470006019c05d800f213a03743328095017b041c01340bb8052000c0338095008e04ac0bc817b04d644dc06680d90cca0b0c5388985006e00fc546812b02f2037c89b8107106e1f843f9816516a100a60018067008e00a434181c702ba3f2405d83468053000c0338095008e00a40078665042a3f244b280bd0a9e03162fe823c817b) (q (ReplayFast.packedGroup 6 0x30944838781032222cc1ee89990dc23af40e9861d098a1fbc01f813e81bb000c06680f302ae34b2068c0d11571015e02c805701b7000c049835b05de0c9206cc00302a6065a066c0031d5502ae0018d32814f071c5f1408d881a25e2044c1f903ae175a03ec813023e251a03dc15d106901c64748959102e1bbc2298cde80cb0774505404381de0222013c87f023a3cb200cc2bd0de625543548bfb129a341c31885da802f233442f8cab196613da00ac8631679002e2608b0b0821000e00a80df01ba2f8c00a80dd01be000c021800b12c6454400b81c707fe40c407c40178032005c00580150006010c4b180dd1a26381c08740198016005406f80030086258c00b809f07fe19a4246807c802f000c021801501be1294005c043002a037406f800300160ffc07c800b07fe071c083800321521c3c38986cf145a178c883400b802e002c021801501ba033400189590032009c6884019802a03740708e0720ed005e0058017038e000c083837f161e241a00bc0030016041c021801501ba2f5c4ac865900321bbc03380e100121c9484d8527112211ac0fa898e8017010c00a80dd01be000c005806500e209ac27d80170cd20ad47da83b71f9a08ac8b9845c80e301940058043002a037406f80cd000619644ac802709f61bcc15c80710e52426c44887ad1606263a013c12b1c660d1c8f8802702f50196021801501ba000c4118065038e01ec26a812080f7000c00a80430016208c06e8065038e13540e381071c6620dc41d90a90e261c3c3b0860b147e28b43d085e10301019632c89590dde1c9484d8527112238048d284b28017010c00a80dd000601940e3800b09aa113a005c003002a037c06e8043001609ac032400b87ca208c880823b047e002a032c0030086005406e865900ca0ae42c288d52135019600a80df01ba010c001865912b201ec1f2812b02f6018c8808b29131e2244032407b803205640464043802a037406f80030086029c3818793038e01ec636818280f7029c0218015000603743818793038e31b400a80dd0086037c03d82e30c6a042404a803a814f000c021801501be008c1cf8dc28087041c1028043073e010c1c1801501ba037c00183ff01da434c15a8669076e03ea021c3d3008501c61618659076e12e45bb81548087010c0018659002a037403880a7161203a483f40a7802a0374001865901b202ac05340318062042a053c107014d01c6021801501ba037c03880ed0572020c13b804480e301c408380d9014f20dc41d87e302f6466c8414043802a037c1f280030cb203741e9842900860ae40b08b09087e41fc4e7852706f22eb442185cd166e0f548a1404387a6005406f83e50006041c06e88370fc2002c021850108162e9450a89f48087037c06e84b880170f94023800b05da173c21640198852273c005854f0a9a1444293909b22d1005600c8003002a010c06d40198006006400a80a7008619a421b811f017a254440984f1181a251c361834b1e55036e6418538817b254432c906f119a32ac448893715fe3f92021c0db1906000c00c8015014e010c06a8c7b01b5010e0018019002a029c08f80db008625440e2913709f602f41d987e101e9047e334843c81eb2d4c60640a7846a029a06dc0a7002a006400182350cd203d406d8ceb024d036e334882301b604664a885db0cc212f479590ea81eb000c00a8043014e08d4334801912a2046467586fb2052047c07a8bdb22c232ac2458b30823f19a44a884f316ee2ca208cc823017a007c37d84fb01eb19a44a88bdb181a43bc8b040bd8cd202f206dc66912a210f470040bd897610da053c019000600544a880a7091a2f32053c0150032000c05384bd1036368a05dc2530aca2b5a053c0f7008501b638886cf08c60f7c71383ae8087000c00c80150086029c01e9137190601b2053c659014312f421b406d8cb2254415e86f309f63ce44488afd04822532021c235008501ae14b829d093608bc1ba83988087006400a80030cb2368c475840d007a320c4a88aed15ea2bf457f8916807b19644a886ef20fa149c4488cab1c2e0be4019c8e902b5009e0368466802b009c0198019002a000c0be817900c601c408d8669006a1b44641812b0e221c3c23a81f1038a28b43048f290b4100d64ae90810a9900ce0138019002a00cc0bc817d025601c40214033800608d4019402780320054001895d004e19a42469161074a320c3824027803200540be8063004e05e401c806b0212028400c8015000600d2013c00312ba19641ab854d1906420200ac0270fde00f400a405b856a19a40b090d300b6269412480a71e520892053c48b042e370202dc2b521a64122013c015017a009c00c800302f205f4178803900e219a402d87f1023e2ae407a405b80c600e45f480a700b60ad4869822a814f121456b805b838a028c053826302e20444865870f0bde2ff41564015802a009c00c8c8302fa018c06d4015802a009c001817d00c6016c334848d03bd016e05e810900b60ea40e184d503e2366a02dc0bb02fa018c0bc8003004e383404c80a700b633141f287fe817702f40be806b021205e401c80bb01430ea408f87110e26260405040bb800622ac24481790236009c00c8e0d014e02ec02dc18b02da20dc02d810c81772e2c1f283711011005605e81c518da02f40e280190006) (ReplayFast.packedGroup 6 0x51c04480a387f60872044c05102be2c240a881831a2208744b2865920fe149c2e6823907922eb2028c15f00a202446f5405182be028c2718023028e1f3c23b8387048a094402881831a16087441e82550532018c10d915f098a0a5404c80890a4226041b4813517410a660f0818302c205e4141c52b06221cec192425183062584686424580461f3c0a38907120a11dc0af80a300a2060c68589611ef2213412a81e100520584031915f098a314a014c0230f9e241446d8147070e057c06381790732044401b8367005101460c18153025a205416680d901e205e402880530b8612bc3db85c88147008c888815f014641dc4b28667030602440d9c29f0a99028e2718023028e057c0c187cf08ee296472386590fc61fa41c390791dfa27fc4f881b30d0607e40eb87270a0e282c36181d3053a0a640518ab90aba01a484c816c83672ec401187cf120a237446f891d015a034c1e6824520a502b61cc8111015a42ea0afc02302ba057c0d982d10581057e01187cf01ce05740af81b302a2061c58482511a02099c74a8fd702223a7479d425182a6205406c810f0b9602dc14141b382ba008c07381470f9e138c4888c610582033c13483871fae05a4088890704a217c42ae8cef13fa27fc37089a1144a400c67c81b28583057401180e70f9e0e640888e9d062a237c7c44147828e0b240ab82c10103059404042c1804644440a382c902ae0b120a3c147038e008c16482c105a3135400342c185820d42164c383028f008c3e78147030e0b241638081040a0592167c9cf175a20142288ffe81030544166808104490b260a38151030e057c0b282c38126043a0afc0230f9e081416041478586060c1648165059a02044e78179028e057a166c0f9021e05340bc42c980460b0c88882c783060b160b880d904ee02040bc42c380461f3c073815d18c20b0c13480cf0e6a3f5c0888907169a1d4400e8e4e8587008c1608815025a05c40498bab04aa05cc13b81170e363282160c15d004600fe0738256804700fc02e83ff004600fc4b080e8857f024c07c42bd830615340b085270b7e426c39340f582fe06c44e780f8804703d4011404b809608bc55c42bb82fe024c15b8429008f1db413181e101f5008e01f80470045000e0018b728573000c5b342b780060bea15ac0031a2d0ace0018c108557000c47d42a9800639da150c00313d109660018258853f000c6fd429b80061fe209fc003027d0a5e0018df8850f000c383428180060e2213bc003222d09b6001914084c7000c696405d8006017212fc00322a9096e001891a84a7000c87c424d8006356a120c003110d08fe00184b080ef000c03b423d8006096a11ac00320c90896001825e8443000c817421d800640b210dc003182d08660018c00842f000c1ce421580062a02109c0030655082e001861a840f000c7b84201800621ca0ffc0031f5d07de001900483eb000c80a41f38006412a0f2c00307a107860018e0e83bf000c72a41cd800624c20e4c0031d35070e0018ea28363000c69541af8006349a0d6c0031a5d05ae001816a8337000c6924199800634c20cbc00318e50536001814c8297000c0a5419580062dd20c9c003058d054600181508293000c0a44189800607fa0c3c00312d5060e00182c481fb000c07e41038006040a0bfc00307e105f600183e68123000c04840938006024a0bdc003030d05e60018c4482ef000c583417580060aea047c003011d05ce0018ac682e3000c1f5416580060fda0b0c0030325057e001819682b7000c45441478006051a0acc0030581055e00182b682ab000c54c415380060fba0a7c0031525051600183f48287000c430413d800629da096c00302a504ae001814e8253000c5bd41278006280a092c0030279048e0018144823f000c0a140f1800603c2039c00300e504760018ae0810f000c043410f8006066207fc00301fd03ee001819481f3000c0cd40ef80062a5a023c003008e25ac06e4085800602141bc83e707b20d3454b40478006011c16280dc81db000c06e86591a5a062444b4047820e03b46708003020e0f9c6ad8837182e1f8402384a71d9103b600180dd007e041c696818919c2196444b403f800600fc07782b701d903ce001809116e903be077896701d203cc07ac107040903ce00180ef038e00fc1f38b431f160e72077c003007e25ac076d15501ba041c69887f101d500fe1c1803e81d3000c59040e182121c3201fc00301c20b1401f81031e22018c56c811b07ea138c816809101ba024c60b86e308f6200404c8ebd1f5a25b41de8c3902022e9c5a08c6e81c300fc0708003058e0fd404886651e22066469680590a990386001803f07ea037c5908df91b861c8c0c1803b8006024c01d40df82ba138c23d82270dc61fec06f8dd507ba06b456080e11b9e3a5a070c1e90d01037e00184e30dc61fec098815d044e415446d88dd140a28c43c880df10821f843108c27041619040d1836c81bf05741138907059a0f7463a88b303a2119430e806f1d0100fe01f8965020e000c1628ce11a15037600183e701b900fe001815d12ca138c01f8091058e0f443328bed0e5a1fc4361816f047a236c46e85dd044e3094494403f82ba041c271847b044e037c3c0803f07ba1fc475e40df820e057423d8dd5061500fe001815d1a32041c74e82271d26)))) (q (q (ReplayFast.packedGroup 6 0x55c08f400180021fc41d9802317c6009c1ae804902fe00e422081870155009e00087f1004e011402cc3b300b9011600087f10766008c5f180230072009c07b802a804f00e400087f1004e0ecc0bf816a804f110402c8027000200e40c38b09059e061c0a8804502c1009e00084e103161fc401c802301ce340474a83991bea20cc1b48781032230145d88a61004e2fac0d0809d04c20774123405982fe00e414b8441030d00e6011803900b203e64ae81f480b3077c04a800103ae00e40b2802303f208140ac81d9044203e40bc8059040e30a2102c0231d52064c14041f9807202540b2800100462d5c12a8841105a0784403880d021e0c6c0ac8635038a0a320fac16516ad077e0de8023007207660b28e9883af008c01c816501262d5c420882d1f46075c1a5810302b203e201dc0931cb607cc10f803a83af008c01c816516ae20b44208fa317a60aca01cc0010fe20ecc01c41c3831608120dccaa1057901160bc80fd0a560a64192873b21ad00e601c8044835f040c0bf8183057d00e600087f1076600e20b4c193035d00e601c80c3009305fc0c982bf0586098c02c8c78807300043f883b30072000402486d50dc6037e32c82ba809300043f88f85000206f443c80390046024c0bf895f15f6341432c892d1c9a012201cc00100721fc427680df1d7a008c0c580e710660e643c0836915823014530802713ca07740fd8a0a807300e436d86e300021fc42768ebd08f605a20cdcc69184905a6049817f01b60c0c1df811b025e04d414980fb15d6083413186350851036e049817f06b60bb40f080db024703ec01fc52b04c500e600087f109da29ec01c8f85124e21fc01f40df83723f1201fc0010fe213b483a837f0f0e1cdc4c189d9062e0efc1dc812f09420dca01cc135207900060118171000200e401f807901be04ac5c58169012a04a40ba81231e5221147fc88e082d3000447c803e81bf048c0b4815901bd05a60008c8b007d052e3f08c9c824700041ae803f86a200e601c803f02ae037a08ec023165a0d3a01fc0010daa115467d8076807300e41c88001038a00fc01c40b39bce08aa04ec0e7224d00e6011803917c502160b8835b024603ea01cc023013a000401c805d059601ce0cd81df0296098a01cc039008b008c5f1403980020d7401c800102e2110410b403981860002014c1e923010006011800106ad009607389e5121a07ec6028a0b06d6278a000c02507220094011818b02e204b416380e707360e6475f810d106e1d241b187e10fd20a6c2e18ba50052257c0158737138e0b1c073818b07320e6c2808497217602b4000822f0d060b9c13081a103c900a601282c701ce04b40c5802902e2076c161819304ae11ec0ee81fb073611bc1be898b14161b8426281d3053a00e40098072804b008c1ab802500461304011817101262972012c0230982011401180250dc61fbc014817101ba024c092819301ae3af453d8929124e20c443f81b9031a28bc6028a5f010a101411888e3023a243406380fa810b02cc472823302390116049824d04c603fc022402582562e2c0428024828f064c12c412385da056a06bc09302e202cc0ad812305da44e411f8449092502ce049817101f6098c1508ca70475011618e81710a56036a014c02300520d5a015c187129500a601484d109c60e440c3817101b2011413b80b3139d00a6268817103ea138c0c380850542000a011c029073e051c06b815d0306075c0fc8683004600ac270802910021f3c1c380b9201608145bc83df0dba24a443e86592025051e06b815d0306075c0fc80230056138401488010f9e08140b2826d057e047c06381790dc6314475e839b006e3984170835881af008c3e780d7120a241c46f8169028e039c01187cf005602e41c384e100522004805820505ee213c42a90230f25051e3e7838704f639240a3416980461f3c06b8907005602e41c384e10052200422f8305201630241dc8c37023604ec4f58187028e031c1c5816100c60cfa0a3c1691576418206bc023005600a440087cf120e070c06b81468387031c0738183057e20dc0b24147873605a43a885ed0042051a045c175134a022c124825b1e660aba0afc175021d044e0c180df82e2077c0788179139e052c087402b80520e7c06f815f02a604940ec8193012219940e1810f0256056c0a5802b005e375c089822283b3057401180e700521f3c765891104ce09a439a83991d3a241c24f80a90be20b647f7837513a6289428f840913be220c18086dd03b218ec30e40df805205c40af81db024a094406f8ea084a3024c0b881930cca070c161854f005e056a092c1830249076e0b8818702560b0a0afc3d3005102e606980b8823f088408f8189043603f407c414785ce3c3c2834125819a088407e815a80830e1c04d808900d20102044ca27132e0492026c0cf04d2099c7c08b3b009a04d40ed404d86c6054c0968815009a42ec5dd85c3006e1d7c65f405183a21112014c051038e1354044815f16b203cc07880290cd208da014c15f00a2071c0448b5909aa03cc0ab815100520a1a044c05102be051c011808907fe055c0a8821d07f6434c04882190a56078c11180610cbe0f0c8684089870601460af805101122c240a881831a22087441e82550b9a0a64122c5270a8241fa029c05304710226011815f0306) (q (ReplayFast.packedGroup 6 0x7b40f587f5005101060ee81e9022100d6073826904ce31f41c9836506ce091a015c17502a21a0c0e28f290cd203f41389018804b00e4011805b004a19a40488034804b016c01c802312ba014489e8061000200ac012805109c2016c01c802300ee1b343638083008211c4031881b006901060008051004a00ac270847700c201dc36686c70106353c0208305011206fc16c8387203d02260288001004a00ac270847700c201dc02083090212030c0f887128107042423b8041060a0c1c19c8337093a084462181a50ada069c0b380d3072501061dc83bf06ce01041c6833f00de01a4044407799f60092030c1bd0049016e02881c300550146000802b004a00e401182ab025a062c02880770122016c16d81c504ce23c41cc8ebf219602a424f90ba80a300940c5800102120a4483c402b8072008c02e8be301ee0092013c36903560e62012c025004600e40aa808301ce00ac4af800109c6009c0c9865900c221e402889290d861b84392868304ce2794147896c80a31f843f8906e804b008c01c81550106039c015895f0002138c013819308ee1964155818b11e20e6401288330fc61fa423680cf15821a0c0ee81fb13321c941ef86c303a6025c307808a804b008c01c802b12be000427180270326055404180e70556062c1cd8399122223c423b8783066e018443c80970dc21b6c0288024812f039c0c58399000224441c388f1125229cc49287e30136128485d4083804600e44af80270326000403080831a1219742268a8a8107257c32c907d01060182045c20f00d204fa041c89919bd018632c895f19563934684841704f100e605f80230106000401c806111f23ca40ab80450122022c31a81f70452088c0b08427092209bc22388448117020c04580bf02ae097c04c8061100200e436884e1000211e40118097020a047446088bf201630e41d687090292072c53180f9187e101401485a4823b041404c8061100200e436884e100021e143c5900b147230e41d687090f4a072c61f85a4820b018404c803910fa28e204bc09900c200e443f8a3880c3022c0418151017e055c04c80010046025c04880f31e5208642958061020a3b6c19688450892219a082c73d101a0c4207cc001013211e4011811d13b60d940df910881871b1c3668bfd07be2b040d587f7008237b204bc0390106022c05f815704be030c36386cd00020264270810902a211e45a184e90d0625c44d4809722ce06740fe812704360584063817907360e4c0cb81ab037e0d943f080f8812f00e4000810908f2008c201887f1ac2025c45e40c397a600e205fc039038a31b401c81c501321384045808300462d0c38784e902ea03cc36686c717fa277c48a83df04be031c53189b7133a099c134909518fa06ac0df8e5309e9022e05f809880bf017c0ba812b108a3fe404588e102510266041812b0132054c061809102bd030e01c809902a6020c07b8044813300043c68099066620ea04cc03901060714636809901e6085c063825702f902662208038812f1e2c4ed4083800200e4041809709c61b545ac84e9037a32145cb81cb0bae26c404c8a3910023cfc43f8e70813318d40ac829f040d025e0618038810700e4000808300360362041c4550073008c01c80990106025a07ec223024e2692041c0010f1a00e401186b10132133c0414099804600e43588183013220b46b84099800246cc04c40f9804630945058f571245026601c8001024a054c3c684cf007204940a9818301ba04b4000878d031600e423c88330fc21f8c3f4808700c6086c5078473052a02642368737134626041798090810f060c0b080fd053100e60118087105a03e40c380390c963b3a07cc023010e20b406c800109c603a407380f910021b8c09d8a7b1c3e249c1de8f6d1a7a1e9c47281bf114503e60438023105a000407480e701b211e4013819301f204146ea8d4f13ca07740fd85d714160f7c0b18731037e2aa20b1ca631ffa138c000802309ea37b416b9026820b000407c80e709c61e143c5913d1d7a2aa44f281ab03ba07ec60940f983a2058a06cc15316ad014e0be812b030e2c240d880d9035a014c131408780021e34011808701f2133c08240b1831a02c2082c0910cca2fcc72c8afe81f3021c0c980010f1a11e401180bf01ba039c0c5891111e20e64419846d0fc61fa452480cf03ba07ec54d8f5a819f039c3fa80cf217502fe8d98000810f00043c68023010e061c07c80e70316244447884cf106611b40a88b090fc21f8c52485cd0a4e2bfc393863515562a6c05f40f9810e061c000878d20ea037205fc0010f1a11e40118aab117e21ec0cd8a050ba602fc52281a110b9021e000878d08f2008c6ea84cf010e039c0c5891111e220cc23687e3149203e4320885d07be22ec0ee87f5020903e6000878d031620cc07388f108da292448884791baa008c6b08aab15362792043c0010f1a11e407c87e10fe205f40eb80630436021c1a2837921d1075e096824d04c603fc14140f99e86000201ccaff14ce26ac3974027954229ba000c023000203e400081650072009c0224149885e1c2208fc15702ca08f4087814902f102060ab8080804f009c000816500720714049811f18da085208fc027015707145a1402780460764000c027000202ac47c839100b902ae00080390093061c011894a808b) (ReplayFast.packedGroup 6 0x33c4f889d903f6282c0e986df098a01ac009859f064500a600587f30052024c0288371047d00a600a800b02ba089c049815d020e1fcc0b891f1022a27c453080291bde3a4c48280370fea017a01bc0c701c603ec283811b0302166c539402982ba213c4834015817e00a403d80150cb200044ac800b0fc22af457f88911aa63804475890b09fa111c4684015800200a403d86ef006e256400587e1025a172c2a88015013201d200ac001025a1bbc4ac800b0fc201c432c817d157a2bfc00a8d53027a0f2c848407b806e00a403d8885211a02c203dc00b0fe600dc01480010cb225640588b0310a2063c4778b3c806f00a401b80a880eb039c024c18b022100de01480370d06000400587f302e225643f08659056e01d46d1827f09e212a41ed40378052002c3f9809701ce062c32c80c9056900a6000895900161f84083815d00521bbc01b8659120e241442488d9181a114c02484fd16062ca2024c00100161f84377812d02ee00e4076852b02fa09348488379043500de000895900161f8401486ef02ba041c01b87ed0fce05bc46c824f08a6241c27e849701be039c6f28abb114900de01c80368053002c01480010fca05740838907120a0fa408a8a61149233e413282331a6900a600587f30072002c3f9803680170004014800b007b061c32c8d4c801700040148959013a1bbc00581931df1002e0008029001602744158049017e02b401e80e708ee137c01387cf02ba318439a827b1a020e1c74a826905b231ac0d18c9f0b2a04d403d8ab905ee2b044448444813b0004014800b009202fc07380ad12b202740c986670cf6015c39686830f9e35a42ee80bd09be099c1178269070e09ec8058b3a817b0004005802912b23d4204ec0010052002c05f80ad013a02f205fc00112b202fa04ec04902ba039c76580c309be04ec04e8267201625b437840c3800201660a98c9a809300040a28c9a801700a40058058802b00040be812d1046170c02485ca80170ecc00080c5068e00a44ac800b0cb2250c49e8941084a030a005c001018a02b41a3802912b2035c0618b03088e002c24789390029030e00080c281af00a432c40c5815a0d1c01480c51606000432c895901ae35a433083431679035e000865912b2002c47480d70002253459e885f10c6198439f84110bb61dd4225863281af000429840c58052000432c80c38976136a056c001005202b40b28c9a817f060c6dc86ab213635a40d440b1800219644ac865d131e35a4448907c815b0ecc0008029068e19647b040a9800200f204fc353015902663418c14812f451c046c05102e203bc53f408584ca0a24104405180020bb417782eb02b62b4c5a84037800205c44ac8659056e024c15a8037011a2bb201bc001004a06bc0498171006e1bac6b4827f0a22143c1ad835f010a056c56983a321a900de06287248053000401b89550136061c0008029006e255404d818300ae11ec04b809901b2051426f809f0276402c4b684e5077a0efc1b380511566104c0d0809d08421a0c4249088813f00041e3409b80022f948cc8d7081333d0c04bc02902ca0ecc0bf408b9aca004c55c82e7039e2d1a02dc0910cca064c0a68e591b5100de00080370116025c688805b12b5020e00086f3030613ec0958083055e092410d40978002022c0c180370052016c4ad814502a6342c6b887cf070e137c09d868321f9022e01b802900b613340a2408380021bcc0c1816105622a840bc81ef20fd00de014817f1c8e059200ec107017211ec0638179004e1cd401b8429032218d455c8013003a0842014c0010052256c1a389548053000401480828007000409584fb139e000c0bc8103063a3b8c1ec8819070900a65ab8f430051015e00081930cca461c0f2404986f20972014c0010092050c1d980010052137c0d780570326022c36186ef1ad23eb479f85dd0466074c50584828117024c024808b01f6046c1df830315421c940c98093121e00041af8c191616124a045c09304c6337c1d5832106b5015e15f82c304c603fc02b4029876600a2039c0b704b900a60398193005220e2039c3b300e5022600080838de6061c5f24077920e2414426905880c300043e7815d01ce34041348c611fae1cd418a8f79169a007417388e714ae26fa01cc0010071017e0008de50162239a024c04916ae016e08380ea809301247238b56809300041a3809e8073039c0a0402981260a2c06b40258002024c0bb803f02e5008e56880018046009400080290da200e440087ef02a633ec0248f2900bd01461b2836906ce35040df82f6809300a41ae8024807300a401286d1009233ec01c87110efe1c3c0f88a2d0c1e279a024c04909c2009401c802307220aaa024c02500521b4401c8cfb00b900a6000803900910006012803900460004014824100a22004155405180520004012803904821b8c01182ab02763d541054029837a000601286e309c600e4000802312be014402e8193005219ec06c86830d622bfc400813b01ce182470f83bd04ce02a41b4823304d2402c49387db04f90146011803912be009437184e3000200a406c813b1f5a200479f83bd077e24a449381010946074c3d390f711ca283452740298002008c01c895f004a1b8c27187ef10721e0c3c481550cb224a4493883710f206347268cab145e09e452f851d0b4a))) (q (q (ReplayFast.packedGroup 6 0xc1c62140338016000400e800f0032258c01781c71e5625240198f1510c609ca019c00112c625346b188cc803b002c001810920760fa423482ad23e500460008953029d000e000800b0006007423d8019021200cc01c808117a6120c38984e912fe28840e586e70c2e185424e820d117a004420f40338006007400c803302ca003c0224039801602ac00e4033801611fc241401d8002007400c81510df6003c0ab809302c205e4078852b047100be26a800a804b00040b28810803b00cc361801d000600a4007800d0002059400c896300f23cac78a8025166a23ac455402983162f5a00ec019001e055c0cc40038016006401986c301ee00040b8812b09f6055c15782490496000a00cc00b003a00a400d8019005d00de00587cf17060e1c05c8980805f000477f40298002002c00e816500322ba401486c3012609540f082a7021e03ec18882cb02f100a6000800b003a050c0e380e0804b00040b289632066233a00ec00b004a00743c68013003e322c25a81910f2a120c0008093025a208c0b9831102f10076005802900661b24012878902121c4c0f8806d0016000401986c30032004c006801f003900a6000800b00661b3c36480250026062c0848029003e00bc05d83bb0e9220dc26f871303e2004c05c839b072a03941da8ba71ed500ce67d800a805f2f44005402985c6002a012c10d002500764118b488033322c0054013801a2f8c007c0f7001500361ff800b80020034005895b1ae50036005800d001e004c3f981510032007401283fb03920892012c001003a003c00580130fe60544379800d0326025402181e30431007600c800b001e004c3f9800d003a0fec10b401d80020034009800f00161fcc3f081cd003202540ca80b7022e00bc84240198002003400580130fe61f8400781511a52005601f80f280270004007800d00161f8427d801d0032004c02a80148043062c52c401d8002003400786f3032613ec09582af08ba3b84124824b098e269421181c0802b003c0ed40138002003c37984fb001a064c09582af00161f844ac866717f612dc5bb90b2801f00340c9800b001e1fcc3f38015020e004c00e802107f60e1c05c821d01ce00944788c6106750086006800b001e1fcc00e8015002601843328066803b0004377819312b23be200ac0010029004e005800f0fe600340b4817f00ba1f84009809100b6021a009c1070f1a11e43f3815d120e089c427884b1c4e271c00983071a8200843fa4013868a0d0400982e8801f00a4007818b14b200740894029817e0076006800f032600e4014401592aa015a007c00d02fa051a006c001001a061c00587e1001e1fcc0a88d29002a007410e852b07f605e40498160803b000400a800b0fc2003400787f302a234a43798187020609140b0401580020034005800f0fe600543f081cd0aa2054469486f3030e0074014815d1d960092014c00112aa026a012c0e70316057474981851ef2141c4f88e26803b0544293852b04c6058410d80c120850056000803c801f00340418001001a1bcc095818709f60abc116800f01ce02244aa815d04cd003e000800d0de6061c27d812b055e002c3f0805302fa44cc7ec8bba801b00340c1800f004a00740518001001e005400e800b004a1bbc00681830fc208746858955005218d4393909b0a4e39640bd8d28805300043f387ed0f1a11ec5678efb118222fc4258a07109a271c4d38a4f04ea01bc0da82e9041a43cc0e9888c804b002c3f9801d801e00543c6800d0306043406e400f801a060c005800f0fe600940c5883b0002002c00787f3001a060c00a80251a162554049801d0371009608180f4801f044c006c015001a11f43c6800b001e00943f68d4f006e00a40738033008100de00080368083137c23e912704d2099c3fa89e3046608bc0e8830515d622042224033800227e42918033006f1a0c0ae895505e900ce1348267033e012a014c001001a00543c6847d004a353c005800f09be1f9c3f683e9090627e451080210a4600a40378ab9009604bc13381dd0dc900a623e8d4f0042356463884c500ca09a2012c00b002a0034007802500021bbc0bb803912aa10ca012c00b0fc204b423e878d02fa00941a283030b860de410d81d6804b018c020400f8fd61f943f9847d0f1a0fa422d883b022a003c6f781a1004a449c13081dd03f60a24505863b04190096101802100d20212007c47d001e00840128ab9045e04c4193915a804b01bc0cf834508720c62010c0e301a1003e23e813700d2073c63884c522b20a72006c00100521bbc00a800b08f600943f384df0066062c07380b907320e6c1da800d001e2aec3a982df05c22304539863b0c82287c33a81dd0309003e0008015004a00cc03089550316039c1cd8d01017211ec014800b1096389c4e3808b0c6a18ec3208abd14161a0c62f400d8fc21e1c0c8800f001a00840f090df02d900ce0148025002a011c000809302fe01040f086ef00161f8401b876d0065011e0148025002a05bc46c80368083000400587e1024634a201bc00102fe0a5c04986ef00161f8406d80370e4610a4023854c806f000455884530ef60cc40ff88a6804b000401486ef00161f8409681770b96009404985270a5200e40b98d2300e500a600a800b0052039c0c587eb0fca1fcc23d804107360e64864845b08c2) (ReplayFast.packedGroup 6 0x162001c0090006001c005400f80ba00260208007000a004c0048045008e003c03b82b1163a013a004c0150022001400a80170012043200bc0050026040c0394015800e021a009c005006d001e0168002800b0094001c013000a001c00e80210106021431a8031018e01c433a80490082000c2a64013800a00540228012802b001401e8067008e01140298019010a02dc034811680270104031806c800b004c0198051000a008402086c3007e0154036801f0111002602080370f1a01e2002c013000a00cc0a9804101f6002402880148013054c0198037021e0024066401580fe008c08b80b7016a006401c8bba800b004c0338005006e00a400d80e88027001c0098011028a00ec00d8b568027001c0088013002a018401a40158026039c01380070022021c073806f0fea001c3e782271d2609ec1c38399002e00bc026401380ca00dc020807b0a99004604084828013010c0bc40078012001c009804700ba206c035808507f6014c03e80b700bd001600280108007001400180148017002c00180050055022600281d68077000c002803a809b000c002804c8003000c0008118810f000400283c6810b000c00280f2810713a40054081896a002a03fc00503a901f60028003046d01ee0018005053d01e6002827680bb000c02e407780063ca200fc01f001501d60018001050901ce002825280e300140008f9a80df4414005401b8036002a036c003043101ae0018005042d01a6002825480cf000c00281f280cb000c68f4063800a000453e405f800a339a02dc00500021bd202cc00112a1015e0008b4880ab00142954053800a0004574405180020014411404f80062bca025c0030919011e00080050df5011600281508087000c03f40418006024201fc0050b9900f600181748073000449a40378006056201ac001028500ce002812c806318dc005402f8d9e002a016c1c7001500960e2800a80431c3c0054019800a172a009c003001205d402e8095091a004c073801d0c6a02ca009c003091a02540ba800f0ca9002600180050002017400380090a72003600583fb003e000c00281590439002600580050006007431a805d012a009400f81590365001e002800100060174096800702ea13ec37d82af045a002407382668013000400280030241001e000800b000a000c00e8635104604b402e870f0d86030c00f8159053e1732002c0010016000c0068005000e00240e381f10396254c0a1801901b21b4c09d84df0e2218dc79f8fad174e2d8a004c013004218d40044021800600340488005023e003c0038159009e08aa004c0030016001c0098019001a0244002811f008a054c0ac80210e121b14365800909a60d9415c80370b462e82004c003004200643e7800d000a01140a98091023e001c00484d9002e00dc1b481391741002601080190f9e002200cc0030122001400c40098012001a00bc00100ed002662a8906800f00040058003000a00344b180070012003c0ac80910cd2088c115820b0546079c0f1848b16ee1b0c0bc853b1e2a092c109880b019608d2004c00300020352003c00b0002000c3698033001a258c0028159000e3cac04886691c9a32ac10082a90215001e151800a800b002c0018021038a00140048007062613a438984750c6e175c4d389bd0069001e000800300420024006800502860184003400980020084006838f12a60362002c003000200344b1802f02ea001404886690012005c5b440098002000c4b186690cba458411580310a9d00160018021000a00bc00340058002000c017800d12c600840a9881309f604ac1f0802d007201f4449888f19a60cbc09480050012045a016c003091a00b201cc001071e0082016c001000613ec409815302562eec04a808f1dc60d840168c8c805f002c0018021001a00bc019813b09be0c4c04a848d02ca0d7c181814b077d00ce000800d00b100be135800a8043002c0108003001a004c0a2816a8053000c0008813028a0144046886f090e13c41bb84151f2a098a010c1c5014d006668f8018801b002c240800c801f000c0dd800e803b1c4c005400d8016003400e81c70006000433480a0803b000c006805d0316004c5eb8003000219a4048815909f604ac00e845d0df206ec7e6822316ee078c152817920d617f4254854b000214ec40f877d07c5006600181591e5200640078222803b0004001815909f604ac0524019800606ec2ec81591e521adc07e4013a062002a007c003000206dc728818917910036001805d021a000c000800b00ba039c00683b30fe61fac33481c503161e240078437092e027a007c001071d0036005800300ba007c006800300520172006c003012a05d40958171021d000e000801d001a0f1c0018013004200cc0018013003a00640078157005e028c0058001038e254400c801d0df6003c5748f2b1b0100ce000800b00320074007815709f6208c5e091c907fe000400c86fb12a229d44a6825d0c0a2e2200ec00b001e000c23b810900662f4c26a800d0d8a1b2c0f885d7134e007420184c90886365424e401d8002002c00180130066003400e895317a61b1436584d503e203642eb89bd134e26c423b83df001e00640849167007201bc03481b506b22de420283670266034c12180ae8073002c00781090032000c23b85d71362459c0fe820f067e)) (q (ReplayFast.packedGroup 1 0x2c5e78007001200140008057001e000c00680148017000c00580090026012c03a4011802a062c00740018012001c002805b10360002005c009000e) (ReplayFast.packedGroup 0 0x150022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700597 : (runProg 6 (evenMask 217) (s700597,get4 s700597 0) p700597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h16 h24 h32 h36 h40 h64 h94 h104 h109 h116 h118 h160
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u100 := (R Z3907 u36 36)
  have u57 := Z3912
  have u121 := Z3913
  have u131 := (R Z3340 u205 205)
  have u133 := (R Z3361 u205 205)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s700597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z2807,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z569,Z3670,Z569,Z569⟩,(R Z1253 u96 96),(R u105 Z2151 105)⟩,⟨⟨(R u100 Z177 100),Z3009,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u94 Z716 94),Z3916,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1428,(R Z2300 u173 173)⟩,⟨⟨Z286,(R (R (R Z3180 u30 30) u64 64) u190 190),Z286,Z286⟩,(R Z934 u81 81),(R Z1602 u96 96),(R Z2431 u109 109)⟩,⟨⟨Z381,Z3327,Z381,Z381⟩,Z1083,(R Z1949 u166 166),Z2633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z612,Z3755,Z612,Z612⟩,(R (R Z1314 u30 30) u154 154),(R u105 Z2198 105)⟩,⟨⟨(R u1 Z201 1),Z3045,(R u1 Z201 1),(R u1 Z201 1)⟩,Z755,(R u25 Z1465 25),Z2348⟩,⟨⟨Z304,(R (R Z3232 u64 64) u191 191),Z304,Z304⟩,Z970,(R (R Z1786 u33 33) u36 36),Z2477⟩,⟨⟨Z471,Z3415,Z471,Z471⟩,(R u94 Z1126 94),Z1995,(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z640 u9 9),Z3823,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1356 25),Z2239⟩,⟨⟨(R u65 Z238 65),(R (R Z3078 u64 64) u188 188),(R u65 Z238 65),(R u65 Z238 65)⟩,Z814,(R u94 Z1544 94),(R Z2380 u109 109)⟩,⟨⟨Z326,Z3256,Z326,Z326⟩,(R (R Z1011 u24 24) u148 148),(R u100 Z1853 100),Z2522⟩,⟨⟨Z501,Z3491,Z501,Z501⟩,Z1176,Z2022,Z2742⟩⟩,⟨⟨⟨Z139,Z2984,Z139,Z139⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),Z3870,(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,(R u32 Z1400 32),Z2265⟩,⟨⟨Z264,Z3119,Z264,Z264⟩,Z902,(R u32 Z1562 32),Z2401⟩,⟨⟨Z346,Z3304,Z346,Z346⟩,(R Z1041 u116 116),Z1901,(R u49 Z2576 49)⟩,⟨⟨(R Z538 u9 9),Z3559,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1199,(R u41 Z2119 41),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z586 u16 16) u140 140),Z3703,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2170⟩,⟨⟨Z181,Z3019,Z181,Z181⟩,Z736,Z1435,Z2333⟩,⟨⟨Z290,Z3185,Z290,Z290⟩,Z943,(R u100 Z1749 100),(R (R (R Z2456 u40 40) u64 64) u176 176)⟩,⟨⟨Z390,Z3357,Z390,Z390⟩,Z1095,Z1959,Z2641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2836,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z616,Z3769,Z616,Z616⟩,(R u89 Z1318 89),(R u105 Z2208 105)⟩,⟨⟨(R u1 Z211 1),(R Z3051 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,Z771,(R u94 (R u89 Z1478 89) 94),Z2367⟩,⟨⟨Z308,(R (R Z3236 u64 64) u191 191),Z308,Z308⟩,Z981,(R u100 Z1797 100),Z2484⟩,⟨⟨Z476,Z3424,Z476,Z476⟩,(R u94 Z1135 94),(R (R Z2000 u40 40) u167 167),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2946,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3847,Z646,Z646⟩,(R u89 Z1369 89),(R Z2247 u36 36)⟩,⟨⟨Z249,Z3091,Z249,Z249⟩,(R Z824 u96 96),(R (R u94 Z1548 94) u96 96),Z2386⟩,⟨⟨Z331,Z3260,Z331,Z331⟩,Z1016,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u49 Z2526 49)⟩,⟨⟨(R Z509 u73 73),Z3500,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1183,(R Z2026 u104 104),Z2746⟩⟩,⟨⟨⟨Z149,Z2989,Z149,Z149⟩,⟨(R (R (R Z697 u16 16) u30 30) u142 142),Z3896,(R (R (R Z697 u16 16) u30 30) u142 142),(R (R (R Z697 u16 16) u30 30) u142 142)⟩,Z1404,(R u100 Z2269 100)⟩,⟨⟨Z268,Z3133,Z268,Z268⟩,(R Z908 u17 17),Z1570,Z2413⟩,⟨⟨Z350,(R Z3314 u96 96),Z350,Z350⟩,Z1046,(R (R Z1922 u97 97) u109 109),(R u49 Z2586 49)⟩,⟨⟨Z547,Z3613,Z547,Z547⟩,Z1231,(R u41 Z2123 41),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z591 u16 16) u140 140),Z3726,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u41 Z2174 41)⟩,⟨⟨(R u100 Z185 100),Z3031,(R u100 Z185 100),(R u100 Z185 100)⟩,Z740,(R Z1442 u96 96),Z2340⟩,⟨⟨Z294,(R u94 Z3197 94),Z294,Z294⟩,Z954,(R u100 Z1753 100),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z400,Z3376,Z400,Z400⟩,Z1114,(R (R Z1973 u104 104) u118 118),(R Z2651 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z2861 u40 40) u64 64) u184 184),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z621,Z3793,Z621,Z621⟩,(R u89 Z1323 89),(R u105 Z2212 105)⟩,⟨⟨(R u65 Z221 65),Z3060,(R u65 Z221 65),(R u65 Z221 65)⟩,Z775,(R u89 Z1485 89),Z2371⟩,⟨⟨Z315,Z3245,Z315,Z315⟩,(R Z988 u81 81),(R u100 Z1801 100),(R u49 Z2490 49)⟩,⟨⟨(R Z481 u9 9),Z3430,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1160,Z2014,(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2960,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z667 u73 73) u109 109),Z3854,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u89 Z1379 89),(R u100 Z2257 100)⟩,⟨⟨Z256,Z3101,Z256,Z256⟩,(R Z829 u96 96),Z1553,Z2390⟩,⟨⟨Z335,Z3291,Z335,Z335⟩,Z1021,Z1871,(R u49 Z2531 49)⟩,⟨⟨Z518,Z3519,Z518,Z518⟩,Z1188,(R u41 Z2085 41),Z2750⟩⟩,⟨⟨⟨Z158,(R Z2994 u121 121),Z158,Z158⟩,⟨(R u94 Z703 94),Z3902,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1408,(R u41 Z2282 41)⟩,⟨⟨Z275,(R (R Z3154 u109 109) u121 121),Z275,Z275⟩,Z923,Z1594,Z2417⟩,⟨⟨Z354,Z3319,Z354,Z354⟩,(R Z1065 u17 17),Z1933,(R Z2600 u179 179)⟩,⟨⟨Z557,Z3639,Z557,Z557⟩,Z1239,(R u41 Z2127 41),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z602,Z3742,Z602,Z602⟩,(R u25 Z1292 25),(R u41 Z2184 41)⟩,⟨⟨Z194,Z3035,Z194,Z194⟩,(R (R Z747 u16 16) u143 143),(R u25 Z1458 25),Z2344⟩,⟨⟨Z299,Z3211,Z299,Z299⟩,(R Z962 u17 17),Z1757,Z2467⟩,⟨⟨(R Z404 u104 104),Z3388,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R (R Z1119 u24 24) u30 30) u150 150),Z1988,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z2865 u24 24) u40 40) u64 64) u184 184),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z628,Z3800,Z628,Z628⟩,(R u25 Z1343 25),Z2230⟩,⟨⟨(R u65 Z231 65),(R (R Z3073 u64 64) u188 188),(R u65 Z231 65),(R u65 Z231 65)⟩,Z807,(R u94 Z1534 94),Z2375⟩,⟨⟨Z319,Z3250,Z319,Z319⟩,Z999,Z1811,(R u113 Z2506 113)⟩,⟨⟨Z497,Z3446,Z497,Z497⟩,(R (R Z1170 u24 24) u151 151),Z2018,(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2966,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z676,Z3866,Z676,Z676⟩,(R u89 Z1383 89),Z2261⟩,⟨⟨Z260,Z3105,Z260,Z260⟩,Z896,(R u32 Z1558 32),Z2397⟩,⟨⟨Z342,Z3296,Z342,Z342⟩,(R Z1037 u116 116),(R Z1894 u33 33),(R u113 Z2557 113)⟩,⟨⟨Z522,Z3525,Z522,Z522⟩,Z1195,(R u105 Z2101 105),Z2754⟩⟩,⟨⟨⟨Z173,Z2999,Z173,Z173⟩,⟨(R u94 Z709 94),Z3910,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u32 Z1412 32),(R u41 Z2289 41)⟩,⟨⟨Z282,Z3163,Z282,Z282⟩,Z927,Z1598,Z2427⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),Z3323,(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,Z1071,(R (R Z1945 u40 40) u166 166),(R u113 Z2615 113)⟩,⟨⟨(R Z564 u73 73),Z3649,(R Z564 u73 73),(R Z564 u73 73)⟩,(R Z1248 u96 96),(R u105 Z2146 105),Z2803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2813,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z574,Z3697,Z574,Z574⟩,(R u25 Z1256 25),(R u105 Z2152 105)⟩,⟨⟨Z178,Z3016,Z178,Z178⟩,Z719,Z1429,Z2329⟩,⟨⟨Z287,(R (R (R Z3181 u30 30) u64 64) u190 190),Z287,Z287⟩,Z936,Z1712,(R Z2434 u109 109)⟩,⟨⟨Z382,Z3328,Z382,Z382⟩,Z1084,(R (R Z1950 u40 40) u166 166),Z2635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z613,Z3756,Z613,Z613⟩,(R u94 (R u89 Z1315 89) 94),(R u105 Z2199 105)⟩,⟨⟨(R u1 Z205 1),(R Z3046 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,Z761,(R u25 Z1466 25),Z2349⟩,⟨⟨Z305,(R (R Z3233 u64 64) u191 191),Z305,Z305⟩,Z971,(R (R Z1788 u33 33) u36 36),Z2480⟩,⟨⟨Z472,Z3417,Z472,Z472⟩,Z1127,Z1997,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2890 u104 104) u118 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z641 u9 9),Z3824,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u25 Z1357 25),Z2242⟩,⟨⟨(R u65 Z239 65),Z3082,(R u65 Z239 65),(R u65 Z239 65)⟩,Z816,(R u94 Z1545 94),Z2382⟩,⟨⟨Z328,Z3257,Z328,Z328⟩,(R (R Z1012 u24 24) u148 148),(R u100 Z1859 100),(R u49 Z2523 49)⟩,⟨⟨Z503,Z3493,Z503,Z503⟩,Z1179,Z2023,Z2743⟩⟩,⟨⟨⟨Z141,Z2985,Z141,Z141⟩,⟨(R (R Z693 u16 16) u142 142),Z3871,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,(R u32 Z1401 32),(R u100 Z2266 100)⟩,⟨⟨Z265,Z3121,Z265,Z265⟩,Z903,(R u32 Z1563 32),Z2402⟩,⟨⟨Z347,Z3307,Z347,Z347⟩,Z1042,Z1907,(R u49 Z2577 49)⟩,⟨⟨Z543,Z3560,Z543,Z543⟩,Z1200,(R u41 Z2120 41),Z2789⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2818,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z587 u16 16) u140 140),Z3704,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,(R u89 Z1272 89),(R u41 Z2171 41)⟩,⟨⟨(R u100 Z182 100),(R Z3023 u57 57),(R u100 Z182 100),(R u100 Z182 100)⟩,Z737,Z1436,Z2337⟩,⟨⟨Z291,Z3190,Z291,Z291⟩,Z945,(R u100 Z1750 100),(R (R (R Z2457 u16 16) u40 40) u176 176)⟩,⟨⟨Z391,Z3359,Z391,Z391⟩,Z1101,Z1968,Z2643⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2839,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z617,Z3771,Z617,Z617⟩,(R u94 (R u89 Z1319 89) 94),(R u105 Z2209 105)⟩,⟨⟨(R u1 Z212 1),Z3052,(R u1 Z212 1),(R u1 Z212 1)⟩,Z772,(R u94 (R u89 Z1479 89) 94),Z2368⟩,⟨⟨Z309,Z3240,Z309,Z309⟩,(R Z983 u81 81),(R u100 Z1798 100),(R Z2485 u104 104)⟩,⟨⟨Z477,Z3425,Z477,Z477⟩,(R u94 Z1138 94),(R (R Z2001 u40 40) u167 167),(R Z2705 u181 181)⟩⟩,⟨⟨⟨(R Z113 u131 131),Z2957,(R Z113 u131 131),(R Z113 u131 131)⟩,⟨Z647,Z3848,Z647,Z647⟩,(R u89 Z1370 89),(R u100 Z2254 100)⟩,⟨⟨Z250,Z3097,Z250,Z250⟩,(R Z826 u96 96),(R (R u94 Z1549 94) u96 96),Z2387⟩,⟨⟨Z332,Z3261,Z332,Z332⟩,Z1017,(R (R u100 Z1868 100) u116 116),(R u49 Z2527 49)⟩,⟨⟨(R Z510 u73 73),Z3503,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1185,(R Z2027 u104 104),Z2747⟩⟩,⟨⟨⟨Z152,Z2990,Z152,Z152⟩,⟨Z699,Z3897,Z699,Z699⟩,(R u32 Z1405 32),Z2272⟩,⟨⟨Z269,Z3135,Z269,Z269⟩,Z920,Z1571,Z2414⟩,⟨⟨Z351,(R Z3316 u96 96),Z351,Z351⟩,Z1051,(R (R Z1923 u97 97) u109 109),(R u49 Z2588 49)⟩,⟨⟨Z548,Z3632,Z548,Z548⟩,Z1233,(R u41 Z2124 41),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z594,Z3729,Z594,Z594⟩,Z1288,(R u41 Z2181 41)⟩,⟨⟨(R u100 Z186 100),Z3032,(R u100 Z186 100),(R u100 Z186 100)⟩,Z742,(R Z1443 u96 96),Z2341⟩,⟨⟨Z295,(R u94 Z3200 94),Z295,Z295⟩,Z955,(R u100 Z1754 100),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨(R Z401 u104 104),Z3380,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R Z1974 u104 104) u118 118),(R Z2652 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z2862 u24 24) u64 64) u184 184),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z622,Z3794,Z622,Z622⟩,(R u89 Z1324 89),Z2221⟩,⟨⟨(R u65 Z225 65),Z3066,(R u65 Z225 65),(R u65 Z225 65)⟩,Z776,(R u89 Z1486 89),Z2372⟩,⟨⟨Z316,Z3246,Z316,Z316⟩,Z989,Z1808,(R u49 Z2491 49)⟩,⟨⟨(R Z483 u9 9),Z3441,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1161,Z2015,(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2962,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3855,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u89 Z1380 89),(R u100 Z2258 100)⟩,⟨⟨Z257,(R Z3102 u116 116),Z257,Z257⟩,Z883,(R u32 Z1555 32),Z2391⟩,⟨⟨Z336,Z3292,Z336,Z336⟩,Z1029,Z1873,(R u49 Z2532 49)⟩,⟨⟨Z519,Z3521,Z519,Z519⟩,Z1191,(R u41 Z2086 41),Z2751⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2995 u121 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z704,Z3903,Z704,Z704⟩,Z1409,(R u41 Z2283 41)⟩,⟨⟨Z276,(R (R Z3156 u109 109) u121 121),Z276,Z276⟩,Z924,Z1595,Z2418⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z3320,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,(R Z1067 u17 17),Z1934,(R u113 Z2612 113)⟩,⟨⟨Z558,Z3641,Z558,Z558⟩,Z1240,(R Z2143 u170 170),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z603,Z3745,Z603,Z603⟩,(R u25 Z1296 25),(R u41 Z2186 41)⟩,⟨⟨(R u1 Z195 1),Z3042,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z748 u16 16) u143 143),(R u25 Z1459 25),Z2345⟩,⟨⟨Z300,Z3223,Z300,Z300⟩,Z967,(R Z1763 u97 97),Z2471⟩,⟨⟨(R Z405 u104 104),Z3390,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R (R Z1121 u24 24) u30 30) u150 150),Z1991,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z2866 u24 24) u40 40) u64 64) u184 184),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z632,Z3810,Z632,Z632⟩,(R u25 Z1345 25),Z2233⟩,⟨⟨(R u65 Z232 65),(R (R Z3074 u64 64) u188 188),(R u65 Z232 65),(R u65 Z232 65)⟩,Z808,(R u94 Z1535 94),(R Z2376 u109 109)⟩,⟨⟨Z320,Z3251,Z320,Z320⟩,Z1004,(R Z1817 u97 97),(R u113 Z2507 113)⟩,⟨⟨Z498,Z3447,Z498,Z498⟩,(R (R Z1171 u24 24) u151 151),Z2019,Z2736⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2970 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z678,Z3867,Z678,Z678⟩,Z1392,Z2262⟩,⟨⟨Z261,Z3107,Z261,Z261⟩,Z898,(R u32 Z1559 32),Z2398⟩,⟨⟨Z343,Z3298,Z343,Z343⟩,(R Z1038 u116 116),(R Z1896 u33 33),(R u113 Z2558 113)⟩,⟨⟨Z529,Z3553,Z529,Z529⟩,Z1196,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2755⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3004,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u94 Z711 94),Z3911,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u32 Z1413 32),(R u41 Z2293 41)⟩,⟨⟨Z283,Z3166,Z283,Z283⟩,Z928,Z1599,Z2428⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),Z3324,(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,Z1072,(R (R Z1946 u40 40) u166 166),(R u113 Z2616 113)⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,(R Z1249 u96 96),(R u105 Z2147 105),Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2815,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z579,Z3699,Z579,Z579⟩,(R u25 Z1257 25),(R u105 Z2153 105)⟩,⟨⟨Z179,Z3017,Z179,Z179⟩,Z724,Z1430,Z2331⟩,⟨⟨Z288,(R (R (R Z3182 u30 30) u64 64) u190 190),Z288,Z288⟩,Z941,(R (R Z1734 u33 33) u36 36),Z2435⟩,⟨⟨Z384,Z3351,Z384,Z384⟩,(R Z1093 u81 81),Z1955,Z2637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2834,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z614,Z3765,Z614,Z614⟩,(R u89 Z1316 89),(R u105 Z2200 105)⟩,⟨⟨(R u1 Z206 1),(R Z3048 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z763,(R (R Z1471 u30 30) u157 157),Z2354⟩,⟨⟨Z306,(R (R Z3234 u64 64) u191 191),Z306,Z306⟩,Z972,(R (R Z1789 u33 33) u36 36),(R Z2482 u104 104)⟩,⟨⟨Z474,Z3418,Z474,Z474⟩,(R u94 Z1129 94),(R (R Z1998 u40 40) u167 167),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2891 u104 104) u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z643 u9 9),Z3842,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1366 u155 155),(R Z2244 u36 36)⟩,⟨⟨Z244,Z3085,Z244,Z244⟩,Z818,(R u94 Z1546 94),Z2384⟩,⟨⟨Z329,Z3258,Z329,Z329⟩,(R (R Z1014 u24 24) u148 148),(R (R (R u100 Z1865 100) u104 104) u116 116),(R u49 Z2524 49)⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,Z1180,(R Z2024 u104 104),Z2744⟩⟩,⟨⟨⟨Z146,Z2986,Z146,Z146⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z3872,(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,Z1402,(R u100 Z2267 100)⟩,⟨⟨Z266,(R Z3130 u57 57),Z266,Z266⟩,(R Z904 u17 17),Z1567,Z2403⟩,⟨⟨Z348,(R Z3312 u96 96),Z348,Z348⟩,Z1044,Z1913,(R u49 Z2578 49)⟩,⟨⟨Z544,Z3561,Z544,Z544⟩,Z1228,(R u41 Z2121 41),Z2790⟩⟩⟩,⟨⟨⟨⟨Z35,Z2819,Z35,Z35⟩,⟨(R (R Z588 u16 16) u140 140),Z3706,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,(R u89 Z1273 89),(R u41 Z2172 41)⟩,⟨⟨(R u100 Z183 100),(R Z3025 u57 57),(R u100 Z183 100),(R u100 Z183 100)⟩,Z738,Z1440,Z2338⟩,⟨⟨Z292,(R u94 Z3191 94),Z292,Z292⟩,Z946,(R u100 Z1751 100),(R (R (R Z2458 u16 16) u64 64) u176 176)⟩,⟨⟨Z393,Z3372,Z393,Z393⟩,Z1102,(R (R Z1971 u104 104) u118 118),Z2646⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2840,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z618,Z3773,Z618,Z618⟩,(R u94 (R u89 Z1320 89) 94),(R u105 Z2210 105)⟩,⟨⟨(R u1 Z213 1),Z3054,(R u1 Z213 1),(R u1 Z213 1)⟩,Z773,(R u94 (R u89 Z1480 89) 94),Z2369⟩,⟨⟨Z310,Z3243,Z310,Z310⟩,(R Z984 u81 81),(R u100 Z1799 100),(R Z2486 u104 104)⟩,⟨⟨Z478,Z3427,Z478,Z478⟩,(R Z1144 u118 118),(R (R Z2002 u40 40) u167 167),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2958,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z658,Z3849,Z658,Z658⟩,(R u89 Z1371 89),Z2255⟩,⟨⟨Z251,(R Z3099 u116 116),Z251,Z251⟩,(R Z827 u96 96),(R (R u94 Z1550 94) u96 96),Z2388⟩,⟨⟨Z333,Z3262,Z333,Z333⟩,Z1018,(R (R (R u100 Z1869 100) u104 104) u116 116),(R u49 Z2529 49)⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,Z1186,(R Z2028 u104 104),Z2748⟩⟩,⟨⟨⟨Z153,Z2991,Z153,Z153⟩,⟨(R u94 Z700 94),Z3898,(R u94 Z700 94),(R u94 Z700 94)⟩,(R u32 Z1406 32),(R u41 Z2277 41)⟩,⟨⟨Z270,Z3140,Z270,Z270⟩,Z921,Z1573,Z2415⟩,⟨⟨Z352,Z3317,Z352,Z352⟩,Z1056,Z1924,(R u49 Z2589 49)⟩,⟨⟨Z555,Z3635,Z555,Z555⟩,Z1234,(R u41 Z2125 41),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z597,Z3730,Z597,Z597⟩,(R u25 Z1290 25),(R u41 Z2182 41)⟩,⟨⟨(R u100 Z187 100),Z3033,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z745 u16 16) u143 143),(R Z1446 u96 96),Z2342⟩,⟨⟨Z296,(R u94 Z3203 94),Z296,Z296⟩,Z956,Z1755,Z2464⟩,⟨⟨(R Z402 u104 104),Z3384,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R (R Z1117 u24 24) u30 30) u150 150),(R (R Z1976 u104 104) u118 118),Z2681⟩⟩,⟨⟨⟨Z87,(R (R (R Z2863 u24 24) u40 40) u184 184),Z87,Z87⟩,⟨Z626,Z3797,Z626,Z626⟩,Z1341,Z2223⟩,⟨⟨(R u65 Z226 65),Z3067,(R u65 Z226 65),(R u65 Z226 65)⟩,Z804,(R u89 Z1490 89),Z2373⟩,⟨⟨Z317,Z3247,Z317,Z317⟩,Z992,Z1809,(R u49 Z2495 49)⟩,⟨⟨(R Z484 u9 9),Z3443,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1164,Z2016,(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2964,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3856,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u89 Z1381 89),Z2259⟩,⟨⟨Z258,(R Z3103 u116 116),Z258,Z258⟩,Z894,(R u32 Z1556 32),Z2392⟩,⟨⟨Z340,Z3293,Z340,Z340⟩,Z1032,Z1874,(R Z2548 u178 178)⟩,⟨⟨Z520,Z3522,Z520,Z520⟩,Z1192,(R u41 Z2090 41),Z2752⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z2996 u121 121),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u94 Z705 94),Z3908,(R u94 Z705 94),(R u94 Z705 94)⟩,Z1410,(R u41 Z2287 41)⟩,⟨⟨Z277,(R (R Z3157 u109 109) u121 121),Z277,Z277⟩,Z925,Z1596,Z2425⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z3321,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,(R Z1068 u17 17),Z1943,(R u113 Z2613 113)⟩,⟨⟨(R Z559 u73 73),Z3644,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1243,(R u105 Z2144 105),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z608,Z3749,Z608,Z608⟩,(R u25 Z1297 25),(R Z2195 u171 171)⟩,⟨⟨(R u1 Z199 1),Z3043,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z749 u16 16) u143 143),(R u25 Z1460 25),Z2346⟩,⟨⟨Z302,Z3225,Z302,Z302⟩,Z968,Z1765,Z2473⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,(R u94 Z1123 94),Z1992,(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z634,Z3813,Z634,Z634⟩,(R u25 Z1352 25),Z2235⟩,⟨⟨(R u65 Z233 65),(R (R Z3075 u64 64) u188 188),(R u65 Z233 65),(R u65 Z233 65)⟩,Z810,(R u94 Z1536 94),(R Z2377 u109 109)⟩,⟨⟨Z322,Z3253,Z322,Z322⟩,Z1005,(R u100 Z1846 100),(R u113 Z2511 113)⟩,⟨⟨Z499,Z3449,Z499,Z499⟩,(R (R Z1172 u24 24) u151 151),Z2020,Z2737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z2971 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z680,Z3868,Z680,Z680⟩,Z1394,(R u100 Z2263 100)⟩,⟨⟨Z262,Z3108,Z262,Z262⟩,Z899,(R u32 Z1560 32),Z2399⟩,⟨⟨Z344,Z3301,Z344,Z344⟩,(R Z1039 u116 116),(R Z1897 u33 33),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z530,Z3555,Z530,Z530⟩,Z1197,Z2117,Z2757⟩⟩,⟨⟨⟨Z175,Z3005,Z175,Z175⟩,⟨(R u94 Z713 94),Z3914,(R u94 Z713 94),(R u94 Z713 94)⟩,Z1414,(R u41 Z2294 41)⟩,⟨⟨Z284,Z3175,Z284,Z284⟩,(R Z930 u81 81),(R Z1600 u96 96),(R Z2429 u109 109)⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),Z3325,(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,Z1078,(R (R Z1947 u40 40) u166 166),(R u113 Z2617 113)⟩,⟨⟨Z567,Z3665,Z567,Z567⟩,(R Z1251 u96 96),(R u105 Z2148 105),Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z580,Z3701,Z580,Z580⟩,(R u25 Z1261 25),Z2169⟩,⟨⟨(R u100 Z180 100),Z3018,(R u100 Z180 100),(R u100 Z180 100)⟩,Z735,Z1434,Z2332⟩,⟨⟨Z289,(R (R (R Z3184 u30 30) u64 64) u190 190),Z289,Z289⟩,Z942,(R (R Z1736 u33 33) u36 36),Z2436⟩,⟨⟨Z385,Z3352,Z385,Z385⟩,(R Z1094 u81 81),Z1957,Z2639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z615,Z3767,Z615,Z615⟩,(R u89 Z1317 89),(R u105 Z2207 105)⟩,⟨⟨(R u1 Z207 1),(R Z3049 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,Z766,(R u94 (R u89 Z1474 89) 94),Z2366⟩,⟨⟨Z307,(R (R Z3235 u64 64) u191 191),Z307,Z307⟩,Z980,(R u100 Z1796 100),(R Z2483 u104 104)⟩,⟨⟨Z475,Z3420,Z475,Z475⟩,(R u94 Z1132 94),(R (R Z1999 u40 40) u167 167),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z644 u9 9),Z3845,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1368 89),(R Z2245 u36 36)⟩,⟨⟨Z247,Z3090,Z247,Z247⟩,Z821,(R (R u94 Z1547 94) u96 96),Z2385⟩,⟨⟨Z330,Z3259,Z330,Z330⟩,(R (R Z1015 u24 24) u148 148),(R (R u100 Z1866 100) u104 104),(R u49 Z2525 49)⟩,⟨⟨(R Z506 u73 73),Z3496,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1182,(R Z2025 u104 104),Z2745⟩⟩,⟨⟨⟨Z147,Z2988,Z147,Z147⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),Z3893,(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,Z1403,Z2268⟩,⟨⟨Z267,(R Z3131 u57 57),Z267,Z267⟩,(R Z907 u17 17),Z1568,Z2408⟩,⟨⟨Z349,(R Z3313 u96 96),Z349,Z349⟩,Z1045,(R (R Z1918 u97 97) u109 109),(R u49 Z2579 49)⟩,⟨⟨Z545,Z3581,Z545,Z545⟩,Z1230,(R u41 Z2122 41),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z590 u16 16) u140 140),Z3725,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,(R u89 Z1277 89),(R u41 Z2173 41)⟩,⟨⟨Z184,Z3030,Z184,Z184⟩,Z739,(R Z1441 u96 96),Z2339⟩,⟨⟨Z293,(R u94 Z3194 94),Z293,Z293⟩,Z953,(R u100 Z1752 100),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176)⟩,⟨⟨Z396,Z3375,Z396,Z396⟩,Z1105,(R Z1972 u104 104),(R Z2649 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z620,Z3774,Z620,Z620⟩,(R u94 (R u89 Z1321 89) 94),(R u105 Z2211 105)⟩,⟨⟨(R Z218 u133 133),Z3055,(R Z218 u133 133),(R Z218 u133 133)⟩,Z774,(R u89 Z1484 89),Z2370⟩,⟨⟨Z314,Z3244,Z314,Z314⟩,(R Z986 u81 81),(R u100 Z1800 100),(R Z2487 u104 104)⟩,⟨⟨(R Z480 u9 9),Z3428,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1148,(R Z2003 u167 167),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2959,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3852,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u89 Z1378 89),Z2256⟩,⟨⟨Z255,(R Z3100 u116 116),Z255,Z255⟩,(R Z828 u96 96),(R (R u94 Z1552 94) u96 96),Z2389⟩,⟨⟨Z334,Z3263,Z334,Z334⟩,Z1020,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u49 Z2530 49)⟩,⟨⟨Z517,Z3506,Z517,Z517⟩,Z1187,Z2029,Z2749⟩⟩,⟨⟨⟨Z155,Z2992,Z155,Z155⟩,⟨Z702,Z3901,Z702,Z702⟩,(R u32 Z1407 32),(R u41 Z2281 41)⟩,⟨⟨Z272,Z3146,Z272,Z272⟩,Z922,Z1593,Z2416⟩,⟨⟨Z353,Z3318,Z353,Z353⟩,(R Z1063 u17 17),Z1932,(R u49 Z2590 49)⟩,⟨⟨Z556,Z3637,Z556,Z556⟩,Z1237,(R u41 Z2126 41),Z2795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z599,Z3732,Z599,Z599⟩,(R u25 Z1291 25),(R u41 Z2183 41)⟩,⟨⟨Z188,Z3034,Z188,Z188⟩,(R (R Z746 u16 16) u143 143),Z1447,Z2343⟩,⟨⟨Z298,(R Z3205 u118 118),Z298,Z298⟩,(R Z960 u17 17),Z1756,Z2465⟩,⟨⟨(R Z403 u104 104),Z3385,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1118 u24 24) u150 150),Z1977,(R u49 Z2682 49)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z2864 u24 24) u40 40) u64 64) u184 184),Z88,Z88⟩,⟨Z627,Z3799,Z627,Z627⟩,(R u25 Z1342 25),Z2229⟩,⟨⟨(R u65 Z227 65),Z3068,(R u65 Z227 65),(R u65 Z227 65)⟩,Z805,(R u89 Z1492 89),Z2374⟩,⟨⟨Z318,Z3248,Z318,Z318⟩,Z993,Z1810,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z496,Z3445,Z496,Z496⟩,(R (R Z1169 u24 24) u151 151),Z2017,(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2965,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,Z3865,Z671,Z671⟩,(R u89 Z1382 89),(R u100 Z2260 100)⟩,⟨⟨Z259,(R Z3104 u116 116),Z259,Z259⟩,Z895,(R u32 Z1557 32),Z2396⟩,⟨⟨Z341,Z3295,Z341,Z341⟩,Z1036,Z1875,(R u113 Z2556 113)⟩,⟨⟨Z521,Z3524,Z521,Z521⟩,Z1193,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2753⟩⟩,⟨⟨⟨Z172,(R Z2997 u121 121),Z172,Z172⟩,⟨(R u94 Z707 94),Z3909,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u32 Z1411 32),(R u41 Z2288 41)⟩,⟨⟨Z281,Z3158,Z281,Z281⟩,Z926,Z1597,Z2426⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),Z3322,(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,Z1070,Z1944,(R u113 Z2614 113)⟩,⟨⟨(R Z562 u73 73),Z3647,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1246,(R u105 Z2145 105),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z610,Z3753,Z610,Z610⟩,(R u25 Z1298 25),(R u105 Z2197 105)⟩,⟨⟨(R u1 Z200 1),Z3044,(R u1 Z200 1),(R u1 Z200 1)⟩,Z754,(R u25 Z1464 25),Z2347⟩,⟨⟨Z303,Z3227,Z303,Z303⟩,Z969,Z1784,Z2474⟩,⟨⟨Z470,Z3413,Z470,Z470⟩,Z1124,Z1993,(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z2887 u104 104) u116 116) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z639 u9 9),Z3821,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1355 25),Z2236⟩,⟨⟨(R u65 Z237 65),(R (R Z3077 u64 64) u188 188),(R u65 Z237 65),(R u65 Z237 65)⟩,Z812,(R u94 Z1543 94),(R Z2378 u109 109)⟩,⟨⟨Z323,Z3255,Z323,Z323⟩,(R (R Z1010 u24 24) u148 148),(R u100 Z1848 100),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z500,Z3488,Z500,Z500⟩,(R (R Z1173 u24 24) u151 151),Z2021,Z2738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2983,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z689,Z3869,Z689,Z689⟩,(R u32 Z1399 32),(R u100 Z2264 100)⟩,⟨⟨Z263,Z3109,Z263,Z263⟩,Z901,(R u32 Z1561 32),Z2400⟩,⟨⟨Z345,Z3302,Z345,Z345⟩,(R Z1040 u116 116),Z1900,Z2575⟩,⟨⟨(R Z536 u9 9),Z3557,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1198,(R u41 Z2118 41),Z2759⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3006,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u94 Z714 94),Z3915,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1418,(R u41 Z2295 41)⟩,⟨⟨Z285,(R (R Z3179 u64 64) u190 190),Z285,Z285⟩,(R Z933 u81 81),(R Z1601 u96 96),(R Z2430 u109 109)⟩,⟨⟨Z380,Z3326,Z380,Z380⟩,Z1082,(R (R Z1948 u40 40) u166 166),(R Z2626 u116 116)⟩,⟨⟨Z568,Z3668,Z568,Z568⟩,(R Z1252 u96 96),(R u105 Z2149 105),Z2806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700597 ok700597)
