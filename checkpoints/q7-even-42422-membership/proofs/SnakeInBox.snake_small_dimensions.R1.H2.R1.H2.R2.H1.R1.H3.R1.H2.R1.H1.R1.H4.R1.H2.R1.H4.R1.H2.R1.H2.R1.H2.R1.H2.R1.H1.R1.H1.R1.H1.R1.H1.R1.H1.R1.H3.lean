import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15101321431) (lf 57349) (lf 57349)) (node (lf 10256777044239291965446) (lf 1153058960070918334) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010555477762724118670) (lf 1245208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 57729259970569)) (node (node (lf 40134925950981) (lf 62129454243881) (lf 40134925950981) (lf 40134925950981)) (node (lf 981871590655615114) (lf 3490065) (lf 981871590655615114) (lf 981871590655615114)) (lf 4228309015) (lf 61029271330887)) (node (node (lf 42334217707533) (lf 132507192090831) (lf 42334217707533) (lf 42334217707533)) (node (lf 1026919682631049348) (lf 3277107) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12685107371) (lf 5973385237)) (node (node (lf 113811198697607) (lf 16577781943) (lf 113811198697607) (lf 113811198697607)) (node (lf 102816082665643) (lf 3244383) (lf 102816082665643) (lf 102816082665643)) (lf 175926223028280) (lf 123709622493385))) (node (node (node (lf 2483200005) (lf 123710025179345) (lf 2483200005) (lf 2483200005)) (node (lf 48929945346069) (lf 141304224751809) (lf 48929945346069) (lf 48929945346069)) (lf 106114751766697) (lf 972891882211819716)) (node (node (lf 110510650499205) (lf 1925227) (lf 110510650499205) (lf 110510650499205)) (node (lf 103364630364300) (lf 3490073) (lf 103364630364300) (lf 103364630364300)) (lf 9076653869361651826838) (lf 131406606491851)) (node (node (lf 95117487743109) (lf 1974385) (lf 95117487743109) (lf 95117487743109)) (node (lf 127005875364007) (lf 3440961) (lf 127005875364007) (lf 127005875364007)) (lf 106115557138605) (lf 5973401671)) (node (node (lf 97316511015053) (lf 136905775325369) (lf 97316511015053) (lf 97316511015053)) (node (lf 1351104630041640972) (lf 3391845) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 55530505183301) (lf 778331))) (node (node (node (lf 1543577607) (lf 15705358564) (lf 1543577607) (lf 1543577607)) (node (lf 101715094462601) (lf 3285391) (lf 101715094462601) (lf 101715094462601)) (lf 450613) (lf 12175328519692063694858)) (node (node (lf 1812045835) (lf 16980517099) (lf 1812045835) (lf 1812045835)) (node (lf 122606218076311) (lf 3195173) (lf 122606218076311) (lf 122606218076311)) (lf 66524816023577) (lf 132505178595529)) (node (node (lf 17043571204107) (lf 68727597867109) (lf 17043571204107) (lf 17043571204107)) (node (lf 10920724715757726105608) (lf 3408201) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356244527) (lf 16577716439)) (node (node (lf 15944596496389) (lf 139105067163867) (lf 15944596496389) (lf 15944596496389)) (node (lf 12684992677) (lf 3457393) (lf 12684992677) (lf 12684992677)) (lf 1026932878649892996) (lf 6510305309))) (node (node (node (lf 11208417415) (lf 7047274567) (lf 11208417415) (lf 11208417415)) (node (lf 32437673615371) (lf 3260681) (lf 32437673615371) (lf 32437673615371)) (lf 12416622757) (lf 114912724082885)) (node (node (lf 11476885643) (lf 1135039063198040268) (lf 11476885643) (lf 11476885643)) (node (lf 55528894308389) (lf 3309867) (lf 55528894308389) (lf 55528894308389)) (lf 106115288604825) (lf 8265082710607389065360)) (node (node (lf 81604190059559036492267526) (lf 139104664330421) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 792726454291169416) (lf 3162451) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691307167) (lf 66526426865737)) (node (node (lf 117110136348821) (lf 16980549821) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567594852366) (lf 3449251) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 127007486189767) (lf 12839492371139302883356)))) (node (node (node (node (lf 1106053) (lf 15101321375) (lf 1106053) (lf 1106053)) (node (lf 100615582834823) (lf 17249050873) (lf 100615582834823) (lf 100615582834823)) (node (lf 8781505959783715618958) (lf 1409068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12101532526851584983048)) (node (node (lf 40134926082057) (lf 66528037642341) (lf 40134926082057) (lf 40134926082057)) (node (lf 15944730714125) (lf 3277077) (lf 15944730714125) (lf 15944730714125)) (lf 7986405399) (lf 12322848423038629232654)) (node (node (lf 42334217805837) (lf 132507192058031) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628003282983) (lf 3178809) (lf 56628003282983) (lf 56628003282983)) (lf 12819325083) (lf 7852433477)) (node (node (lf 7600842263877932630150) (lf 2039929) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129204227498123) (lf 3408225) (lf 129204227498123) (lf 129204227498123)) (lf 106115557171377) (lf 119311307448473))) (node (node (node (lf 10000343173) (lf 123709958062288) (lf 10000343173) (lf 10000343173)) (node (lf 48929945329673) (lf 141303956250849) (lf 48929945329673) (lf 48929945329673)) (lf 132504104607917) (lf 972891882211819656)) (node (node (lf 92919001391241) (lf 8255266859) (lf 92919001391241) (lf 92919001391241)) (node (lf 34636696838159) (lf 3293467) (lf 34636696838159) (lf 34636696838159)) (lf 66524816023607) (lf 131405532684431)) (node (node (lf 112711552868493) (lf 24696987758) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981128999046) (lf 3547567) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 139101174472877) (lf 6376054855)) (node (node (lf 114910844559503) (lf 9445854497302812229816) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390292621) (lf 3178857) (lf 97318390292621) (lf 97318390292621)) (lf 55531042086981) (lf 6376087627))) (node (node (node (lf 4764852231) (lf 7047258149) (lf 4764852231) (lf 4764852231)) (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 1499317) (lf 120410282221707)) (node (node (lf 2885804043) (lf 16980467885) (lf 2885804043) (lf 2885804043)) (node (lf 122606218043535) (lf 3162407) (lf 122606218043535) (lf 122606218043535)) (lf 106115288719529) (lf 132505178595473)) (node (node (lf 25839664226311) (lf 66528305913909) (lf 25839664226311) (lf 25839664226311)) (node (lf 10920940896786378424328) (lf 3539273) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 35738356146207) (lf 16577650839)) (node (node (lf 46730922074117) (lf 16846250171) (lf 46730922074117) (lf 46730922074117)) (node (lf 34637770743847) (lf 3195253) (lf 34637770743847) (lf 34637770743847)) (lf 47834058006599) (lf 6510256205))) (node (node (node (lf 1122313) (lf 7986798663) (lf 1122313) (lf 1122313)) (node (lf 10404369013426366930954) (lf 3391755) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 12685058197) (lf 112713566560397)) (node (node (lf 1155085) (lf 1135035764260307116) (lf 1155085) (lf 1155085)) (node (lf 55528357404677) (lf 3457325) (lf 55528357404677) (lf 55528357404677)) (lf 7084382990303170461848) (lf 8855446076609772716176)) (node (node (lf 113809185431691) (lf 2023543) (lf 113809185431691) (lf 113809185431691)) (node (lf 1400875) (lf 3293523) (lf 1400875) (lf 1400875)) (lf 12819325103) (lf 53332287234073)) (node (node (lf 954862087250813060) (lf 17249001695) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015240155303) (lf 3187075) (lf 105015240155303) (lf 105015240155303)) (lf 127007083520135) (lf 53332690001999)))) (node (node (node (node (lf 1089541) (lf 14967038159) (lf 1089541) (lf 1089541)) (node (lf 118208171532423) (lf 17249018097) (lf 118208171532423) (lf 118208171532423)) (node (lf 97318524526737) (lf 1671244) (lf 97318524526737) (lf 97318524526737)) (lf 114912455614661)) (node (node (lf 84122371432583) (lf 66527500738601) (lf 84122371432583) (lf 84122371432583)) (node (lf 1279038238836817932) (lf 3211543) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12416639127) (lf 100949364644899552838074382)) (node (node (lf 81000834017453136196747268) (lf 16040943823) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10847144912192706764806) (lf 3473723) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16845856923) (lf 16443449557)) (node (node (lf 1187857) (lf 13872496543863466164312) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 3514795) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869299194305118384) (lf 136904298930329))) (node (node (node (lf 11074117765) (lf 140752589619408) (lf 11074117765) (lf 11074117765)) (node (lf 10330573011789929414664) (lf 9482761497348356702400) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132503030800529) (lf 58829174317131)) (node (node (lf 6198790635083801870468) (lf 2056427) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551816850382935736334) (lf 3490077) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953542185) (lf 8781650092566125297806)) (node (node (lf 112711552966797) (lf 16175194321) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 3293509) (lf 22542605918217) (lf 22542605918217)) (lf 139100905971869) (lf 5839052823)) (node (node (lf 114910844559497) (lf 2056315) (lf 114910844559497) (lf 114910844559497)) (node (lf 11611234469) (lf 3391851) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 16846151899))) (node (node (node (lf 79187223900077411688054791) (lf 13134604255219358924836) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 1053955576194228362)) (node (node (lf 80396297311661228071944203) (lf 16175112365) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 999903581552459918) (lf 3326247) (lf 999903581552459918) (lf 999903581552459918)) (lf 136901614297257) (lf 132506252353741)) (node (node (lf 43433863553039) (lf 13724936101521842143284) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716705222823) (lf 3342667) (lf 101716705222823) (lf 101716705222823)) (lf 11732417495893935570974) (lf 66526963769431)) (node (node (lf 86321931657349) (lf 208915598884980) (lf 86321931657349) (lf 86321931657349)) (node (lf 61027123585067) (lf 3162487) (lf 61027123585067) (lf 61027123585067)) (lf 56629748359175) (lf 6510190621))) (node (node (node (lf 22541666164743) (lf 16040911047) (lf 22541666164743) (lf 22541666164743)) (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (lf 16443154581) (lf 14027432077)) (node (node (lf 24740957888523) (lf 62129856929839) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119098552453) (lf 3408175) (lf 95119098552453) (lf 95119098552453)) (lf 1531963) (lf 1761493)) (node (node (lf 96217938927759) (lf 1684411688424226870) (lf 96217938927759) (lf 96217938927759)) (node (lf 32438613270539) (lf 3211609) (lf 32438613270539) (lf 32438613270539)) (lf 12819292319) (lf 103972048137830297584173080)) (node (node (lf 30238650343447) (lf 16846348527) (lf 30238650343447) (lf 30238650343447)) (node (lf 131404458762415) (lf 3309947) (lf 131404458762415) (lf 131404458762415)) (lf 963883583378350214) (lf 52232641437727)))) (node (node (node (node (lf 4630585349) (lf 8265145767599913156766) (lf 4630585349) (lf 4630585349)) (node (lf 963870386419851398) (lf 17248952513) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705)) (node (node (lf 110511187370119) (lf 62129453998121) (lf 110511187370119) (lf 110511187370119)) (node (lf 103914386137229) (lf 3375385) (lf 103914386137229) (lf 103914386137229)) (lf 16577454263) (lf 122609573945487)) (node (node (lf 95118293049483) (lf 16040911023) (lf 95118293049483) (lf 95118293049483)) (node (lf 127005338443943) (lf 3326271) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472891) (lf 16443416725)) (node (node (lf 1224988445433233416) (lf 13872496543862660726840) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1417261) (lf 3228003) (lf 1417261) (lf 1417261)) (lf 1153027620231119024) (lf 9150593986187843240088))) (node (node (node (lf 13221798021) (lf 194620672491620) (lf 13221798021) (lf 13221798021)) (node (lf 10330573028832560971784) (lf 3219847) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8855234388183685070992) (lf 50033081278475)) (node (node (lf 7379454317793767399558) (lf 16040943819) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10551960982613777367054) (lf 3473695) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524279119913) (lf 123709085573325)) (node (node (lf 7527046286980976582794) (lf 17248952497) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727112241161) (lf 3260743) (lf 57727112241161) (lf 57727112241161)) (lf 9298023808194401632412) (lf 14564384967)) (node (node (lf 936845489248256140) (lf 1702428286225432634) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318390243469) (lf 3342703) (lf 97318390243469) (lf 97318390243469)) (lf 125907571875973) (lf 16846119067))) (node (node (node (lf 13355786375) (lf 16443547813) (lf 13355786375) (lf 13355786375)) (node (lf 17044376608779) (lf 3424519) (lf 17044376608779) (lf 17044376608779)) (lf 3557072917) (lf 5167996997)) (node (node (lf 13624254603) (lf 16980418765) (lf 13624254603) (lf 13624254603)) (node (lf 29140078370853) (lf 3506473) (lf 29140078370853) (lf 29140078370853)) (lf 136902151184565) (lf 123709085524113)) (node (node (lf 25840603750407) (lf 136905641205973) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716168319113) (lf 3408207) (lf 101716168319113) (lf 101716168319113)) (lf 12953575611) (lf 66526426882073)) (node (node (lf 117108257235077) (lf 139105067245757) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585039) (lf 3309943) (lf 61027123585039) (lf 61027123585039)) (lf 12027736550504854519879) (lf 8389304349))) (node (node (node (lf 22541129293829) (lf 15503777959) (lf 22541129293829) (lf 22541129293829)) (node (lf 102815008776331) (lf 3375377) (lf 102815008776331) (lf 102815008776331)) (lf 3825655847) (lf 61028197556295)) (node (node (lf 24740152582149) (lf 61030076637231) (lf 24740152582149) (lf 24740152582149)) (node (lf 125905424130181) (lf 3522863) (lf 125905424130181) (lf 125905424130181)) (lf 3959775259) (lf 1744981)) (node (node (lf 113810124955787) (lf 136905775440087) (lf 113810124955787) (lf 113810124955787)) (node (lf 58827831894059) (lf 3178845) (lf 58827831894059) (lf 58827831894059)) (lf 175926223028280) (lf 123709622509721)) (node (node (lf 47830836371463) (lf 16577716415) (lf 47830836371463) (lf 47830836371463)) (node (lf 131403384971431) (lf 3473789) (lf 131403384971431) (lf 131403384971431)) (lf 48933166964805) (lf 123710025195727))))) (node (node (node (node (node (lf 90117) (lf 123710025162911) (lf 90117) (lf 90117)) (node (lf 87421443301511) (lf 1153058959534047422) (lf 87421443301511) (lf 87421443301511)) (node (lf 8781505959783715651750) (lf 1277980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57730333745161)) (node (node (lf 22541666230281) (lf 66527500755017) (lf 22541666230281) (lf 22541666230281)) (node (lf 981886983818403978) (lf 3522833) (lf 981886983818403978) (lf 981886983818403978)) (lf 7986470967) (lf 52232104501263)) (node (node (lf 24740957888517) (lf 132507192090799) (lf 24740957888517) (lf 24740957888517)) (node (lf 1368103) (lf 3309875) (lf 1368103) (lf 1368103)) (lf 12685107355) (lf 696389)) (node (node (lf 113811198828687) (lf 16577650871) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218878664843) (lf 3293535) (lf 96218878664843) (lf 96218878664843)) (lf 21475369016) (lf 136904298930389))) (node (node (node (lf 4630683653) (lf 141302345490649) (lf 4630683653) (lf 4630683653)) (node (lf 31337759301641) (lf 141304224686305) (lf 31337759301641) (lf 31337759301641)) (lf 97318390276241) (lf 7969930299079227113608)) (node (node (lf 92919001325701) (lf 8255299691) (lf 92919001325701) (lf 92919001325701)) (node (lf 846763051944411276) (lf 3522841) (lf 846763051944411276) (lf 846763051944411276)) (lf 1515577) (lf 122609439694991)) (node (node (lf 112709673787525) (lf 202317723713640) (lf 112709673787525) (lf 112709673787525)) (node (lf 127005338427527) (lf 3473729) (lf 127005338427527) (lf 127005338427527)) (lf 106115557138589) (lf 7986683991)) (node (node (lf 114908697059469) (lf 136905641107641) (lf 114908697059469) (lf 114908697059469)) (node (lf 164929764409356) (lf 3424613) (lf 164929764409356) (lf 164929764409356)) (lf 42336097181701) (lf 745547))) (node (node (node (lf 2617319431) (lf 1876069) (lf 2617319431) (lf 2617319431)) (node (lf 119307280507017) (lf 3293443) (lf 119307280507017) (lf 119307280507017)) (lf 483381) (lf 120410416455883)) (node (node (lf 2885787659) (lf 16175161549) (lf 2885787659) (lf 2885787659)) (node (lf 105014032031887) (lf 3260709) (lf 105014032031887) (lf 105014032031887)) (lf 66524279021593) (lf 114912858284177)) (node (node (lf 25839664226315) (lf 68727597867093) (lf 25839664226315) (lf 25839664226315)) (node (lf 10920940896786378440740) (lf 3424585) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 35738356244511) (lf 14967038103)) (node (node (lf 29139004497941) (lf 139105067163835) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611185293) (lf 3482023) (lf 11611185293) (lf 11611185293)) (lf 1026937276696404100) (lf 8389353549))) (node (node (node (lf 13355901063) (lf 7047274535) (lf 13355901063) (lf 13355901063)) (node (lf 50029859659787) (lf 3293449) (lf 50029859659787) (lf 50029859659787)) (lf 12416622741) (lf 14027432139)) (node (node (lf 13624369291) (lf 1135039063198040236) (lf 13624369291) (lf 13624369291)) (node (lf 55528088969221) (lf 3326251) (lf 55528088969221) (lf 55528088969221)) (lf 136902151184553) (lf 8855378520966094717072)) (node (node (lf 81605370723245044522893318) (lf 1135043461982748852) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828755251310133384) (lf 3195219) (lf 828755251310133384) (lf 828755251310133384)) (lf 12953575599) (lf 48933972287513)) (node (node (lf 117110136283269) (lf 1153060609606975676) (lf 117110136283269) (lf 117110136283269)) (node (lf 11142328850567594819598) (lf 3473785) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 113812943986823) (lf 1826911)))) (node (node (node (node (lf 1138821) (lf 14967070927) (lf 1138821) (lf 1138821)) (node (lf 118207768879239) (lf 17249050865) (lf 118207768879239) (lf 118207768879239)) (node (lf 8781505959233624260750) (lf 1425454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 99135754527523827993837576)) (node (node (lf 79790579942186610048679940) (lf 62129454227529) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1946378261) (lf 3293461) (lf 1946378261) (lf 1946378261)) (lf 93696104730989123407757334) (lf 12322920480632667160590)) (node (node (lf 80999653353768227677749252) (lf 16175194319) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56627600613383) (lf 3309881) (lf 56627600613383) (lf 56627600613383)) (lf 16845889723) (lf 5704818709)) (node (node (lf 7600842271574581174410) (lf 66528440295513) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 102816082649227) (lf 3440993) (lf 102816082649227) (lf 102816082649227)) (lf 141300197728441) (lf 136903762026649))) (node (node (node (lf 11074084997) (lf 140752589668568) (lf 11074084997) (lf 11074084997)) (node (lf 48932092846101) (lf 141303956250817) (lf 48932092846101) (lf 48932092846101)) (lf 132503030833297) (lf 972891882211803272)) (node (node (lf 110511187435657) (lf 7181262891) (lf 110511187435657) (lf 110511187435657)) (node (lf 52228882882575) (lf 3326235) (lf 52228882882575) (lf 52228882882575)) (lf 31339772715033) (lf 8781650092566125297862)) (node (node (lf 95118293049477) (lf 202317723713640) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035927981531652230) (lf 3178821) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 139101174472861) (lf 7986733143)) (node (node (lf 97316510998665) (lf 1121531563521802424) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686315) (lf 3211625) (lf 11879686315) (lf 11879686315)) (lf 11953940565910847266820) (lf 6376087579))) (node (node (node (lf 2617434119) (lf 7852564549) (lf 2617434119) (lf 2617434119)) (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (lf 1532085) (lf 129207314800843)) (node (node (lf 5033287691) (lf 15772262573) (lf 5033287691) (lf 5033287691)) (node (lf 855771350710796430) (lf 3211559) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115288719513) (lf 123709085556937)) (node (node (lf 43431850270727) (lf 68727329300533) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318121824421) (lf 3244363) (lf 97318121824421) (lf 97318121824421)) (lf 34638576082975) (lf 9076798002144061472918)) (node (node (lf 10182836931263069331460) (lf 16846119099) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 25841409253391) (lf 3277173) (lf 25841409253391) (lf 25841409253391)) (lf 56630151028807) (lf 8389402709))) (node (node (node (lf 13745036271623) (lf 6912794663) (lf 13745036271623) (lf 13745036271623)) (node (lf 10404369013426501148682) (lf 3457291) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 16443220149) (lf 13758980237)) (node (node (lf 15944059559947) (lf 1135039062795190444) (lf 15944059559947) (lf 15944059559947)) (node (lf 10773348927599102173188) (lf 3506477) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 9150449853405433594024) (lf 712789)) (node (node (lf 87420906365063) (lf 66528440279127) (lf 87420906365063) (lf 87420906365063)) (node (lf 32438747504683) (lf 3342675) (lf 32438747504683) (lf 32438747504683)) (lf 12819325087) (lf 66526963769369)) (node (node (lf 954862087519248516) (lf 17248936159) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318524477583) (lf 3219847) (lf 97318524477583) (lf 97318524477583)) (lf 127008023109831) (lf 53332690001951)))) (node (node (node (node (lf 872488965) (lf 122609976598687) (lf 872488965) (lf 872488965)) (node (lf 118209782210711) (lf 17249018081) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 1687630) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125765)) (node (node (lf 92918464454791) (lf 57731139051561) (lf 92918464454791) (lf 92918464454791)) (node (lf 86322065875085) (lf 3277079) (lf 86322065875085) (lf 86322065875085)) (lf 16577405111) (lf 131405666967755)) (node (node (lf 86321394720907) (lf 16040943791) (lf 86321394720907) (lf 86321394720907)) (node (lf 10847144912193109417990) (lf 3211583) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9224227824150619963546) (lf 14564368533)) (node (node (lf 9346855575561) (lf 13872496543863466164280) (lf 9346855575561) (lf 9346855575561)) (node (lf 1053937981860438154) (lf 3539297) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9445602264933595545776) (lf 136903761928345))) (node (node (node (lf 13221601413) (lf 843877) (lf 13221601413) (lf 13221601413)) (node (lf 10330573028832560988180) (lf 3162371) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 132504104607889) (lf 43435877294091)) (node (node (lf 7379382255801213173892) (lf 1925323) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960965571011592206) (lf 3359007) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 35737953542169) (lf 8781650092566125265038)) (node (node (lf 6346382602072256233604) (lf 16175194289) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727112241189) (lf 3342661) (lf 57727112241189) (lf 57727112241189)) (lf 139100905906333) (lf 7986667543)) (node (node (lf 792713258540826760) (lf 68727732002907) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915460059277) (lf 3162479) (lf 103915460059277) (lf 103915460059277)) (lf 112713432342661) (lf 14967070875))) (node (node (node (lf 9597689991) (lf 2007269) (lf 9597689991) (lf 9597689991)) (node (lf 972878684850667656) (lf 3547567) (lf 972878684850667656) (lf 972878684850667656)) (lf 3825639461) (lf 1053962173263995018)) (node (node (lf 9597722763) (lf 16980517069) (lf 9597722763) (lf 9597722763)) (node (lf 999903581552427150) (lf 3408169) (lf 999903581552427150) (lf 999903581552427150)) (lf 136901614297241) (lf 123709085556881)) (node (node (lf 25840603750411) (lf 139104933028069) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318121824393) (lf 3391821) (lf 97318121824393) (lf 97318121824393)) (lf 11732412989545260630046) (lf 53332287348761)) (node (node (lf 99516339658901) (lf 17249050875) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810447) (lf 3211639) (lf 61026049810447) (lf 61026049810447)) (lf 56630687948871) (lf 8389402653))) (node (node (node (lf 40133852209159) (lf 16040911015) (lf 40133852209159) (lf 40133852209159)) (node (lf 102814874558603) (lf 3326221) (lf 102814874558603) (lf 102814874558603)) (lf 9002857885867424645268) (lf 13758931085)) (node (node (lf 42333143932939) (lf 62129856897103) (lf 42333143932939) (lf 42333143932939)) (node (lf 125905692598437) (lf 3440943) (lf 125905692598437) (lf 125905692598437)) (lf 4228341803) (lf 1794261)) (node (node (lf 113810124972175) (lf 16712130791) (lf 113810124972175) (lf 113810124972175)) (node (lf 58827831877675) (lf 3277145) (lf 58827831877675) (lf 58827831877675)) (lf 12819226783) (lf 103972048106303450790821912)) (node (node (lf 47830836387863) (lf 16846348511) (lf 47830836387863) (lf 47830836387863)) (node (lf 131403519221903) (lf 3342715) (lf 131403519221903) (lf 131403519221903)) (lf 1035945575462789254) (lf 12913153249393756520526)))) (node (node (node (node (lf 1409392645) (lf 1843297) (lf 1409392645) (lf 1409392645)) (node (lf 1253401) (lf 17248821441) (lf 1253401) (lf 1253401)) (node (lf 106114751783057) (lf 2064508) (lf 106114751783057) (lf 106114751783057)) (lf 114912455598217)) (node (node (lf 110512261111943) (lf 66527500509225) (lf 110512261111943) (lf 110512261111943)) (node (lf 846763051944411276) (lf 3408153) (lf 846763051944411276) (lf 846763051944411276)) (lf 12282290327) (lf 131405666967695)) (node (node (lf 112710479093899) (lf 131407143362735) (lf 112710479093899) (lf 112710479093899)) (node (lf 100616656707719) (lf 3350935) (lf 100616656707719) (lf 100616656707719)) (lf 103916399599773) (lf 1098997070629994644)) (node (node (lf 149534722342924) (lf 13872496542763149099064) (lf 149534722342924) (lf 149534722342924)) (node (lf 24741897609229) (lf 3260771) (lf 24741897609229) (lf 24741897609229)) (lf 1153027620096901296) (lf 9150562459341049888920))) (node (node (node (lf 7231862348606289805445) (lf 1892581) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320592) (lf 58829174300683)) (node (node (lf 7379454317793767399556) (lf 16040943787) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 86441664369572064459407374) (lf 3490079) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 66524279119897) (lf 132505178595533)) (node (node (lf 7527046286980775231620) (lf 16174948529) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31338833158153) (lf 3293511) (lf 31338833158153) (lf 31338833158153)) (lf 9298010295745849426076) (lf 16577667287)) (node (node (lf 936845489248256136) (lf 16980599019) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879686309) (lf 3375473) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 1126021967331803290))) (node (node (node (lf 10134610055) (lf 15369543845) (lf 10134610055) (lf 10134610055)) (node (lf 32437673631771) (lf 3457287) (lf 32437673631771) (lf 32437673631771)) (lf 7852171301) (lf 5167996941)) (node (node (lf 10403045515) (lf 16980418733) (lf 10403045515) (lf 10403045515)) (node (lf 24741763391493) (lf 3522857) (lf 24741763391493) (lf 24741763391493)) (lf 101716973658265) (lf 132505178546321)) (node (node (lf 43432789794823) (lf 136905641205941) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716705222793) (lf 3457359) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 53332287332425)) (node (node (lf 117110136316053) (lf 16980598973) (lf 117110136316053) (lf 117110136316053)) (node (lf 11142112669538808283150) (lf 3342711) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 12027736550504451858438) (lf 8389238813))) (node (node (node (lf 40133315338245) (lf 1108016365720617126) (lf 40133315338245) (lf 40133315338245)) (node (lf 120407194820747) (lf 3408145) (lf 120407194820747) (lf 120407194820747)) (lf 3825655831) (lf 43435743043599)) (node (node (lf 42332338626565) (lf 61029808201775) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682631073957) (lf 3162419) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8254873643) (lf 729173)) (node (node (lf 113811198697611) (lf 136905775440055) (lf 113811198697611) (lf 113811198697611)) (node (lf 58827026554891) (lf 3244381) (lf 58827026554891) (lf 58827026554891)) (lf 175926223028280) (lf 136903762043081)) (node (node (lf 47832447049751) (lf 16040845503) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015105872015) (lf 3539325) (lf 105015105872015) (lf 105015105872015)) (lf 57729259987013) (lf 15101321435))))) (node (node (node (node (node (lf 90119) (lf 15101321423) (lf 90119) (lf 90119)) (node (lf 100615985504407) (lf 1153056760510791870) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781442908838841073806) (lf 1294366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12101532535098123534404)) (node (node (lf 40133852274697) (lf 66527500754985) (lf 40133852274697) (lf 40133852274697)) (node (lf 981886983952621706) (lf 3178773) (lf 981886983952621706) (lf 981886983952621706)) (lf 3691307031) (lf 61029271330831)) (node (node (lf 42333143932933) (lf 16175194343) (lf 42333143932933) (lf 42333143932933)) (node (lf 30239724216359) (lf 3326259) (lf 30239724216359) (lf 30239724216359)) (lf 16845873339) (lf 958549)) (node (node (lf 6420178585566483398790) (lf 135805189939383) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 129204361732267) (lf 3318163) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 123709622493337))) (node (node (node (lf 4630814725) (lf 141302345441489) (lf 4630814725) (lf 4630814725)) (node (lf 48932092846103) (lf 141304224686273) (lf 48932092846103) (lf 48932092846103)) (lf 132503030833321) (lf 936859236700815496)) (node (node (lf 110511187370117) (lf 7449960523) (lf 110511187370117) (lf 110511187370117)) (node (lf 103364630315148) (lf 3244315) (lf 103364630315148) (lf 103364630315148)) (lf 35737953558569) (lf 131405532717199)) (node (node (lf 95118293082253) (lf 202317723713640) (lf 95118293082253) (lf 95118293082253)) (node (lf 819750800968704134) (lf 3506497) (lf 819750800968704134) (lf 819750800968704134)) (lf 139101174472885) (lf 5973401623)) (node (node (lf 97316511015049) (lf 1153058410315284696) (lf 97316511015049) (lf 97316511015049)) (node (lf 164929764360204) (lf 3457381) (lf 164929764360204) (lf 164929764360204)) (lf 46734143692805) (lf 1007707))) (node (node (node (lf 4764803079) (lf 7852597349) (lf 4764803079) (lf 4764803079)) (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 483383) (lf 129206509478091)) (node (node (lf 5033271307) (lf 16175161517) (lf 5033271307) (lf 5033271307)) (node (lf 122606218076303) (lf 3309861) (lf 122606218076303) (lf 122606218076303)) (lf 94298575369917379513745432) (lf 132506252353743)) (node (node (lf 43431850270731) (lf 68727597867061) (lf 43431850270731) (lf 43431850270731)) (node (lf 10920940888539839889416) (lf 3457353) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 35738356211759) (lf 16577650887)) (node (node (lf 46731190542357) (lf 139105067032763) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936768500368374268044) (lf 3506545) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1026937276964839556) (lf 6107537437))) (node (node (node (lf 13356032135) (lf 7986864231) (lf 13356032135) (lf 13356032135)) (node (lf 50031738740763) (lf 3326217) (lf 50031738740763) (lf 50031738740763)) (lf 16443187381) (lf 114912724082829)) (node (node (lf 13624500363) (lf 1080992568731861164) (lf 13624500363) (lf 13624500363)) (node (lf 29140078338053) (lf 3375405) (lf 29140078338053) (lf 29140078338053)) (lf 136902151184537) (lf 8855446076609906966672)) (node (node (lf 87420906365067) (lf 1117027413064843444) (lf 87420906365067) (lf 87420906365067)) (node (lf 828759099802173576) (lf 3227987) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953575583) (lf 66526426865689)) (node (node (lf 954848893111279748) (lf 17249034463) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318524510375) (lf 3506553) (lf 97318524510375) (lf 97318524510375)) (lf 127008023060679) (lf 53332690034767)))) (node (node (node (node (lf 1138823) (lf 122610245034143) (lf 1138823) (lf 1138823)) (node (lf 118209782161559) (lf 17249050849) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524526761) (lf 1572928) (lf 97318524526761) (lf 97318524526761)) (lf 12101532535098123534344)) (node (node (lf 79791760605864921497911300) (lf 62129454227497) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1946378253) (lf 3326229) (lf 1946378253) (lf 1946378253)) (lf 12819308727) (lf 12322920488879339945998)) (node (node (lf 81000833945388945089052676) (lf 16175194287) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239724199943) (lf 3359035) (lf 30239724199943) (lf 30239724199943)) (lf 12550758555) (lf 7852433429)) (node (node (lf 7600842271574581174406) (lf 66528306077785) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 129205167055019) (lf 3473761) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728433) (lf 136904298930377))) (node (node (node (lf 13221568645) (lf 140752589668560) (lf 13221568645) (lf 13221568645)) (node (lf 48932092846089) (lf 141303956119745) (lf 48932092846089) (lf 48932092846089)) (lf 106114751733905) (lf 1663051)) (node (node (lf 110512261177481) (lf 13355992209000575352874) (lf 110512261177481) (lf 110512261177481)) (node (lf 52231030431767) (lf 3391773) (lf 52231030431767) (lf 52231030431767)) (lf 66524279136297) (lf 8191291231262545068174)) (node (node (lf 112710479093893) (lf 24696987752) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 3195205) (lf 1384489) (lf 1384489)) (lf 103915996946589) (lf 6376054807)) (node (node (lf 114908697043081) (lf 1153058410315055288) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915460059301) (lf 3309929) (lf 103915460059301) (lf 103915460059301)) (lf 11953940565911115702276) (lf 6107521051))) (node (node (node (lf 4764917767) (lf 7852564517) (lf 4764917767) (lf 4764917767)) (node (lf 972861642219094152) (lf 3449251) (lf 972861642219094152) (lf 972861642219094152)) (lf 1532087) (lf 120410416439435)) (node (node (lf 2885902347) (lf 16980517093) (lf 2885902347) (lf 2885902347)) (node (lf 999886538786652302) (lf 3260711) (lf 999886538786652302) (lf 999886538786652302)) (lf 136902151184567) (lf 132505178579145)) (node (node (lf 25840603766799) (lf 13724936103172250435636) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716168335525) (lf 3260747) (lf 101716168335525) (lf 101716168335525)) (lf 34638307647519) (lf 1777753)) (node (node (lf 10182981059645284720644) (lf 1135045110511911098) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 61026049810471) (lf 3309941) (lf 61026049810471) (lf 61026049810471)) (lf 43435608825863) (lf 6510256157))) (node (node (node (lf 22541129293831) (lf 108203214782563847118569510) (lf 22541129293831) (lf 22541129293831)) (node (lf 87421711769739) (lf 3178765) (lf 87421711769739) (lf 87421711769739)) (lf 12148056213) (lf 14027432133)) (node (node (lf 24740152582155) (lf 1957999) (lf 24740152582155) (lf 24740152582155)) (node (lf 10773348927599370608644) (lf 3522861) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9150449853405433594008) (lf 745559)) (node (node (lf 96216999387271) (lf 66528440148023) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841543503883) (lf 3359063) (lf 25841543503883) (lf 25841543503883)) (lf 105015642808479) (lf 66526426767385)) (node (node (lf 1237015) (lf 17248936127) (lf 1237015) (lf 1237015)) (node (lf 131403519221927) (lf 3244411) (lf 131403519221927) (lf 131403519221927)) (lf 118211393151111) (lf 53332689936415)))) (node (node (node (node (lf 1409359877) (lf 14967038111) (lf 1409359877) (lf 1409359877)) (node (lf 963857191877664902) (lf 17249018049) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751783081) (lf 1835104) (lf 106114751783081) (lf 106114751783081)) (lf 110514274869385)) (node (node (lf 110510650499207) (lf 66528037642313) (lf 110510650499207) (lf 110510650499207)) (node (lf 103914386186389) (lf 3293463) (lf 103914386186389) (lf 103914386186389)) (lf 12819292327) (lf 114912858300559)) (node (node (lf 95117487743115) (lf 131407411798191) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617059377319) (lf 3277119) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187757) (lf 16443416773)) (node (node (lf 1224988445433233416) (lf 13872496543863466033208) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1053944578930204810) (lf 3162467) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1153027620231151800) (lf 9150593986187843240136))) (node (node (node (lf 11074183301) (lf 876645) (lf 11074183301) (lf 11074183301)) (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7084346957107568115856) (lf 50032947060747)) (node (node (lf 7379454313395251101828) (lf 1925291) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10551960982613777399830) (lf 3408159) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66524816023605) (lf 8781650092016033906830)) (node (node (lf 7526974222789667537028) (lf 132507191877809) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31338833174537) (lf 3162439) (lf 31338833174537) (lf 31338833174537)) (lf 7084401006900703232156) (lf 103367511432038939215052822)) (node (node (lf 936828446616682632) (lf 68727732002875) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12684992683) (lf 3244399) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 16846119115))) (node (node (node (lf 10134560903) (lf 1876165) (lf 10134560903) (lf 10134560903)) (node (lf 972878684850651272) (lf 3358983) (lf 972878684850651272) (lf 972878684850651272)) (lf 3825639445) (lf 1053962173398212746)) (node (node (lf 10403029131) (lf 16980517037) (lf 10403029131) (lf 10403029131)) (node (lf 8191210140077751713934) (lf 3424553) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115288703145) (lf 132505178579089)) (node (node (lf 43432789794827) (lf 139104933028053) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716168335497) (lf 3539277) (lf 101716168335497) (lf 101716168335497)) (lf 106115691405487) (lf 66526426882121)) (node (node (lf 117108525703317) (lf 141304224768189) (lf 117108525703317) (lf 117108525703317)) (node (lf 61027123585063) (lf 3252619) (lf 61027123585063) (lf 61027123585063)) (lf 47834057990151) (lf 8389304397))) (node (node (node (lf 40134925950983) (lf 16577781959) (lf 40134925950983) (lf 40134925950983)) (node (lf 120407060603019) (lf 3211535) (lf 120407060603019) (lf 120407060603019)) (lf 1499191) (lf 936861435992506508)) (node (node (lf 42334217674763) (lf 62129856897071) (lf 42334217674763) (lf 42334217674763)) (node (lf 99517145063557) (lf 3457327) (lf 99517145063557) (lf 99517145063557)) (lf 4228341787) (lf 1794263)) (node (node (lf 113811198713999) (lf 16712130775) (lf 113811198713999) (lf 113811198713999)) (node (lf 58826892337163) (lf 3293529) (lf 58826892337163) (lf 58826892337163)) (lf 7084410014100092207262) (lf 123709622509769)) (node (node (lf 47832447000599) (lf 16846348479) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015105904807) (lf 3391869) (lf 105015105904807) (lf 105015105904807)) (lf 1035945575865442438) (lf 12913153249393756520478)))) (node (node (node (node (lf 2483134469) (lf 6510338137) (lf 2483134469) (lf 2483134469)) (node (lf 13745439023113) (lf 141304224751857) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607919) (lf 119310502109321)) (node (node (lf 84122371432581) (lf 108807751488355205487820840) (lf 84122371432581) (lf 84122371432581)) (node (lf 86321998758028) (lf 3424537) (lf 86321998758028) (lf 86321998758028)) (lf 16577388711) (lf 131405532717255)) (node (node (lf 112711552835723) (lf 16040714415) (lf 112711552835723) (lf 112711552835723)) (node (lf 127005875314855) (lf 3375425) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021037) (lf 1761367)) (node (node (lf 149534722342920) (lf 136905775554777) (lf 149534722342920) (lf 149534722342920)) (node (lf 1351104630041640972) (lf 3309923) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1613893) (lf 9150593986187843141784))) (node (node (node (lf 1105927) (lf 1925349) (lf 1105927) (lf 1105927)) (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827497287824) (lf 12175328519692063703115)) (node (node (lf 1138699) (lf 16846250155) (lf 1138699) (lf 1138699)) (node (lf 87421577519247) (lf 3522847) (lf 87421577519247) (lf 87421577519247)) (lf 35737953443865) (lf 114912858316945)) (node (node (lf 7527046286980976582788) (lf 1153054011731607728) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 57728185999397) (lf 3342663) (lf 57728185999397) (lf 57728185999397)) (lf 9298023808193998979228) (lf 14564384919)) (node (node (lf 936845489248239752) (lf 16980599003) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685025453) (lf 3408241) (lf 12685025453) (lf 12685025453)) (lf 117111747289221) (lf 6510305357))) (node (node (node (lf 11208351879) (lf 1892455) (lf 11208351879) (lf 11208351879)) (node (lf 50029859676187) (lf 3490055) (lf 50029859676187) (lf 50029859676187)) (lf 7852171285) (lf 5167947789)) (node (node (lf 11476787339) (lf 15369609389) (lf 11476787339) (lf 11476787339)) (node (lf 55528357437477) (lf 3244331) (lf 55528357437477) (lf 55528357437477)) (lf 136901614280873) (lf 132506252353681)) (node (node (lf 43433863536647) (lf 136905641074869) (lf 43433863536647) (lf 43433863536647)) (node (lf 6789194545579406164104) (lf 3490127) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 66526963769429)) (node (node (lf 99516339626117) (lf 17249050869) (lf 99516339626117) (lf 99516339626117)) (node (lf 11142328850567594852390) (lf 3408249) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12027736550504854511622) (lf 12839366270349736509468))) (node (node (node (lf 22541666164741) (lf 66528037642343) (lf 22541666164741) (lf 22541666164741)) (node (lf 120409073901723) (lf 3440913) (lf 120409073901723) (lf 120409073901723)) (lf 7986421815) (lf 61029271330891)) (node (node (lf 24740957921293) (lf 13503516619794991923246) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284316102788) (lf 3195187) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 11585104751532957843482) (lf 5973385285)) (node (node (lf 96217938911367) (lf 136905775308983) (lf 96217938911367) (lf 96217938911367)) (node (lf 10994736881380184383498) (lf 3342685) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 175926223028280) (lf 119311441666201)) (node (node (lf 10256632915856673923078) (lf 1153058960071049438) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 131404458746023) (lf 3383707) (lf 131404458746023) (lf 131404458746023)) (lf 57730333745223) (lf 123710025195679))))) (node (node (node (node (node (lf 141837671120900) (lf 123710025097375) (lf 141837671120900) (lf 141837671120900)) (node (lf 118208171548823) (lf 1126035162746568894) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651726) (lf 1376296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12101460469257547055112)) (node (node (lf 40134926016521) (lf 57731273269289) (lf 40134926016521) (lf 40134926016521)) (node (lf 1286173) (lf 3227925) (lf 1286173) (lf 1286173)) (lf 7986405415) (lf 12322920488879339946054)) (node (node (lf 42334217674757) (lf 132507192058063) (lf 42334217674757) (lf 42334217674757)) (node (lf 25841275035655) (lf 3473719) (lf 25841275035655) (lf 25841275035655)) (lf 12819325099) (lf 696341)) (node (node (lf 7600770206283894702214) (lf 1117028512710705334) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102815948431499) (lf 3375457) (lf 102815948431499) (lf 102815948431499)) (lf 106115691389105) (lf 136903762026697))) (node (node (node (lf 9463472261) (lf 1153045214564909264) (lf 9463472261) (lf 9463472261)) (node (lf 31337759285257) (lf 141304224555201) (lf 31337759285257) (lf 31337759285257)) (lf 106114751766673) (lf 972888033719779464)) (node (node (lf 110512261111941) (lf 7449960491) (lf 110512261111941) (lf 110512261111941)) (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 122609439662223)) (node (node (lf 112710479126669) (lf 202317723713640) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583082487942) (lf 3522881) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557073053) (lf 52232775720983)) (node (node (lf 114908697059465) (lf 1153058410315284664) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915728511147) (lf 3359079) (lf 103915728511147) (lf 103915728511147)) (lf 55530236715013) (lf 745499))) (node (node (node (lf 1543626759) (lf 7047258181) (lf 1543626759) (lf 1543626759)) (node (lf 119307280490633) (lf 3326211) (lf 119307280490633) (lf 119307280490633)) (lf 168229171806260) (lf 113813212455051)) (node (node (lf 1812062219) (lf 16980467917) (lf 1812062219) (lf 1812062219)) (node (lf 105014031999119) (lf 3326245) (lf 105014031999119) (lf 105014031999119)) (lf 94300641405253634983526424) (lf 123709085573265)) (node (node (lf 17043571204103) (lf 66528306044981) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920940896786378440712) (lf 3490121) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 35738356211743) (lf 14430036119)) (node (node (lf 29138736029701) (lf 16846250203) (lf 29138736029701) (lf 29138736029701)) (node (lf 1433647) (lf 3539313) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 8389353501))) (node (node (node (lf 7305658333200028598407) (lf 7449927751) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10404369013426501156891) (lf 3358987) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685058213) (lf 13758980293)) (node (node (lf 7453250302387237781643) (lf 1135039063197843628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528894341157) (lf 3391789) (lf 55528894341157) (lf 55528894341157)) (lf 136901614182553) (lf 8855446076609906933904)) (node (node (lf 96216999387275) (lf 1135041811574325428) (lf 96216999387275) (lf 96216999387275)) (node (lf 828759099802157192) (lf 3277139) (lf 828759099802157192) (lf 828759099802157192)) (lf 105015911243935) (lf 66526963769417)) (node (node (lf 954862087519273109) (lf 17249034431) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 131403519221931) (lf 3539321) (lf 131403519221931) (lf 131403519221931)) (lf 118210990497927) (lf 53332690034719)))) (node (node (node (node (lf 9262121092) (lf 14967070879) (lf 9262121092) (lf 9262121092)) (node (lf 100615985488007) (lf 17249050817) (lf 100615985488007) (lf 100615985488007)) (node (lf 106114751783085) (lf 1638472) (lf 106114751783085) (lf 106114751783085)) (lf 12101532535098123517960)) (node (node (lf 79791760605869319544422404) (lf 66527500738633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1946329101) (lf 3162391) (lf 1946329101) (lf 1946329101)) (lf 12416639143) (lf 12322920488879339913230)) (node (node (lf 81000834017446539126980612) (lf 132507191861423) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109426215) (lf 3391803) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 16845856939) (lf 14564368581)) (node (node (lf 7600842271574514024582) (lf 66527500640313) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129204361715851) (lf 3490145) (lf 129204361715851) (lf 129204361715851)) (lf 141300197695665) (lf 123709622395033))) (node (node (node (lf 10000375941) (lf 1153045214564909264) (lf 10000375941) (lf 10000375941)) (node (lf 10330428896601853558792) (lf 141303419248833) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132504104607913) (lf 50033081294923)) (node (node (lf 110512261243017) (lf 1958123) (lf 110512261243017) (lf 110512261243017)) (node (lf 52231030431759) (lf 3473693) (lf 52231030431759) (lf 52231030431759)) (lf 66524279136281) (lf 8781587041621250719886)) (node (node (lf 112711552835717) (lf 17248952559) (lf 112711552835717) (lf 112711552835717)) (node (lf 31338833174565) (lf 3260741) (lf 31338833174565) (lf 31338833174565)) (lf 139100905971885) (lf 7986667591)) (node (node (lf 114910844559501) (lf 1153058410180837560) (lf 114910844559501) (lf 114910844559501)) (node (lf 95119232770189) (lf 3342697) (lf 95119232770189) (lf 95119232770189)) (lf 117111747322053) (lf 14967070923))) (node (node (node (lf 4765048839) (lf 6778560549) (lf 4765048839) (lf 4765048839)) (node (lf 972878684850667668) (lf 3482023) (lf 972878684850667668) (lf 972878684850667668)) (lf 12483739828) (lf 1053962173398221003)) (node (node (lf 5033517067) (lf 16175112397) (lf 5033517067) (lf 5033517067)) (node (lf 999903581552459926) (lf 3309863) (lf 999903581552459926) (lf 999903581552459926)) (lf 101717107875993) (lf 114912724066449)) (node (node (lf 43432789811215) (lf 13724918087123332661300) (lf 43432789811215) (lf 43432789811215)) (node (lf 92919941079177) (lf 3293515) (lf 92919941079177) (lf 92919941079177)) (lf 11732417495893935570990) (lf 53332287348809)) (node (node (lf 10182981059645553156100) (lf 2072701) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34637770743823) (lf 3342709) (lf 34637770743823) (lf 34637770743823)) (lf 47833655336967) (lf 8389402701))) (node (node (node (lf 40133315338247) (lf 16577847527) (lf 40133315338247) (lf 40133315338247)) (node (lf 102815008792731) (lf 3244301) (lf 102815008792731) (lf 102815008792731)) (lf 16443154597) (lf 114912724033677)) (node (node (lf 42332338626571) (lf 62129856929871) (lf 42332338626571) (lf 42332338626571)) (node (lf 99517413531813) (lf 3359023) (lf 99517413531813) (lf 99517413531813)) (lf 9150418326558640242840) (lf 185823505596500)) (node (node (lf 113809185431687) (lf 1684412239321022518) (lf 113809185431687) (lf 113809185431687)) (node (lf 58827026571307) (lf 3424599) (lf 58827026571307) (lf 58827026571307)) (lf 12819292335) (lf 103971162662587912732344344)) (node (node (lf 17044108140551) (lf 17248805055) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015240155279) (lf 3277179) (lf 105015240155279) (lf 105015240155279)) (lf 127007486173319) (lf 52232909873183)))) (node (node (node (node (lf 2483101701) (lf 14966972575) (lf 2483101701) (lf 2483101701)) (node (lf 963870386017198214) (lf 17248952545) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97318524493969) (lf 1966192) (lf 97318524493969) (lf 97318524493969)) (lf 114912455614601)) (node (node (lf 92919001325703) (lf 66528037642281) (lf 92919001325703) (lf 92919001325703)) (node (lf 103914386186381) (lf 3326231) (lf 103914386186381) (lf 103914386186381)) (lf 12819292311) (lf 122609573945543)) (node (node (lf 112709673787531) (lf 16040911055) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218610196615) (lf 3309887) (lf 96218610196615) (lf 96218610196615)) (lf 106115557187741) (lf 14295802005)) (node (node (lf 1224988445433233416) (lf 113643491687329514818043960) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1053944579064422538) (lf 3195235) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1153027620231151792) (lf 8265118743802991411352))) (node (node (node (lf 13221666949) (lf 876647) (lf 13221666949) (lf 13221666949)) (node (lf 10330573028832560988168) (lf 3195139) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8855301943827497320616) (lf 58829979639883)) (node (node (lf 7379454317793297612932) (lf 16846282987) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10551960982613777399822) (lf 3440927) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 31339638497305) (lf 114912858317001)) (node (node (lf 7527046280383705464964) (lf 17248952529) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57728185999399) (lf 3211591) (lf 57728185999399) (lf 57728185999399)) (lf 9298023808194401697964) (lf 14967054551)) (node (node (lf 7674638247921714299016) (lf 1702428837122228314) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11611234445) (lf 3285391) (lf 11611234445) (lf 11611234445)) (lf 117111478853765) (lf 14698504347))) (node (node (node (lf 11208302727) (lf 1876133) (lf 11208302727) (lf 11208302727)) (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 7852204085) (lf 1679437)) (node (node (lf 11476770955) (lf 16174915757) (lf 11476770955) (lf 11476770955)) (node (lf 1351717) (lf 3457321) (lf 1351717) (lf 1351717)) (lf 106115288703129) (lf 132506252353737)) (node (node (lf 43433863536651) (lf 139104933028021) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716705222821) (lf 3359055) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405471) (lf 48934106505241)) (node (node (lf 99516071190661) (lf 16980599029) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049777679) (lf 3277175) (lf 61026049777679) (lf 61026049777679)) (lf 56630151012359) (lf 5704884253))) (node (node (node (lf 13745036271621) (lf 16577781927) (lf 13745036271621) (lf 13745036271621)) (node (lf 120409073885339) (lf 3244303) (lf 120409073885339) (lf 120409073885339)) (lf 4228325431) (lf 1695823)) (node (node (lf 15944059559941) (lf 62129856700463) (lf 15944059559941) (lf 15944059559941)) (node (lf 125906229469349) (lf 3506479) (lf 125906229469349) (lf 125906229469349)) (lf 8254906427) (lf 14631485652)) (node (node (lf 96217938911371) (lf 16712130743) (lf 96217938911371) (lf 96217938911371)) (node (lf 32438747488267) (lf 3342681) (lf 32438747488267) (lf 32438747488267)) (lf 1581121) (lf 136904298930391)) (node (node (lf 30238650327047) (lf 16846282975) (lf 30238650327047) (lf 30238650327047)) (node (lf 96218744414351) (lf 3416479) (lf 96218744414351) (lf 96218744414351)) (lf 1646665) (lf 12913148743045081579550)))) (node (node (node (node (lf 4630618117) (lf 193520556818520) (lf 4630618117) (lf 4630618117)) (node (lf 31337759301653) (lf 141304224751841) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849681) (lf 119311039013001)) (node (node (lf 92918464454789) (lf 108807751456828358694338600) (lf 92918464454789) (lf 92918464454789)) (node (lf 103364630364308) (lf 3473689) (lf 103364630364308) (lf 103364630364308)) (lf 16577388695) (lf 113813078204559)) (node (node (lf 86321394720901) (lf 8855513644349823500462) (lf 86321394720901) (lf 86321394720901)) (node (lf 127004935774343) (lf 3408193) (lf 127004935774343) (lf 127004935774343)) (lf 139100906021021) (lf 6376071255)) (node (node (lf 149534722326536) (lf 136905775554745) (lf 149534722326536) (lf 149534722326536)) (node (lf 164929764409380) (lf 3342691) (lf 164929764409380) (lf 164929764409380)) (lf 46734412161093) (lf 1794139))) (node (node (node (lf 1006706695) (lf 1925351) (lf 1006706695) (lf 1006706695)) (node (lf 119307280507029) (lf 3260675) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827363070096) (lf 12175328519691929477130)) (node (node (lf 1006739467) (lf 15772246187) (lf 1006739467) (lf 1006739467)) (node (lf 105014032031895) (lf 3178789) (lf 105014032031895) (lf 105014032031895)) (lf 66524816023593) (lf 123709085573321)) (node (node (lf 1171471) (lf 2007157) (lf 1171471) (lf 1171471)) (node (lf 57728185999369) (lf 3375433) (lf 57728185999369) (lf 57728185999369)) (lf 1564735) (lf 14967038151)) (node (node (lf 1220629) (lf 16980598971) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 3441009) (lf 11879686285) (lf 11879686285)) (lf 125907840311429) (lf 8389402715))) (node (node (node (lf 13355835527) (lf 7449944167) (lf 13355835527) (lf 13355835527)) (node (lf 32437539397643) (lf 3178761) (lf 32437539397643) (lf 32437539397643)) (lf 12685090997) (lf 1495237412451287052)) (node (node (lf 13624270987) (lf 16980222125) (lf 13624270987) (lf 13624270987)) (node (lf 29139809902597) (lf 3260715) (lf 29139809902597) (lf 29139809902597)) (lf 136901614280857) (lf 8855446076609906966728)) (node (node (lf 43433863667727) (lf 139104664461493) (lf 43433863667727) (lf 43433863667727)) (node (lf 828759099802173604) (lf 3539279) (lf 828759099802173604) (lf 828759099802173604)) (lf 12953575607) (lf 53332287332377)) (node (node (lf 117108525670533) (lf 17249050813) (lf 117108525670533) (lf 117108525670533)) (node (lf 11142328842320922066958) (lf 3424633) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 118211393167559) (lf 12839492374438240485404))) (node (node (node (lf 40133852209157) (lf 62129454243913) (lf 40133852209157) (lf 40133852209157)) (node (lf 837756402579759242) (lf 3457297) (lf 837756402579759242) (lf 837756402579759242)) (lf 4228309031) (lf 61028197556239)) (node (node (lf 42333143965709) (lf 16175194347) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682362613892) (lf 3227955) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12819341499) (lf 7852466261)) (node (node (lf 113810124955783) (lf 16577781975) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736881380318601226) (lf 3211615) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 21475369022) (lf 136903762043033)) (node (node (lf 10256777044238889312262) (lf 1153058960071049406) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 131403384938639) (lf 1179664) (lf 131403384938639) (lf 131403384938639)) (lf 48933166964745) (lf 123710025162959))))))
set_option maxRecDepth 524288 in
private def p700635 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e21c2c38518153776177895b078a376e45a88409bb314fc2bf4dd78d5a304a6eac0bf0561338e0488ce29ba7372c6004dd182d6003a68bc0931a2d373e178800e9b9b13ec1cf4c339402280c4378c329b971dfc103824e9b930f8c4948dc795de2ff45dd4dc5837206f40b28ce29b87225c49248b799de260c45b49df93be306a6e0cd09181136fe43583109b7b141427f89fe9b7725cc467c8c3119d36e66058903920624f26dbc8c5108136d642988409b6713046ca4db197ca2a865c88aa095532e145544daf91ae30226d6c14f033936ae36b8c0e9b5313fc2274da78e9a1db441786d9181d336e22f84ff19b522de4008a010a0a22da6d2cb1d1b472ff45594da194ae29e26bac2691aea1bba6cfc4a11b3b301c18a8c0a9b3710742178c0b180e0c1c1a04d7d995e14c46be4d99860e0f6a6cbc9a913b227fa51dca3b000d36560ce8d9399f215e26c8ca4f1b1f29fc0ce4cef8ab233ba6c6c60f0c0e21842ee4d73800e09a46b98a3a9203240448388409a6f34dc40f4d8b8a2e148c2274aab94922aaa6c4c1f1057211dc11b4d8796f61f826c2cbd516c9360e4868ca3080536061d6835e9aff2d5c5fe8b3e9afb25dc6524d5d9aba073a6bdcca3121a102236dc7690ed6303c60c86db015a28746238c66919f233c4204d798e7e21ea6bbc089046d23fe48288fe9aeb2d946b9cbd51549242e485893c9ae329b40864d6f8db6303a6b6c8d5181135ae57d84469ad32a246b3cc5d000d2aee5288aba9acb204448586aa9ac7151c0fb82b89ac31bbc484ca8517d22d82481c909120623444204d5f849a124412a4d5d888e356e5428d5997d22bea6abc3151aab0f041af4d539212240c42040af815e301a6a8cbeb16fd353e67c857e9a9b160c6a5ccfb125935260f682369a8f2e3c5288d45964a160a6a1c57f1a8333e40ce4d3f972634f6696857c9a771d243a082ce9a73269c39d89ae9a6f06745c68d35978629fa699c19d1a63160c67cccf914fd34be2bf8d2d94a62c9a695c071060e08dc694c3471a4f2a7c56bcbc315ad34964768a029a4726b460c4d21946a2d843774289837e03a41448c0304ae0a7247fc8ff1081347e4d28c189a3b26bc60c4d0d8fc6343460b4d1b970e34665fe8aee9a2f027c0074d15954a2f5457f4d1399ce24b2688cbc31781343e6798b8a9a1b1fb4609890b1405342e609890b182d3426296851b089d341e16782d102d6085a682c24f04aa015410c4a1194223062681cb8f14a22c942bf4d0197222e3a67fc92d19fb15fc67dcbc119f32f0c5914cf7846e33d65908cf397c22a7245bc8011402281445b89cc99e32f1c1a38adb94a62b6a677c55f089d33b65e0892899d72ef4674cbf717e902860508c0e99cf2f045e18b8c99cb1cdc37b4ce3813a003a670c4a3097e33641254cdf980e10c41b24cdd963e15ea66dc48d089d33660548c0699af22644964cd58b6618aa669c493091a2802668c44b089a13a2667ca01134220aa666c5970b36155c2ae84d9089d332e41687fd192e20c2664c00b05e20bd41ca844f194625dc6544cc7900a24740ba86c70d6508861e28c08843b0874110860e998b25544ab89530dee113c644880112ea15bc5024cc393c6255c6598ca38ad2328a660cc230caa039420548c793fe25cc46388d9108132c64de8cb0997f200465ec975140132ce4a98cb3191225d44ff4cbb8db21e343144cb9900a247450148db91b6302265bcbe9157d32d62b489bf140132ce4aa89530dee3224658c7fb1405209e40286c7104d32be298851f089d32b61258c009957254c4d34ca9922626ec4ff4ca7992e20844de8a00992f1ddc64b4ca593fa28144df8ca38ade113a650c9e3135e26fc6234c9f8382071462f4c9d84ea0a7264dc5a30b3e317e0038c5f0ddd326641688310e6e1fec64bc7830ded32560b68167001d324e51b8afd000e111c648c37702a60f82647c069010602146038c0f084a24f446288d111ae31f4420887110e618941b0870f00721712629c43118a5323646688c11081322e4cf83669913244c48c8840990f005c1d24c859282266a574cbc315d1320e31586290b6216cc42085e9001d32063658c410c5618a441385af0e7e1bda63fcbc5125531f6457862b0c52215463dc8711081158e2b18c0a98f32fdc5a94c7782ea06da63ac91d080d31ce60d8c7191a63042637cc17121a24f2636c369074531ae5ce883898d30dac1f04c6798ae24f2632c84d0749318e0038a451485318640f87ed0fa2304c35e8c10987f30fc0038c5f96ce31765db8a3e98b71f443e98c599822231c60d4c57915e0d9c1b2885710e6210262ac4c909aa113a629c8c1119a2104628c9051279313e4818c0a955b2fdc5564c4d903e2acc5fe8b8698970dac1cf4c49935e26b44ab897b089d311e26e84d1089d311644a899a9887225c4cd4c418eea1e0437b4c3f8f821f343774c3d919e304261dc86509121ccc61cc6ef16c628e45e98970986f1e343c88c0f1802022411c4c358e0a2542132c5430fce099415a82b7008e07fa619c49f040e261a618c71908e22592617c8950ece264218ccc070632302a616c6b70b661aac323800e98571f943f486ee98530d8c6034c27912a1d9c3024c258bbe16d437b4c2381be1952610c6ab0d66037c3294c1f9336264423e8970983b183c30280450bb9) (ReplayFast.packedGroup 6 0x6fc60181b3054a105c6578c0b1c0623b44948bc1149e2c8c2bf85410e0e35726adcd5b039d380e714857f0a7e205c7014e29964a29445c7881f0fc615c4701c977140931d63f6822b043e1154144801b1cc2207c05f8b9305662af65298abc91a712f460384a308620d944698c11037e03a471482a5195e0c746464a47800e29245234b3f97fe303405484bd180e345c05e809f015a0d8c2608c190456087c22a84a3182a0a2400d80e9167e30447018c051cc231d46094e039cb22ffa6f0c6070c1a211c2d64c758d7a191c33a88d90b861c3c38a89ae967f303460a8bff01520d8c59f8c17097a301c68b80bd044e08ac10f84a708aa0a2400d80e91cb230147308c1302d231d40848c090846324c605891d07061014203834f1bc2328a649c5491c0531d65ff8d1702d202b46078289037e03a46018c9303620a7407180e11cb614fc2a48c751815396e2bf8b1d16422c8c52b8a4d149e2acc5a18bc1056a24a43f188ed0cba396c35a4c9397fe345c0b480ad181e397420b8c93181539863f6881f170e295c55982b5056638540ad8c5c9cbb2ffc68b80ad181e05a46498c0b123a300c0df80e91cba14fc203840901c20c5465782a2992719dc144801b0a923974476892917762efc52b8a4d15662bbc5a182b505621fac0ac865d1926363472fca39166d3976144857f163a2c8452b8a4d15662d0c15a87e30cba1acc72dc5c70c0d396625e8c071a2e06fc0748e5798e238da72ac56d089d394e47b89289ca3111c41c8b011c4f2edc5cd4de18a5e0f1259fc4bd180e02b46078d17013e130460c82270456087c22a84a3182a234c2188c111ca2301472986c918263784144801b037e03a46018e271566295c59f87070f7a19740e78607150a17246904e53927a23544668c8d10e621bc1af89a712ae0c02728c4bd180e234c6088d17037e03a46388e289c9f191c32286431906392e3c386f69c7f19d435886ad0c2631f26fecbff0512006c0748e25180a15242bf8b1d14ae2acc15880bf02b2373e6f9810c86c738fc60a80a91c9e0a3c6068c1b0456115400d8363180a1f2c3df81cf150a2a1c51a8a3d15f62d845378e150dde39446fe4363981a306c60184bd180e129c5ff84550946006c0df80e9053a0a941378dcf0846105c29b8c0b08ce0d8c3e58303039e2a1451a8e4b15f602fc06184470a8238b41ed4de79bce2bba728c7eb1899393e71f8c0d015212f46038bff08aa345c05e828f1c9539362d6860e9c97006c0868e4994de28f45438e478e0e073a5a2ca4f1689373e6e783669c8b15cc40b82d29c7f3054717c7cf183531760038c5d1601389e14e80db01c206e43648c130fda0acc15a815f0a7e356470dc4071815373e14e82a5036631c4137846702d6373c29b4def893e085a638c26d053902a66068e1b18e22ffc60a8e2f180e389c60080a908aa128c144801b037e03a412a824b0e7a0a3c0df8c031bde0a9423a8cae99db293c6764def980a06fc6018e3f053a0a9428f86f7050a1be405e8dee9c8723dc4954e41815238e620b8e229c5f38e47174e3f837e300c14e82a5195e1ecc3dc849f092e280271ec6bd1c4938be25f8c191802128c0df80e904aa092c3bf828f18060a741528caf093e125c7174e3b94862e145ce4e3997fe30040558c0f1132115400d8e27180a0a3c0e58a85146a33fc57d8e149c4f300425181bf01d2389c71bc28f180538d65438bd514dd337e5268b430c1d31c660b8e1b181a337c6384e2b9bea2c7270fc78b12aa26ba66fcc1717fe378466f4d598a92356266fce2b180a300422a84a3182a006c0df80e91806072c14e82a5150a32bc2998a3508ea30245198a8f15f62d8407a80071c2a387c12a824b0e7a126c24f849719be38be60084bf18321e2c37b87b30f72280270fcc01051203a405580a919c6303c60380db1c5e302c20f81b90d92304c383865b0fda056c2e68e1f0d1238ce55c8e3197862d6a717c44702b20dac6cc8e2d95de295c58e857e9c57300425181bf01d2389c714cde11805389e14e8e190549386e70d8c149c4b05cc0da4e2382e206ca710c70f0075386e1478e1a9c3f09942234dbb9b76281270ecbe11685386e6068c1b18022ffc22a84a3003606fc0748c0303962a14543829d054a28d451e8afb16c229bc70c8c051c2a15fc58e8a57156637f270cc50304da09c467182550496385e1018207040a003c37b844f0e1e119c01d4dfd8512006c3e587cf0f7e04346fe86ee9c2b11dc2a18446997b14fc2a48cbd1809384e2068409080e0c541c0844e9c2323b44944e0f912a24b2706c06f1c17052c0ce4e098a8235664868c0a96131aec60944c7898e111c6ac8b089c0f01bc30680490339237e46f8c089bd330446f48c089ad335a40e64df19be22a12702cda314f1380e2bf8b1d164a295c5288ab3171e0ac4630813f037132f640a8cbc9c03111c5248b049bff23b44954dfd8fd602fc15b4dfb9bda0ac26fccd61039937de5c38df597fa2d5a6f9c00714da37c65f48a329bdf07345428a3514662a3c57d8b61000e111c2a182651bdb36942bf4de797fa2c72132c5431bce09943774deb8e5a07fa6f4c8d7182d1c9e15882b70e4e07fa6f3c7eb03f20ad26f2c24f1a0a378e24f89ac9bc304246b64ddf99ce24a26e2ca4f178224b229ecdc5012206f229cc53d0896)) (q (ReplayFast.packedGroup 6 0x30ae4048a02978321ac431860c927724ec60b4bb386da0f825cdc5150a42113a5cccb610a4a14642278c550e4d2d862cd85970aae315259fcb9b10712a3e2ae84cd0b3129be5cc8838948b201c6094a3d8b921a3a51ac4d7089d234e2ab826f059d1c9e2ae85988d770c0c43d42278a32155c2ca41cb837206f40b28d1682170264052800e8153303405484550512006c46981cb043e089c0858c051782067453c8a5715660ac470a8707051e356a125ca451515042e60681cb0216234c60a80a90496305c14784c11832089c11584a71822115400d80e90d76067469b8a7d0fc629345a187070f42073c5428a89146a290457d8b61165e111c61586ef18261ca46f08d43181e150435b8cc91816060c71f46bb89823064113822b094e086c60884550512006c05f8707039e2a1c51e8a6f17660442132c5dd000e2cdc5f58a368497234c60880a91c0a30340e584bd180e042c4698c150152128c0df80e91806317460480ed097a301c113822b094e304422a84a300361c1c0e78a85146a28cc57d8b61000e111c1328c130d76324c63341cb91a63034054824b051e301422a82890036072c5428a35151e2bec70a8deb0e4e00146f68dae8e4f37ac22a801b03962a1451a8afb1c2a28cc1448727167e001a6f5c0bf03261c9a125cc010216128c0df80e9049638da6d7c2b1056e11ec6f5430f810e0672125cc71053a0a9412a824b04de09c470b410b91a6305460680a908aa0a24034810b043e08ac1878c051782067469b8a790fd61f9c52b8ab3056238543838b05960a1bbc5248b6a9783115400d80bf028e001c5198a3514da2a145e0828f02212f0600d80fd1c8d0c3e6068c150152234c085828f182a36bc60b84c1183208ac0348c1108aa006c1878c09119623744208e49022202fc0ce8d3715021f8c5288bc5125223b46a1853f12e62812187cc151b5e305c2608c19045612f410f84a7043601a460884550512006c0768bb3033a34dc53c8a8114ae294452a8bc5125a24a438387a110be073c5428a3514662b2457d8b61000e111c37787291a8601442a0830e9767300c09f8707039e2a1451a8a3315f62d845d98007088e099401e814909e2304c6058bc10a7e205c48e8a05140625cc4ba8def1162210416a88d904e227325e0c57f163a2c8c52b8a4f161a2f04496892910be23f4451837309f928e62238afd14722c4c2a94e299602111a6fec5ad1bab073c6ea8b2e9b5f30446fe80ed1b5d37f66088dfd1c0b03f46d74dfd897a301c11584a700d2304422a801b0e0e073c5428a3514662bec5b08007088e099460986bb119e241c49e8c938832302c0a485411a850996615814b1a6d042e0348c0d1802042c6028265180e025c051800f017a37f2393c45519261c9a132c06908aa0a2400d84a504ca381400280eb017e072c0ce8d37150a29e43f58a3514ae2a3c57d8ab303fe38541584e0580d237f622a8c93051e1c9a649c455003603f40e58a85146a28cc57d80071c2a051c6a147278036044471a81ca84cb129422a828900361c040e68a85146a28cc5478afb16c238542238727000e051c64982648e4f001405f8727192738140ce410b980206fc074810b012e028c72b800e8217300460684a3037e03a460384bf1832324c604810b1c6d37565208a889b9722643074db79c3a29f2649cc0108aa128c00d81bf01d203f40768c03039631c46e58a85053a0a9451a826f04e228cc37b80070f1600f4127800f040a00b4227846b0e3531d60a8819c98bb10941b2836705e6317468482a498bb0c746db4b3f808237ea469c0a90202302407f8c03182a06fc07482a50a6638ba1b1cc5d088d042e6e5829d054a09c468486f7040a1e2c12740a9967e0d8c60680a9097a301c10f8bff182a03a44698c17021630446498c0518ea304c35e8c7718160a3c5ff8c110d7a37f263bc41718ed324e25e8c070456129c6494d5d92ae0bbc29784729993393c32386450ef6320a649cbff01d2324c71c8c0a992703a45ff8c111c7a304c22a88f71212394c2a08bc1088e293c5818b8d148a207c5b48707185524262bf840799da2c8a085cc0d182a2ffc0548363167e234c60b84bd180e130460c82270456087c253828901d224246028c751826101c6048423021606cc64981751815042e5ff8c0908461154251801b037e03a460185330546357460581751c522e1c52b8ab302160d941b3891d062e3322085c2891baa042a714c81f0e0e1ef43f58df19ac2073a6aecbff1812108c22a84a30512152408580bf01860ac455c8a4f15ea0f6c18183648217006c724810a880f301422a82890036042407a8407082e302c2a4857f163a295c55982b102b21c1c525c0071be2073a203cc0509460a240748a4b181605d40db86c3181e24740848c03180a195c14481bf01d20d941b38317062a32bc1518cc91cb6038c3db8653050a22fc2848406999314fc20380e10a1a33240074a4b894615242bf8b1d163e2c8c1b38a571496293c16b8ab315ce2f041cf82b107a624a2484cc15182e115400d8d5d182638a421184171812302c08488f712522f045278b8d103e1c1c6158909039d38a660a8c171aba195c25181bf01d238a471b4dd182ca3742714c1bd053a0a9436f8271195e0d9424e89ad0ef6392a6aec455003603a41478d5c9c0724546054d5d82e6) (ReplayFast.packedGroup 6 0x39f629e8c049cf724fc38d4e799a9e067a73bc3c1033d396e09f81949a2b002c72d4b4794a22d1a135c4471a2a09aa73ac7271ce92ace3628e64817302e45598c029ceb2e6c5b0472789921c9a6a8c55d173520264048c0492b3256460c47f58dde1fd46a88b629cdb172c441860c8daf138c36b4e698982389a72dc00d01652ace46b88d5156630424b1c963127939563778b67176e07bc51f80069aff1a3c6bf860c9937097412c8c9a9bcf1a3472c868e996f32dc5e84d579aaa132c26b8b9b19de165a6aac59b0b3214846774d0993c6306a63ac53f0b012cfe251858295671f6c60d4a4f80a6061a526c4bf0b0526b660c89731359258e46888fe920703fc0cf46d792b226ba1e1c40918150ece519800685471684209424f9bce0f8205bc00b001a02da05dccf9032902e605c8b3f142e02ec3628e651aaa20c205dc0b9167e2ffc15183c3142e093c013800f00ae0154379806918261b5c05d8293052e1c6c3c28d551802109455983b3180a0a1428685090802165c6058e6718190ece14b8b3f17fe0ecc40482d2876710945b08c0d01d201a429f8e2681771b5c05c8b3f17fe0a8c1e18a17049e009c007805501d21bcc03483b3059614fc05d82990a4e1c6c60687851aaa30045598e268177093c1518027001e015405c82cb0a7e2cfc5ff8e5b0786285c07486f300d20a7c0ea8c01017610945598b611c4e3032202cc0b0ace39521d9cc1301722cfc5ff82a31cb6303c50b80e907861bcc0348c05029e0ecc0df81d50e260a6460080bb10562acc0cb8a7d149a2a7411c876d183226944d78c4713e627e41db8512876702e459f8bff1826053c36b82a30786285c1278027001e015c07486f300d21c6c3c28d5518021094559819714fe293c591829f0766149c6068e670afa302c6ac84048daf396c1518131004e258a2b6c59718190f1626984df089d0f065298a8285470f0449b82a286b315b460542a387821b4436b83c3054630043c281d50e3600b44b142a387821b5c05c8b3f043602ec21282a3181a149c2cb89030542142462a42a38de60f0c05c8b3f07821b5c10d80bb15661094127806918ea0d541ac8d571a120f144628931070239b4204844f03c215cc14282a29a1301a405c83c10dae086c59f80bb1aae3424296848d1262384a6abc6c518262cfc5ff8de3181531d637983c301722cfc1e086d7043602ec5ff8ab3084a1b14609806918ea34246f18d571815378e0a88d3298eb0f0436b8c0f0de60f0c05c8b3f043602ec6f18c190eda2ffc55986c51826093c63a4e678a92364c6d64c75884a01a415281bf03be08e40078a9d00ae29341af8a7d12620ec42028c751815378e64b89ae956710942518903181a39a42608c971831240e293859a878302e459f8bff00d2378c2128e67142e39cc48188c511a2128c420887310620d7c38983c10549240e60984251206302c0a888310e2634cc60685271566166a739c425127939c6053809b001d39be02c85f09cdb1124226848d1c260e5a735c405181539a62518e689ccf399c6f14e6989823472733ca171ccb1094731c93d11a22402730c2391cbb33d42c0440b8816302a6f1c0b9167e378c6aac6f318821e1405d4b3f824a355205cc24f07861bcc029800f005a009c014871b18821e1459f829d054a0b0c1628d0901721b7473040b980a602e472e8e61942e20b272ec4250d8a062418a83b51262100a59fc24f00a6003c01486f3004e0a74152851b0509093e08c824f167e1b7414e87131bc52cfe08c824f167e003400580b31cb71b5c3798c411bc7285c4184b3f83aa0a72127c11904e6093c684844f03c20a92127c11911ae036c6aa86f3049e2cfc006800b0166133c05a424f91ae046406d8d550de6093c59fcc41167d093e006800b078602cc05a878503aa093c212871b09361704179835e9aab1b7421581b8967f285c006800b07862cfc38d81d510621b5c36e80b2967f20c400586d712c723442e043c38e221c641e18d55054a34244b184d31452378c1274a4194822cfa6aac3c30e321c4472d8a29054a342428d883114521b5c36e80bb084a311c4d6849d1aa902ee05d80090171396e1e18719054a258e23589629c770804568c6ef15222fac5b144eb907238ec00344138eda223c30743c38826009c08c800f00b20494388871509d62b440138119001e015c1e1842506bd2b460138119001e016402b84650e2223444628963108228a44cf887b126220c2524ca4915a1295e0cb8a7914ae2d5c347868d0b9639662e48c929caf0da428783e111da27fa724c3810801389e6c9819e9567109451785270b2e3154284829e89d702ec36b86208827009c08c800f024a2ffc07487190e2201a404b8e050826149c7138c0c8827285c38c829f04ae1c44379883110561b143f18c1309d610a4209819f181a302c53c815114ae2acc724826f180a393e2a482b69c93202414244eb8e2220c438c829f08ca3924232844d0a1214442cb84eb133e24c44ff4e49889e134c4b1c8d511a2258a71fcb4517c538de3468da1833236845ab4e358826305a717c44715962fac57e4e2781d22ffc2518e179a62067a70acb230b053816127825500aa37b6013800e9bd7301c60082551b5f025c051800e9ab7093c6004807900e20a2649c62f0c62317637788391c4e2d9a4d2ca291349))) (q (q (ReplayFast.packedGroup 6 0x30324d5c9ab1831269e4d38c188c4f189c6074c499832312460d46258c4a303a315c62b181d18a63148c0e997730646078bff19763052310c621181d328660c8c071942306a49ec93d182d330e60c8c0b1836330c60a48db91b6306a2cdc59b181916562ca8c0c8b27164c60646e38cee24842fb865703221b8a36fc81b0cee195c49085f70dbd1b9e40d81910cee24842fb86e68dc3206c0c886570bee19dc37046e9903624842fb865703221ba230ac615181d026e607809b180d02b66078bff015a301a0d6c1ad17fd069e0d38bfe814b303c0528c008487090c60040ab981e2ffc0558c00814302845ff409d97fe027460040a7981e029c60340a3980e028c60041ab83562ffa057c0af181d027e603809f17fd024e5ff8093180d06c60d88bfe81630cb410d8191016102ce0c8821b0bee02ca21cc3c7124206441968399087110de1968577078e0e64490843685ff0cb417f42fd865a0e6417e4c37982a30dc60c46698cd23042332c66518211a5634a8c128ca319dc32b86508ca7195c3294cc18cee330460546558cee1952324c6491821199e3338c108c9b1934609466b8cd63042327c6770cae193a323cc110c8e304a330c6611821198e3318c10816b06442fb832d0169085610d82a7042904ee1cc82870cae04ea099c2870732064409941378732195c0c88136830f19dc0c882a7030d06161e382a7032206120c4c3c70cee06440c4418b878e0a9c0c88677031506ce0d98bfe85a30b4460242d585aa3012169c2d3180906d60da8bfe837706ec5ff46b18d62304a2e2c6570b8907ae14381ea83d3086c0f441e5850e086c0f245c38bee170a3bdcc0f0ef630623bbcc150eee3062108c2111809084e1098c04840f30141038c0091bf304446f8c1a87530ea460443b9877230221dac3b51811149e6068c090a4e300a296cc030a5a3022299cc03181214cc60d4529983630342948c08874f0e9c604412b981204ac6014125824a300a094cc1117fe04a460444239812301c2118bfe881b302c604840d180d10a66048c0d0852305a213cc0d17fe109c604440f981230342078c0a825f30240978c1082432ffc0908c08882330245ff84111815063e1e38677054e063a0c6c3c7054e19dc0c8818c88770f1c490857703220e6421d4435878e15dc1968191073210d221ec3c7065a06444908577087906e60dc8bfe836f06dc5ff41bd837a2ffa666cc19180a3334606412d982204b460146bd98222ffc35e8c128d73304460a86b9182519b63368c108ce319c4608411d9822047460441179822045c5ff41239822048c5ff4c3d987a305a367cc0f17fe1b3c60846d3982230543698bfe98e731cc60b46cd982e303c3668c108da3304460b86d118291b5660b8bff0daa304264bcc19192e3052408c81118251ffe60987ff182920064008c14902b205460247fb8ff63052410c8211829206640d82a70cee2062406cc05101a304a409cc051026304a40bcc13102e3012407c80f18090b261648c049013202460a4a45982a29146024803980a200c60a47fd980a1ff460a483190623052414c829182920be4178c148a6f15dc4e783990a6d332e6028c191996305220ecc0b181a107460b4415882a303220dcc0d17fe106c6054a15983228546064a2d981a30645168c14885f303460b842f180d10ce60b8bff0866303248ac915123621022e0c8550b8104965ff81251811093629881d308961bcc4b0829f054a1c6c06a85b70216003c1428203049926be5048957135d3b9e4cc8b8b17bf2f845ef4ee5940612644fe49e39402280c4f1897312a63b8e45788409c9726ec4de8e4b12a6255442086f70ef63122725cd391c963282667c9cb199d0b3e167825305a6036c0854415980e10546054ee18f0a1de437b4edf810e020c607878f8f1e300276eca03196226fc6238cc5135d3b6e042819e9db326ec4888a029daf1afc3c6882e9dab3b5440588110ded3b5635986b1140a1d1432186f69da71e343c88c0f010a30026cbc5190a4a113c4bb8d969da3053c0cd4da19b421a3a767c4d9099a113a18ac205062a133c2504ecd89b6074c12a4ecb944620b2764c1411d912946540834714a22b626d8c943038a1d9411c8db113353b260758259032a034453c8bfd14cd3b1e184830709d51ab632386ac94a7294c57c48cb91963022762c6450d593b0e1268c009d8324ac75fc19b1d7b2f1475dcb9115013ae64a18945160937b60698dec9d6f1b2c41642cb91ae01841654eb5837a048c6e881ba960b2c142234eb38ed6207a46bc2cb05a21d0c10b48d591aa235c60d87cf18213ac66e383e09d5f0e042aa84029d5b0c542248e1308063aae02980dd001d3aa603483649d4f0d941af802b06013a960418ea38ed634da204c83f0642100c20480dd07293a861d183a506d60dbc16c82dd1ca13a7e25f8580946b132c51a453d8a7a301274ec53f0a923a6e1658c04826b009c09a4e998a7e39e274bc2ef08e53a5622484db1a093a4e0bb82790ace0b426bdcd7b181539267248c0a8b2f355462a85150ab2165a29ecce3022a14f26a8c59b1aa21662748c2391d1f294c5514e8d899a2e6a745ca29135d3a2612d825906c53a1e0f98e5497a32fa45e84e8596ce1bba741c46105fd0b361668c049d030b3c60246d78dae3062057c0af180139fe0f98759046d) (ReplayFast.packedGroup 6 0x301a0d2c1a517fd105e6058c07082e2ffa215cc0917fe10ac60b4421981230342108c069adf302471a8c0a8833302c60b8419180d10c660b8c0708622ffa20fcc0b182e107c5ff442d981a2ffc2168c06884b302460b8425180d163e2c78c0c8b1b163460646439822190c609480b9016304a3fccc130ff2305213ac2751805327664e8c028ceb19d46084c81982230546408c0e904f30545ff88271825326660c8c99182920ae4158c14905b20b460a424984923002123c24718011e3e607878f182908fe11f8c008efb30043be8c0e8eff30043bf8c188ef330543bc8c008eeb30543ba8c0e9883303c6208c148c3f187c607461d8c3a303a30cc619181d1e4660c8c150f2230023c3cc190f0e303a3c1cc150f063062309c613181d1e0660a8781181d1e366078c150f1a30623cbc81b043617dc3cb479d903617dc4c4821b0f391e6610d881b13121e623cac81b0bee26243ca48d99822236460d48dd9812237460848cb9196304263ecc7d181d0ef61de8c0893c3278460d49db93b6306a4ebc9d71835232660488c91835315e62b8c0687630ec460443bb87763022461cc1711863042460cc171182306a466cc17119a306a499c933182d24c64988c1691a3305c4688c08918b305c4628c088263300c60881311811049e6018c11024e2ffa0d1c1a317fd0ede1db8c08875f0ebc60442998532300a14bc29718050efe1df8c088233302408c8c02822b302408a8bfe835f06bc5ff42938526300a08fcc03023e2ffa0d0c1a117fd044e601811317fd046e608811b180535b660b8d6d183524d649a8c168d87303c5ff86c318251afe60a8c130d7e303a30bc617181d1a5e34b8c128d331a6460946b79822303c35b8c128d97304460a86cb181d1b6660a8c0f0db22ffa64acc151b56305a630cc6117fd1b0660b8c0f0d82304a584cc1716123042362cc17182a1b1460946dd982e305436e8bfe8d8f305460986c717fd248660b8d6f17fd1b2660b8bff0d92304a372c81b0322195c33b89210dc9208e4118c1493a7274c60d492f925e305a4eac9d5183520964128c14926f24dc60b458b8b163032508ca11182d284e60c8a131829287e60c8c1b143e30524eec9dd1835283660a8a0d183528ae60c8c1714563032514cc17183228a460a4a1d982e306450e8c1a941330645048c1a9443306460d8a211819283e6068a0f1835282e60b8a0b1835289660b8c1b144a303250ccc171432303250bcc17142e3052511cc17182a288c60d4a27981a306c5138c14945f303460a8a2f182d286e6068a1b182924e649c8c1698632624618479b931217dc10d879a946326244e789210aee206c518430187320c0209ec399050e064432b813c923f302c64a8bfe887f0e641968191124215dc21f4139850e0e6432b8191027117ce2fb85f28beb19dc2fa43c7878e248433b891e991b305c6468c1a9913322460548eb8732273c490865711d523864e789210cae2382474c9cf0732195c47448e3939e0e6449088e292cf273c4b342fb865a0e6417d496593122592357c6af182532c660d8cb11829100e2018c0a854b0a946014c83981e320c6084c218cae308460948e58732195c49088e4939b273c4e64c238cee308a473c9cf0cae0e6449088e6997f306465f8c149973302c6098cb918290a0e143828285030a9c1438280994b306c6528c0a9953302c6548c1a994f306460d8ca718290a7e14f8c0285370a6c601429d853a300a150c2a118050e361c68c0a872b0e641ca4391878e0e641c84385870a30221f3c3e718150eae1d58c0887130e24604438398120e0c605438b8716302a1c7c38f18150e1e1c38c0887270f1c1cc8392872f0f1c1cb48c7982230644638c1a87ff0ffc60543fd87fa302a1fbc3f718150fe61fc8c0a87eb0fd4605434d869a301a1a7c34f180d0d561aa8c0687cb0f94605431798160c5c6034329865a0ca21a5c34b180d0fae1f58c0a86470c8c60543ed87da302a18fc31f180d0fa61f48c0a86570f1c19543218642302a18ec31d180d0c6e18d8c06864f0f1c196832686a70d4c603435186a2301a192c3c7065a0c924c3c989130d08661538218842f086c10b41e784360a1c0f3453b850e273c1cc853a9947328c6054539939e15dc14383990a7113a610d8577065a13a2276c989043615dc27644ef93120cb410d84ee8a3b306c28e8c088a2b302428a8c0c8703302c1c08c088a33306c28c8c0c996b306c65a8c0a938b271460d427784ee300a13ec27d1809157e2af8c0c8b0f161c60645858b0a30322b4c569181515662ac8c0c87f70fec60543ef87de302a2aacc0b0aaa30322adcc0d0ab6302a163c2c718090b0e1618c048aeb0f1c2bb82a70ae915ce602857318150d661ac8c048ad715ac6024567980a159c6054565981a159460245638ac630322b0cc0d180a1584605455d981a15746024557981a155c60246ab8d56304a359c6b318251ad635a8c12998f30545ff8c0b198e304a2dfc5bf182116c660885b1181d19ce3398c10985b30446098c2d181d16ee2dd8c108c23184460745af982216bc60745bd8b7a3042337c66f182116de2db8c0e8b6730442d98c0e8b6b16d460745b98b72303a30dc61b181d0d9e1b38c06935326a460c425584aa3002128c2511801094e1298c0098cf301c6338c168b23164460645998b32)) (q (ReplayFast.packedGroup 6 0x381460042a798020a9c74a8c0691af086c46b8c048597086c1658c04880b10146024e93980e3a5c6044e7d981630347578c089c9339246044e75980e302c7568c08973730345cd8c0897ff3aa46034597981a301c2cb8c088a7b2ffc600853d181139966048c0d180a39d46034e63982e301c6048e651825355660b8c091cc6304a559cc171812301c6098ab31829235660b88d51811258e60b8963181130ae6048d55181910266028c2b18290e666058399081139ce60b8c091ce6301a722cc0b1d2630126a8cc09181a35446024727981a30143938c0696c330346028b61180d042e607810b180139061cc8ea7180d089e6068c1b044e301270ccc0518223ad45ff4a35980228d46064daf980236bc6034d57981230346ab8c00900f305460288071825384e6088ec5182502de19685f7043602da527c191054e19dc5274e099822305475b8c0e9bbb30046028bff1c32300a4e7cc191812377460348b7939e303445b8c149abb30246058e13180d35666038c19183635746044d179ab2305a671cc13181639146024cbd97fe345c6034c7197fe338c600481b980a31c460141cb97fe301c0e58c048aef382460b40a9903615dc0544c33997a30624c4c989180230cc6024e1f9832306c70f8c009c7b300473e8bfe999330646088c0f1992304a6f7c21b1bdd31de6098c0717fe31dc6054e399802302c6038bff1c823012712cbff180a38946094e35980e302c5ff8e391809388e5ff8c0b1c463012701cc1118262ffc71e8c049bcb30641538de51801374e60c8dd3180937465ff8dd1180936ee60c8c111b76305a682cc01054e34126b2cc171aca304a467cc17119e30426c0cc091b02301a66acc1119aa303a677ccef1819362e6018d8b181934ee69d8c049b37305c6cd8c0c9afb300c60d8c0b1afa30626d3cbff1b4e3052637cc6f181536e660b8db91811357e6af8c008db7305c6038c1b0db62ffa485cc171216304a6e0cdc1180534e669c8c189a0f2ffc10d8d0718093346196821b0aee33426c1cc171b06302a6bdcd7b182d33866008ce117fd323e60b8c8f1811245e48b8c129237304c48d8c0a923324646054905920a305a6d5ce03182524464888c129227244c6054c4f989e305a4e0c9c11835270e4e18c1a937726ec60d4295852a300a0eec1dd180507860f08c0283bf077c601497992f230624bdc97b183125ce4b98c1884df300c1378c0484e3300c1388c04933b267460c4c8b9832322c603499f933e30624adc95b1831257e4af8c1a92a730644a98c1a93b3276460d42bd857a3012160c2c118090afe15f8c0488031004605497d92fa30624bbc9771831083e1078c048a63300c2988c1a92af30644ab8c1a92c3258460d495d92ba3062291cc0d0a46300a13fc287054e09fa142c2a7050907660ec8c0083a330040e88c0283ab30040ea8c0283a7300c0e98c0083b7076c60041d783ae3002106c20d1801080e6008203180908ee11d8c00840b30041028c04899f301c2678c008d531aa460945e58bca303a2f0cc0f0bc2304a2f5c5eb182525d64ba8c189967306c60c8c151966302a4dec9bd18352476609891d1815331660c8c0b182a331460d49bf937e306a2b8c571180915be2b78c0a9347268c60c49a193423062265cc0d09963002270cc01181a138460344d19832134460344d39832134c60044dd9832137460344d79802135c60644db9802136c60344df9832137c60044e79832301c2738c008483090460044d99832136460644cd98321334606423d847a3002122c2451801139660c8c0109ca3032297cc1b0a5e3022290cc090a423032292cc1b0a4a3032657cc03195e306a295cc1b180614ac60645898b12303228dcc030a36302228fcc1b0a3e300a28bcc030a2e30323c9cc0f18321e4c60042f398120bcc60342f985f2301a17bc2f7180d0eb61d68c0886af0d5c60346238c46303a655cc1b195630621afc35f180d0d861b08c0686bb0d7460342ef980e0bbc60442f198120bc4603436586ca301a17ac2f5180d135660384d51819132660684c9180d31566038c551819311e60c8c47180d33666008cd917fd138e60c8c0709c63032628cc51182d314e60b8bff180e314c60d4209841230022f3c5e7181d082e1058c008bd317a460745ef8bde304a04acc0f012a2ffa04ccc0f0132300204bcc01012e301a048cc0101222ffa139c273180509e613c8c0484f709ec602426d980609b460243f387e6302a34fc69f18250b161628c048d4f1a9c60941679816059c5ff416d981605b45ff416f982605bc5ff4169982605a45ff469b8d36304a0c0cc130302302a0bdcc0b02f6304a0b2cbff02ca30120bbcc0b02ee30120becc0b02fa30120b5cbff02d630120bfcc1302fe30120bccc0502f2304a0b8cc05181605c45ff49559832255460d4789981e1e24600478b98321e2c600478598021e1460a45f18cee17dc2f84535850e15dc1cc8534900b30544028c128bbf304c2ef8c0e8c97192c609464598261914608469d8d3a304a350c6a118251a8e3518c128d4b1a9460946938d26304a612cc13184a303a2f1cc0f0bc6304a2f6c5ed182505d66098c0b02ea2ffa483cc13120e305a487cc13182e243c60541839826302c0c18c0482e7304c5ff817318092436605890d182d06a60d48bfe87e30fc4605435b86b6) (ReplayFast.packedGroup 6 0x37b60298dec9eef390442c835e96332c6c58c4f7598aa156c2c94f73870a2102568cad103fd3aae2018eab07853dc6029800e9edf01542504f6d9ed20d7a7b5c6f505093da673e82ef0762113c2ad84029ecf31547204f65829e1a327b1c91d1b793d863c986289ebf15cc2054f5d85de136c6144701802a1c046b44f5b90e60ca27acc083112e3d5e0cf8f559d7a24aa7a9cb9117893d4626c8957144234727a7c4bd1a993d365c28ac49e97178c66486291bae20346014f4994223d1e61e88ff12793d165058f0a9e87233447f4f418c4a18a438785c49e7f342c3594f3d988e0d9a79dc6690c493ce640b86b29e6f13042c14f35902e1ac2799c08911320d244958ad517c22efa798c6451e5f17bc4204f2d97123cae5fb8ae69e5328244d34f2798b2210278bc2d701d23c5a792c36d1d8d3c8e50e893c9e431d343b3862a9e3f1ff474a4f1d8f661bda782c74d10613bde1038e809d971e4468e4d1b84ae0ada541c12d001d2a0640f8d1b07b50a8e50582a28fbf01a473480ae8db72ca4541819a86ab19dc43d42a385460d5234bca81074a2e44575435592ae112c76542a39e16323449882a31dee276c78288770a7e27fa151c6db1ada31cc0808f0b1262323415183548c371d9c3b580ae86ab3424232846f1dea0d9c43b80691d3227fa151c6db1ada31cc0808f0b1262323415189d7137a186c37087df06aa118c2368eaf06ce0c640348f111cf10d5608087df0dc21a5c18c83551e2239e404284db06ce3c6e16b8f198afe3c5e58f8f1597ee2b9c1d24f138aea2812788c53f0a923c2640b8a0486ab0d3c1aa84728d2f04043ef86e11d6a21ec03486971d3228123efc97f10ee1bdc7578eb50fa21f7c38d879d1e1139661528afb81aa0a7a3efc02d0b81186e36087df12fe21dc37b8eaf1d6a187c30d871a8fbf1f7c18c8151033629ec53f8bf717862b9c5918a9f171a2bec72c84db1e1f0d9c16b83a49e1b09b414f4e5989823acc2c087e30a7e281257dc069015e0d3c1aa84c10ed611cc543c1bf04711f7e75a861710f50a9e6a7819a849b1e2412642a385463c2c224844b191a276c4988f031dee21dc4fe89ff0aea2022151cf0b0d8a1b4464a86db08a20a9c6468d6d12620214260876d0202067c53d8a7f14fa2fdc5e18be115ce2c8c54f8b43046e08e43ef81c10af20e941d1848109e6111c57d8be9157e0a8c17547df810a13043b68101033e29fc5e18a9f047204040cf8a7d17c22d0c53c8bfd16ae2bbc53f8bc317c629ec5fb8b5315ce217422887070fbe183c2d085a3039e2a2c5438b8512d22f345bdc951132d2a1e30685c71e1a14fc43d8a050632152440447df8e0e223c3ef86071cb2197a3efc7070b4619642fd81cf150a2a1c5458be917aa2e145ca8b7b158a20e43ef82eb0f420e8445386869e1b2174306860f0b8e16842d1887b039e0c0c18c8a8502a22fa41ed8b9506de20e2785cc5119190a9e7858e951056202440086f703b60a9a785c9bd0ff634244168c8d12623bd443b89fc9e130a9414f80d51b5d3c1e0a8819a9e0b14bc36d8449195e03f4233845f06ce01a473c4f0386323bda780cd3503353bfe02b832a9dfb1b0477dc93d120e323277cc13f1c351b6e36d8c539416314a77bc45f08ce0d7a77ac46508de0d7a779c8cd1a293bc637a873718413bbe3a687670c513bb6089811f001d3bae22f846706b93ba623383669dc30c646464ecd89460bd41b34d3f8a9215fa36dc6dd1d9a1b6a593cb29164e160a36dc6db1a7e044c08f800f1d6a0c7c6464edf89b63b3a76ec98713f93b3e0e98cac9a7f1b6c69f846308da0d9a69fc449195e0a92551cd3f103d1b6e36e89210d9211242258069197a33640d681a70db63b3c6578aa312ae28746238d1d1a721e5c76cc71305492a8e2608aa30a7e16045908be1153a3b5e11c8ed5837e0a92551c4c115462ca45c98eb30fc61fb4769c26d05a12a8e5938aa30b0208e40df829b01c209b468b85491c353b3e36e8ecd8fa21b52765cc471d8b269c75bc97319193ad61b0846106c93abe231846d06bd3ab63f18a0485170acc14582329d53048448f4ea7870604541104e9792020d9a725c5c70c19333e3d982829837048465e800f062e0d8260cc0e9036530564a8899495fb2fac57e844698272c94680881e981f0bbc605c31906bd300e3bd87870ded3006238871903d1245607480fd0541195e2b6859b0aaa31522fbcc13122a302a2e0c6570bee1702126cc0f180630041268c1a935f30644d78c1a93c730644f18c1a980f30646078c071c96306a602cc19199e3052167cc0f18020b3c6024e9598023b8460a4e8d9dbe3052745cc0b180e306c60a8edd18313a0e6098ed9183539c660a8c1918263b5c6074c1198223b546094d9798323b4c60a4c0d983630646cb8c0c9cdf30647678c0c862b30046038c0b062a30126a9cc0318023b346034c17982e30547658c1a8d5b30443568c12865b0cb47414c09981a30247468c188173305c60480b91829345660b8d5318150f1660083c518311b5e60386d718192e6660b8c191d163052547cc19180a2a3c6064901981e39c460348d3981a301c60d8b9918090a1e6018c0d11a630120c8cc131202305a09ac2870322195c09a46778cee17dc737421b843606442fb8d1491ff23fc60b49a5982a305c4d28c189c0b)))) (q (q (q (ReplayFast.packedGroup 6 0x409474a50b78ece34da85ac4e118ce16641af84951dfd42ce0bd800ea163025c18b8364a15f1bcc3ca50ad9432242a855c6250c8e042a853c5b30c49427e5458a192132040484f909311da241447f890d1a163234421814d214e0214854c7d5105a1f8c52b50a795164264080909311da2434685814d033629e45fe8b5711fe215484f8a1921521a3c2e3862500d2429c854c7e31059429e0808da10b8e1884852cc410ff620b2851c36f0745397e41c85db1cbe2e5a850c309060a3942821c59b2086166284fd0992126241484ec7cf1919426e2e38624a13328647a350978ac6100a84acbb7165d424e50c893ca123001c31a86eea11f26641a385c70d7725a435d508d8e6e1e62845c517050914f629e9082a0531ff481450838376420c0de5089812a02846e8800f022a06e2843c527024a06f40dc81711ba200ac014822120be143414d5085839641dc841c1211ba141e683f8c71037641e40de50818242003a83fc11502d206e283ecb690ddd2a2e545907d11aa1b7283eca190852258a83dc8050d6541e6090816f001d41de0dd81b9022a32f283ac1f1046d41ce1778220a0e33f142c8506f83a20a6a545ca8b20db10a450c8d56a0d701343988ad0a0d3092414f504ba09228d428a904aa0cf13841b250658bd21892545c8c511a221042148a8b1432159448288d5101215b450289811735418e293856ca0c329140bf86b2a0bf088414d826d072d41764488c84951737a46b687db15153d3640286aa991f323c0428c949517286421488d5209e128c293856d1456258c2cb8cef192a1b1404184510eda226c6d68a7f14fa2f0c5f08a9f15aa2d0c11c83490c1e008c80b884f05da3d34545505b8106067a82cc96913fd28ce11b8e7f047207c40f78007146628dc5f48beb150a2f4c4b88995128a250c0e74bff81062ffa82bc2ef06cd292e3858a4aa0ab315418c8e7ca0a735446048ccc9f83213c7e0505185de3cf27d1c87906bd36ee2938ccc94573e8c6dd8c0909b210a45158cef0ad93e8e6dd8de908523e8c51587db209d1b6e36d8b92a09f149c2cd504da09239bc604904b8aaa15b2824c59b0b32156c5cd50478ac61662822c769010a4102821c55b1b1541063f6814f1a6d40fe3a489a8a07b1b14487893c96ab2d54576cb2915d9406680c893d01061b146d6903b8746407e7958a7aa03b40842aa855b1cde362c2cd4dbba03e36ec368901ca0730b744498feaa06f19d414e9035806e170a819c309068d40c6404882e827706f40dd80d3027600240c7502f837240b6029818e9e4b3c941f0501f9f461f6c80f502b8ffa20b2814c8030ded409e4188c97204b1fe4416502389b2166a80fd01f145624ec7f3d02120463f9c2cd502389b233ba810c5990ada13346c5501f9b7640765158c98a0371e34315501988661b7449e50178e16008c0e750158f5a1ea4159501386d60e8a6ddcfa31b761f3c467501186da0e8a807cb03088d40360f68286a017188431580590be940267f99005134d401e1388e80a00b33bc4bb90039b1616527ffc7b3053d3ff60e98d5a9fe7214c4b34fe78a4633ba7f1c101033d36ee7f38fa3107e20ec4748fe3107620fc5158973120a3fcc7de86f71b7613944d3896708e2148c14f87b90f6627f27dec6f50e6e3fc26ddcff3120a25cc41d8a2b0f2e1bdc366893d1b763ef44fe852309b21ecc7fe4dbb94561ec44e587b91b7639bc2c28ffd9f56269a7f9c973107628ac3888713134e13647378fbd0a2e144414f4ff193fa281428589cc9fc73e8c41d8fe714563f8c7f88ff312cd3fc65158ff112ba3ffc691897b1ffa113a800c6cd1fbd3ffe5158ff11cde3ff628b895d10763eac2888fbc9fc728ac7f14ffb8542046c3388393127a161c2894ff98dee09dc7fbc2a1053e00bc0f44ff584ee0a827f9c46513593fc627289ac9fdf1c646824fed804e04ea7f5c3a506922b9c5fb8ad29fd312ac1a34d6b97d235aa1d9cbe907653f9e3e98fa29fcb15945024fe392e6347a7f0cc030dee3f7e2d786209fbb199c3218fdb980618826c2c6ef1b0a2d2a7ecc5650b3139de73b8b929faf05340cd4f2587c60dbc7924fd59ab63f4e0f58fd184a600a46ad4fcf82f21ac27e6c79110613ece3fc86f69f4728ac6468fb31f9a3e8a7e2c5571f893f364f085190a4a269c4bd844e9f9714ac2cd4fc98fc625cc4fe4fc7934e348c4aa87969f8b15742274fbb8c423eec3144fc391fe25cc4df89fe9f83211c1a44fbf83e608da7deca2b11fe25cc67789fe9f7700b42e24fb98bca18827dbc5091f553ed64d18c97138a34227d9ca2b1cde14647d14fb1847208dc38381f303e21ef43778b69170a2c0c2238faf85b20e927d6c083032d3eae150829f005e30027d4ce6f0b353e8e64688cd11fe25cc7d18d091f4f27fc7d2c95719dd3e8e4eb89bf1f4339bc4d34391917a143c1c84f9f97c22b527cec0851bc52bd65e18af49f373a0414a8cac9f3325dc4d34f9786ca126c1284f9580d2021426783649f271f3c3e981309f230a1414d4f7d87620e047be4f8f8f5e1aba7c6c46f10b20c027c4c5551f113e2e35986af0f5e194a7c4c55b089d3e1e48083609f0b158c1e14f839cd60f0c28383949f0322f428783969eff1ee41424f7d98aa0d7a7bdc0291d253de608c812b001d3d4e5c78f531245333e1698ccf1d35) (ReplayFast.packedGroup 6 0x10743e587bf01da03e40a6819d1a6e29e43f5898d97fa1bbc5778b6916ce2e145db8b03147e111c003836b0a9636621cdc13b086610740a6898d07362cbe3f68d36873728ac4c68c73027610bc6b28bc317c641743df87cb151610cc07c88cf10ba10740a6819d1a6e29e453e87eb17fa2f843778a5515de2b545a18b6707362edc44d8b2f1c99359609d8433083a05346c745d98cce42aa1cdc43301da03e420e814d085e1bbc5b18b6916ce2fac5c28bb7166e2c0c51f85d9000e366c183839b05b201446cc84810a96111a5faca2b0ece1d34467813b127624cc2f0862120022a763338d6522012636515875d0ea22a2c09d843301da03e463988cf10ba10740a6842f0f7e06743778a7b14f229f45b48b6717ee2ff45f08b85176e2fd45778ad5173a28fc0038d9b060e0b741cd83df068e20e44c688a313a1122e09d8433083a053449d8939085e2a2c515808309862a742458c73191a04047d68a7b14fe2fdc5e18ae7153e39fc6c890131ffe08dc11c90e303e207bc0e181c503820db48488ec89fff05340808fad14fe2f0c55c8a7b17ee2b9c42e874d105e1f8c7ff854d1d413ffe88b82b89b2314ac87a8831105a08e439b81bf053e0a947ff80d50dee437c388898b937e3422245c13b086628ac21784c3010610740a6893b12722a2c24581011f5a29ec53f8bf717862b9c54f90131f5e39fc87a823703e2111c5818b8516d2262a583c831204a31024c5c7c30faa1bba245ca9d027610cc515842f0986020c20e814d127624e44998a8b119e230c42e8d911f5a29ec53f8a7d17ee2f0c5f08ae7153e2c1c56a8ea103e215341828237068e262c2454d91829a03f487a882d1b2203a454f8239037e0a7415285030f66362c2c289cd130227fa54ec13b086628ac21784c3010610740a68a8b0ed62a746398c8d02022174865511985b60e8254eca2b027610bc219841d15161f3c467885d0ed6130c041814d153a432e7d68a7b14fe2fdc5e190ca953b1efc3e5876b0986020c0a680f901da395454e8be114fa0672884c7130ded395673f8e55046d43f61b5900ea1930f0c06e83949ecf0b641a44afb83e61fac15c413b827624dc57d8f67203343f4889852519dd3d9e09d893715f643ac87e8d8b1ece1f6c3684f67827624dc57d90eb21fa1f4c6c54afb827624dc57d86d50dba3d9c3e88fcb0a5615b4677855908c61194152811321e13d9e09d8afb0dba1f3c36a4afb827624dc4988a8b14562bec07e9019119a323442e8f671fae29ec53f8bf717862b9c54f9109192a1db404284d50986432226ac4d50a4a14646778c550b31442657d90190fa231ca881cb9d214620e27b3c5631ece15b42cc85250a320e64277501995f604ec51587db22052bee09d8937203214ac2cd856d19de15642318465221a2bec8785019945604ec49b90ed09862a2c8818101221229ec53f8a7d17ee2f0c5f08ae7153e2d0c3e78c950d8a1db40428e6d2192406288bc1f11d4143b687684d4a03304ec49b89311516158c82191050ada362c2919019091e44561b48d82a207440c36651138ada166428c8a34a2230c041b0510f83da0ae2886c48d05420a942848463089d3d9e32b83190a4a14647b3510b84ae0a7a884d05b1fae4412883c71d0ded441682186570992362a881c6d10daa2c2404290a8a1d326f44fe509f8e7218924fdc5250a32113a09dd09f21d22a2c84c89fb143243ac87e813b1b15440635590ff90161bda87ec59b0ada135c67750e994323c2c84c909f143227ec875809118e21f6c7768d8b0372036c87450eb899643aa87dcd0918620a7a817c78f106127ee84f902f151642644fd8a19027731bc09d890a93f728644fd8f0aa1f3124c6c550dfa1be0a7a852d0a5106143de3fd8c4093f740bc50c909f037606f4776805d21ee017c0b7816d21322a2c515893d11fe210c42a8625011227ea87bc4d51dd6362c67784c90b3143d63a6876b106143ce42b8300a05f28648178f0aa1e30a7c7bf8d08a1df15b42cc845f0a761134277502fa05e1f6c84c44d58b3615b426a8ceea1cf1734306502fa13228646378a8b00d2427c51590e721de02dc49e8d0b11fe210c81789fb82be226c3b680e913f5434e3f68eb293f723b43e787d5105a1f8c4fd8d7f0ada172c6c58de708ea434c5af50ef997a044c0dc80db21d243b66c584c921d7157c2cc50e7a132286484f809501423bb400781b901b6439a874c59b0ada0a6c2318ceea1cf1f3c150829d1062148c38981e8a1cb3a3c871c237047207c40f781c303820d8a870c59f0c1d437e41687b3050942468488446a1bb166c656846903d5436e86b8123022e247c86ccc710375435e0de81b902ce31c286ac2d70075434e5768ea0a1a319cc31250cf812a028430e800f022e19d2866c8cd1a2a24f2848cb0116062edc5c28a3f16d24242865cae7153e432683a8ea0a18f158c84b89ff078603742878394950f2a7c54350c586320d7c1b28e4105ea3aaa861c255195a3bac39e8317043143068218a350aaa145c2b650b78ab6155451a844f0a4a166a85ac82d106242b63fd8e94a153053c3f690b6a13f42b40a7909f151642640808a19127a23b448288ff121a3234421885510ae42d43e790c1010e42a2860c78f105e402c39f8620a17f21e42f483c3217b100c06e8186a17714041ca50b99062)) (q (ReplayFast.packedGroup 6 0x2d8e5d2885096232e8c4284839973e20e2587cb9710712c365ca88388e6b2dbc39a4aff96da1cd2377cb6b0ddd29ae5b286ee94d32d8c37744fd961e13f2533cb1109f9297658684fc888f2bfc22340d194d6034252dca6901a1296653380d080a329740284a5594b6014251bca5900a1063652a8050800f28dc003418b831a00340c54af995f21592603cc47180d30163fd8c049caf282474545078a0e395a7ffcfff0a55431641d90c4a17f42fc2f04ca194123282606ca091819231e50488c69e9705fc7a5511d9412342245bc449116d263637a898c9ff3112c7fc4fc394163f0a7bec3ab1ef933165048cc49afb28246be49e39412278a4e7c46b139d433e49486c4874f0e9c6c04f69881a3da2659ca091965330e5048cc2994f28246534c1b882e306a73ac40d1ce9377614a8ddc986f1d3461b50b78c3e433a844d0b72225420e8449082a10f109c8435055881a4152607c40d181d3ef639d8fbc9f6b287c7da4f95810e3e52664c6b719913dde508890a9833040460c4f058ece3c1277acef51eed3dd62268f749817105c6054e4f829a393a1ccc44d0731369e3b58da699c313046704c918a963242621c4bf1885446e51390b8a22f1ae485c4b078d7e2c1a80cca0f2031135650784d4a20b10548824657882a195a842c423210941de2119076a097103c825504d881e4132824c40f2091407620d901c9fcf28b480e4701942a3f9a114c2290e01442e50889629aab1b046aa45978842165a880ca1f19950c561ac83149ccb108473250df824e380a671c18319c5432e366893c9cfb103c73e50ab94263262658ca0d196136e66b78db89e0710647814ea788223a9a6acc4dd1ab1424e089881a997f284c65f4def8e9237ba848c5611c3529fe53f843320d71b5484c4fe59c7a045c63841f583ea08da577c29d0cea09c46114a7f98e6230c46780d514fe24c449b893b0fa615947ff856c94ff233c4828c730fa62bbc849841d02a224e421788c3119e31cc06a8a2b14fe035446188cf18e615947ff8fe4a00309bc77bc8151ded3ffe6c58517130227fc5028ffb8f6227327f2c0d50aca165451a8fe504de272c14f81d5047a1bdc40a82869fcb03544618a8b146a09bc7fd4a7f8ed6130c752819d0fc63b2453f856513022f0c5018d8b153e165411b84ef03da112c80389cc9e5b3c246c584cb0aba1662784c56d0b36155c51a4ec98fc63f92580c5e51601393616c839e9b37042c6414d9182fa003a580c77d0c412bbe46188cf18e603544838b0112722bba6c7c17f001d2cbe3398b2f0c492a0e08d8a829acb0a94625c1d50ded2bbe3e98aef0aca205c50186ab0cd6190c4e685110a2e0a82577c87515dd17be2f786ae97eb074414e4b9d840a0b4a5c7c56103060f0a5b4c67502f205fc5b3c5b3001d2d6e15282a103a209b40074b5782f2003a5a9c04b1c752d0e79683a2965f19ac6f686ae965319ac3584b038c8e1aba580c8cf120e424a577c5651e11259637982710c8640da245c3051c7504ee4a2899481ab122c06a813b127624e485a439b900a20ba06ac13b08662a2c1cd8101091610740a6893b127210bc4998a2b1fae29fc5e18ab915de01a404387cf119a230464680d50fda1f442958af90b2a28d426b89bf1a1227fc4b2871110ea18a2577ca8b027610cc1cd8101083a3f5c53f8bc31572122c0a68939126628ac57787ed0f9e23343e8852b15f2165451a89bf21f6280c4ff87b30e82206257cc53f19de0adc0e9910a95df2a2c09d84330736040420e8fd714fa2f845a18a7f17862ae453d8bf716a6122c0a6893b127210bc4998a2b0f9e23344608c8d15de035444d860d0c1e171c2cf87d10f7a14ac57c87e31016204437b81d5053e095c15982b7090241aa06ac5e10fa214ac57c880b10221bdc3c481d50c520a9414f80d502152be63558c210f6e1ed487d4aef8e9a1d9c2f08fbb1dde18842ce87170cbe1f44316852b0d5e2b9e6f682a494870c141a3439b891604ec49d8939073642d24c6c8010bb325fc7f8439b9186233c639848b027610cc20e814d127610bc4998a2b0736290c03480870bb21fb47eb8a7f14f22f0c5fe8b8d16ae207c3a68eef131a1efc64185c716ca02f4347868917aa23e456acb4b0c7d290e1cd8a2b18e604ec21988cf10ba10740a6842f1516065453c8a7d17fa2f845ab8ad514861fb48548b2f0ea21d743df86ef16c62d945b48beb17aa2e1459b8b4b173a40ec1b7836d107218fc44882dd0d120d1402785da94870e6c09d8433083a28ac63988cf10ba10bc5458bf5029a065453f8bc317c634dc3e587bf0fd61bbc5b18b6917d62e145e98b9d20760dbc41c89411122307a51fcbf715ce0e8a1cdca2b18e604ec21988cf10ba122c20e814d127610bc4998a8b01f203b41cd8069010e01b40038a37147e290c5f58bb7170a2cdc5808b67173a17643f6898d103e2e245c98b8d171e2fdc5948bc317222b9c57c8b5b17ca2c0c82e8aef1072176c47c868e960712e419d84ad1896111a577d05d10720dbc47c868f07be1cbc19c8998931b1d443ae8f211dde1bbc2d785e50f3e1bda2ecc08700d217842ec86290d561e243be90fe87372a2c09d843301da03e45158c73083a0534217839b097212b45778b2f033a1d443ae8a790f7e2632577ca8b027610cc5fa842f14560e6c25684b918e6) (ReplayFast.packedGroup 6 0x25405091591ba206e20c8c5e30321478e100831323c32b3454951df8fa631ca8eec36705e237428edc50d07293f967f28e1896e32dc43b951d999aa247a8ebc1bd03724756050891ea31b4634129419197ee06428e9c15523a3096415b51cf8f6e0a728e6c0910375472e0e0807f047147261b680f10745471e4a885ad16622f328e2c4bb2387070c11c51c1897a16028dfc0090016063a8dec4bd154546ee63881bca367359c6c4c7cb0f7e3a1236ac36d01820e8a2f7c6d50bde46cc36a85ef2196285c6c48e3d1e92233c46181b9236337440b981650b66028466a86750c4a46c432a50cba196241648288ce9b1317bc36a8d892367456404a9065919e19cc8324d899bd21b546c481b8a0d712fc63988cf149a217458f8b211e5633cc5ef82391466006c7c1c2db074936267c187ed027e1b5483585ef1e92233c42e81bd00d202b405580a1097e29343b5891f163e2c7459085491e56368c67982b71b1208e41448ea0a36317943798798a35b152457d8e8514820dbc47c83e0a2233ad48884f838bde1b5483e45ef8daa17bc8d68c731f0646663e981269f071b542f78c73118606e46e8817302ca1f4c70c90bf00522bba2f7c8cf120a1b548d985ef119e24146f4906b0daa3d2446187670fda207c5c98d2d149a34fc18c91990246045c48f8f82a3331d9c3f69199103d17be46789050daa17bc8d891b3942e24f22f7c66b024645648a285eea363233c482906b0daa3d248d991b0a37316f437b51b38ece05d469f8b2117be3e7c8d981bca36f073c11951b5913646544cc51b382d201a485f8cbd0cea226c25f869f0d770d1c35d8998a3631b540dc51af951a2f6a8d6ca172357202441651a9889a0ca28d3cd9907b60c1456851a58a86151c8d1ce0117b625c28d0c5491d3d467e0b98f34a33b095c1665199972634b45269198a3371dac0558f20a33334fc8c9519793de3aaa8cac089046e0d1c242830912e1464e0de81b902ce32f28c8cd2d1a7d463e16d8348a31b3b0c26b81eaa317286c87651899002461e3fd86f6a30b286c85a5183810e3d5a8c0cb4f15c115562aa8e48a2ff291c5a8863e8baf29bc2eb8a3aa2fb412432b84c9173545ee4bb8d22a2f3158c64483c2a2ef42d4416883110021c3c3cd51758b5e310437b8801105d45ce042876d22d545c602e805b094145be4fd8977141e348a7b7c0571edd45b618c8360a2d7225430750bf80a642fa6e5c069012a024c3b48dca917f386c0728e1b117e19543da87af140545a662a8590a2cf23d44788c6aa2cb1f343e086eea2c7060404c8c078d6e178c603516180d202bc8afd13b033d04ce004800d026545767a98eb2a2b7002400681330d7a05bc04981baa2b3048c08b800ea2af060418b83c2a2ab249c750915395da2f1a8a8c9bd0ded44fe28c8e6f0a4a33bc606877f227d453e655891113fe27644d34911922e2444420514d8b36166428c8499089d452e15b82b904b2096c0f88362a29301a40de514787c60d1c7cf8af2a28b05bc0b4800ea28731044174bb591fa29bc5da514195423aec6808237033a0aac759513f8a321494227897709ca2884606878b21fe28125d3c083174d44f638485aca277225489ccebb178a24b25f5c6b70d561acc323890117d544de4ba881113f944d6445887f148144ce4788928a263021c44a8767125a2f1c5e283c11a0244b440f912f8f961efc3f58e84a25b067c0ce80ed01f2051c6b3512b942a165a894c20b04121bdc7facd8b1fea113a893cd8b054a0a840e9912584e6113a845c2a521160a72891cef51a3944865168c971061447e3fc86431bad42fe016800ea0fb06e40de816f02d23ffe050800e9f8706e40de816919793dd60a68f4b92563a2e75e819c9bbb1e34516882e985b003c420873d10e6019a60dce0f14590b8e5b78e8518d60b8c6b34c078d5e19a6321866917fa188a08ec11d025e003a602c05d06c92fae34f86a317d630b43124bfd8f121df437b4beb80ba178c5f58bf78b6218925f5c6430c8a2104314862510f616bc39d86f697d316bc3c4862297c318543574bd58b3230242b64bc9997a003c44c80a0978706041e180650d652ede17b895b08e52ec63c38fde974f1dac44b84c3125a2f1c5e28e8f07822e966808237033a0aac40f4ba386323aac1b24ba19412301a5cfca1318092e5e41f8ffe972b21c485f4b918d6e3d2a45bca1b116d263641f898c970b20ec7e14b83822a306a5bac2971bb92c6e20a8f7494e72c6c5394a6596362992546cb1b15192b1e58d8ac695c72c6c5714a9796362a5a5b7cb8520f92db65c28b8296d72e145ba4b4f970a2d3a59dcb8516752cc65c28b3094e32e145384a63970a298a54acb8515292d365db8b4c96732edc59c4ac3976e2b0a530cbb714c12b7e5db8ade959b2edc5664a6f97aa29ba535cbd514d5111e5ea844694772f5451d4b0f97d62c3a534cbeb14d1001e5f5800696cb2fac5e44b2d97d62cb2560cbeb15812c365f48b0c966b2fa459a4ac997d22b22028cb9100a12d765c88b5c95632e445584b6397862d8a068cbc301a129565e18a5496232f84588473597c21cd251bcbe1146d22b65fb88ac90a32fdc42844fd97ee13f252dcbf714b521b65fe886c95ff2ff457f4a5d97fa297252ccbfd14b106365fe818c915b2ec4456486d974e21b2428cba110a1))) (q (q (ReplayFast.packedGroup 6 0x34d45918de30afe12c425285411c0249f469b874f242949f63f49214a4f710140bb8e1aa4db31cc09d8a1124da01a42f7808509ce0d9c4678973134e348c237926ea4db49b4934813b24d624345088c73119e230c61e831912e647ac43d86770e7e1bd47f852799b5e003c0e88254a4ef17340c6526da3be49b43b485ef24d249ac0a88d370fd21f949398c72a4eb311c4d3527382a2067469a8b230f9615fc6f18b6f0a8a1504259900ea4db17bc934926b02a2067469a8b231a7e04ec273926d24e3284463988cf12e6269c691846b24df1c447f9526d827628449368f490ce2233c18f8b5aa4db139c1b291231b5e091c08d881aa4d704ec5848f48a4d304ec51552678fda4892932c49509323bd44d352639b0a18fa930c36d073904ee09d8de8a4bf0ebc1b0525d870636ba92dd0951bc1496600f8df2a48f160c5908b23164a33cc69a8d010472067440f801b028a491a92bc4a924ab15142c05253902a0b4a928c56b0ae2113a927c2ef06b937ce6f98110a3db26648f6860ca3c30c448f081fea49b47ec189524b86923e7c53e5219801e36bc6fec2f106cd35ee29390632432164209dc13b16121d9c2f78dfd1af61fb436d9041103e03b407c806f1726359c6969240a49312a4922c5470b0149062c1857f096a12a491bc5431c5135ee2f78dfd02762c246bd8c73098202143b392450b0603b407c8b251a02491c40f4d7b9af631ca914c1d119593b360e8800e9af749042f78dfd245204ec5848767249201a4043806f00f635ec0768193148e1efc79692150fd2207c5c68e31246d35ee3b38ecd1af6207a766cb8917263cac69683c10afe160c0cd84b5095205146b392431c5135ee3e98d7b0fd2485452380bd028a003c0cd81d11a6a0a9414e8b2304de160c7668536a4931d9c92280ed01f2491c40f8d37171a052c5a28a4716661f2c7968de0a48f1f943f487cb1e5a48547428a47212a052c6f08db7033949163b3819f1cf229ec69a8f2b16462e342c1881f096a12a43f492151c02490e27983a2a48317bc6fe813b161231cc91ec767247a01bc03d923fa47e03b45238c63242a47fc3f48c12a47f1efc0a8819b240a34d45c98b23103e1fa491c523d82a234dc0ce87a10fd234d45919238a46703f4919523b854232bc2b882051d0148e63e58b6f23fd48de3478689114a45fa91ac255195a1cf410c5227862616b45988acea41f36741e14dfda3be37f287cc26f14693f664a292269e5b17242e691b29e1311c414d4dfd81aa1d9c2f7920f010e3c247968fd91d662e4c5c68adb1d1e2d146fe4fd98ac228644868fd90ada43e47644f098bde483c043813b16121d9c0a8819d14fa33cc7cf8e1d1bfa3c22919c151033634d45918b8d0b0615fc40f84b5095248c62a087e9245f38048b246db8fda053c36d881ea45b1f8c40f4d7b82fa080c04b83171dbe35ea915ccf31f3e38746fec89b0986183c11c83491f821c2c01182d91bf948a6338813a9e133c243e98f2d94323cb2913c4b91335489634783df0b920db461f4c6786de290209dc5ef0276319c911c08714fd4886103881305a5487e2df800ea43b080c0075113901a204c37b4f09944a15768898f090aba27ea7ecca191fb1486e0f5800903114866251858b18aa08e41379217837e0a6a633c13b0bde29fc034808509c2286463352158f961efc37752138e261e52908ca2511a5483e50c90eca413212c89e413b827637a2903cb450c1904ee09d84bf0bde021c44d8767240e482407c8b2716922e4c5f38c730c1a183c40f905d0f961efc394920d8b5a482e84a8e84a41312fc043889b0ece067c7138a7d1a6a15142a08f9f1c3a2e341a4860d0c1e207c16c87290e061e845825207827612fc2f7808711361d9c467885d149a2c845918f9f1c3a2f7c69a8349068e26640cf8e0705b6121c18980ed23f5481669683c123fe066c0a18c62920b0c5c0be83c28277241409d520384de113a900c2d30a120b3209dc13b1bd140ee6fb86889a8b38a456182ea827717bc6a28c73119e230c61e885d02760c648f585730786100c1cc90c51d5605dc1ca80a3089613b209dd03b027603e40cf8e7914f615142a08f2b07460e941b782e505d2394209dd03b16fe1d9c09d8149033a29f469a87bf0f96387459191ff16622dbc2e78de0a0772dfc037807b02752dfe0a18b7e82771d9c6318d6723fe2c94680881f0f7e1f2c09d8bdd8fd23a125bfc0ed06da40ec0cd413b8ece001c51d83b318c62dfc5f68abf165647fc58f8b211e5638745ef87bf0f961fdc395872917ba223c635836f073e0bac229813a97bb2f7430251ff8afe160c23b854123fb12d48074bdd8b5a20d44a0884f13222f747958ce9073e27441b589b8a3f7001c56551f9a0ba266c6358b31227947de0e9844ea133172462e4d459a8a42628fad0b1001d47ce09f819aa3df1f2c3f58b6ea15303b40cd4d458bde1d9c8548085098245046a250a9987a17bc6398de9119e21748f38d150ece47bc628831923d601a46d780a31d5627bc854817b23e3191c35851ef9136021c25f8a4d16422c9475d8f9f1c3a2f7c89683470c1a26645eb848723db1cbc4b851eb86323ad41b08e411b060b5c25183690b060e7c8f4cae91645479e3b3814d1a7e2c8c5928d351a023f5c0ce881f0f7e1f2c07680f900de1fac62f51e59c32) (ReplayFast.packedGroup 6 0x4bfe29f8c3314063c8640786f69cc74c6458493391cc6342c584906503224c64074813b18e6233c3358f2125fe0a9c4b98f10a0cb064409d86cd23be04c45418435013641928a5c2b903de452a597cb2f119d4ce60c89337827610d46f44191832231ca2eac8151409115611b823108aa0704700900f0dde17546314a43895a290a99ac51105053f4e70f8d390efe081c6e989571fa54cce4fd8594a66334842e783b2a65f171c355500d894639bc8068236a65b2be42ca532b8f5a2b420c8c13b085e488c0c8532981a60612993c26f053d4c963c5877f22261bdc13882cca647205437b4191832228aa990c80f04e2401c02d82d0832303540c8531f91f60c2434683df019e18fa245cec31abe08620c8c13b085e10a407487d3150600f40c88151033629f469a8cf31f3e2e3498f876b0106130c7598239046e1fa43f287cb242a38ec2458a8d0882073a98fc7d315061b3404c9064a637203c8034c0785a63a6c407829317fa3b0a0c8c13b085e1f4c541817f263602640c88c06a63b034c0c4531b810629fa597c5e1165d4c6649c813aa62f33e474f40bb8176293298ac9430ec2266a989c4051d354c460438e78a5774aec31552f9a5f2403a987c1ed05610f2e1ce83cb06854c361018ec2a617224416e8850a613080c952c6b1059a0b4c32192a4a60f01ec6b35305957e0baa97fc43523ce205c97f86b302fe4c0e3e98a82a5ff205c07492ff033634d4591857f0fa614fc541817f00c60b4a97fc0e9027e1f4c541806300b24bfc04282d326033b7c92852ff9cf24bf629f82d29cef39dc40f52fb85ba0e9297cc36d18c54bde57883daa5eb1e3c0578628a5e73a2414852f1897e4bbe0438e16a5c3208c97052ed80c63b0a975cb4f0c7d4ba65908f9f068d4b9e0ea8ec305820a7295dc78f0b5e4aea96fd2df100d4b9674a92e504e205dc0be800f15062fd2972c8231d2a09c4166823f04064b8e541829ca5c31ac496fc6431d2940ae8158e94a5bb1c9c6c58b609e8f29144164af19e562bc209dc13b142e1b447a352db854a0a742818536a5b309c481b4c85911e321296bc00f1b5e0be41b352d5827e053452286b0a5a7112429b52d186c20d9c247832aa11f226c847860aa59f2cc42d652cda57616bc0ea862b0132042c965ca8310354b2662092c78c3a192433a52c588ca3fca961c0af06c94b062e3868aa57f01a41b052bba05220a295bc44d0a6d47ee8fd83109f6716bc33386ab0fff1ffc7d951eb8e861cfc8c685b30c45473e70487fd232f3104418413b827637a2865d0410ae6386c201813f06062946528819c9e9329345918b251a6a34048e7892f8bde4adc0368079148d17be0768145033504ee09d86cd2196286450585ef232e24bc7a488cf118630f442e91eb097e293458f8b2116462c947958bdf1a6a340495d874d0ea21d7495f92b700d201b403c8c83017a291a95fd2930fca1bba95dd05d103e1f2c3df87e916de3a143778c6b256e01b403c8d6701da0dd41d152b7833e067407680f90296291a8f5c90d063247ac05380690c363aac8208572a32f24bc486813b0d9a432c5058a191e9217bc4678a9d0bc2189491f831917d6029c8cb523fa57648cc260862500d21dac2c18b2119e608e40df8b2f25621f4c33a829d054a190c2818284a467060c79c514183063cd2790c13f029a3cd2497c5ef02761b348658a1914163d244978de9119e30f48a092b716fe48fc0a88f210ce616cc05792330946136c2c1830116460d8469a8879063e066c314800f01fa2ff41248c9ca46702bc1b2836710f20c7c18086291dde003c233846d17fa48cc13a829aa47f12fc5268de3164a01b403c8d01148e473e93e92929e4348fc0578f210c4a18ac91985e910f22ff454183650cea09248e7523f897e378c034806d00f23c8491f5141919e286436685e1153a189431092bb00d21d34260858316462c9469a9141033a205c09f8f3ea57b1fdc5c0ca6b17012a7646785e10d9a16bc54e52bb8c4a18840858bfd0c8e4ae640586aa925f04ec49790caa56f13043b58de300ee01ac91f52b58ea2317a959ce1b00ba100a958c00b001a02c2957c4bd164d4ab625e80831c2d4aae29184d703a611ca954c2cd254f0b4c952c50905054a8e59e85daa54302bc833529f9c02485294ec349068e0b747634263948231ac742826318c54a6e6b58a8503994a661e68344a52f0b6c16c8362a52b359c6318aa7159e09a4222836b06220f6a57ac3e315ea2ae2949c81f0ea24852245c2db0392122c1a041918d9a02640c852918c8e240209dc13b1bd14a3e2a0857ea51b138c2c9528b9a8e207a944c4051ab94a1609f814f080a0f0a93fc381188d491e3b484bd248e385a936c0f718c504ee09d8c72a4d72a0c5ad526981fa385a287c4a3134d04ee2f7926924fe49b4043813b1e922434508850f0e9a1da433888cf12e6348c68f84a309be0f147f987191c2e328c6de80fd13fe144414d4ef99a6a4854591857f0b06150c2a392848a1f04ec508927f121a49ac2f7926d010e41042b988cf118625cc4ff8a050f621f8c4e68d370a1e3be2943ccf922594a162588e00a507172c2e68c6b05ba0d241a284790625000671d8d21000217345958de0a1fb2b445b790fd1b31470e25b91c2a50309a45558b50a4ff17bc936926924d631cc0438151033a)) (q (ReplayFast.packedGroup 6 0x9c423586f70f1634728d8c26f1cdd43e60768a469f73304c5264b018a82403a552c2031d012a763bf935e8d9b250c60f435b98e604ec1ad841d083e24346b784191272233c3668f4912e629fc3a687931806020c8208573101e281253fcd1f1a4624fc25184650b06328c58f89ff19d226c44e846cd919e04ec1ad841d121a107c20c86cd03222a742f08675247e3f721adc35b18e51b5639f874513f90d6e53f813b06b610ac21890f90d9a064449c88cf118624cc42e87d327222a9425e8583163e2c745908f2b1b4633cc58089732362057c2a482b705722bec36a81f103de3a841448fb90b5e4e3c3a692c4a71f08e490a807d148d3ee64b98675235a3fc46018fb9103146c68d886750b5e16cc6e881b5012a42dc0078d1f212611c47f951b1a72646b432a8c030016300468f51ad8f5e4e82580c4bd0b062c845ef8cf3163a34646d1885d0ed646c49c7905d0f961efc8d64aa58fa64e4458085af0b664e7c552897327452a962a480ab036a04fc25f91a1163e2c745908f2b1b462f7c15b82b904ae1b54150829d03a614dc2788dbd12d225fc43a86f726e61e7c4ca82690f9625145524b01815606d433a8b010c4a308c3248aef0bd2063a9c8c7e30fda4e4425e8583164233cc8d889731fe228141389251054211a414e51b1a3621dac0da8069012a028411c938d001d4e8e9d787930b5e4b1668f92c51a454e46055939f272216cc5fe8675274618929d7c0ab0f2618aa9d6c30907c52a965528a6b03f6111a9d5c8fb1481427e84f862aa73f374499dc0ab03690d6e1ad8c72a4e303ac61f45d99806347a1add0f902a229fc3668191027637a449c88cf118624cc21a885d16fe1f4c2ec835b0a921fb469f82a7163a2c8c07c8da31a3234d472782b9033a1e9c020929486b7233c4b986cd027624e47848815101e1bdc60185af1a460d6c3154f09919e25cc09d8933118624e40c88a0513fa3fc428592510f72311c9388f09134d17663e981510bb24ea499d85491a7e0a9c58e8b23164a03e46d18d351a020ae40ce929300822994047533ba73e1bd44bf933aa75313046a38eb2a73f02bc9cf880f274f1bdc5fe93a58b5e18aa2ecc7d316fe1f8c3f693a5273e1bd42ec53a58fca1fa43e592731d0a01ac03b8d66a73f02bc9cf86670c5618945fe93a390ea4e863da89fca73f19d42d786f704e20a8414e87bb0a0a074c29b539d8a5a49429cdcd532583494474052919bea4b0287cd0f91a161b340c888cf153a178433a86250c8e3ffa87cca7f1a161b340c8813b1bd2233c54e84350bc219d49488624972f27345034a7f98e604ec219842f14320644467893314fe035404185650fa62e5c15090f90b294e66501874113fd4e5e182834292fb25f437b539584de0f129c9d093053a09c432a51b982ba0c1c1f14aef9ba2074414e8aef04e246e29c8d37503694e3e09f938f014206d29c7c13f02be06d403480950156003c25e8239271b06fc849538b83a6148c152538984de0a829c3c06f029206729c2c61b1ddd4e0e16e8348a44709b41664fff812a3ffa797c13b244610ba0e4c2011c762a440e480068bdb2d3c63545bb8bda1bdc2de85bb1e5e003a9c0c181001d481e9038b8ca6ff0744761537d84060a746ad82a50a060f129bdcdc105352c0e0bd8b02a6f301a47014985863a261443d521f81fa0a9a2f6c5eb0bda487c42053779ba2080c166537599aa37429b9c76b01563bba108c21105a54dc62f08840a6172504985536f86920d1c1839296a6db2ff46cd536b92aa1bda9b4c5c90eae18329b3c25b0a960ada9b2c97514094d8e85187c718b943d6402882c965b2cb42d6419183221b4487a90aaa6c32554814535f92ea348a9aec643192d4d6e12c917ea6b316bc4b3535780f6318a9a8d0b5105a20c4400879aa1eb0644368931901d204ec9a89357086610ac20f8431024e12fc9a98b1f16423cac67991ab2026472485a90f50112438a9abd35103221b4498c80e9216a20b4042880901aa4d562608e16a6a734fc8d5535183221b4498c8e08a69f1e3c62084c10f3e160c58f8b231e5633a469a90a3202647241d28195002e01ac9a6cc6317e231ac4dc90f792822742704ce0921ee20c29a5c8010ff6310480546bb9f3e2f7c35d534985b212e41a453478292050c6b34191832231ca988cc031905494e2248534832306448cc51df889215d2731c21100cd2c26101817d24a6398a0c8c191121a04ec20e8b0923be2a0c20c931901d2233c191897310f617a40439311033e385c29f8d3509462e349a250658e9e4a7a731c20302fa4c8474d86f705261e2c7024d7998da102a584cb0918e52cbe04387671ced2c2609d8191083a35bc20c80e91e924bc44878b08864325544ab895326821bdc2278841194a0c846bc4b0996122cba0c8c19118e525664cd8995110625c20c8d065027606440748e6302a2066c69a8b8d1646477c098843515064c6491e85831a7e15fc49985410a8a14fc251934512ea256468e874d103e1f8c3f48a03242a380422884b326724bfe3c586f692b325cc4ac92ff1082271c4e49340a68b348c50293438e9a48b29a0c97512ee1bdc4ae844ea67f016443d52ff8a7e280c97f87e30e32207c3b4933d812e080c65649598a7e20f44ac895b25fe4ce437b8975267720547f8533993961ec422789771409) (ReplayFast.packedGroup 6 0x1d2416953cd8f0e255468e5323901e4c8a9e5ce6f0b294f2668f887b12a621029e3c6f7278b1e1c9e1c9551a3d49ee226844b001a05dc1c5927b1eb610029e0c19b033e00fc0b1807714ef28ec53b53bf9e22261a9dec4c327694eee75d8bc512514ee65c68eb283c725840f18472a76f01ac03b8c62a76b020c3b5819f276708dc9d8ccf314f93a460df8e90a747020c3b58e76a3b703848ed53a19f3e0b5c1a053938442236c17f538f81fe237a35dc6bb26bb2efc49652c98986020c9648346a6a73a3c11b534d8ac24d329a7c40f0ac214a49a6ca0f0ad94d16041819ca66f289c2b653199cde28842c952d9a272416a964cad91d76067a94acebb1fc5492e69a8b23234148ae44d80870c1d488e2938e81154a08f446751e79dfe0d7a6c8c1771b2145de09f82d0a0d705e49114fbd81a64c747dcc009026d3e7656b8be29e5f01e416d924b03313c260368c629d9b3b348074f0594864dba766cb310b5537a619883de98e7178c04d8628919f3de414d46d186de20e21adcd8b0b2104ee1ad86d1027642aa461c78d19021fec41745f1897a0d220c8c82f26ba1ac209dcde9027631cc218835b0da24c6485a80891e5e3c1444d8433097e107c0c8882d22ee202440087fb0cea468446788c312662c8435d8655001a17c26f4d31906b61b447044c7386b61b4498c8c7322ee04ec6f484191e5e31cc1ad86d11d9a4c640c886751f7213047ce4de998e60d6c368931922ee37a463980871e120d6c3688ecd2632064433a8fb9149a1db49158b209f7320b441887af1d293c26797835b0da23b3498c813b1e121064212815101fa066c69a8b2326a53c266f48ecd18e6021c25f926898e731cc09d8ecd1e5e0d6c36893191e121064212906b236a40bc260854902a24d4c58f8b1d16422c8c7958ce91b4634646798bdf1a6a3ef48ba879f0ff620bc467874d10ba3ee4035807723be03b4523929517b60adc15887f103e21bbc4b889431329477e851901307460db49a64fbd82764c641ad86d11e1210947668f2f083241ac8da902f26a62c8c69a8b1d1a32368c2a4815103223ef44678069120221740ca80bd259203e441787e3056e0ae40f787a7252941ae639813b1e12109407e8f2f083205441ad86d11d9a4c649a98b231a6a06540348c810ff620bc467885d269d3ef61ad8c810da2064409d86750c4a233c499887523593c26784813b1d9a3cbc1ad86d1263235bc7de91b5205e020c0a780bb01da477c8ba87fb105e1d3483551df82763c246b78ecd06b61b4498c8fbd205e020c79791b5029e02ec07681910cea230c835874d105e18ac3fd92b10ca946d6418882d0f0240a27dec13b1d9a3c246b7835b0da24c647de902ea11f016c0074ff184e231027dec0fd25593ee60ca80f901da28ca7b1c87918513cbe1ad86d1263243d2788c74905a93c2699b8ecc9df33be41764b5782fe2d5a1f7ce8107de0b3277cca9515893b361ad86d1145e03548d54e4d81aa3d1a2eac5730ba9392e2b285d49bd73a2480785a516dd0d6e1ad8c72987b028c6144aef92e621024b2c9bf146924ee10289fa86b70d6c0c8813b1bd224e449d88cf118630f449989650866107c2188ecd12e637ac3e98aef02be15243f68d3f163a2c946d18d01056e207c12b874d0ed2348c1e28dbd05412bbe5778769097a160c5928f091a0248b47f84deb92e621746f58d3f163e2c847958cf30fa61f2c3df8e4b0ed2022425e8239046e07c40f781f31d421bbc00d8a8d148e073c1b68e4c9d9b04ec4b28431083e10cc467885d1bd20d6c77c8ecc95df3c247f8881515de1bdc0da81d5103631c2784c6f3235a4b6277cc4bf11361d9c5268fb9163a2c843f487e50f9634645ef8b6f20ba26645ec8c6b12e20dbc47c8545060a0f72766c13b12ca10cc21884bf06b6226c3b3841f126630f446188cf127624e46f481910fa637ac8d08b2119e63e7c70e8bdf133626644a289691c96022411c8e7f211e46d48d790169c97392c40588110dee07541528dbd0a6e2734224857513fd392e7f889fd0de6190c3dc90369bd7467c0b988170c861acc43a8ff092cb233c09d8933118624ec49c8de906b606447978ef91c9610644b289731e2215fc5918b251a6a34043e98deb0ed2021440f819d0fc605347844deb89ce348c4d393450f163fcc6f5844b23bd25961ad8f2f1bd204ec20c8b7f126630f446188cf127624e43b391e70fa6259404293a90982385c2c180f916422c8c6798d35046e4e1c39691b292cb205c1ad819112ca3fc443a86ab1e7e05fc7b186471d993d8e40d82a5053a36bc13782bd1dbe14da725c4350fa6392c4b98a7f1f7a49cc7f886f7102e1c3c3898675054a0a743238f63050949ce4058643140a0fbc3584e4b810e1d9c44d84bf149a2c9c5908b491c961aea923d25114093be61ad813b1df21da40429247083248f60a88d370f7e1fa49394ef986b6064409d8ef908321f4c0a8923d142237ac2a487ed1a7e0a9c5918b2501f203b469a8d01270e207c6b3923f8f961efc3a78e849bd7139c54e923f24a24e3c40786f70f16075440d8dea9df30d6c0c8813b086a021c7a487d314224e4c0a79041033a1d3c77c53938ae64e3c40a880f0dee1e2c0ea829d04de0b049c8c3c51ab54e3e5018a0512ee25d496283c5247e113a962c505271148fe0e9829d054a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3ca0ccd13103d50563e087cd0afe2c7c58e8b25155a368c6808291282a2b44a0bc7eb0e9e207aa0ac2b505621fac05f8c5e95632ac4592540f83a60744a05c44f001e13c405e8362a81331c40b28127281249440e9881aa81309b474d93518476206a66ec7a10e061bba4eac6d3141a3824332d3512155084640a821087973c34702429781d232bc28f8297053214ac29983cb19ba19946af8d5b1c0a01a46f681ed092e081424d849f01ae046c0cf8a791a6a3aec6d18b23178a2754a048a0b2816102c502814d0a921f8c15c540b9a16345c0a787ed0571502669f892911da102a4eaca0d216a20ac3f18805029e0ae42a4840b0802243421f86e3015d1996657851f052e0a6429585330796337429880e90cca125c102849f13a944ee3628c1693ab1d34a0486db281e1bdc5fe86f90f16504c5c98bc7103e1f8c3f387eb281644ec37789d500de01ec5028a4716fe2472a09c3c11a5a067c0cd924100de01eca08c1411acd503e4de880b140e502c48e940da3222f1a89dc19f1d762f14a0589bd13aa1bdc5fe8a050f1644ec68b8e78a817281c50088ed1252282aa04ce95141a1feca02c9bd1401199665694050f223a543c2878f141a1fec4de93510f763b94349866501b222e432854079e3e0b32a02c0271bda03a4a02940700d2067c69a8b2314f234643a694090b0634fc82084bf123a36748b084190785502650489770f161e4c2508f6f0dee0c0c05a89bd1b3a453c65589ff1d3a05341f188f711fd501e03480e91d3150169288e9a99bb03a4251848f09261244267848d19ba500e09f93fd9a62066a66ec0e91d36337474e8579164634d47eb4cdd99ba035c1ca88bb078610fc5058ca899bb102c200843f12190f2e65784750a6614ac14c82970a3e044c08f8eed18e208247618cad09460f142478493099e123466e83cb27fa225ca00c92b27ff2c9c5e353fd923e4f8c20f8c4f217610021e5c03d01d24ffc74e80671d3615ec58f8b211e563e7c9fe815f02a6178c44d83cb20264a5a9ffc0e9027e37449fec5490af62c7c58e8f2b1a320f8c1848ea099bb1d3407488ed19ba282c4ed89fea7df15ec58f8f2b1d414f8e48f841f07853376476889727c64fbc47b8ea1228a3cac74e8cdca7df247c205892d06d24fb651f8bbca7c721944cc8dc517c54ed64ff9399130d4d3e46588dd10812cbe09f89df81fe1c9e75f892c87df158c20a859287cf0f9c4ef83e70a5627ec28c934f0ac22cbc1f78a35040a094c7e88d5b27f601a40df80fd033e29ec556829104ae4fba1f7cb2f07de0f9c295934f0e4e105420d858901fa4ed48b7472787de0f9c29589fb269e4fb407e93ed0ac21c9c2cc8a8f09264f8a9f6c56102e24fec24784910786100474d88bb23b52cbe1f389fb07de2cbc37986f50ac2203c4de8a0112ee1e649f690189bff26f45014b2f87ce14ac29289fb269e15845978491040a126c24f93fb0e4e03f40f6874d0106416c53d8a7d1d763cac6798bc5046e130c6018dff194a31b4164840a9bff22646ff53fb8ac2106c2cc4b2f87ce14ac4fd85190ac22cbc9fd53b5912e4ed2597c3e70a5614642b08b2f05a63a040bb8282965f0f9c4fd872707de14ac9a780fd0e9a1f8c59780831ced2cbe39b86f70fc62ff4597878a87df20241f753fb82e2106c74d85990506123c0708400a7cb25544d443efa69e0f9c4fd8a270e4e14ac2b083ef03da1244102849f0b32106c415882d01fa020c3a6905b14fa33cc11b84c3194d4d369b48b6f25072b3c94143ef87ce27ec29585250a3215841698e8102ee0a0c3dc83ee8e4f1054393514d9132249a1f7ca270ac210245008cd307e645321f3c56107ce0fbc9a68d9105a54d369f2880887df4f94404800b07ce4d341f793e50ac2289c1698e8107e64fd62048cb126690f9e9a683ef27ca15845138595082a0f9c24893f50012002c40493f909de085c6f7844b0dea0a0c9fd82d0a7f3091441553f5a7ca20249f28561144e165424883ef269a10541f393f5001a391451a82170e7a20aa9fac491001e05f410182d109de112c23282830f7234221f7d3e50ac2289c2ca83e7269a106c20a934f27ea0fbc13693fd054a4fe424882c1105620b439e82171f7219c29fcd3e50ac24d3420a83e7144e16549fa83ef04da4fe49f28561269a105420d83e7144e16549fa93fd054a0fbc138812d10120b4c415882d03061b8c62053fd87de09c4136846309de124c24893f903be40a437b82d327f70fcc2ea53f9801e05f49fbc80905a50fbe14f846309de124440483eea7eb158451a93f384de0a7c9f8c1d1047a4fbe6c88e9aa7cb4d3c9a6841508360f9c9f28561141e225c2ca8a35094626fc6848853127e24b46448bbf13fe2f7c4b48992a7db280c4c483f305a54fae2888988a7d33aec5e293e0a7cf44e40cf53e5912e020c26193b501fa4f929dac4c30ed6020c82d92c927464ed453e872d0f4212140258e3b19e61c1c11c53e58ed603a415281bf0472371454f53e39eb24e8c4768ec8a7c3223449653cb937e4f2a1f3ca210ac24f2c9a68561144226fc1f3827d13c6342440a936a87cf26fc2b08a210a260e341f389ff12e621044a98d08a7bf416c9eecebb178a335a9edca4505a14f6637193d7948a20aa9eac72d1c754f4e2728594a7a332244b989fe9e231d0478853cf8e82) (ReplayFast.packedGroup 6 0x2eec5e28df51a023cb40f58c610016333a796c52b052a3a6c1cf87ed02be0db4796868ea8a30e9408487cf0a55513e29583a50f9e0432a26ccad0b3651342cc544582a6022404380c700d2128c219859b0b325114656944d88d233baa22c4a30b36506c29287d30a45437604480870b32166c03491490376411ca0d8497058e016c2349234a08f32b4129871308d200bc0f5829882a7022404380c7067e0cd419d80690946054c65682530e261e4425684b91436411c36e84332292166c01790dd0531411e04480871436411c2138d56a08f021c50d807501025114363892d177a2f1c7958a53208e4feca23ca81073d054e04480c7067e0cd419d84a302a61e4425684b91436022411f808700d2502ca2393fb289a1b742198599058e06eaa26c08100ea512e540892d289350945de5447810e0224a058075010201a4a2394450d8e24b45e38a53208f512420d9046a8932a040af88f707bd422620d9088a88b335c8a9d1532889511e36e84330b3206ec24b805b24695116043807501020e941cf80e91502106c8a454218faa317aa05c4270b361484a0d41538112021c063833f067601a4251825502a607440eb940b2836106c219842710621b1c6b486d2a837166c2cc84ff092e113aa05c0c71435209e5cd859082a7022404380c700d2128c12a80750102054c10382031ba2003c41381db20521bdc13d856505a1209e101800f040a128c7e2844f04f20b448148719104e28b47654827895a12e4a054153810e031c251833f0676209c0a98451097228b44188a2d0dba1b1c3698cef0b2a166420d842711ee249c5de8f2b074a04246c5849f1a45209e0448087018e01a42518255067e0cd423a8477095a28b4a0d844f284213fc2cc841b0866209c0af88f71b8f249c6e383e2a84333bc2ca541b945a11a42388595135227e44154d69821235a472141538112021c06380690946095419a833b00ea02040a981d528361bdc578c7fb143620aa0a9c1530e87510c8c24153944e20c436e86c70da6406420d842702be2a0447b8109074a2bc41ef40c7810e022425184bf018e054c3a19421143e387aa21c7db0da5510607481b4a8170814101940aa87f003c1408202a85b081c37b54218fb62c4a3a1c08900d21e44043825316261f6c3c8941d0e86461aa0eca1f105540de50f8fcc96271b4c85541538112021c25180c700d212fc3c8825304aa074c0e8808100ea1294258941d28621bdca078b13067e0cec81b8152a81f09d413b942ca06f03a40928e03925a35a678a8bbc96271b74514883082a71e44589815305412c4e36988290f5e19d442a903682a71e444968bbd1e56054c6e0849f1426348a0b0c7fb1055054e1d280f518c6403c278844f0a6e127c50f8d22818f12c425f84a5010e01d4040808900d2128c0a99421018e5074a1886f704e205845898cad04063bb414e4b1380d202240408075283a50c437b8271010e074c0e88b131ba2094c74d9325080a1b7c0da81bb086e04920b0c4a300d202240408075094a12c406384bf283a50c437b815304e2508419f8087024e437c14e81d102c12c4e1028203281d2ac64078377a4a20b420b0c2711a2607f40b087cb25f105863cf8e851ace02f4007880f26ed031ea108153096212fc252833f066a0cec04380750102022403487d10f9a1f040638161025250f470188f712562f1c5e28a531a0207f48b28a471c020ddc0ab83de83fb1d3c3f4881e82c3058454081fd1562403c57e824b162607341488aad163e154c2bf4ab186e213cc6b4857f155f2ac414841fd81e2318c496900f178e13cc6974161955e2f64807943f01d203c47018d67000e2a4c7428a7503fa1d3c3f485c9103e2e4c5c68b871a5a38c457f857f0a820584347886512dd2abe1258c63039a03c45578290818f1f043e8828d2852031ca1fc39d04d73cac5de892c818f04a4a1e8e0311ee24ac5e38a5307ba0f7c27a80c704d550f62088e22955f37145575081822a4202a10c153096212fc252808700ea0204044806909465082a1dca1d1c3d50de65682530e261dfc37b542f853608146e0542182761f443e7941d28621bdc97cc271101e48ee91d8df99dda047c9bb4a8186d64be20a9c4a300d202240408075094a12c4043833f097e37e4a0e94310dee1e7ca178335067650dc496813b0f9e1f2450e942101d23bb4092943b0d9205bc0dd841f0a92054c807836b0afe47a41ce415398c62dbc0a9836d0fd62a02a1dc7ed103e3c545c4542182765074a1886f70f3e50bca1087ed103e2e4c5c68d2d1c6215fc2a48543083e403c0d98c6316de04fc31994398b921a22a10c6c9036a45140b781d1246a508465654378f3e2f1c5df8bc51a5a3874680881f0fc61fac3f6932f0f922dbca1ad00f2867150c2bf532f824e190c35e86750b3a21543028911265d50be3a7942ea86307543c58254a85f1d343ad825304aa1bbc0e981d1148e380405e84f1285b003c104844ea857275c4d3542989f203341b15427824a14cc15054259e560e7aa11c54902be0adaa10c44d092e25dc1048eed283f0a7464e8f7f0f6628025aacb55074150763bf825304aa506e105820d281d37e66fc94158fa204ea6fcc7cd0f8250546fc81cd0fd61d3c542881f1ad62e4c2a18d2ea82b1f043e694150a86506aa0ace892829506e8078b6f0fd6)) (q (ReplayFast.packedGroup 6 0x10ac3e787bd0fa232342f0815f0d12196c58e8da3163e3caca2f82b69ed70354a319477163a368c00580090276207c3a687cf0f921ef43e881d128d63bb4638947509160a942818f6aa8d70044a3580d5027651cc15c54778276160474f84a3103e1d343e789ad935a3232a3ac0091dda2fd2a39cd03103e1c943e487bd1d0a353ca38c19b033a03bc0368d66a8d71d34008800b2822053c742874f02161b04a35546f83a2002477682a4a8db3bb40da546b8c5251a62f08c8c96cb2d945e954679cda47b2a32c07521cd518ea2b8a0aa8bf2beca2f5461a28a06d2a2fc0cd0745517646288d1108146de03e91b6a8b72fc44dc5459a01e4a5c63181070749515e3e7813aa8a303bc631544f80f203ec0cf544d928a266aa25c069010a138485883651b3a362c91a859103a63e22a24cd9d06c951160418208a0eb12ac83a541b943210bc8764f2d868e0d0442482d91ca135d67968594819b033427c8d74a823051ca084b7194d22dc2a05c6eb0b3e3632933c2fd08e5454e56f837ea2931d9c915513f8b46183a878c06f032d437623681eaa1b321e403285f4a11f01a41b350439bea1a3a81fc5dd0b421822773ca9703fe380412d82b09c070e1470d4d6984aa094c069802f211d333e0dd81b9012a3bb2630d07d1dda02540b781ba8c7b06e408990d889731f3c3e8852a86771dac7738eb2866b13942cd8d5b04aa0154a0d8497043211ac81f425f89ca1662104c14d0339054e3c88d22818f031c1048a190412031c19f833b010e01d4040825f02a6109c4968bbd1e56285425684b9288d054e25180690112021c19a833f018e054c104825f0c7a06cc667833b00ea020450a84ad0972512c6304ccf827e14fc6e388f719de157c8784c618b222bd62948a6d8fa6149a31ec153010e0e74074825f0412031c19f833b00ea02044968bbd1e56285425684b915020e8212fc4a300d2022404380c706760cfc0a9820904be18f4536841b15ea16443e9852895eb031c2b14a6d8836149c09285910366388c2ad891f02da333a31ec41b00d2128c2a8863d0dbe05d449681b3177a03a478a4a598ac6164231ec41b024e06cc711891f02ce074412a8cad0e7a422c37987950e0115463e98a0e84bf054c04380c704be109c8a4839d82521f44092425f8412031c19f833b142a12b425c9153125908260a98a6d0f821f4c2a88209010e031c2518c6121ba109c20d944501120cfc19a833b00ea0204034825f1c06165212fc9fb08ea410c25c8a8115ea35a447a88f122ce29045a78c6317de38a431e80f1136e097c1ce8ae514b20f6452e4d699ad224aa701c42719de157c87881b501d2380a878c173228a05bc0eb9234a08744fc6e7c8d9122135a65e38a53177a3cac1ef813f036a03a41ce493b8b2a24ec1694af5a8924f822a8ca6d0fa2054a104ca6d010e031c2518c6121ba109c20d9445067e0cec6b482090a7e031c04384a318c2437420d944511ee0cfc19a8551027e371a2a8c0c70946318486e82090a7e021c20d944511ee020403a833b067e054c2138a6d0fa6022419a8069036a048c8ac8551195a094c38981eb08a203a447b8e43177a2f1c7958a5307425134540455183da080c3f6815f15ea0ae2104c33b067e054ca228087018e128c63090dd084e29b43e9841b011201a42ca89fb1ad215440da9047041245622a8c13f067e054ca228087018e128c63090dd14da1f4c2ca89fb083623dc49380c7010e128c63090dd0836511447b8a6d084e054c19a807501022f1c5dd8a531bea0f8c1ef836d06d6499c6318b1708ea1542536c087018e128c63090dd084e106ca22815301120cfc19a833b00ea02040348dcf024e06d409f904311ee24ac5de8bc71e56294c1f183df0a7e0db42ca83b314da513a821c12721be05a48a2816f03a232b491a844d093e125ca0f908a9b9f021c06384a318c24374213841b288a054c044833f066a01a4a28859520861f3c6e750438a7e23dc7218bc714a60f8c09f815f036a3f1477682031d9d373e06384a30112021ca228c6121ba109ca28859502a601a46e78ecf19dd373e24b8dcf0342044c776820300c6082c8218255053e1424142844f21e21bcc3ca8956a08707540e986f7089e142c684885311ca192c45786ae9b9f06d4712805b228a333e0e8923498c3021c06384a3199e318420d904298c3333c2518087018e0224630940b288a054c19f833b00ea02046e786bd28a216542cd81af211151460a980c70676335c5de8f2b28a1373ea0586df125a2ef479583a5073e0db46e754558a561654150938b092e142422752258b2a42269c58cee999f021c063808918c251140a9833f066a01d40408ccf0d7a1f4c84484a3281624b45e38bbb14a637d4912820513f6514e2b28594a44b23dc3f6815f24495136251847508ee27ec1f1859502be1592667cc610946021c063940b0212511419f833b1c053186a2281530112021c063833f00d2128c65682530e9a333c2ca8c611e5b074c6774c61925a2f146808c610ac9333e04384a300d2022419f80c702a65114a2681a904a61d34656858508d2333c6c5844f0a0624b474d8bc51a023182667c0690946022404380c7288a51342c281a9084e106c19f826b089a022404380c7094601a4129874d195a1c4c0a9833f0676020466794510d79333e47b84691256) (ReplayFast.packedGroup 6 0x20c495944527c223d453e8f9f29a953f609d88972a0a130c041840f0ac6540453e8cf31f3e2f7c1a3830329fa24ac9f088ed11e620e484b83c3148e0e0c01e8186a9fb020c26183470606158c2078a1b100a53f2a80c563081e286c6d686b9100a24745028bc32a02127443b8328aa03201420786b90ac624745e18a1b1972425c1e18e7d07060e1409f89cd001e0c3ca8055078b6619d2028c4c30106286c5e38bbf07823a3c56d8bdf1b5a0d1c402830300a2103c2b194fd923a32e484b8a051cfa0e144b489cd13261e7c4a0894529f901462618083178e3a3c73f83c11b5a2b6c1a3826506922f146d8805106121f1c17155059436541409d4aa1a966286c07f813b1812225c07e8aa10986541688b904b029e390c5e383c1061e540e3658e08954303fc09d8c09112e2a846e28bf8aa0316cc56cc6430ce92a863e38c0901fe04ec3ec8837112e2a84220894513a2228c4928bbf17be3f644c9872318712a8607f813b106a52cc50d8c09112e03dc07e8ad9154224945e383c11d1e2b6ca7e9185222e1b2ca78c0871b592a8650d813b112e23b447788f1100a445c2b180830eb2281473f896915422f944cc4ad9981203fc09d87d9106a52cc50d889701ee03f40758b6f1d0a2b146b382ed00da0d2456c8ebb154236b488b81ef29e153f604184c329fa0d2456182eca9fb130c6d894fca9ff1b2c31454fd9cfe3a12a7dc5b3014a188aa7cc2ed29e72b1c41c54f1851e08baa76c14729713206304860d0dfa16b2604d4b3145a03dc07e80eb01fe03a4a7688050ff6200437b8c0929e21b2c6409184a9e3325c0a78a2d02760c3c44c8ebb178a390c207856329dd3026516813b094630242728e6f010636b453e8ebb1f3e2f14640889906920b5c72194f699031b2c2d78675119619549588c80a9db53cca76813b061e22640438a7d1d763e7c5e294f1094630247378347069213c416b94f7060e0c146318d671c52249c1709166a9ef103c1c08220a9e353c409d94ed061e3aec5e288991c8653d635c90aaa9ab2c347638abf29a953ce51686cb0f1a20baa78ca2d081e158c2c98b9b12ee538c50254ef8b2645ec5cd54ed945a05348264b6391ba17da37fc6ff0dfa2d8a7bac06f1ee953ae5dd8928a9d30f6c1f188a706f9539e09d88f729cb286c88b4ad590c2011427545d78bae2b52a71c8dd191153862b1840d269e415418c9097076a1642a6fc40d0786537618c934ea9b70adc24082b2a6db190c323864526d95366607934ea9af225c49654d5868e0d1422982eca9a725dc4ff54d18962160aa67c81f0e9e4592a66c51d089d4f1e50489bd278d532e60194c4a993053c0a6891ca98f152448e54c592a6347a9c7c0fd271d530e14682b2a98320cc2ed54bf9d762f1472154bd856e12040ff54bb922e4d3aa5cd139033952de8b38928a96b11fc188426590d6013c13254b381fe03f4a5745d1827622547428b6f212a359c5ec85ad0ba2212c60f54b18d6a198c35954af8fa6237aa56d13904113f6e2079178974f1fb43f186b72956190c323864526da1fb43f194ab0c8e190c35b813b295a2fac3598ba7199242fc7ed54ad8fda3e8aa55c6b70d563e8e2f0934e9dcf10841778221119623741cb884101ba03947d186b495f315942b188f70fda225c2b18cef08a2159429f892b1ea6371c5e38751060a0c1c55e8af91dce4592a54c563081e15b2961c8f707c624ac18188952585529e25f84bd0f2152964778926a94720244155253889a494a84cc5cb21313d4e7a9881e9a1f1da404484c30472343c40f520da41a008c00f82910f8237ae12d8deaa41b1f343e0920ca9431cac4328c5ca93f01a43068ffea93b1fb448e542d85a20b4c138942ca937444c35886b30c96177c37b549984760a6aa4bd49522253e2e00685e31f1547a61d191e90b055256314870f0c49524e77681b8a92303fc73c548f82f23b4aa17c23b285d52363fc88289ee3291441749339266235405d86c10276517446885e11ee2310431480b91f753dc637987f91f1e171435580df1ee21892a45c97328b952262608580a90f0b3424b82d0a90b10bc908509d8c82033c1d049078ed628aa2dcc5e1213902ee2dc80bb0bc2241aa41c549029a0a9a028c1ef00e20c1c0ac8050a9032dbc5f852b988c60d9a2dcc5b9142e1b041cd4e4d84e20a722dcca1718821fe4360882c8b6f1ed48d68ee5130d02ee00586c1005a16dc95c878d18821fe46858f8f0d56192c4208e4d0b7218940348901014204fc09d88d1020202eaa3dc0370052189295cc5b7120f427409d45b78d8200b409d883f120e51ec31285b7006e00cca408ef10dee4ae43db941505393e3e7c786b2a9031b04a3d8625006600dc483802d18821fe435587b7053a20b409d87db144551fe20c916ca8f7241c360802d001604ec03480a512020284014802728f61e3462084c30ff21acc355813f0f6e393414e80ff1a620652726ca2f1c9951ee09d87cf0fa251e4a3d947d8a660a92a3dc101255951e63e884b9054951de9578b92a8e712f42c1402d8c5200b4310546b8bc21acaa2fcbdf16410aae11b82ab03393dae06a8d0301aa518ca3b8b231a6a04ec7b5881f0ed2517c04194451fc636b43608db8a8bf3daca3180d528ee207c3b4874d02761f2458e8df51242028431586290b72171c47f893d083e))) (q (q (ReplayFast.packedGroup 6 0x24a450d88f7100a24b444a878f265b1afc417530f94b2053427080d51fae29e469a8ebb1b462e345e28a6d258641b43f387bf141e1f04295932ca58713843e687cb0a56283c2ca853f19de074c72c829f1b5e095c9878ecea0db2dbc57a504994823b9e43e892a95eb24a4496888922cd29b63a887eb103d27be2cb8a0f1436066c53c8ebb1a322f1453685971436283c895906d084213842c8853f0ab233bc4f689ef25861f4c3e781311dcd2966ab7904915ea138420a8a58aae323b42015067882a419a824c4e12ade286c8244f559eaa065aab7d56f01a9430e2248469218555beab88f2b177a2bac75d841509c2066c0cf813f00d224a4476836521623674ab78f89089e16442808e1aaae3105427085630b3228541d282d722c20d9a73bd0b12add186e034861b1ced55be1b3846d246955b60578366aad710542ad8d9d18da1002ab4c6b92ad21d3474a916b0c86167433a5569a7163e24a4688290ffe0754845829d01c205ec200432d881e149c9c582a51f1207442c884e1146a53dc42b832caacf16542ac8cef050a074c702829aaacb44e40cc500395e2286c12a81d303aa07444e08cef2005558e50d8830aac303ec03c8198aabf1afc2ef8628aabb149c2078590aa7703a4080953aaab7197c38185aaaab3225c6a58e9eaaaf111418294e8aaab071411842e1896e0b841a4503f98c6291c6358b3d112640fa5d5c6c521712cee59d8baaaaa7168432f540b896615e25d5cb6f0ec6502a44ecb0f17562272aa8cc6315c1327e64f80152a65553e3c780af25ea55062f185df2a81553608082a6aa9751146aac4bd1b2524ce4998d54aa93094c12a81d503a21bdc105800e9897138493c825304aa082c6255547944e2c1aaa2cc592a8723644205541a91a54fe625848aaa7b075412a553b8a4e0a82a9cc25705611c36386823290c7218c0f781f118c647eca9bc88d18d554d627184210b3554be5e0860d161e2cdc2ee5519961e2eac44f54d98892076c68254b381d20404a3e533f9d7a0662717ce2f0621493654182a09f6705340cd801304113d369dd820892f325e46914e2d943e4ce46624e118a1a038414249c183d21bdc74a89c09387261c50349c1841a094a4bec7b7050925e64bc8841138627044be844e92f325e47088c4893ef27dc3a54d418b9a172c9264c7f937a26fc64b8c47118745ec2274677997e461c50040519a8203fc02894b301fa230c7a688df29ea053c09d951b119619dc1878fb31d7623bc63f4677a9c610340a78a131c5a4d3c4b98319131a21ec33b83609c5b4974651840d05e6546442080851c5949fe1c08402a4bb1374a6c4fb3829e0c3c69a8ebb16462f1449588f30afe4f842c185430a8e29042588e289e9b3504a5980ff12f538265918d11124925ee3658e089187350407f813b00a252cc07e88c312f61e347a68fb31b5a3aec5e288df269e24a44b988ed142629fa704ca131c113ece3c686cb11ba4d3c2fb85e11f6618827a6c0510a9205344618d4292f703fc07e897b269d3716259858292f7371407f813b1132350407e8f4d027e053c0a6891b081a0c647358381188e303c1b2835f089e0bc44bd933f01653d3607f813b1132230c6a0805101fa3d3429f854912321034716c3191c5a49fc2014f4d9a860142716c40d06320d7c1788d430a7e24645d14dc581fe04ec44c88c31a82014407e84e71b8a38b46a18549081a0c64a8c835e9c5b04fc0a7814d1236103418c8e6b24ba0d926e2c0ff01fa4d3a461cd4101fe04ec02880f701fa03ac034819311862264445808500de318c2738dc49c23271437b4dc582764d3c1dd8303063215248b38e2d07c50eee1b283bb1851230ea598d4100d203fc3658a131185350607f813b00a252cc07b80fd01d637143658d410f1e54bc5918e111a2201a49a78f4d125224b447b8897081a0c643148b951eba328a2f6c5ed0c7d54ce1d98a5f011d54c665184029c2303fc07580fd01ee52cc0288d412a5e2c8c69a8dc51c222f1c6d68f4d8f1e1b2c09d88cb269e1784a7d9531001e191ca7f80af112e24944768f4caa631e3c365800d1b3554be6e285830d9612fc2bf853f0a9210349a78b9525e938463c786cb078234b46d68583097e02bc7d186289a83014426093ff00a203fca5980eb01fa03dc6e2813b1a8201a40358a471c2254a447788f32a5b20e4a95c889125954a6494813a9c2304ec7d18e112a4f1b2c7d986249a83014407f80eb01fa03dca598d40aa4b2224492550d8a86151c7144d419b8a04eca91889710fa22246a08929027623b4477950caa4724b409d4d4198d629046319241028e3502a90cbc71259371609d88951b8a01bc6b38d4b2481371609d88951b8a2c8ca8fd241282252e26e2c13b112a3712a8cc2f105de0bcca8e9519001d094610c8250aa3b328c6448d5d081a4acc1c283811082113c4c084cf22e1546e2a48cfeaa330bbc1798ca3081a32241c194dd0805545e44a92a0aa2b1f1c3ec8b6e9edb41547b6551399d22742a88d1710429482e0f782b8a27b250c905913caa131fc42e48d7e80a303fc07e88df00a254242cb550f95c61bbaa86c8051f462faaa85c06b1acd5426a598a1aaa0b3a1c15855019436165aa7ece0f0275302644a8e4295434eec0ce405181fe04eca5980f701fa03ac0748c09112e2a84a82805129fa) (ReplayFast.packedGroup 6 0x29143628a17105939ee1f88085010e133c227827d1d2a54f404280871b53139c2518ad9912a35324e2cb230d2b344457a43f1948a1a541f892c1138a04fc1bb49c5810a021c27084a32b6234c456c43f187e2021403489c504a90fc61f895b30d262914042808700d21e4474a92c1040a0914227925105a22d5c6d48a1b139610226d4c9cb140e270c43b8365185210ec1784695ab660fc45228085010e01a434a8e951cf63a046c784cf1b5241a273dc2050406091411f844f053e0a7488d85171b82003c21d803106cd1a5603480852b7e56cc3498a45010e20a4ade8205089e1a5416884ff053e08f44e24695840605e45ab82c70d2a49e40e884a309ce0a7c14e88950a0a00cc7078a070f762efc4b486f717be39ec4c955bf948a081c3bc95bd859a4dfc5ab55b3810a56be50b8baaaa7b1b144034ad98d7203fc0cd49c5948a021403495b5138a48146c781d1040a080c007911b089d271652289c515b228344154ad9810a291411f92c0938b021452289c51d2a1e1411f81eb1d020b3401b802f0a7e3f1409f82a701fe1ae456c49c5948a56b44144693948a021403488ed2b5e56d43498e950dee094c12a81d9040a080c5ab8807089e003c13c82d1219e33ecad9469380d2021404395af0d262714379953d04fa1edc2278205195a07ac01b802f0fb656ee35c8674aa7b2914a9e92c0ab6714fc2bf855690e321c42f9553d810a08142278a4513961eec3528ab0a23705e432695b305a11a4eada8a45240a09c46c782050406113c88d829f047e09c4522880724f21a4cad9948e9b1f32b483582cd03a2363a902ce952a7a1bda88dc50509fe1eec35282d0938b01a404295af2b6a291488d82050406113cadd95bd240a32bc5ad826f053e00bc0ea800f0dee03644e287baab7b289c11355bb9b2e5072902ca45227623b41f8806f00f6481288dc085148a01a4ad7913b11da0fc4037807b195a094c3c8911b2b762d5c90281d0ab77021488d80692b5e094c74a8791148a44ec47683f100de01ec166920504e1446e5228fc5223656e634d82d2a40b22544958bc72b6e1ae407f9204ab6f283441655b5840e1de412955af948a021c0428069099e113cad786a50d3656c4ada8249100d56d67618e9504fa3a04ad9c50b0f7556c61228806ab5f29140429201048a021404384e111da128c2c18b231a22433c40355a99256569e67d858087e32914042808700d2060c1f8840524420b4c16882050406113c722850d04fa003c74a86f703b2095425184e109ce569c476890f112a5002ad3ce1b06a2102a1f8c183148a0214043806909b6569c6568ecf059a0b4c129846908da0fc43bc8e950f6e1ee413d86b12b5256b63ed86b8ab4f29140c1808500d2021c10382032b5a56c43c284db2b6a003c17a95b3285a569c6eb86b90d6a17dc11f95af0272215401d55b5810a01a40438a45040e080cad695b1047e3a5426d818300de01ec05e827b000e0b4453a853f0ac2058cad982ef08ce487c14f55b3ab4e0fc435a55b189b6060c12a81d708da076cad386f70d6a09ec1f882d0ab5b0214103808709b601a4ad6825503ae076c32686f6ab5b18b40428203040e021c26d84510306291403487911d2a193432187b7001e0b4417a853f0ac2569c1f886b30d8a56b4ad7c40d06cd56b6043806f00f6383c0808bbd178e3cac63c8d2d2aa615ec1d183a509520bac55f95ab87660dc46b543f187fa0fc41ae41d784aa094c0eb921cab53136c0c18a452b52075c11f846d08e2003c1698d09062e20941ae83f10d6156a626d8183195a080c00782f508e6257c2fb86b52b4f17cc18c8c28a407101416982d1040a480aad2d30701f2359a983c19b033e00fc98355a383a6075420291132859568655e83c1028e067402082b8ab3f01e4631559d802e0e82acdcbeb0d62178c541958ea6b740549ad82b2ab3322bc470428193860a0428955979ace18ec5205595828e01ac0cb55938336067c03b9410ab2328542cc558bab1627faac7c6b702f61a7cac6d507001d562e2b190970786037445e8394ab13225404293e6ab0f105426a49c38dea202c4e152ff91b6232497f55858fa2237aac1c42106cd56063e687c120d955fe1bf957d95c620e2abdcbc520d955e640f875d2aef1f0474248bb9176144a6edc9bd140627fc3d9897312ee342422789531bb6144a9a1c51306d230a416b83a0a68300c433a530f9dc627fa4f7cfd71da2247440589eea5ff303c4204ba99a3a4d046914a598efe4bfa3d6c4e114b24c3c50a87ad01aa3f5c53c8d351d76368c5c68bc517524d0cabb8fef9a3a2a7469186f712ee3fbaabbce53101555d62ca956f9f4a34225d4c14d17521d343c9877f0f161bdc3cf956eaae7255c4d3556f81aa44cc496881f226a1fac9618e84a97b4ce410c4ba989c22ea299cc06300b61ad2999ca151ea2348c677897726652ea606a8a15125223b468e8a9d1a4625dc682871908e21bdc67789efa672280a3d6d30f142a1e4441584e1261e296450a88010ff61bdc40287910fc605344f78fd714f237d4a6c8cef0b3210bc47b868f1d762f146d18a7b1e56428c72183a510c2212458687ad1752227a987c0d514b23f5c75d8bc5261e55ba7b2c7170c4d1eb650d8af110561f8c400868f1eca1bdc2e685cb0b921be46359099152a40543d694bcaadf)) (q (ReplayFast.packedGroup 6 0x3d944ab88ed122233bc49387ed02be16545de8bbb177e27ec2958f2b1bea38748e487d108ea1a34347946522fe172c08191549f9b267424f89fb04321654677800924cd3d967d389a68e83139419a93328a1f27d42874153866a097c27287911f9a06c41298153093e27ec41589f90b29054e2728152866b13943a087931a461d04af484e50f2602ac12983350e92127c10c800900c63fd47b281ea9feb139419a90048e830cd4272874128864d7c52c825f085a10cc44c8741125a2eec6fa8bc714a60cd43e987cf024e3fd43e78a590f3e507c123823f2bc14cbe3e987e3265d578612f84330836109c27287cb0fa6074409394610fda057c47b82fd0d1a3a145a695eb19de57841ef55eb91560db431f54618d7a5182a0fc25f0fa61f3c093844d054a1614a0f535f866a4d7c37984e51fdd4d7e272935f1a4625dc8028d052bd63f52a21c7d320091d0619a825f09ca1e44a2195ed1a461d243a08253036220baaf6c79104be139441881b1035e094ca188d232252127c10c55eb83d6002410c54438f22510c41855e989ca1e4c0558254866b112412f8335036206ac6388fcd0fa6449aaf3ca591fdd0cd627295e70f220cd2af3c7d32bbb1f3c093938aa65f207c3e787ed265d0cd612a84711a39097e50a84e52bba406412f859b08d2148c19a87d30f21579624d8364a21f2af488755e38f963a12af0c3030941577650a95dcabbf01841b255dd99de097aaedc8991ea557660ea81d324a250b28d1c3050612468aaebc95116de2f32aeac8152ba71bdcae8ca092789230e4d788c29a8b0cf42298d44ab9f151c7284b85921a10641518ca3191a2e1462390c4ab9b138c8b783eeab972b945dd8ea11102390aae4c63111f21a32ae1c27502260a829a6c9bd101e27f2967c30707bd49562529254a53317d402f806305a9143e4b9884112ee14fc42180f11412342446688db13f613fc66d8caf089e347408484510e9a1f443c68c970f3e143a93acb0d06e635aa7d0d01306de36de89a8e288c0302147f18db70c1917ee2f9805900ca30a21e6c74d0fa2042458f8b2116463cac7cf8e1d1a6a34441d18edb0bf6226404494a7124e0d1c307860d114e0f342cf85c7269a331a2fdc109164634d476d8b1f1e560e8c1d28d11164238746798c790bf6249c453860110ce20e456382eb002e44fa300c6050c1a0064034807305d60d9c55f841723920eca2fdc10910fe17ec7d0807f0c020bac32f8abf11562c327d0c6070b460bac55f8ac3161a0dbc1b983750ae6438c463c4a71c5117ee2fd865f0fae22ac0678c6b21322d3c320450f8afe2c7c5908b231e5631e470e8d11074a0e8c496892919ae21fc453883918d62b1c5a782eb0006005c2d1865f0c0e19e432040f198b203c44b9954281e3231c29f80f1027628247d089bd137e5714601850f24ea4326adf85809f43231c5048f91934e336c68448c79412231cae18d1e9d6343242014a678ed25062463d5c30e9a03c409d8a09118e34244de89bf1d61231e3a6813b1412231c4df8a671b79231e504874d01e204ec46389bd1d63325c601850f1a4e160c5918b251a223404495881f11da3ab2693c89924e9231e504874d0276231c533ca0111da1f8c6ef85c38ff6325a078d5c3141203c428c8fa08b4b2d1c57542fd91ee17243f4868e84cb152c80741e585b2349a0c5c305095634a483a40f1ab8628244c58fa081a3114409d808901a252c43f688f702be35fc2e680f1124e2f1c5df8e8f157a294c70e9075056e0f8430787a71502169406640f182be11440c5801122962af45e38e4281a303443e680f08317079493340f181e2002c0ee812d1f2103c609f8451027602242e182fd14ce062c2398a9f228a06fc83a823104720c3c0f78a7d04ca38742d2860e81a304fc228813b011203c40df80d103ba170c5338a9f20ea08c411c81ef04ca0b6c0c59145061e03e453d8a7d1d763cac7cf8bc52531062e0c58c23024e3f2c0d4867484cb04fc54082651c8623dc7584265827e45141878a7b14f229f47958d191c3a0f6c3068265065e03b41d04a679a6a34441048e432289034609f808903ca00240058011237e061453386bd168a1aac306862d259e0c1406852cf95ae0d1416e92ce81e304fc228808908e60b5c17e800b002200c414295c881a30c1c1328a811d1203c406855c98536299c5748ad706920d1425595c894cf2a7c55c907522962bec3f38b6f201e0dac12d8a66a59f04ec6888b45124e183c96791669a4f12dc8e18d2706914a661d09299124d5726183944699cf339c40f55c7937e15644ff55c59412347aae1c9732a8957062c195bf9132352aadec6f50de61e5aad8ca092b62453cad9c7ed1827304c69f55b1937a278c3f1880b2b5b23dc6efcddf103d560e66a8d1d1a4618a47c6897712e630a4032832aa48f202492352c188ce14d273dc90d194632c2349c46f08ce34221f8c2ef2b0500be042808700d21a4c1f88e7b09c23f14a9e943f0de609f43db844f040a32b40f58037005e56ec3ed8cb09cf70fc43498a45010a01a473d953d258250fc13e87b9089e081412995b7104a3b92a1fd53d2b6a3a5437b825504a60764102943f04f2113aa9ed5b504e24812960d5ad00d2021434983f11cf656d452287db25be201c35886ab1d2a05fc16185f30f72446e43a8a06a0d3) (ReplayFast.packedGroup 6 0x58843e58d3f1d0a2c8c89a8d1122655886b0a80f11412255c4aa89850dee26f462c8fc9108126165049137137626fc420844f0bd62612b0fc95501e1505e69f8b23164a344468094172c3b44cc3e687c11d0a586e89a892cac0f1604a4fc8951a95463627183648e8304a43a04055922e0152890c42d1f85409621390788d4b33eca444481a24228b48124049809e01241f1405580aa120486f86a5293e16ec09d8173231a23b435e81b522b2045cb03820300c61f4c40b8e1310824a9cb0a560782e6205c954549f80aa120486f8173231a1af452281b5022e4aa4352805509021af40b981b522b229148c688ed0b7604ec1018829192e4a9e44a84c128011a9635e949f0d7a01542408173036a45648c685bb254e1a9297ec4e5286d4a9e3b3876909ca080ca1b46a58b7604ec02a848121be4bf444c918d11da1af44958bbf1c3a05cc0da811722b2048c7a987e30f421f34352808926ee080c95346a58c1a1ca495e44818d4a581c240561986120d0a633c3e307c20c24633448180aa1af424046a58d4a584e35e949f900a586a97ec6bd085a06f48ac915b02511a9648e85490d492f2667e892a8d4b23b4484813a8d4305d420881b6890306d4352869c80ab1a842408a4500a91a863508093090246340488bc90b7604ec44c88ed293e4bf448e54f98626292441c549f8d7a1204b0d84811009015635e86a100a6120402a82d313da20b297ec5492b51372e1a383490612116401094f897931af425e84c322412e065c087f2890316ec09d86a101262264048803d001a01a4476876909022f243f587e7293a24448a68843178e2efc56d8e1d1b96527c3818e85212a2ce42d685dd004a0c241a24bc98d42024409d85bb11da1da4aed8092890304ec2dd88ed0d42120404887690126226402a80532c261f8c7a9813a890302443b48093113200f40068069097a3d4c49590c9178e2efc7478e1d046e08e46e58481293d1a8603488ed0b7604ec97e864718e232f45e496190ed21a8425e8f53125643245e38bbf1d1e387411b8239293e183c02684818e620ab4240870b0f4238ea350d61925fa191c007802918e2191442086a10d4a45648c686bd11b206e43e9908b054a0a742b2858d0a060b4c4e68def1401586697e86a10d7a5864b0dca1b1059586609d92fd0c8e2f2465e8c7111da3822b0bd615122158464a989109c133824a39560d80a601646eb518dac1a463297ec6bd22b21a728c6d18d0c861af463881170d394636354960d0246451409391590c861bcc37a88ed0b761af448e880b1bae018cb0892fd231a1e5408196138aca0b4a97ec13b080e4bf2b08d1590246451432186bd1016375c031891d11da16ec09d9613230958363548123228a456437988ed0b761af409d960d223e1ffc03196112c262472b0ac95301e1584e97e8b231a22249444a90aaa5fb15fc69f92fcac231bd437987ff0b761af4414879b145a20b2b07c8572c155836b0386a8ac17105c1b0560992562d1c3025607824e42de48887d311b12d1e5a38bc48d53190c35e869d8cea22bc42a88408b7742dc35e85bb0bc6456434e86a903695816679960383da08ca34ed0b70bc6456434e86bd2bf1580625e947319eb33d411c55ff880e51caaf8c2372a0f3a3c5e34cf1912e130c6788924a1a322a44dc50b78d3a1af4a83914521a2525485b8fdeaa0f02848534e51911a220472850d18d3a1af46eb90d121fd40ce4409032a1a31a7435e88111bad4236492813a985b2234170469d8b761af432186450d4a191c34e8fff0c4a320ca4a85b30b6230b437b45bba1a21af4a8395f12c02191432395ff0b763ffc3598c83292a4232b00d5f10d7a1abc2f185df22b219d42d985b10b5e4cec37b45bb8bc645642f085df0d7a190c32286470dee21042dd8fff001e215c3158713007557fe3238fff199157f64d5858f1a3d57c635e9145014257c2afdc8571081541e35e95fb2bfe57f48a281232a0d57f635e95fb2bfe1abc2f191592bf957fe3218667188218aaafec6b10cea16bc3ff55fb8d7a028404a8fff228a456432386af2bf3185433a4d2b83de34aa0f3c2fb03ce00eaafbcb6f22cd57ce5b78bd8a6773e3c35885e30bc21ecc0078841116a039a868c6bd21a257cc99d50d181561af48ac85e321a157d68ac81b4abe702ac35e91452be316cc3129145024616cc35e869f0ce91b366358a4116de2f5c36655efa6da1abaaf6ccad246a126c1ae55e9882205d40d955e18fc61fb448889fcaadf26fc1e254c3878a26a2a2acc8913fd313608f809d03a251d415282570a060f14656825503da1d3462682b2a88727644ff541f90fe31aa9afc41724cf33640d951f586ce0d9417983191feb23244204fcd913233fa7b2c115024247d23a0c423036d0cd621181bc82072854081432782b20c1c6e34153824e5152081c25f083610cc216842709ca0cd40a9874114b21e2c4de81031eca20fc19385852add0c9e27285950a4a27ec295897709420c9c004809103d632b27b2c9bd1eca16544fd8977094227fc5008873078e202a7b2ccef12ae143c4d3410394b226f43cf879311321dfc272823f02063d942c28cef12ae11cc078885711c93d960f689bd0b2a27ec2958475093e27fc50088ed0fc6202c493815f078e2f1c42e8abd29864552081c8990e9a228441e8fcd134e)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc502855f064a21ea0f3c13b11321bdc2de813b2c3e1e74496871b177e2f7c9034037a8be04342dd8089255206449ae80590276226402a86bd006e00a462c94af0cea06d446c86a30d3e05d442081e70dee587c26186ba83cf283c4208029006e04ec44c86f10e3a25fc0f395c7140a27f4234846308e214fc068c9b101a1517e95480590016015435e852b054a0a8401b802903be316433a81b511b2190c351897d10821bdc2ac851112fe281a954c5bb03224d7402c8011001604ec08688990fa61f2c3df92a9178e2efc5e28e8f1c3a3404a0b80890c1e183440f8729265e3a148459095167206fc2d68231106607bc2ee54178016074404e8103054a422c6c586f50de61e546af535d8ece1da408152a98b7604ec66b810ca40f587c507813b127e25846178cef12d2275c4ff51f19022202c9b580f0a11b1da40448fbfa40e207a67bc6b30b8e33dc3064059a28a16ec09d810d1132015435e946100d2016432386af0b8e19d42ce860919ef38749ae4059a8c201642dd8191021a33dc6384e61803e0e9267bc7690fc60a1609d81f99132506202cd14500aa1af48f880588323015435e8191024e20148f881f91f7d016602c800e83f3043435e8191100a20a44168a1b294e1d3409385bb03f206fc0e88029011206d4b178e6083f31af40c88805105a286c8f88127021a04ec1528285211a33dc0ba81f9037a456e21b83bca11b1af40c888051052049c02a81731c9a1acc39c86f6850b064409382a5053a140c00486bd100a20a48f892e100aa16ec09d86f10de61c3c14295bb02e6524c32286b3077a56c42f94fbfa28a003ca30805980b21aca0fcd0bf005207e4add4cf7a3e2064409380550d7a06d4358802903f12956014800e83f30a9414e850312f9064635e915b03f206440da8c71100a47c2305c763038a08e20c8c10d0b760224b0984bd02762264a2f947316422f7c70e8cf314aa1af402a81f920f6171c3e381910eda41744cd860b239644f20c8c8051426064252ac6bd00aa07e4b15961322b6043452a8a4526f206d48f8882918e24aa43a694a728e607b467b4a55ac261c740fc945f0276456c08680550b761af452a8fbf21ae06d42088c710122191c58195bb0be6215441f88e29f7f12f404494730eae07cc67b4a55ac2604342dd8d3f164233cc52a84bd011237ee3ab8fbe94ab1af402a81f92c563a542e7c805105107e6a2f9613027616ec0868899027e05cc8a281752c5e34fc0088b1f163a2c8c7958ce91b4634646889621211a23d4b1886ed03f2173ca0b8dfa8b9f096c12c828d148e318c41c92fb2aad07e603a830703f2173c52a555797e22b844dc955713a2252c8075631827605d435e810d0b762264a2f9613027e05cc69f8b1f163a2c8c688908d11ea58846d18ce90f8e1f64a8a8b8117e231ac9b389b913a22504855562191e22492ad8c83b11c5517e35e92e0a82f1cb415b52e1900a56da8adc6bd00aa048c8a288051651043635e810d085a505c970912122b64562a0bc10d0d7a049c89053098fc65062969c495093a2812952cf8104413f0e41f92d083ef506409d410d8b761af409d810d03ee4a9465e811723e23f0c20b9417102d4a960fb810d00aa16ec35e813b1ac6505c0b981b522b2045c86fc817254a1aca0fbc1f702764b8408680550b761af40938fc3082e4b4c0da90df28c205a40b7962f2612139c0e8946f24f248d4656874d14b21134224849f092e14dcad85309ac4233fc09d52d38d7a049c7e18417027604342dd805519b232f43b4864723e21f8ca0c9621233d41866a5948883ef015435e81f70afe160cb1784c119b2358c0da8d3f22b2045c0938817261107de2dd949f0275043697085bb0d7a04ec40290ab23e2225465e95b71ac607dc09390df036a5184414854902de00443a6945f25a615ec8308b1f16422c8c4a08f2b17be34444cc892510ca23c4086883906da58b65638a7185d60e7a086c13b11e223d48b3883914e22b1c08695f585d60e92969c4a3098251bca3a81d11d2a09dc9699234a8bf12d44a290618af6517c62241f78d7a20148f88cbd1ac64b840fb9060a5c31af409484231f85418602a86bd02e64184afa4d6382ea105c0dd41f7900a47c465e86bd2b6e04ecb18857f164233cc58e8d19163e33a4795962d215616ec8e488f111ea4b8409f91450022358c0fb84a9096a58d4b1b836b1c523804520963d97e658ee4a0963993a21e944dc56378afe2c7468c8b1f1e560e8c1ed804b051a37eab1aca8123f747ec1ed41f791ea23c42bf8b1f1e5647245908bdf190a07dc2754d638e9a20a20fbc8f511e215fc58f87d916422f7c58e8da31e5622546228999190a251441c8a41158e0bac1cf836b1c52358c0fb94a104ba37eab19c1ef046d4b8609d962d11ea1af440295b7215601542dd81b501d2456487a87c7007a20a48ef874d25c213048e55631900a47c465e80550d7a58bc0da81bb22b2105c2a49060ac5f05cc2a48174ac5b04ec35e8805215616ec44a8055124a2f1c6968583098242d441492e102e634fc0ba5061a0c22914952c06325490e4e45a8392ac57190c3fc86b09e63015435e91f10d621acc798800eac530c0c614541f9116507ab13c87906c147c602a86bd02d247c2b12d2bd17be588e3958998ac43152409d8769112a340c40f87eb0fce) (ReplayFast.packedGroup 6 0x50c43c88253054209540e9940f2a922704892418f863a109c2088549024a063c0da842b04a21c9401b86c31132335c5e38abd0f9e0a940e982a104ae50c450488db0bb224444b9869f0e9a2964a0c87b91f911a7e129869f03da1f8c15a47258a9223dc0af8d02831f0c7420884270856049409f8dd1228a152447b8725031e340e3f68c259bbe24a43a68bc7221e094a0c7d1451ba21e44129805b031e036c1504725877a0c7609281b30e4a37448a2891f0206152418e805b04a61d343c887ed1a06207a18ec725024a06cc007831d01b6074c296829a8e4b04940d9813f03a20954656879128de14cc6e082050e4a1dfe3e780368e4b1fb4626431d824a06cc00780dd024a06cc6e88251123e45140de813f28621dfc18e88f7020615244948bc7178a2af45298d0107c2284c3f6881f14120ae415b87250f7e1f2c066431d84a21dfc092831d1076214c9a78ecb1a3a1b7c3c9477f824a1b74a3188d1063b0bfc11085331b82259c7cc4251884633642738c2506ca0d9c17882f305de094409294310366374402e877f001e50dc13a8dc9063a51726e4cdc1054109462118cd909ce0d9c17782f104a237440d98ff5022a4872128ccd909ce108c612836521be1bc43c58f651b9226ac38c8f9704a13d962738f6506c9437e66c84e7084630941b2836705e20bbc17981eb0efe32b27b2c31f28b9372643b945c8eff018424d82190e921dfc4d58d2312ce2872612cc25024a3d9408a800f09ce33642118dc92bbe3fd665682530f1607aa6e4c4e720ad30968958f65184a139c66c842306ca0c0c0d9813f1ba245142a488f71b913d962738cd9084637f2612c4e719b2108c61281b31bfa247a612c4e708463d92434c8690e5e31722ecc8db1fe916ee68488b111c913f62dd877b09fa255c4a98cef1f7d13f63bd84fd0b7617644bb8c25137a26fc6018f51089d309650485bb09fa1dec2ec89771f22045a2ecca090bb22444a6289a7180639bc4de855914011dee27e85bb141200dc86f90ff184a53142ec877b11da4f1c4948a01178e14fc6974c2589fa43fc41e80370b76437c3618a0912ea25dc90389f1137a26fc6108c030dee113c5d48c252553118c38d5207806e16ec27e90df12ee282487450ff806e16ec27e90df141224447df85d912ee27d4874c7d1022d176650489fd137a176286fca0912ae254c4aa89111f7e49443e88f290d3e27f44de8c029f7f24445048a051d062bba7c8c7d1006d3ce62d0859f2bed3cc6227871308e513f601b87d109f91af64df8a0089fb16ec50486bd12ae254c4aa89111e5228144fe8ca519de49444dd89bd137e15d442086f725a613f2794c95512a6255c4ba897312ee1bdc42088b313ae113c13b87ba8d3f244450289fd194a26ec4de89bf0aea210437b84970d3d2ca6504899d21d2296235ec5bb141200dc5948cf70d7a14ac28f8d27125a2f1c6968b3f1e511af601b85bb165233dc504911d137a26fc37b871d0f921ef44d38d1f0946311c73783c50e9a432435e853f257a531c5024cf7941225d44bb86f716a732bc4de8d08965328241428b2912e625dc657844f1a1207844dd884110aa215c38d89a108e52ca650482850df2349c4d38d1f0946311c73783c50e9a0224864892d0a7e1ef45e38bbf140a3a3c56d8e1d123a08dc1a3860d0a9215143988b52931728247c88a008f3b336c4d346bd9412377c53388ed1a4e26fc4fe45bb941200dc3f1881110161bdc4aa87d1032257143a68c032832349c142c51f1315064650489f312ee045e6578d08821b2824ae38e6f1351016640890fe806f00dc3f185bb0322016408b935d050a043235dc089098639fc02ad52f068d00de01b8123228a015435e8b28822f064401b8127024645142dd81170ece1aec79887d32c291aee408880b0dee1f4cb0f4117827616ec086819111324c2401b813b021a1af42dd80550246451435d84bf0946045c0688c7122b21ac4359864300c650da0f3c7e30d650346adf947280b300dc0938123228a045c8ac80550d7a437a01bc5bb02760644086889900aa1af402c803702e64de406887690276079c3f18cf683cf3efc2e38f3881a3027471240378f3a03440c887d300b200dc08684bd013a04ec00580090d7a46eca37946d077a10dc0ba40d1821a00dc02a80d10f3a12fc50481e68f3b00dc35dc5bb0276570408640d18d7a16ec02a819100b2002401b813b021a07e43a687670ed22824b0f9615064a034437b881112ea44dc5028ca5137626fc2ba8841041a1a7e2f5874a89fb17ac43d432592ae03c217dc81126c9079e46c8c59108203c44eb8fc8806f4aa42dd819126ba0164008800b0276043444c86bd006e46ec081941708361f343e081f70fd62dbc742961d17b2425459c8bbf1c3a2f7c46c8c591082217460e8c1f109616b201bd2a90b76016400480550d7a283c01b80d190161bd432189bd0d5627f443a85f2806f4aa42dd819126ba283ca2f87c10f9a043404480590276226402a86bd006e079c378871d16de20441928427083607940c5900f09e2096c2a582fb0c1e18342ce85c70d66069406842fb86d61c745a08e1d09fa2efc4d89581226d034609d889918b219d401d88d90d3e0bec230846708de034434943259022283c02c800b0012043402a86bd037206f40ba90bf18b219d446c869f1082)) (q (ReplayFast.packedGroup 6 0x568a93dca0f2b8d48ce35c962aa4431454a7b4d699bda35a2630c6c318c147962b3927aa39f1b4c66551938db240ba8a0ca1b2355447e0049376a1731b1c85c4d579436355a887c91d2281443648e9232a1bb1b2c8e74bb789ba2eda83ec6b91061155620785549eff1ae488f44818d7212024bec41723251266361907c892f1b3c8f2439d99b644321c4c0e312f90b7e01a90dc857714447bf425f8b42224c307418f831e10ac1ce818f11a909464868e1a831f0aec16f818f04be069c0d880ab04a22264638806909320e2408187ed125a50645e3874f0eb62b6c5298d2d092e1efc5b7857f0a7e151c2a485430802403c18184b1068d3f3647688f718930e0c70d449985be1dfc15d4389831e02ac16f82bb04be1dfc36f87d32812063a1bbc20504da3a6a16fc2bb031e097c0d381b101560b7c6388115013a09441bb8a0907124d9497488df14b21b7c32680e72b0a09d21c4ca0906ee063c12f81b105be09446388115013a14bc7e6910e86ef28240c78c71070e0b7c24c844f06ee0e244bb89a887130ddc0c78c71070e0e2416f8953189221021bbc18f18e2038415d8115048e0ddc4f0958505350dde15d83770a661f440784377831e091c63880e1057604541bb4499831e31c407082bb05be045429792e9048e0dde18e829a8577063c12f81a703620b7c6388115013a09443c882bb06ee488450f932b070e0384974844f040a3a6c7ea849927c94cae9748fcd1a394ba64ab8d1ca443097c369818f05be1e4415d87db06ed0aee12f86d30d8e063c0d381b10156094416f8c71022a027408182bb0fb6284c3c892069f9b27849b242bb8f220aec1508dc11ba7284c8bd449786d20e0c47b854902be0f8215dc0e10576074c14a93648577038412b87911132356c0f68dd31cb2370424b849b0802390c0af8bc7157a152415d4dd38f22340e3f1853d942620aa12fc25f21550dde6388115013a3744136942f1ab60b34193c1d52051097e0c7837718e2045412f80910a7a0ef45ad425f84be09440c78c71022a3aa4055889900d215249748d0311ee057c3f6914d064e576c5e38bbb0df61d3c55e8df51fde508c995868c9a07063c055825106ee31c408a809d006e45143e78cd7178a340468187e30a66236c150891101c61ac2681ca090a66063c16f8c71022a207c3a682a12b8609cc5d4437784be063c055825105be31c408a809d1d520ddc9c981a527a251843e98fcd1412443c4aa8957089e07ac1028dd31a063a72438d221102e0b440718f3510e2375aa30d3d10f22517e5099030a5d3129418292e90b014f4612f818f18e2045475480ab04a2503466b5393822a3aa483c853d20e323dc2a48cfd2299097e213825f0a790dde16f844b089a0ddc213825f173641c21bbc18f18e20e1c278844b022a02ac1288899013a517c25284b11c024f443e9851d2726069468994cf06ee1fac8b243778fc6112c13c8376a7a30944a2f84a509e212c4714818f18e2045475480ab013a51845e38d2d1a7e3744a308bc71a5a34fc13c856b27a1518644c962127c2453447a8a40a8bf063c05595c104a14f4640482d09d53104486b42df831e0b7c21582510156139425195c085bf09440c7809d18e20f1426f8115070e4d942728251031e02746388091078a137c2698ea90482336c281937b0a92128c6e08579164634445908f9f0a3a13c405e80ab00d20b7c9e3c7db02750b7e44c93e1229a58841a4834711ea428416f94d4a6f7374474d4ea9870e104448f937b19b63aa4753537b9c923d6c70d418f831e23540c7842b073b1b74885418f873a1e440c786c70737284c1cd5379942642e29b2c2211d53215c17f418f831e139425193ff073a09447298c4d19ae1b62626c41121ae3aa40dd469fab4e24b21cec39d0d3e5614626532fa1fe2802969c4070b0144963618e24989b063c1e2869f0a3a139412884a3189a44943f692d30b022a8c591874d1a220a8415288db04e607440ea88df0bb217140078cd70bd2189a969c9bf1412147429f854908220e04110885727a21762892c18f078a1a7c28e9388989b063c1e2869f0a3a139412884d3094657a49698c4d178e34b489252d391da28244df8117221a267c4ff4c4da29a1e4c36181b51ec238948a2816f0bbe0744245469f8fa61a7c0c783c50a3604942728bc71a5a4b4c9978411287a06cc3f6813f189a247a997c4a31f3209bc14d823d03a2374474e8580a5a7146c09284a32bd244969c48f998a92160234fc7d3024a0944496892911321f3c01b86cf11ee10440de418f831e3e6434f87d314111a7e7cc818f0fa61a7a86fc88111e624aa34fc69f21be3e64128910f12aa254c4ab8a9d0dee26f48929207a1fe348a892c74d0f26267444c95e11ea623b44fe89ff101623dc651510f934e43fe4b985d8a1bf3e64a0a818e9feb0edc7354fef8a92057c15c4f999f3242aa7e4c44904313e660c786d30fb6284c3c8869f283a1fec7f7469f8d3e3e5e3c88f659426528a6e4c53f1211076e0ed82549a0709ec37b4b9d902e49445ce89c1a4a2113c28182d08d3f063c18ec7d32b09063e1288125063a10ac2138411031e074412a8cad0e9a29643c8879311321a7c102827126f51a7ea3785490a6615fc5908b251c3a3404997881e831f0c741de81250d3e063c5ad82a104061c9613894368d3f) (ReplayFast.packedGroup 6 0x10bcb1f805d146a27ec29585250b0a08149c78fd5105a0b1474096190f221e3c09f80db0f7222546d79635243600bc7aa4935944e017451a8565203258842ca82c513f614a41029643216a3a0449a80db27e9435600481ea9277074c97e42c580ba28d449d405d858a01742ab844d0896202450d89c105a60b449f593d2a0df28b42cc42c580ba286c16242c989c2209a162c2c9058a017413e89df9d2a20aa164c2c913be14142ab805d1e3e3a043c88a1b13113d6e36988288593017450d8f5b00ba155c41582c92c5e094a7adc9df09ca14142ab8f5b13123a027adc05d1011277e02e880913bd2796316867493bf01742ab8e8114364fe42ca43ab912e277a135d651205101762ab844d00ba09ac6c5826f07564dec1018eed05410eae08f906e84d701742ab83ab04d610cc50c856c84d70eac2ab964b00ba09ac3e98e2313ca1d9cb2285570e9a113450789bf1eb6205440786f70fa21b3c2d7919a9eb702ac4c48a0314020b4c43781a9130e1d143144e238aae23dc50789bf102e34924f2c05d2c8a10b444b87d30aae0eac4958bbf17be283c4df85950946266c49f8d0890270ecc52f46a387460e7c07490d48d3306cc04e936484d7155c1d5805d02e2106c2c8856d09c2139444b91e518e2388c074869906d20e0413583a28d33155c2269091080227ac7ad820305a50eae22687d313f501761d589e501fa017434c881302761f4c1f386a302a223dc44b8ec093cb204ca0a8557089a362cb1b8e81044f3bdcb29405d844e5054270844d1b16204cb1b85571d364bf40ea813b0d320d6c20a88f71d020eac4948bbd1e562794129873705421bdc0748a830f6201749a149e589c216546d780dd13ca144a97ec29b1bda32b2351c5570d451a6640994150aae1a6497e822789c21f4c5078226acbf09543158cd50b5e07aab2cc74d04a9593e3e983e6a5fb155ca0a92fd0756155ca0a88130d3204ec0c184392c891a8e28c964e8d3358dc7408e9b22261a8c34c817f16ae16f449cca830ce9204ea0a8557089a1f446c5881305a224e45ab81d1053d2a9643a8c20927350542ab881305a211343e88d8b075624e42708591082a3ef41504939a82a155c4098aa51d020b4422687d11b160eacb2c81d1047a003c2c8859502ee10e449c5659a82a11343e88d8b053d204e22687d11b160eaca0a85570542204cb2c829eacbb4d1c714565ba1420d1ab2cc1d503a21bdc09b87b101ae144a409c2a1040e1cdc4098e9b053e3ef49f88d68acaf0b4414f82a103a2034c09b56558ea21d745b752fd902e0b42911c5e110f51456317863318bd0eae2ab851507561644a0a8ef725fa488cb29c80f0dee59460ea829ea5fb1f4c80c83ab87564bf44df564f94424f4ab26c30f1d7a4532b24d139061d4bf6a0a83ab0aae4bf455287d32c91592e50a93d2ac8f3de483752fda5fa0eacb2396499ef24b12b23c3ab0fa626fa97ec3ab0f621f8c207842108521454a0a8557007a080c74d813f00a605fc97e88f7112e24ac5e383c12c8e3d4c0cd875101ee49c2b23c7b1053e075477b86f687571454a0a85570756144aa0ac26f282a59163e99018a82b155c13785032c8a1654a0a84e0ac8b15441375415a82a591418e40b5816a014c16956458fa6590e21c83e6ac83014c0c4563f8f0a20aab17ca1b2c5e2024740562f8486528aaa8d55106fd209e210882683b71bdc74a81daa87f113c13c827d1b5e50fa90dc4e104a632b478f8e950f0a2094b1785650b2a3a04169846904f6486ab1bc2050406362c935563591da1594204563180160622b17c561082a13842cc562b912e463ab10c52b0b29586674082d301b60a0aab8c3032ae1584e67787fb13c557de14f8e59057557a64fe911d2bbf202c9b555cd846608e40208200ab8f0dac2a083e0ab8b2dbcaeb8bd905b258644b855bf840a080c6578eed16b556eea3a829d26f6080c77655b192a63472ad3c309110a0d1a69dcd3b1401568e68f89a714b20f14124827705392d4e68f89a714b2134c5a9559b9bce1fc43f78b6e97ab33bc5ea558f8966378a6ddc4291b75561611f829eaadb24c488555698d8a3dc2aabd0291055552e1018f789dff0d7c1b3849d1dfd49bea2e8d6d12e6348c93789a6aa4f36742274e97880a35bc944890528ba05dc18c800f08060bc41c08e96aa2f20ac1688271192d53de273956ca63f0e041d88e97988e0d7a475cd6f07020e0c1d88c471d2d1aeeab48fe6827b226c35d41398272002c09e48e791d620f44734281889a0a022e8c5f90ba135ee41b931e90e310846bd417982f221c2a6cc6b72b35533e75085269c5b255c716500da01a1392190ca0906412c260068b089feb35bc7fa5471aac251c2a25c415289549ce48e9272980b014c602514f9412453aa63c05f2b1d376e5048ddaa9671524aa554a79f46549a2dbc6f50b6d44f6425913c98ff287c63f5265891a49927eec6b71fb94d2e9a58804a2534e2c8944c1b983628ba8bac6cb22e92e864df8ba0a8c323dc8a65441941e5732693c8951a4d230e50488c2a7a31bc4a6c4ef18e723bc29c9c10128814dde07f94b28cef284c33b5373912e545a95fc083257d4cae3b39372a5ab054496a528582a24a1296fc6b925bd466e3b3919a9d931fb47644ed180a23b4245bc6f5116d4b8635c92e09a8b21246a252e98306))) (q (q (ReplayFast.packedGroup 6 0x579a436c05d19de161c9e8482781aa0172167c08700ba0b3c1048ebb178a335c3629184859f286c88b808700ba412c080819f1d762f1466b80d480bb27ac50d880900ba20aa164c5cb10d90b1612995b5016a08140bb844f03b609ec3fe82d083af052c62f40b584a6075c9e7405d858a02d402e8bec8487001c5238c6314ea20e48b388f302c501764ef82cf0486225c1629031016a021c3e9805d025f03f49f3405d848640c404389df059e225c3a680b51d2a017409f882705923dbca738b570d72190c8a6812f0cea2efc2ce8e1d22d50b2674a82c92095017678f805d146a419c2b0840f05a616441028b9aa0cf3a541219031010e277c1678897058a1d3405a8f6f0fb63dfca7385c7229a2d1c3064f6f91ee0544b264f558e523a12413c0ff2ac90b2616790af1435090e02e8a350aca0b2420a8243104e36748338daf0a7705dc1c184008487159402e8a35059210542c882c5016a14ec3e98f1f1d2a3ba41218daf1eaa036c74042c9816a0b141648bed8fa61e3a4f5d3f501690b2616280b50fa60b3c4ef88950aca0b14818874d016a017451a8f1f1d2a1e144f58c09177a2f1c5df8f2b19d20f0470e8f6f089e0b2422880fd202647241d290a321e20ee451d83b317da2afc86ad63b05d53dbe22482051d020b4c13d96410312435465649eb858a02d43ed94e4877301ec012860e859f0b143c887d301690846075926c816b08442b282cf058a27ac102823f1b1602d41dc8bfc816b159402e82c5206202d4167821113d608146c5964b047e15742278203040e1e545ad8f0d0e223dbc09b49eb8f9e3c82108c56520620b3c4ef80b5058a017451a96371e4245c42ca87bf1e424c6c52c8bfd112a24b45e383c104221f2c98d8a5917fa22544968bbf17be38745e383c1177a3cac790874d220e183c4f593f70c1927ae98d8011004a03e41d0819906d204fc74d82d304da1cdc40b89eb001e1bdc0a88f5f0e26015c656510797fa01a403d806f195a291c38991070ddd084698d8bfd017a03b49e3819900d2021c76f8cad089e0744389800f04221bda9e3c143028a338a8b8cf21263629645fe8895125a2efc5ef8e1d178e0f045de8f2b0e9a4f1c65680690c1a183c3df870322e24fdc0768199282b03241d15171804a45c29fbc5d126621cbc5959209185d4aae6d78caca2e303e41d24f219e3e401c74a455d9d2a0ee6138829e859f159402e8a3527d60b3c10282032c6e08ec6c58e59016a40c40138b5a859f017451a8d5b03aa4fac0298f2100ba28d47e88119001e09b477b4119a7d600342ae40539ab60b4c7408d6900a60a545ad40b5a062017451a85270aca164421083b915ce4fac08c8f931ab63f440ea9029016a0b3a7c9c20316b52b9e78f8e95200e09c4ac243b98a4e017451a8565077204645ad93eb001a080c2aed32100a6157208cc1191ef235a4702820305263a6a1dcc2c51f261594293805d146a0ee4227820526362b9c1088ed90ded08464c1917104212b9e2938b5a8773149c2b2805d146a0ee49fb81d325562b9c76743b9901e0ee29fbc2d32557080c7bc8b5a8773149c02e8a350aca164440a86f727161c441dc92aa93bf277c54548cf84060afc4674935858e24d24efc13b058a1f3c4ef4e4b9306392a9e3c713052a3bdc3ca49df94324f1c404805d146a15942ca82c5089e14ec102931b13bd4f1e50c805d146a15942ca82c5278e148a878c14921e14fae12a825303a64f3e102844ea15f1bd48575031a79e0b143e78a1b00ba28d481893cf0aca16549fb953d27d6362a9fbc7db058940c69fb8243282a286c81854158aca017451a81b1143616629fbc09d1ba215949fb53cfa79e1b4c8c253cf8aca017451a93f52c6e4f3c9e9ccad03aa07449e98dd10dee2054a1653cf813a4f3c63853f58fa60b12815d02b10610b7e38982dea7d70814a3a937a858b283c1624bb381962eca9e9c1d104e24dea9e7c26d26f54e3e3a886ee9edf00c49554ce5978e24a249dc897112a02ba49ac2c312751c3e5ab817f025a2d6a2aecd5b04a63f440ea81d3001e1bdc22793cf1edd0b1649a805d146a1594b1087d1126a339437a805d146a15942ca85252c4227ec10286f31faa4e3c3ca855d0e1e14a409d83e72c8602bc8238cad03d6002400585b327a60b1474081890f6e1adc33a53d38f6620340c48e9a99cb4e3c2ae870f00ba28d42b296210b2a14a407e89fb040a24d4b0c87e3097204ecb21861b195a094c3898ce4a71f017451a85652c4216544fd82050a4a4e3c52c8e1f1fa94e3e02e8a350aca16544fd82050f624d0e4bb880f14011ec63dc87b11d014bf613881d3053d009e0138136a43705440cc470f80ba28d49fd8935085a109c21985652c4216544fd8475040a486cb0c8815102e1bdc3878d5b04a63f4438b81b118e206ac9bd80e30fa219d2387c8f70e9a1e2c38987890e1e225c656914d00d202740d88c7103562efc9bd8e1d01c6183c73686750cba455290dc05d146a15942ca89fb040a1494b1089350dea1bcc4de880f1faa2804162898112ee37440b58173035206942fa879528f632b249aca27126a486c814882d25fa06a42b282c4a5fb289c2ae521b944e47963c294a2926b202449a519b995a11c468443918c9a039c1c887ba9eab36bc121827b059924d6513805d146a514c513893511a6) (ReplayFast.packedGroup 6 0x1316106852700ba0b3c06a84c512ca13846f24965829a225c4968bc7178a0f0455e8d011fae08247d9830f00da1f3c536814d1be6030451d92930566536c54b81fe898b017406a820d2032108444b8d1300ba0b3c06a820d2032108444b8a6d11be24b43e48bc70782053446f9471077f1ef4742420d859e017406a820d112e25943ae8751125a2f1c1e083bf203210e44e143bf8f7e1bbc74284c528220efc89649c380ba03541068897125a2efc5ef852b0ac6283c2ca8a3509460a1449f8853132632244b4927a92cb017416780d5041a225ca0c820d00ba0b3c06a87e30fce30242959019141e10e42b1949d0b2a2594501420d80ba0b3c06a81f90f5a03b407c89c3041a1d345fe8895283224b43f687e70fd62f1c5df83c1157a38747038a47167a1bbc66e8d8d03264b0a4e1c05d0f5a03a406a8daf2716449c6778d05027e0534a648415241d083602e87ad01d213840fc82551896094c0ea86f7041a449a2d4c6470ce9163e35b8b03001e0604af743bf877e066a262c897181224b43ae8bc71d0a01e41e0912c866329ac6c341f983f201741988a35099615644e584c5027e05340a794c91016281c4e18a03107621dc2c79178898b0cc451a851704ee017406a81f909c2225c15080e90e4d0cc602e8331141e13142938bed029a16a46f2c7ad084203a4844859097db158caae45a98a4e07e402e82cf01aa225c4968d05178e0f0418785a928321f3c51dc7ed29762e9a2d4c19b01d21d3412a825303a60744a0782a0898b0cc450782cf00ba03540fc879f098a225c604892d0eba1d4451d8bc6898b13142b1805d059e03540fc87ad082a03a4080835b1b3a4dcc5858d050b521d348578bec961704fca6483c2898b017416780d50662283c0fc879f029a1314585819d14f234d475d8da3171a2f149618d7594da41b2585c1f900ba0b3c06a8d75112a22243cf8331141e13143d6810101f203b4074814d1a0a54cc01e804116161d3460d881f1bbe2e4c8b38abd2b422aa46e94d7580ba0b3c06a879f03f20cc450784c50f5a040407c80ed01d20534682892d178e2f141e08abd1a0208249618a6d1d0a359c01e806f16161d345f6cc1b28312c2e37a805d04a649e410c827509360a842c692a0898b053444b8c09125a1d743a88bc70dde0f04104819b1f660efe03690f88663017406a83310a5640642ca856319de4e2c07483bf08721eb2198c2cf0f9e1bd41988bed0abe165429390eb059e017406a81f90f3e131444b8c09087244c4496875d0ea22f1c74286ef078244b449780690d6e094c24f9272898b1bd41988bed0abe16542628527059e017406a81f90f3e1bcc3d6910501da03e40a68d0504aa094c14a81ed2252127c93c8d7516161d743a88e8520da1bbc6b38bc71556568455e8dd38a9609a41594d758fc61fb43218a050722245c34d869c9a0b01a449d94b89617377ca0c88ed11ee24ec4058253093e2812198c2cf00ba03540fc879f0e9a42bc1988b0b18121eb488280e91836377c47688f70c86202c35b8beb0c2619d260dc7e30fda190c35b86750c2616c44888bea9813225c4969419178e1fac3e58a3b87821bbc742912d00f201b4a0890a9148d0cc63e782ce83f31bd402e8331142a30240fc87ad0202165a391ca150a5626f4aba41f98f26021c27282cf00ba03543918bc7078207e43f187ed041228ea604ca1509ca1bd48bd8bed80ba362c6ba8d048e472854272805d01aa335c3c98d2312ee1c8c802433189ca0cc42958a210b2a2dce1928cee8663139402e82cf01aa0cc450a8701161610e42b185950a46401469181f90fc61fb451d4b0b8a4e04c49124a3b942a158c48e85950fbb28143b7c9771b1507e63a681f90f251c8e0e98d048d770f0c06e8402898b046c14c8e04866301743d680e9271613943798a15200a3fccad142cf80ba0b3c3d680510d76506c50d85970202539c19880691e990cc602e82cf0f5a014435d8a1b09c203a42cb8101271633bc2ca8d8b08ea14ac45b9117216a539c07c80ed28360cc480192050e9a1e44410879f112a30245de8bbf1eea33a45ef8c63148e2c2c5be8723136228044b489991322115c262472393a21c143ee46bb8662017416787ad00a203a49c58f892896017416787ad00a244145178415066203a4270835b2aba36740808c1b178e2efc1e08e1d033a053c35d45a9882a13846a98f8928920d6a198c05d059e1eb402884e10f1e02bc80142cf859e1e3c50d8331075720149964331859e286ca81805d029e0cc42d483ab01a916a6272805d1436579c27282cf0f1e0cc42d482551ba6094c50d805d0dea1bcc10c80090e4516a62728a1b0f1e017405285a90dea1bcc6f2872383d611c476545a989ca286caf3805c8663286c167878f00ba2bc42d4833109ca579a2d4c2cf0f1e2bc450d950300ba4064295882b10021bdc0ea8e59054a042c1df8fb92a7d0cc6167878f2ac6325444b805d029e286ca81892d177a2f1c5dd8bbf0782294c6fa8bdf033a066cab0947100d201b408080ef000e28ec5b9900320962cdc56e84a3146a23dc2788331106e18c4ae4868b0fe2176a198c37d07be0cc4763894110a241742d489930e461dba53ac5af0ce927ae7ef87fe93bf04049f34827810e4f740cf42cf93be0174167814f2c92209a4efca1b00ba226c272879115e2)) (q (ReplayFast.packedGroup 6 0x132e9af9417123d0cb60fc83f10836430450d805d0b0e4d740818895024e054c4a1832d125a2ef45df94171e5638745ef891f036601a4638860f0c1a02f49fb80251cc112b60fc815307e2106c86087cf14350fc60a981f907e212b436787cf0db112b61f8815300ba07e408184ad11ee24a45df8bdf1c3a2eec6fa815f112a16742e984cb0a9a152c31e87e30fda286c36984d70d321b363a6882a8d333ae44cd8fd9018e3804307859f0ddd18f602e815303f2040c25688f702be24a45dd8df50b3a174c265854b0a9a3ae444a8bbf17be1a3c2e5863d26ba307c3e595f28c7b12b41f8805d02be23dc196815303f2040c4948bbb1bea1a3c2e5868d0ba6167444a8bbf17be2ef450d86d309ae57244368c930ec21b322e9c7f11479167602e84e18fde1e8c34644cb865a0fc40a9805d03f2040c25688f712522f1c5298bbd02be132c9ae876114361b4c74284d710da319a265c32d00ba12b40af83f102a607e408188f712522f1c52983e106d60db444a8dc713de2efc5ef8bbb1bea2ef42658a1b0da6135c7ec886d2141135e0fc842d21d9132e3f686df0d1a18fc3e58d84895b0fc40a981f9006e1f3c36343f182a607e48c2877f230a0cb40a9805d03f2040c47b815f0fda24a45dd8df50d1e1a342e383f1085a4cac44b862d11ee24a45df8bdf177a1f3c3df87cb024e19d42ce88552616238c45088691322266425684cb018a18fc5a58a6f0ba629aa265c89711ee24a45de8f2b202645542e98eb887e301748c287ed11ee057c4948bbb1bea1a343168bbf1c3a132c8c2805d03f2040c0de8069015624ec1f844cb83f246140a987cf024d0fc60a9805d03f24d74307859d0f9e19d2196c1f900ba109c19683f1204a135c092863d237646fc26543f183f2109c6ab81530fa607e421385270d32138466c859107e233ba34cc52703f2109c6ab805d0d321b3c09481532bba505c1508cef26ca16442868a348d3307e42138c4d1aad132e0fc81250a4e109c06d80dd0536074c677936509c21642196c32d0996135e0a981f9084e1f4c6ab44cb83f2109c0a98bed0a4e049451a84e10996135c910838110ae1a6464488e102da39f441f8328989b1f3c0a9432d83f2109c6ab812902a61f4c1964c31a1ae313408a8c7095e32184491437d819e0df2436c5a126151df685891588d532b8c5f945878d9e436a0a9c1f902a61aa429585872b862bc4638829f04aa09dc51a458780ba07e4081901908661aa42958153085a225c507892d177e2f7c57895f7054a39644368d091dda559c49f820b0946161c4c9877d15f325a45004af180ba07e408186a90a56283c0e98cef0b2a28d41428853186121b60fc82a503563b0a3bec1f9203210cc02e81030efa10b444b86a90a5624b45df8bdf02a6283c37b881903aa21b4afb85951a12128c49f88531326244482c477d8d5214ac0a98a0f03f240645789563105606bc4008d648d53054c80c86a915e240643548153141e1df441546a983f210cc02e8103085a225c20d84270d524d743ae87510fa200dc3f6815f11ee24ac5e38bbb0f82294c6fa8a6b14d21a343478b4b166e257e6bd95eb259e176a3bec15303f24064219805d020610b444b841b0efa1aa49ae80ab0fa200dc36788190de247aa3bec7e303f24064219805d020610b444b841b084e20148c2880102be23dc36986d90dee042437c8927177a2eec7958df50d1a5724347862f25f642620a9c1f9203210cc02e8103085a225c20d874d02a61df435490ac8efb054c39b8a0f00ba07e4081852b0efa1bdc4de87b30f2b342442990fa8efb1c440ea95f71a11054e3a681f9203210cc02e8103085a225c20d8a0f02a626fc4de8a351d2a1aa4295859519de074cafb46a98fa20b2601b82198fda23dc7a9415383f2406420d8433084e10b4507805d02060b242af858502a61aa4b1f877913aa342442988e5107e22bc76e41538592054c0fc90190b0e1614677855f00ba040c50781d3043246140d782a48433086439e8cad1cb231c210cc1170e221e520a9c1f92032161c2c28cef0abe106c219842d141e0174055878f0efa1e24354946f022e3b3c0e9895f054a054c10c81af0b8a018c31246a983f23e4402e81f90206057c57c42c98e9a07e480c843300ba040c21688970836109c5078d251402280c4b4873b10de261c23a84cb093e165429582c901561e3c5fe90470fa21aa4682c7ed1ea50b263a6889705923a543e88f530fda00da164c8970de642bc4ea810921724554ae58309059127be1b788f107c11eb64f08592863b585407889771912510a167c19b033e01e4a0841f980ba0b3c06a81f900a21eb418e889713de066c0cf8147028201e452391650fd630263a8941893df017406a81f900a21eb418e88972271139612d8290863b302418e805d01aa07e402887ad09ca28842b185950a4a27ec4bb916f0e9a1e4c52c8899010e26f44f78a0113fe29f43f1880b11da53246448e1d1c6e585432c860e9897051c0a08c6298130b3c3e981f894772e344e1cd1129ad25968bd8b9b0b290c7602e82cf03f2035402887ad0fa6406421c831c841b285488241f980ba07e410684e5142a579a262c52b14421652106c2cf00ba035410684c517da412c2518a3509c2283c44b892d178e2b6c4b287cf0261259691082d710ae0d0c64483031cf9) (q (ReplayFast.packedGroup 6 0x15644ad8ba910821e7c3258e851f6629e46d1881d1a361eea36bc769204a411c3b5874d142a348c4b98d1d205a1b5c38a88410fa61f3c49cc6b7176219142f18938a0631d7c3a99030a08f241c3af875311ee1f4c494826520631efc5e38e8507823eca816c9070ebe1d4c3b58a1512ea25cc37b879f1c0a3a148168929178e0f047d9842d0fa64082816c8ed11ee459c40588431406271c4204fb39fae44b47d980ed2a1540963b4876b0e9a28847a893cd2b62348c677897712ea25cc4fd86f7108222bc6ed5019944222ee9e695b11ea23f1451089791a4625dc4ba8973118627ec37b884104fa22ec6ed50039e0e3aec5e28e52981b30347dccddb0ded135e3a1834909ae0d1a7bac42920c53dbe202927f089d3d3603793569dbb12d49838e289c6f368471b86312131015e09d87db00ae04ec0a887cf1452553429f8edd101220aca8b8c970f063ef41389321054239340c48469001607a202bc13b0fb63d340a88085033a29f467988d51452021421288091eea3d9c7b7835f06ce015c7bc4f75894613742688c4724a237041378e8105a207b402d931d242e08ba7b7ca29084a3d9c1af836700ae02cc19580291a46393464b4f6785de49ba7a6c42502763c14370910a9e0b28a476ec79129453b1e24e87db006d398608380f518c538163af875316dd1dfe2ca917b1b1512766308433093a361c27e849d0efe361a6f2c5651ba7205ca474d87945a2c1a24ec49d189b286c583449d9b0e1264630841b086600dc24e889700ba1dac261892d177e2f7c4cc94190f421cac3e492bc893b225c02e876b098624b45df8bdf133624fc4cc8bc51a022f1c56d94190f9e29b450787a10f9212e42dd88430995126621680ad0d861264626432b893a21dc19544998d861264018912089330024056842d0d8612646b180331b1b4b442f086249b0f109c0904d85916a08826bdc0ad1acb0bcc1b34d57942a53ba634c9111a3e27fc4b3871513924dc4310412189321b0c83f81211ffe31368a281ba9873362c50a8595185f4e247374bed9102223441c4b5d87c613cc1ef4a6f91ee57fa4f2d3ff12510efe47b83bf020611b69dd9444877f11b43a9875f11ee01c403e85150d1a055c6b383be88db1dac38088f708da109c0a88aa088db1dac50a87cf097211b4737858d84de3eac14244cbab8a1104aeb449f8d9e049c5dd8df5178e3a3c05081b5027e374434685b313c9028624b812700ba01a47ff80a1212609b40df8c01054216242c285231b1616349bd81e903da127c38989a909861dac11a410380ba057c08180d50fda23dc1328699099628f4380842714de377c3af892912bf2f1c5dd8a531bea1a3c34687a314d23a1459b8b4d12bd29be3a98dde947b1da4aed4a3596ba2f12265c05d020603543f688f704ca132c34cc89722b9132e08180d511ee1fb450a8701084e377c9ae87cf08da39bc1428953099518f654f8d111c85132e4cf88e5115e49ea236c52b0b2a1c8c6778c0312ae56c42dd4265885a099405684ab08da040a255c1270d9e06f2236c0d511ee01743f6815f0e0213547598b93171a2af47188d110d1a572434c9525124618cc43e883914822aac3e58e8503e6374c57d42658206035447b87ed00ba1da46ef80d482070354265918b0996040c13280a11ffe044c36c8ccf01b6037423680bd11ee01a40af805d1ca62f1c56d8a5310d228d4380446d8a4e4d9414d846d0441099608184ab0da606b431e805d04ca1c02255c10300ba02dc81681b9024a12ac09344cb89962f1c72944cb820606ac0d88427085a23dc034815f00ba2b6c529886909963ffc05e90ab146b130c44b8f049277286ca8144cb80ba02dc50d8831105a19943fd8713211512ae02e82652155040e0af805d02061b7436986d911ee132c2168427011222647218bc717762efc56d8a531bea38742e9869905b61bbc3b190e085b721a43a182db09563802434c54b18d10b6e1a4834705ba0b6c1828f250ec3152c7004743896e3d9a34cc62f0fde1a32132c8991c862efc70e8bbb1bea2f1c5298adb011223dc0af84c30eda4d2452195a72c56097c132916a8997040c36e88f70db21b4c0af805d0d32462c04488991436390c5e38bbf15b6294c70e870109861db4b15825f09963c9407a854b1e091aa62718a2d0b351a66092863d8a4e286c256d04f03f30e742b641038206109c09281bc8207040c85581f9095a167650d90a489af0b7485044ad824e01743b6889b095a0352132c59f1e4a566c13244cb80ba130c5de8bc71e562b6c52995a714860d24a6782db0ada14fc79244ad80ba02240af88f71436390c5dd8bbf1bea38743078659105a1f8c34641f98206017485584c302be06f421988f7112e07e43b680892a12390c5e38bbf15b6294c70e8bdf2692290cb15834728ca2a041f0854b234626620fcc15314360174416883118821e043d982a1053a148c0f44153823e46fc0da4103885a462a02ec05d01aa054c0fc81030fa61d0a1f8c9b9065b1aa41bf410382060fc40fc841b2182286c3df81528207040c0fc83f10836430450d877f02a5040e1f881f90836430450d8153065a1f3c02e81f907e2106c8608a1b02a6040c2c3889526ba12b44968bbf1c3a2f7c617899b08fa031c3e58e6d0c1a172461c44ad83f2049c20d858709960172196c4ad0659) (ReplayFast.packedGroup 6 0x8aa61fc40d03020c5c1b28361188e0bcc1c085f71cd530b662388c292cb3814a2d4881910223d44954847a26620e2339c53f102e16e2310c95712a649447df45b991b63efa235c46b0456077c3b585b90ce618843b4875f0ea61dac7f1810113be29ec75d88471e562f143de89291c0a3484742885f175a2cac520889f0b56229c88c4673845616e4235875f0ea619cc7f1810113be29ec75d8f2b18f22f143de865f12523814535885f114a31ac5a58849213919ce33985b984561dac2dc896504561f3c46687690d821dac3a6822b1f763adc9e249658f9e28722dcc7690b7208aa3bdc1071f05032e58f8b2318f234d432f819b0f7a032c62f446b80d208ac3b4874d08d61b0c33985b90c5119ce11581df0ed618863e7877a88d708b411581df0ebe1d4c03580770202160c58f8b231e5634d40cd87bd0dde5054523422b8ed21d4c3b5874d006e1adc23586210bc6199c339890701fa08ac034806b00ee335400780bd187d19ce3b486210bc611ac01b86b70e9a03a4541822b00d219ca115c1df0ea649a40cf8e790966129c1158a7b155a0a448b284f51c0119ce339862a920f17842ef85e30d6e1a7433a85b10b5e16cc42086f7001e22c413a933b0d4e1eea333ccc90c86191c32280b1120118860ef87690d6e1d3448386210cce1adc31085b112221adc3148069006e1abc09f90a11606256e2a48d42920f1da43b5874d0d6e18840168bb116ae444c3338dd688d71da423585af269e199c02c48d7a226375a02cc6b70bc2245c02c86aa88d71da435b874d120d077e3b5846b12b6077c3b484fd0d6e13646778a1511ae39bc3a688cb185a16c44b24c2d908225cc63449658d6e241e7d1862083bf25943b5846b09c6077c0418151033a241c75d8bc51ca625925eac66f0c4d25963b58a1511ae41324adc8d709fa237a46bc4fd0ed611ac27181df035639bc26684d9120e1f4c50a8cef2c2a03c44fd899f24f6322421c856c8c5f203caea44fd8fa206aa0efc1ab0fa6077c213876b08d6288426c8bd48727236c64441df8ed611ac0ef8393120e06ac3b4875f0ea613f2283ca031bb64e6440c44fd9cde26fc27184cd13f61fb43e8911d2c2a267c62c884124f623b448c895b12510e4e3b589070ed23b1c27e41df88d606ac3b481df0b121f4424b41df83561f4c3b4876b0a0e11ac2668e6f035613647e28a15199a106c2138393137e144c3e881de8a0f316c0d543938a1a0e4c1dfc00d02ca235a0efc6cf04fa09e47ff931083571dac50a876b08d6138c0d5808309b2141c7e290211cde09bc2668d8b0946241c3b48ff7053e0a840df81df01d2067c53c8a7d1bea33cc11781ed050e3a6c3f18b5701a6003c0be8439077e04c20d5c76b08d613642838fc5204239bc13784cd1b161da43a68ff7053e0a840ef87171dda06ac0d7937b00c6188a283c76b08d613346c58e6f09b2138c48387690e9a33bc38085070c5e103c20d87cf1f1e24744b282fb185a2a0c2f18f50985b1adc7fc85af11c6191433a49658d6e20f42d8862b0c42177c7fc86f3016118be3b5846b09c6241c6ab8965084d141e3b5870108d6136467784cd1b1639bc27184a3120e1da43af87530e9a26fc6069031203223b464489112bc2040c0af80830872511453c8a7d1b4634646fa8f9f0d1a1a3c283851304ae0acc02690330bb62cdc534862f11bd141e27883690a0e0f7c2a68309060e176c59b8a6915fa18dc6168b0ea063254c08b4c0d9cde26fc2668c0d2033267c08b4fa7870239f470d92b3060604fc7bc819d04424e8453e4965a88a3aec5e28964981b28847d3810c92b7057c4af49398d0e1a3c065863e8933031431f446b8ed21dac3a6846b0932406230ac523200902c601b85df0bc2178c30a86f7108202c442980290e351266235893888e328542b2877e88d712643b4876b0e9a256c6068a151a4634744b9897508d63b1c3e987cf08e111ae3b5874d142a348c4ba89731a3a256c2b18c0d0932241c3b48f8f203a1f442354f8f8106053c0ce8ebb0f7e2f1470293e11e3b24a436bc8f311de31aa235c41b0d9e164c805846b0b624d62238c6b71ea2178c54194c710a617dc42086d70c8a11ac238895d0d623c7414d4f518d6e2ec431486210dee4ac485085b10bee3e3a606c95b0ed21dac3a68a211ea24f34ad88d230e9a1dac7c48c8912ea30324adc74d0ed612644ad93331aaf241c3b48d571d8e1f4c0814d57a0622592615c8812a6d25969f087bf1c0a52da4adc9650932241c6ab876b0e9a28549998d231a3a30ac4bb8973084e2e6ca22814d0b2a29e475d853f19de34645e2895b0f7e4f844208e051142459c9d68c6a92cb1dac3a68a150aca25926abc74d0ed6103c2b18d56a1531584aae50a1949e42fc35b862089331dac3a684992111422e1b290d90c4d42262108a151aae348c2b18cef12e60bbc77f5025865626aa24cc76b0e9a126420a9025142a448a812c76b204a12643e990679b3a362c8275059823616a2827ca1507dd075e5e383c1033e06743df80f903ad412e2b295908933126481289398ed6285449c50479a3603b407c902da68e359c035819c92731dac3a689389a37067c0cd8077268d24e62b287d30efd1b5e4b388410e2a24e224cd0250ed21dac3af87530e9a28546918d1d12e6411c24c814d0dae14fc67789f913ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f943cf87bd0f460c94078868d11da23dc5048d2319a213a42468ca9064131ee0a7815119121752619c22b0ed605745048a1d03be1b543b4874d185a26fc63d8975298a30cc2c08b230f7a3444a628c591252210447688f7063217949e44c3392ea14fc619945498f705743b5879f14df1bdc3de961e943b05740ef87690ebe1d4c3b5874d0946282446193cd1a4613c44ba82610dee1e7c37746d582ba1dac50e87690e9a1b54a6295d11a46347c47f895714de26f44df89bb0dee113c42085e5091e4f22537c15d0ed628743a686d51a3e255ca6288ff1a4604ec0ef89ff194649442468cdb0aea14243e88faa8dab05743b58eb68b6b05743b586d512e632343b586d512ee25d42da81df20320574115875f0ea623dc86c895712aa113c37b84f10f3e1bbc13089e493ef02b436795828dab1d343b5815d14121da4a6285b503be4064115875f0ea657446918d1f0946255c36a86f70f3e29a459b8e2b11ee31ec7718a010c5e27dc2a48f9914de56a458e862910c2346405691b90bb53b8e25190190456077c3b4874d0a7e123453784e9015a18a2715c92111fe314c4ff848d09d131ee2e384a3141227dc4fe88af18f527de47b87e30c5e057c7cc8e2b0d1d1b560ae876b14121d343b494c50b6a27dc36a85e51dc527de3b4874d03be08ac80c876b02ba282469184a30b6a30cc5378d1f12ae531431480ad19a213a44fb848d261d29be49088f725a527de3b485e50ed6057450490190e9a347c4ab8d23298a30b4227848f10f629bc47f45b58ed6057450487690e9a26f44df89bb118616d4ae894c51a3e1bdc42089570bca113c247849113ee21ea2dac74d0ed605744df8769137630b44de9019045625cc4ba88410dee16d45378921201540663b5815d14121da43a69019137a26fc4dd88c321f20c8468f897312ea25dc42086f7089e16d495450f9941232244f894c4a0331dac0ae8a090e9a40646448953298a25dc86c50198e9a1dac0ae90f91412328c2b78957064a26bc3e890191a3d43e63b5815d141227fc9cc897721b2255c4aa90eb8dee43a64f08ddaa1b31dac0ae8a0921d203c2860ca0911b632248608ca329a6113a860ca0912ae381687f8d1e99d727fc959840312e625dc1944bada1fe57425a5c00905e2589c9684af1a4a228244de89e326865332537c22b14de077a576c127036929ae2278c47289126d607d945082bb0574a2b49659422243446288d128ba25cc68f8d2319a21194651896713fe1bcc4e64939862e026c1b248eb9422517447589730632348c26e8d82845b517426e8c0e82bb077c3a9921502ba09843af87bf14d62d2c70287cf103a08ac2c18b1f164633a468884fb045a24b4422896513a113ee4778928845b08b463542618966129c700422d91e62c745918df51a222bc449c415d8ed21dac0ef822b0f7e38143af8bcd136a43ec0ae82610ea629ac5a58a69166e3a143e7881d0e9a2eb447988f7148233ac4968849108a08b45af8bfb13a213ec5c18b1f16463cac69a839f21b2066c705849921f108b63a683c115da34b42c1822d0afd33ae3a9875f0f7e3a143b5822b03be38145e689b5175a23cc52090fb02ba09843e787690e9a2ef45e390eb1e5633a41e08d2d13a2160c2bf884d045b08b4279819d073e43025d6c76b0ebe08ac3df8e05179a26d40ae87cf103a1d4c4949123177600146fa92630d1926d6221883511de26d20aec4430f7e38145e6875f0ed62eb40ae8835136b26d44a7892919d627420aecbad0456449c0ae9122a24f1da40ef822b0f7e381487d8bad027e1f4c3e784070296448e221875f0ea61efc5358b4b14d22cdc7028bcd0f9e207411587690ed624a45de8bbb21d633a46fa89d1127253044a74bad827e09843a9875f0f7e3a1470287d3242a1f3c0ef822b0ed21dac47688f311ee23bc52090fb080e05140a58a4700ee2eb4890d25d25112eb607c82e90d2f1a5c0cf44078d9e049c20b81b884c31efc70287d30f9e20740ef822b0ed21d7c3a98bad0a8615fc5918d1104c204fc0a7815f0d9e049c49488ef21f602b420b81b684c32c746fa8da314d22cdc15b82b904c207bc20388f311de176c9318688a23323dc1f04bad8f7e38143a9921503be08ac8838b231a2224a44968bad11de30aa5d6c22b03be1d4c90a91071646344449488f3125a2c7c67487bf1c0a2eb43b4876b223225944e88845113d441e8769106a23320dc41a88ef113e24a45e48bc70a8e34b4883cdc51c0143eea398b231a224f8486f8c6aa1f3176c34450ed894e4912875c1df0ebe1d4c5e38d2d0b0615fc3df84b3094e13dc58250e185e245b25c1c5830afe12cc25384f714710ebe8408b83062e0ebc20050d9815a1b3c8ec8740a1831b3c05693750e8142be705819f033601dc0a28c62a15b1b3c2089082a143004c00e8340a13b20e44798928a05b0044009819d0d9e02b46e88740a0430bcc644410f94e6043c5238e0b80d6382a7fbc92908d723cc4778a40845708ac3e7846a98d30c642ec446b88d61d343b581df18d23fdc2ec4ff999463efa7fbca09107e20ec48b89731a46347c9e4848f12ae13a422789850a3a26fcaf44fbb91b617da7c7c97709a2453a7c1c911141244da7a8cca31ab9346e68d80fb01de40b2763d133125a24a447a95189aaf1f447bc4c698ed2178423585d90f9e) (ReplayFast.packedGroup 6 0x25d44fd884d0dee255488e89bf13ea176421c9318909b26f4b098957223904362a88de511ee2014738855114ba379447b8f9100a201544b4805d010605340ca8a7d17be3e7c67984c3112e39fc1a4810d0e9a31048e18239132e1e7c0e2884d2bad043647b83aa80ab0174041814d032a29f470e8f9f19e623dc40288f111da27f450289bd19de0154086889721424cb2086c95702194286041814d032a29f470e8cf30eda130c73f92c904be34aca97405591e223dc3a68c971882130c44b8e7f04be34ac02a4f91900a44626f2c8f71bca3e427d0c8f7101626f46924de580ba077c52e8083029a01444788d370f9a1f9c3f58b6f18564f9a52ec55100ba262e2b2898a936f23dc40b85651c4623b45028fbf1cde25dc4fd85930872236a2a8c5511435262e47b881711da349450283d71bde003499c817f0f6a4cd416843d79d021ec4288961883574f84494916711ee017404189b7035629742b288171bca2ca409f83d711020b4c00881ed001e083c6c58f55046e2a7c69a8ad72142262a7aac05d0946130c50a85949653459c52e805d03562db447b8083033a34dc53e87cf0f42387429087f711322b96394860c94bb0174041814d13b701740d587bf23de34da290c8f70d6e459c5b688ed00ba020c2b28817127637940d589db033a34dc53e87a119e61fdc39682370946130c50a8701140a514c21c85212009276e47b881711da04fc44082d30d660044031800e936f23dc50d8cd7160d22068b388f11896050c0a48242908f4f8444088469317066c0cf81430292567a3cec4bf09461e7425f8a09094644dc4c5897312ee26dc4a9895512ae210437b844f1016192c50185090f7526de25f84a3141234724c5ca09226e26a4aef89fc8f3b28244de89bf17511a0652c880b137a2ca488e44ff96422c8c5928e1d1a223404306892b0d02207a1e6d3e7125a50640768bc7177e1f2c1e08e1d1c0e1834ad28f5485872ab47958291074a0704175404993b6278464b879f0f1a1e4450f85c301e221bc4c58caf0f3a25cc4d085d900920424161887f111614fc27f850f089e4b0445088b308a244d441c87bb079a2fbc12b8579136e129c1308fa106d62974572479d8f3a28024c5c97719a6269a437c9fb12ee157c50045fb885a1662024c78d1316249c5e383c10f221e0c3a68a1f0b8603c40848edb009214fc2a48a030cee21bc4578ccb078e1b1a024c927177e38745e38a530bf601cc024860c9317325c47688f7101632c44c5821f224720f428742c3943e170c692878d0f221e0c64b8a1f0cee170c65880f1134222bc0848841078e215c16191198d8e20b27d0cfa1074517ee4938bbd178e2efc7958d2d1c3a0e8ca0585790ea6129c540430d897a56a2161cedb08763aec80f8bc52299087e3bb8805192e26f4186881312e626746468977223a27ec50485d901e2045c08487910f1a24447df88e50a7e13fc32592c10f76095c88c8edb14f629e469a8aad1b462c8c1488579043e12f42fd86b5027e0ac41615119900a1b1c8cf86b10aea059c13f48139412269cb0889fc861b26844d1898a811b0c14253830d046e08cc00a8813011943fe0e184b31cba08ca815ca23205543ee3c887fd283943e67a691fea1b351a479f501fa3ce0d9a7b3c7ab0ddd233e5ab95d8901b10947b3880d1a460d7c04b832a901b10947b383668f1729643c59325101a50b411f88cea0334e1c4da900b8336067c0a18f4c89771f3c25d4fb9881a42c490c4dfd9bfa003a7d5c91f26bd12ee25d84b5096614f42518e8a9e2b284c3c88ee3900a20aa745ca1302c31e440b095e68a7b12ec3e784b5096614f43e788089cb7025c10182529c57480c0be8e2a8a7b1e4429e4e2b82ee49e2652c2f1001d12ee22984510946017425d84b7194a1f3c7e28a2d0b3239942168101074a2bac75d81011f8a28b440487db1056545c6cb8e5a994b128c228845300ba12ec25b8ca499db0404666c3a5203e066a652c7cf0fb628b48828ca5200a33343c68d22999b017404282090b2e29ec0808f14994b28b488282650d8e409a63dd3d9205521462d0885098b712d4700471f8b921c7c3064c338b9a18225bcc97316f220043fd85c327861bda5bcc97313fa26f44eb8c971a3d2a3e20293f294df25cc5a9895712aa27846518fb8943b12942c0476b88661da66668a8f13f51d7e09f819b02e91d4e03f913e8dab37d4a7545b581864462115cced153d057650e81df0b6a057411587690ed61d3436a87530ebd27e60a88e8b1c851d7e50494c51a3e255c3af8d328643255c5048ca9191227fc6ed89bf06411d7e504814f02a218bc6448ca48ea71d343b5815d0ed21b543af875314de1bbc50e81df0b6a08ac041807700d630b452389f91a6217ba4fcc145137e27e42c08b231a6a066c07788de93f32824a62853f265e27fc317854919111b563a9875f14de34845bc876b02ba16d436a822b0ed21d344b98c3300d2020c61689f90fa2585462d884093f3112c4bb897514121f8465782850dca25547948c7d0dee27e46ed4c338ed625cc3a9875f14de34845bc8a1d03be16d40ae8c330fc217640808e1698671dac4b9815d143a077c2da92690bb129be0ae876b0f3e30cc4ba8a6e98671e7c3b5815d0ed2574c3b581df02ba28243a694c50b6a1b546198083045631ec0ce8a791bea)) (q (ReplayFast.packedGroup 6 0xc744fd437980020de44e1d6151912158c0788859996232cc4df8cc48c6f1f345b74379800204ec1f3805d0112077c82091f10ac637c200ec9d70a0d000602e80890276226442c80010eda130c00e8037125a23dc5de8bc7177e3ccc56d8e1d17be1b9cad3916b26d23f644cd8025227a48248fc89b30c6e2cac45683791ad5007609d800110b2017400e94451fd2087675d8bc50355007602e800109861db409d88590112226400e81ab171e2f1c5df83c115b638745ef95a72c5636c48b9860d20ba266498a85ad0e5e2cac59a83b3172e177200ec05d0002130c3b6813b10b2022444c805513863d64b26892b1e662a7c5f180eb003a05245df8239046e266c5238e1d043a2ccc9044b8f80ba0004261876d0276216404488990262149c0d582a5178e2efc0df8e8f15b638745ef82350dce36c41a4860d1fb24174398820107723be2000c0011626000409d885900ba022444c89f909012166000805d011204ec44c8d610eda130c42c8037171e535c5e38bbf15b638745ef962b068e45ac5e0946520ba266498a8ed70b592e3e20d80370da6017409481bd037202dc85f86751196308c37a86f30f5e1e6c7ad485980ba3584261876d0276216404488991fd22e3ca6b9589178e2efc07c83c11d1e2b6c5ef912d04721d0c98a8a89039d3fa609d80512b112e3e09d805d09861db404488990262149c15281bf04722a7c69a8b45033e0c3c7038b8f22e535860008b130002216409d8899125a2f1c1e094f10901216602e885909861db409d808911323584a6b8bc7177e2b6c70e8bdf068e58ac307860d20ba266498a8bc10b5a013c76bc48716562b241894d6180ba2164261876d02761584000808911322cb44e18a9f17c608dc4cc81ed12d2286c40483d714012cb620785611436418a42cc859027600048e88a2d0902158402e80891132335c5df8e1d0c1e1834a328b2c972f03b40a28198965b04ec66b8bc715b60f048e7889927ce24bc0ce85ef01fa03e4599813f18c64a0ca8b883520521be42d64859800228b4164c74d2945000602e813b1132077c0008b97165a0b2402e944527d221625cbc13b011222642618b97006e434c3f68b8d171642346878b4517be1724307899b00461efc89e4b97898604ec04488990fa60f345cb8eb3055634a65e394d685570f0474782aa972f2e4c5c683c1168a06740cf8e070c1e2e3e0a09258965b0174000813b03be022444c8b2d006e1fb440f8b8917262e345568e8f1a222d1483a860f142a40748e1813b11321fb484685cd0b924f849064b2d80ba04ec0ef808911320f3450a904c8e2f164c2518fa71cdd1b9e1828fe8800301740ef80890276226400088ed1ac2130c2b286e7006e23dc20d81711f0a2cb41818d288dcf01746b084c30276077c04488990fa60f3409885270dce06ac5e38e8f1dad1b9e09d889900ba02240ef83cd1ac21f4c29380010aca130c476840f1f4e2e3c37390cb070a0e0c09882a1054a09c432a867511ba1c5c81a4b8f881e159402e88170306338c5c782d12122018413883851bde2e5a6b0c001027628546b0803711ee40363e9901c9ac328542b2805d03be022444c83cd0fa6149c826859511ee06ac40b8bc71d1e40321e6c7bf07992cb6261813b0112226411c823703da0b4c3f18eb3067642345c68b8b0e5e12242e68b4517be0804307905d262a2a440118b2c800304ec02e81df011222644958f53178e2efc1e08e8f15b638745ef860f0c1a1f4c39487a10f96358400080372306067470383cd003e02fc6f940018276226402e81df0112183439487e30d060c3c0004d6189863f646b082388003159402e808902762264307900d142a1c042ca84271b161d0c23a8d61000208c242cc14d2c9a0154594446f88de21644b351ef912a504ca9051eb949a479e4e18b22a3a328b482651bf9ffe16cc48f81b695b3130456c4d9baa1e0dfa34ec6b7122e1a722d4c7930d6e20f42d885a91b35029635b80a50216163c32395f882c705740cf819d046203b402381628417082c04b8066a3770c6443d518592e625d42f949e989be112c408880b0dee29644ae8ba913d226aa6abc18f123a017420684e72376025c6d783831c3615cc745891d081a0e0c70d85730a7e39ac18c80691ea20bbc2249185108223746ab8221292237028c2c2ef081a46140288e78a37724747a882ef0896103479e51859ef245c62968d84a2db3adc4ff515d937e453e1e288c2a27f34fc3e98f96a2631e444155129942a4a32893d3b10461070e0e1911988a608e2850cb731ce347c46f8d6151f7d377622c80211be1358680b870b1ac136c61838071068d265e04180510329213615b82b103e61fca09eca0d13764cb44fe8ee5130e1e32086c4bd219101566f28055021a1f6c09e4551a38641d4700413d91ee1202086c05500ba23dc2a88a5d1bca3e440418051029a065453e8f9f19e629e46d188f511e2130c44b8db11cfe0d1c1a483d5060e1f1c5c091d105c5015602e88ed11ee154452e8de51f22020c028814d032a29f470e8f9f19e6201402a86b9105e04346ee8c410eea26f432189fd1dca1aac2f08986821b1d3447b86b90106201447888ed1132183c30685c70d5641ec3238643030a325c01e84c31f8204f202aca5d11ee15446f28f9100a201744788055021a2264850897312ee) (ReplayFast.packedGroup 6 0x264288bd0cb065e1c3c11f9324a197396c93550bfa42a006c83ec72d0461233e0ea81d12226233a011c3c9073d00060008023097e570409d507191b23222832c6d3101256da81ac60d133626642e4845b23453fa640b870f05a657641018a83054913fe3b384ff0b053f4650694a29f3b11fc24183471f3a26627e0d1eb02753a462a488f72b5129463b387ed283109d615282a103aa074413a49e7829e23bc479819d27d220e213ac6b90ffe20a474a8275270248ca3d8d2df148a445c1248e9504e21eec4f387b1264208fc971471f8e3e1e843fa4859854a2d6c0ea81d302fa0c3e814920280470c3c01b8023027600048388a5110b227840784a5190b22944b0a80f1064a1a7a528ca51178a340442c830f006e008c3f68a092c2a0c9440f8c8919461d340ae915d0a0d21661878037004604ec0008b1311321fb44969419178e1d3c69685830afe28742588543253d1a7e6518c8910b10c3e1878bc714a10c3e34f802300020f04696830f0afe053c29f8e709c5b255c4df8ca31c5928762a38a1c8d3f04ec00088991e9e1a7a4adc14d12b51a7e011869f0f2229445e383c1061e053c509907c8d3f04ec000802314a21a7c5e38bc5078234b4680830f29a215fc157854320ca207a528ccd702751a7e44c8547094a1a7a51ece91178d043604484bd113205740868a3d07b20f54528402380460004068813a9df30a846f4c27119a7325c7b24081aa0e24aa011c13b0002008c04080371bd2334c6b89461178e2f146968d0124aa160c2bf81fd096215049174cd380460204adf812719a632bc2698b7524760a746f8c1d5264537a650f91ce9ae3587c07885731a1f4c8c4eb89e113c5334e5ad82a1012209c413783c5286d020609d8081010e008c44c8c9193f22f9619292511ce12e3e197812f8e1e075488995d881030204043813b113204bc0118a092c3e58540788573264632247948a04865f0a9414f8a8304e209bc1018a592721020646f80238276000444c8023031e24b45e38d2d171e44fc000813b006e23dc44c892d178e294c5de8f2b01020db40ab839f07be0cbc5934081827600040408127086e22644968bc71a5a495401b88f7177e38745298adb177a3caca0481b3027e3744ae3801103a24dbc5f284a32cb25192040c127000204ec44c892d178e34b492a8437006e23dc5298bbd1e5601a40638075010206cc2bd813f0a822f941b68de9073d2f9694b83b31ae20e925c7c0231626008c3e9857302e250245bd932303aa50c49ca95ba96f750b490184df2861032652e868d017f032405f83a294bb031406783a284931ae440340239f2e021c09d80011132008c4fc87d3049224b49f38bc7164e03e41e08d2d094a12c40ce928f2cb9092609888170e162964138829d048e08fc1248d8e8e1704c438583c50a364e22385c1310e162d5c7e881d110970af414e470b8262205caec82a503af14b45ce4023810e04ec44c80230e160f3449693e70e9e1d6c07681d68e171f4c1dcc57302620ee452c85bd84e24c6c11f829c87730ee426f83c50a362a3a1dcc13107724c8c0ea829d0582356a1dcc1310ae60de428d8dc127d608140294379854a2d6c0be95d88047021c09d889906f20f340114379902e060c2b98087027622643a687d327ce57646e99203285a03a49be800f12ba16f438d40238fa604c49748023053a0b6e1388a58804704c4974829d26fa206c152826f001e37041e282051fa1000609d889900020b6c1dc80370046289c62c88df11b221043858379177e390a1bcc2db077200040118a27006e1b4c416837900ba20c439b879b11be316446c88410e161db4044813b1132040c0c5815f11ee54240f2885d0df2130c6798f9f1c3a2f7c8e5834922d60b742d68b2b212a2f445e5897116f51c2e02e841b0ac632242cc83990ada117c2774023877200dc1bc805d05b6130c3b68001011204ec44c87ed1d66343c5c68b8b168a2f7c8b5899b00461c2c425845d238d0ee61bc805d05b6130c3b680890276226452e8d2b288a062c53c8a7d1a3233cc7cf8e1d04720d248b983b908b23f0438585ad16562cc41d98d6b22ce324252ec3790276017416d84c30eda022444c8a5d029e067453e8cf31f3e387483a823906920d1c8b98e6d28ca0ee47e0870b244d297652e800125c129761bc813b00ba0b6c261876d0002022444c8709a08224742b18a0f0e1226644b4930914091c265f38be5055634047594379800204ec1f38379006e23dc02e82db09861db404488991e6651845e38bbf15b638745ef916b13363f04012870886f3000409d83e706f2289c2b2880911be10e42cc856d13f614ac24883d719a51c2622d8709238d0de6000813b07ce017416d876d147a29742b28a0f0a5615b421c88de85b7000409d83791be200dc5c78ef90206587c4ea805d02be23dc044889903be54244938bc715b6294c16d91649df3000451085652c3e03c49918ed70b2a27644374ed7944239bc35ec99f0d7937c609d83790002288402e8b8f08721da4a228b731d7639c45e294609ac3172c5204b8f8002237a51ec089113228f48a6964d23062efc0a481431c3a183c306801f0e52270e5238cdc86f300041bc803708362e3c4e14cc58ada2f8e2cc85191cdd2e3e09d83e71442158cb0a832519120c7498c8b35937e141a18ec5631442))) (q (q (ReplayFast.packedGroup 6 0x336c931850327e20a7454182032431075e0eb8a8305324cf20ebc1d71b5e206c0bb846903aa0c3a0ebd53d2b6a0a74902846903aa1ff42029557047e3a020b1c13b03ae02140b18315112a130427f431582c6075c0ae8085027604bc18a8d710487388444582430f7e07f43e58b6f1d0a507c2d291f8862b0004098840d1b8214b46ce835909a225dca7184a11ea2241420186bb057a003c1d6829d00520d720b1c1d702762b640eb812f00020c540b18d70862b14b439c41d7827604bc0008e9d112a1d9c0eb8d4d094615cc1bb8e21195e0c54102898326360a5c37b81d510364aaa710c92d28321efc3e58bc70fd20f048fc8e8486ef370418a8981269d075e097800103064ba40eb8531195e1014267820506ee4aaa0ebc001025e3a740eb92e903061d9c09d8895079a24b4a0c8069178e1f8c69692030afe119c76f8d530a7e080ca16948f1506388400741d78306075a74ec12f00023a7477c80971b5e2a0c136881b08d208ec9894ef989ce50c42b9932316f53a76273817d02ee2a0c93c800f1bc329640e88e4c865f025c9658dae825f04bc197923314ef04ec44a84c10b062c8c1bccd112a450cbe1bc813b000249ac04b82031dbe29dc074832f112a49447f48dd582a223dc760432f82760de453b8131087603a4935820300020cbc2739117052630140a88e9d054d29de000831ba4d6080c04b8edf23ee0a8415284cf063609c40ea90cb0dee1cec92884a086f304ec097800106f22b646b84379a4d60c5c0be80970406019c76f9219240609c4137873f24c64fac37b8713195904be09d837914ee04bc387c08515b22a84a7a412f827604bc53b843b06f200043878b6324d6054447b80e9012e080c4948bbd178e3cac5298d2d074a0b5c6c4853f15ce2024941939a9b130f8c2bd830309460d7253bc3790276000453b8ad9142620242b98f652a2e325c0be8271249929de935809704063b7c94b4379825e04ec1bc8b8f14ee02145508b0982762dfc5848dd50a8a1504997814907b242fc4f24b8f96fe22543b3949f21f20f3253bc13b025e0de45bf8b8f02a223dc4948bc717760f046fa93872b4a1a5e17e8d8886f304bc09d800106f222543b38ad9079a506403487e324d605f41018edf24050de6097813b06f202140ae83cd111621fc0b182430f7e07f43e58e8523f229042d2cebb178a13ea121cb93171a0f046888e0d033a067c5cb84fb125203e412141638276057404283cd10fe222c584816314ee207c3df87cb257a1cb43948237094e12cc2d280f900421a5a2d2c001039e2a145449275158642541758de10b4a0e7a53bc15d010a2e245c98b8d1e560f046968b45033a067c2c180bf01f212cc3df87cb039e2a14544933124b5058e0ae823102c6207c3df87cb0e5a4af20b1c15d04622e245c98f2b078206740cf8163008e02fc07c8a769bab2c240ae80850afe39e45908b2501f23874680881f0f7e1f2c95e872d0e5208c411b8de109663752584c13b02ba02141e6887f1116000454d8a9f19e63cac69a8b4516422e2c0cf8583103e1efc07c84a709661f2c95e87291bc22cac59992752c590de600084e70ae60de45848a8286f30a940ea932306f104be0008131025e0a940df8b63010a3be467ac76d098233d42c14ef982623be25b1c2a104da36bc950412f826204ec5b1822b241e22543b3949f0b064a3c92b84b51c02460c8d18f53242a0a943f4812e845702140ae91cf0a8a15041158d37265e1f943f487cb2b1e2c12115c5410a8a0574042813b0292050c1ec822b217e385c9128238a17f057404284b304c2403c6318ddf12522f1c1e090bf033d337e4958f57177e007c66f532f82ba02140ce8d3714fa34d43df87cb19e6387459192bd0b061cb439484b30462181c6b58a85202d473e6a18149028605742bf8e7916422c946f98cf31a02006c40f823104721efc3e5847b27a92d8e09d8b6315b204ec44a8d4d0946483413691ce96c70004206813124ba1014a718f51120a05dc007934f05e20c6498f82208e73060c5b19288841701742b092b11c6a31542648cbd04de0efa070c1b305a2038465e40b5824e0a841368cbd04de09c4152926b23ee075493180b502d60c6c37b873904154cae0938423265606cc65e826d05414cae3318423024e37440b282f1044236149c483968cc7108c842812702e206cc65e826d0706198c0735311943639922aad2b129ba31542aa817d02ee047400782f12441489e9919226a61f34dc75d87e9178a5872970c565143620249708594a6131ae47a352e198aa4b3e2ab826f050e0a84168805b15051646210859127123152961ca1528a54ac62b084150b2149ce0be8317081a49cc8584aa182a223dc55052a984e20a82950c2a123ee133ca9e529784062164202921915ce4a0e1498ec2a4ff139c3c88e5a8e1f09243878e950aba08fc13894069c933924931527389b6498c936c4051c9147de15082a504de47da931c4cf09b6113a92cc4db24a1491654e8af10ded48ceb0f80f1064a4c8c928922793ae278a912c01b1be54866202817d1d35485e342892aa41f0004273920d04da09c46d78a592a91483609882a0a22f139c88b41f582ba15142c08aa316421efc3e58cf303ea4af28fcce0d0bde56928e7c0011f71468e47888f51071460e4a09419125a2efc90a8bdf0e56) (ReplayFast.packedGroup 6 0x7360978001082e0734197c6d31c32072c0499158839b04bc00081cd065e1f4c2b981271c6a32f413683bf089a112429b82a0865f000409784171c72139c3be41cd82e2538c890412f8276155444a892d039a0174097832f00022f1c1e08edb01fa4c422aac13b0aaa073402e8085065e2a8424045dd9b0210022aac1cd00ba000419785910276225420a8561025e02144968bc707823b6c0ce80fd027e537473285550802162c6c04591882a1584271906e839b04bc09d8591112a17740e6467b912a17763858b2323fe44e42ee41cd8276164456c832f039a15cc7e88e9520e232c20e6c13b0b222b6433d813b0b2222549f3832f0e2219ec2b988090b2204bc03d871f177a2f1c55683c11a5a066c2c1813f028a12d4168930704ae2a2414887d903991c7e09d8e0f0b2116fe01d85bf108119ee19787110276164444a812f01d603dc38f9523177a2f1c5df8ce9078234b470e8e0d033a15fc2c18211076612a458b8b2b0aa613dc27990f70dae32042e5867b115a31aa38fc12f01ee03ac19787110ae604ec2c8889500d201bc7a683b3148e2c5c595892d177a2f1c5df8ce91a5a38742bf8583094612a42a984f109ee0b143a68e950f3e43dc3ec86ef0b5a172430247118d724b7c88745918b2204bc09d832f00021c3c38880850e3e1ce407e9269033e39e423b84b31d7615047148bc50f6344cc89a4739825e164438788de8e3f324409d4711943e139c8988e1f20511c3e09d870b16464a3c2bf8583227e15142598261201e177475d8bc5125a222c8d189288e1734d468885dd0d2f24b4899941e8bbb4e1c108900a8b2304bc09d85910bba03f4934819f0d0739e453d8ebb1e562f1433ec477125224b41d183a5114e13cc2298db68bbb0cbc4048a1329c615cc5028973269d164619780851f2d13fe273830fa9ba0c3a197c12f02760cbc02e81df010a16442ee889509fe03f476d8a7d1a6a3aec3e087cd1c3a2e345e2860d1d661ca483645dd82761644197805d010a077c09787d311be2f9407e8151261e3b6a2c8c32f025e593c09d432f825e04ec2c8832f112a1d9c33e89f90d0605240a185dd01ee337c1ec8e788bbb1d9c44a8c63148e47fc59e8b2116462c9470e8d111a021834495881f10ce1ca42ee4683833a34dc53e87c10f9a4af470e8ae48cfb225433e80eb02861c9a33ec8951e9a352c8ff432f8b220cbc097867d010a05745f281512b1e378c6a18d37094e48c233ec12f0cfa03f42c8832f02762f940a88f0714f23aec6fa8bc505fa587233ec00109ce0cbcb0f8a09064a4c8c92245918b2204ec44a812f09fe03f49f3812f01fa1d9c09d889500de01ec34b867d1ea63b043f48683028a270cb04467d912a353425a84a901fa1d9c689881f0f8207f43e6867d0d0a3a14377921f0336359c7008a7b09ea13cc52d469780f604ec09780fd0ece22541978d13103e1f043e692bd0e561ca4a7e8bbd178e2efc7958d2d1c3a2f7c2c18c27132212d463291c68a1b060c48e88170ae60f0c70d83191b3a113c4df850d277e281a2d2c91d03063d422c8c32f1ae113fe46f832f8fa604ba115c31906b104be000812f04560cbc29592e0865f08ac097805d010a000409d85651436202497091051cca4c2441585231b16054447b874d116e0cbc44a89290f362f1c5dd8bbf0df20f046fa8e1d17be1c7c5cb819922e64da4306868d01f21e8c2e8432f901220ac14a8c9726422a0a14ac82b2a2e325c3c18e4d200e07a402d9630845704bc02e8085000204ec11583e70a56283ca298e6509c6315444a8e2304de24547ab422b825e01740ef8085000204ec2b2822b112a0f3409885270b2108ae2b2805d03be0214271912b142a4b0c1e685170a4640142388d272b7a1c444b39323107a273450041d7882a158402e84e3256242a41ad85170a4636747208a6b06be20f410d82f9072a02cc0be840082c725dc653412f825e075c0b1870f027504be0eb812f000208ac121c053195d08ee3d48498845704bc0b181d700021ec440480530456136c66d92631382140c740805b047a4b8a115c13b00a6370421d8809065e50fc928853713823bdc7408505180a062454180df0456206a029c809099e08142b88e811e42014ca9e422b84761eec90241d7825e075c53b822b0a6232bc92889772c3e2824078932313b22802115c1d702ba02140b1813b0456090c58441d78276058c097800103ae22543b382950a6232bc92884cf040a13fc47b89f91ea601a43f18f9a89ff49445ce8817291e2d5c6d79228852b22543b38b8f293e370494792570b06133c1028571096a38048c191a31ea61f8c740826d052a4aaa0ebc12f0002139c0eb8377195d075e00084e70276058c09781d702a223dc1bb8dc112522f1c5dd83c11bea47e434b4377840a15c498d943714b2356c6f8805283af04bc00084e702c604ec40b81d708760ddca478daf286250b40bf8b571506378493c437789ce4944197c1d3065e3ba20ebcdc10e1608142b8931b14b1058e097813b0002058c0eb8ad906ee058c000812f03ae02140748a831cf205f429f8a131012545a1bbc001025e058c0eb8085142620242b98f652a2e1d3464b813f263639340ce81ed037e449a1acc40d06bd0c3e206836483af0c3c0eb92e51cb649e4541881b08d207548148e2a862b2024aec430f89b6)) (q (ReplayFast.packedGroup 6 0x12d470094190fd648521d6c91d081a14b46e08f511b3a05ec2018daf075a0d721f4c89514a107367428e29038a1392060c01f039a15240a6813b018215fc6a18b1d16460fa468c8d11125a27bca0f40c191be030400f81cd0a92053409d870f290615fc6a18b1d00de01ec68c85b51be5030606088de8b7f26147e340c1803e07342a4814d018202146a140c1803e07342a4814d0276000438794830afe350c2df8b1d00de01ec6d18d191be6030c06083e107b6393c15888f50fd612148f045bf8d724de20e6c1cd0643587cb0a80f1064a28246518c8921d21bdc4ba939913b20c822d3d615064a169a2d6c15d0db5169e8f88ff8839b04ec00f85a7010a0f940e694f48b4f073400f8a13000213fe2738160894320aca18918887d301ec7a68c4b01da0a9a1f2c14f033a34d475d8b23178a13ec496888b10fe0cbe41c82f9a866441a139c40d09ce23747dc800b24ba32246518ba3269d073609d801f00020734139808502ba41041e6888b06960fa4453832f01f20be422184b307ca160c11c8b1f08b2509217cc2f90a8e150c6b58e29157e44b4175942514f50fa66ef8929178e0f04696819d055e15fa1f2ca9b19e63cac590839f21da35142c142f789ba3ad41b3831905ee21021a5c87f111644d45da912f1bbd09ce09d801f039a0004115892d1252222c13984fb0dae44d41a586031e9a03b436d434ba47e4102139c13b039a000400f822b125a21fc445892909ce1f4c48e8bb51142229c19780e901f209cc03480971b5e05ec323834b06a60f9422882f90a8e150c2638e29250e160a1f2cca30816476c1c58537089e25dca4c84a0869705ec48e84e7057a112c22889e90d6a461417c853f218a281c2f986f513990be62bf8d43163e312c7958ac514e10af66518e1b07860e2ca934273839a04ec00f8001045624b4494888b10fe2ed4453832f01da03e407488a109ce1f4c15e83e507d209cc0bd83eb001e30a417c88e284e7000415e891d09ce09cc4f481d309fe1ad4323834a89ff112c8c28a07139a1ee437a85f30536119c7b143e98a7e0fa42bf8c29163e0b5ca124273857a24742738ca304e60d2e1a5800e87cb24a445188a7007a0c5c6318c29179a0b5c1cf8f2b15d22c7c5fc858313a21f2c22b894e869707441a5840b23b642ec14d434b86320d2c2df42738016191c13985ac865f0e8c5758f2b1d76340458f819f033615fc301832d855e207a17ec00109ce007c00781d1246a4adc15242739b3a0f94227827301cd0af648e84e721620d941b3831910820bdc96b817b09ce0d9418c90b1194629ac70d838b071a4b5c420422b977a2f1c7958ce91a5a160c2bf87bf0a8e150c263845308ae0e7c1d289d121a203b4454832c839b1f4c00f81cd010a05748208001081a04c448e820b061e4974651915701664d3c178822a8417247420684dd188e3d4428d8381030205ec6528220839b04ec00f82bd000223742068911039a082a15ec14f041601a4820819d0e9e1d6c75d87bf1d0a2f1427d961a8417000427f41cd9b5e05ec1c1934f025f0c6473540b589ce355c0bd8fb8803f02d4000812f085a135405a805d000204bc216832f03be00dc09d86bd112a082c49681cd177a2efc7958e1d17be1f4c15e87bf05fa06cc0348cbd22d64da43068e6d017a1c0c2e88b6f0b4e007c88142fd912a24b45de8bbf1c3a15545ef8bbb1bea2f1c5298f2b11ee04fc6e882fd002248545638a470cc60db422084af073e321417546639492291c1b68a5d07be1a2c2e58310841704ec000812f006e02d4216832f0d7a225402e81df02e224b45de8bbf1e5638745ef87d3024e082c3318e351b1601a465e956b0f7e45ac9b4860d017a1c0c00f85d08d7b04bc05a8001085a138c82542bd8a4e4caa0e6c001025e02d42169199065d02d609781cd20ca04ec05a8ad9057918de50486bd188d0b7e19292512c3e4c8c50480f11e5228044ec9226816b04ec0e6812f006e0af444a82df11ee24ac5e38bc51a5a340405a87c123fe07f431b40b5800204bc66c95bf016a32bc28f84cf27d632b45ba92130e6e48ea16fc13b057a2254000812f19b2105c71c9159024e0c5c1018d4d0946338472d82df06b90af60e682bc8b5b43cc61442bdac3e03c419292511a1d07360978037000204ec0e68895057a1b4c1979085082e24b45de8bc7177e3cac6968e1d17be495c2d6876d0982155415f857b190a15047148e0115862f6c39c807f28cd1ce617594468b5b0af409788090b5a1e7c74a8f5a8e3f23dc714900f14c22dbc2e4860d2c1200640458c630e23010c1f145ad800204bc15e813b039a0cbc44a8417125a2ef46748cd910121c7c3ec8bbf17be2f1c69692570e220afc70e803711ee4a3c8ff8e0116622dbc5f985c90c1a582400c85ad106a58ea38fc6d315da20a46e88e9504e251d2388c12f0e9a3d6a15ec13b039a225415e84c11a99155603990e6857b073409d8895025e00dc00091991c7224b45e38bc51a5a34043df82bc857f251425a8c44811700fc00c808a857b07f491c41cd825e2c4c09780370276073447b8929178e2f146968d01057a4a3c2c181fd0aa90af609d81cd025e00dc47b8929178e34b40008cd909ce44fc0939431057a49440e98ecf057e0a7215ed323024e4f4ca1682bd17ea3742385c42323ba06ca2aac2612429) (ReplayFast.packedGroup 6 0x67c9f084fb213a006c0a28a468183000435b910d221e190c66486471806199c085401f8c86300c33340018276000400f80c100ba098c132821905fa0d2c21684d48697225404294bf04110bf6060805d043204ec44a834a8433098c10c80c10002587c1928b7318fe32fc33b86f712ee27ecb09421982760994060805d003e077c17e8895043204ec17e8895018201741a5c01f04ca00dc04294ac85fb098c07880c116e6283c00084e321421ad421687ac84cb0304000841509aa098e17e80c100ba007c000813b069600dc216826302be099447b87d306b622543b68929177a2f1c5dd8bbf1e563a3c55e8a531bea38745ef91c90fb221a42e9855514360f342fd856d094631548e58999133614146b38969128a28047148e850fc60974a6d43cd9436225402e876d0aaa23dc132815f085a14fc2ac8cef1b8e315422883030b363bac03490e31cda12bc717435b81820d2c00f803704c6000413287d31625098e0608001069610b413186d312fa456404982b582da06ea131c0c100ba0f3409d8895069600dc00f800104ea2e34688892311da158c13187d305690cee63186d6856b0304000812706b625f2131c8f311de225402e876d04ea2e345a2855517162f7c5c98abd1d1e1fb42518c5506764c544cd8c8509e225142358e29090607c44b682b5046608dc00a826286b710b41ad8d9d0786069c1b243cd818200041a5842d09c60f3436986a9145a25f42fd91591f12024c18b8eea879b03041a58a1520190d2e17e80c100ba007c09d8085069605341048a7b14f23aec7958df5178a18e42408e4311ee222c43f85d3079a01443ec9362879b0bf409d801f01820174042834b041229e468c814d0c72120447b88691d762f14721800109c60f3450d8a7d19e637d453d8f2b0bfa1af439c85951b16428c1d28475226a38a422c91188e7321a402e853f19de27bc1f18451226a38a40f88479046d1af61e680c10002462c09d82fd0696007c02e808504123aec5e2814d0c72120472188f709c6286c53c8d191b4603a407c80ed0d7a165429190051a46269c3c18ff28d7b017429f858513de0f8c15088632a7117f63a685fd1a061a3a31cc8952971120624083cd8d7a0d2e09d82fd0182017400f8001082a0d2c8c580512b1203042b18a1b0002105427185988697158c20a805d010a077c3e99041079a247444a834b2252228428b8d8b0bbb367475844818182120217ec8df05fa00dc2ee801f0182000413287d32a01177600080c10e722e6c264855b29ba0bf421086390bb91ce600080c129ba0bf409484210ac645a473e902124410bf646f82fd0182000435e95008e1f562402e46bd8276007c060805d010a082475d8bc5029a1f4c4ed869685fb237c060805d010a007c000842102760bf40a7870f0d7a01440cb8a7b14fa2ab46798e1d17be1f1c39c8b9b08ea22dc3ad88950eda39b48b993690aaa47146f581cd0522545484a81c117b2482460f475b80020304264855b29ba108402e801f11ba25dc8bc95111b3d1ce600f80510276053c060805d010a065c3e38a7d17be387467980010ac6286c89483ef112a1db48b984a326d2472c89e899a8e1f1ad417e46bd8182000421082fd23161ad600f80c100ba02140ef90408be71bd4379879b29190d6609f94b885fb04ec17e889501820004a6e805d010a007c2108563161652e217ec0010182537427188dd06b224447b440c182760bf40608037003e00041f486d30be6105c56c90da8be704ec2f982fd112a24b45dd8df5178e34b45298bbd1e56030401b801f0002057c2a488f71b8e27bc43492570af612d47148acd169a1ad42e585cd06211ae6094897c8be7030435c8129000204ec17e8895003e546c2f946b981820bf401b801f07d204ea17ec0c116260bf409d801f018200dc3f688f70a92057c2ff8037003e1fb4000813b19b2139c61242fd8642030417e8b128d6b007c347868b0fde297431f42fd8276030401b801f0fda0bf4533815d04ea1396445887f1bbe2e4c4778d2d065d0bf606087d3024e000427380c119b2105c272801f03663eac0b6816728de430c17e4663824e17ca22ad55508a918e648f809f061d139606080370276139447b801f0c07152448445ff82ba377a2f9c6d312f91396060800129c649747a8891f013e0bc4a6e960a84eb1fb40ae881e8183007c13a85490276030444a8cfe84eb09d4060801f0be62f1c1e08d2d2826490407c80ed09c917ce09d8e0f01811746042935484eb09d446f45b589b6493a13ac13b0182225400f83ad04ea47bc49680f901da2f1c1e08d2d248213966b3806f22590eb644a80850eda5484154c4c107823a3c696819d046e0aa4a4442758276030400f8275075a007c0a7813b018222548f7892d177a2f1c5dd8bbf078234b46fa8bdf1c1a0674924857f0b0601ec2a184b51be6031406184e5106e23bc45685d30d1626cc8d285ff1d722642272c01f0276030444a892d178e34b4924857f0a86160c25a8e0117e62ef4674963b003e053c09d80c1112a49042c18b4d148212d447985cb201e24ac5e38bbb0782504c6fa819d0d163d3431c849884eb000409d80c1003e13942da857f0b0614fc2518275075b01448f74275923a10348ab811d075a09d22dac13b293e0302272c13b0182225400f8767293e49242bf85830a86)))) (q (q (q (ReplayFast.packedGroup 6 0x2b741bf401b814a006c20d80c11442158c18e961501e2164c98c8c89133e49ea060c0a500361f4c058c41b00021b3c66791d50955006e06080a500ba006c02881df0db602c42d3422b882a195c2cc855b13f502c63e9801b8182029402e81df0456020c82085a70182029402e81df0276006c1158083208202c43df881f0ac6285448e87e30fd61f2c5018b6f1d0a26c45e6912d14f63aec7958ce9178a4f84494892d1856229c1cf89d105b2253a058c0010182029402e81df0276006c115808320821adc5c98b8d0782344431c819d125224b409f8c4b11da30ac4508563142a304437987870b5e2ec4058862a845708ac052841509c6030402e81df208201a4833918c8457029411584e300ba077c40f8563142a247482787e30fb908ae09d8001014a1054271893900ba03045c68d11125223b42b18a15209e0bec10acd8b042a25dc6cf401b8182029402e81df000208ac04190410036207c48e8ba68037029402e822b0106149c20780c103be2e4c1e08e8f033e06740a081471be6006c11c84a30ac628542c9422b814a103c060805d03be138ca6e822b231a01a482040a58182000405280370d9e09cc13a8b931a5a51cc2c1841712fa128c49c915884e70c3c0528037018200043c987d314125854078832504e50c3e06080a5006e0c3c13a8b931a5a51cc22b45099fee38a222bc12708a70004367897c8643308c45f430f824e00043678793015647640da40a5818202940ae830f00a21b6c2c7430f814a04ec060845304ea2e4c1e0830f0bfa0c82187c0a5018205742299041010601a42d680e9081a497453583810a364834110850929c60c3c1a6c34d0805114e052815d0182114ca3984bd01062c845918b2519e634d45d24453814a000448e84530fc62fac00f94d888a704ec06080a502ba000440f8ddf28322e4c42f8d2d05f22ebc5dc889f106a23f2115c0010d6e2374488934f061e17845818900814b030400080a50456014436d87d32c3e585407883250f821f346448ca316e21c74875422b84560c82139cc8922ba328c501939921d22062115c273018202940a787ed0276000411586b50e421efc40f83f19252199c8218bba845709cc06080a5029e1fb409d8001045613ec3df83f1163a2c8c5928da31bea34d468085ef0336067440f80f92a66199c020868905720acc24c854325010fc609d80c1014a09cc3df822b09f6053c2c1857f0a8e150c263845708a63334076875b07e22d623adc13b04e603042c1857f0a8e150c263845308ae02943f687bf045613ec0a7800101f203b41f88a7b156a2e240ce881f2a66199c020868905664a0424c43f19e5633a41cf83f113a109ce06080a504e6237c39cc14f0fda04ec00087211252377c5dd8df50d1e1efc3334721829e1fb409d80010e422c745918b251bea34d46888d01033606749f087bf103e004c03686d70cce318c06286888e4304ec47780010fda053c39c857f29a21b4c2a18e0108d6403c4f38bed27c201e403687208e73151c2528a1d15462c743df87cb1b462dc40fd82b88e4350646318bc717760f046fa819b0f7e031437dc6670d111b4e50e857f29a248da333c7210df62dc2052c0a50b1f1f4c2d3453b80021adc3c984e71ec2094cb2f85df0bc63f22052c91d00020294203d163150502960008793080e241c0528cc8880f000435b94fb0b1d0d6e00086b7015e33244838f6085fb000436592cc84c751cc5918d3506b5086625189e48183030400086cb0f1a517a060c2630da6098c02e81df02760f9c10c88ed01820bf41e6c9291bbe2f1c3f483c10bde382c31c91b286b734441ad433d8a762402131c21900020bf413186cf1ae232242d893af0fa6101a131c13b05fa086447680c10002199c1318d71079a0cf44948bc71a5a160ca68857f094a13cc51c42fda9c6086617e82190da7106c132421982760bf41f387d305fa04ec060805d03be086450a91050d6a207c3f18ec90ede1af650a9453259e39ba35acb93171a0f04688892f09010bf610c82fd04c6101e333817100021b3c0ae8aed080e1aa60348fff271a5802333c15d027603046b885fd14f634d475d8ce916462e345e287bf103e13ec494892d0fd21f2c4798b6f170631ac42289d08bfb05742f78e0b0c72359c6318a470bfa2fbc3df92150fd2377ca0c881f11de1b5c5c489b910923cac6e6463980ee03e40cf45fd98c6291c90a87e91bbe506440f86d717122114a8942fd84c60bf22cdc5ef0336052ca9942fd80021e4c10c80c102760bf46b88573079a10fc19e83692566386c5418177021613de00781d110964dfa19ec4f7125e29ec69a8ebb1e562c8c5e2833c89ef2f3c2408bbd178e3cac6748d2d073e53442c1857f05ba129451c84f713a21f2c4a74481a7c213ec84e433d873e160c19e892c879b1e4c05784e71aa650c49918e2a87731bec0008b7716fa1dcc37687e085fb000436780ab024e05c40da4219827608641f3840f04ca1f4c17e435b810613ec86f93e11c16067c1088c6a85fb103c2b0805d2152149c25184e31cde020c7d342658002125a10cc219027e05f40bb8171001e099417e834b8106067467c947285fb0004206934f12024382132c2630771086610c82638fa635c210cc13b018200041dc90ad2242057425e808328e62c845918cf31a6a344411c8e0b033a) (ReplayFast.packedGroup 6 0x41bb961f01e22dcc10e87ed02761f34238801b02be23dc347868d08aa2bcc57b8cf315764d9c19c4455818200dc00d8001003e0ddcb0f80f116e608740af87ed027623dc346868f042601740ef87cd08e20ee4434833915362a647958da3093e30ac22a8b6f000600140f9935a893f0dbc1ef8333073d115609d92eb18550ce68e19075201e38045b78bed03e618ec22a428b88e204ec00d83b9018200dc000801f06ee587c0788b73043a057c47b805d00e201f419c828b16be294c1ef836f06da164a146c2130f9a11c409d801b0772030401b8001003e0ddcb0f80f116e608740af87ed00ba23dc4938bc712be2af40f98afb0566153414691548517030401b801b0002007c1bb961f01e22dcc10e815f0fda04ec47b868d0d1e0174238807d00e2084c3e681df111a127c19f959715e62bdc7428cf3157607cc145449f88e204ec446801b0772030401b8001003e0ddcb0f80f116e608740af88f700ba01f419c83df06de0db42eb4471803e0ddc5b980f1018210b44f0912887730ddc46f421d942a08721bbc7d3042704ec00d80c1006e23dc00f80010206125c2168929178e127c74787e3003e030401b801b020615940008497024e1b3c50a86bd0142362c2c48dd112ee45ec2d98a0118061ed433a40c1803e04ec50a801b01822dcc1098377087233121bbc01f16e603c450a84e313c2165210ed3231dae0d6c45d421391be030609d801b003e01740ef80c10fa6084c0a6832511da23dc10e8b2901062234a5c43259252377c5e387e70fd60f047d995e2843b000435b87d3043a300c321880b0d56178c5418906843b000435b801f09c6006c060805d03be1f4c109814d142a560c639806912022a0c69b86470fc6241c3554213803e285400d800102761c0421c84e3258611c42918787201103063e980c10276007c02e801b04260874a2242138262007c293801b029a01740ef800109c60c3c2109129180633bc1778c1b211e34da060c7d3003e159450a852728a604c42668c38803f007c589801b0276007c01b88f70182057410982df8fda377a109c0c102ba04ec00d801f006e084c16f87d32c3e0c94991925106ee51cc5918b251a22340489990df27c2207c3e687c114822f721bbc00101e20d6c504801b0c6e27da1adca0918062674a0242dfa95e084e060815d0276006c00f803711ee0b7c48485450a8224a46ef8bc70fd234b46e2929e818304ec00d801f006e23dc301801f031e0004367801b0b4e04ea00fc01b0002007c060821312f6088e2a487ed02ba09d48208aa31726088c55e8fee8427030400f801b042615246a78ed08427000400d80c1003e04ec1ad8213141203c446f843b06ee237c1ad87ed003604ec47b89291bbe0ee45e383c1125d0dde3c984e71dea53dc6918f8d00120caa1adc0010d96284c81742138276006c0608549003e23dc0a887392906350c127801301860dda060c01b003e054406082130b5205741ad921f01fa15047838d3516462e343e68583103e1f04130871086b70d6c16f45a986b60c94928961f2646585450480c10426006c00f80010f260b7c07e8f071a6a2c8c2c184a31186348c54e897912e61bdc501884104fa22e43dd435b8182084c09d801b003e054447b800112522f1c1e08d2d1e0e17f40ce858301d203f43c98069094650c49f5825304aa4c8c13782070406576437b8189258a19243dd421386b61f4c504961f064a4c8c9288af10dee25d450089bf07ae084c227435b91be0d6c0ae801b003e05442d48f07054e34d42a08b23171a160c3df881f04c21f2c388c7e90ddd16a609d801b003e16a4035807702a223dc00084ab0186031412785410e222f1c5dd8a531a5a37d41ef85830d161a34130872910d64a8a388c01b1ca604ea127c24f0afd16a60ae923c8b1f390c29dca350d1512ae0ae8df3022201ac539927d1a6d0d6e000879306b61f4c504961f064a4c8c9288af10dee25d48ae8a0086ef00042bf8d43163a54cc68c871086b704c40fa8dc123ed07d62698376803f006c000813b003e15240a694f503ea487c21d835b296612ac50480f123e2585c7388f2924ca27f46578ba0895705342a48d3f2906350c5bf8b1d01f201ac6d18a4715f648521adc1f50276006c00f814d0a9234fca418d4316fe2c8c07480f91a220d6c423806d148d115e028948286b7007c00080af0a760d6a0fac0010d6e115c9a7880b102217847f0401f80021adc855801f17ca006c255858f02ba12f4041947303ea2c845918b2519e634d46808237208e067440f80470e5a2a4c100458f97ca12ac00086b70b1e4c0c00086b70b1e205c5f2813b0b52244447186451f9e5632255c81708af00049a785e1122e3f74a55401f902e1dcc000845702762f9435b801b269e10ec00f89110b62215c96889010fa6416200fc0010d6e115c40b8773269e12ac00d8beb003e3cd47e78b570b6624049a08d8c803f000400f47738002178448b8bea8edf02b465d475b83da4672390c1290d6b000436780ad06690286132842d00021b3c0508aec8b4f3f9421b8001015a1b3c3c984e719aa396c8ac939e8b27318c615458f800205fc04c85e319922fa446b44ab8002006c3c980af09ce53dc66a83651f1a409222bc00101362e4218ec15d23790c3e271908884e725cc53f401b80360306000897a814b)) (q (ReplayFast.packedGroup 6 0x2e347188b93078205742eb8421029e16b47518ed11c16004c6f980c50d1a23dca6e8e7d18aa2ffa24fc09500022e9c02e849f0baf207c1bc8b92893f0004057805f00361d349c2866d0c4d0de609d8059003634b446f838725262e34688837908af13ec43e888910710e1e924854d03b350cc700409580b204ec00d8095112e076447b81511c863d2c5e38083093d076609d80950036225c22b85732a42020c00d84c30276225c1e08adb1a5a06741a3813f06060e1c1e1409580b204ec04a81d911ee16a69dd80590b1212642b281510002382c783902d00b21fa43f1842124e2149c96791688b2713045934589827614ee47b85fe8933006c260805906ee04ea1bec28d1bee207a0ecc40d000215cc9a7831908061aec1d88f86812b016409d809511ee030e0ec80c319c9076609d805911ee164c672801b02760764444887d00b2054447b80010782294c783819d205a0314a99804307be2d74455957d06f9030e09d88f700ba006c0008d2d24ae05441e08a531e0e030c0ce41d980b2054409d88f700ba006c00089f91c862f1c5dd83c114a634b46fa8f0724ae004c06185930d1e1ea4062953300860f7c5ae88ab06fa460424c40c380260114a99808f0186297c1ef8ac91b7d025600080af081a4d3c18c83651eba133c7b7405f80b204ec00d80010b8e0764316805f0b121b3c29d87ed0b523acc5c68e310d0e1a2447b813f082206dc7ff809501ca3f34735856f10f20ca22d4c059003604ec44b805d097e3a442c7c0010d9e3aa229dc589003604ec02f889703b218b42e380590a76163c47b892b178e34b4a3985a7884e09922c7c5890822099229dc0010d9e006c09d889700b202aca1e81b511ee04fc29d892a8b13006c09d805f112e076431685c700b203042c788df11964d3c43a88790b4e15842c48cc08b1f04ec02f801b112e076431685c700b200045d3814f0d1237d45dd892c8b131bd43d787b70f6a281c43a9298818323dc0a8858e80bf076400080c10d9e02b4211874100be037c00782f12c4e4d3a060c0c103b218b42e38059027616a49a7887510f21624465934f11be01642068f6d0b4f006c09d8a310b4d16a60ec862d0b8e01640008ba7029e40ec13a40c1800202bc06086cf0669030602e81d90c5a171c02c801b0276164c06088df11964d3c518887510f2169e2b991ad198103060ec862d0b8e016400d8001174e053c3448b5f1bea0f045c38ed1033a066c536801311be48545328a73011e00140604593827601642c4c8f702a21b54345454d896a160a0ecc1d90a9a16242c988df1196006c261815d003604ec44b805929ae50645e387d30fda34b42c190868b27162400d813b03b2225c02c8083269e2374a6b94b910f22f1c09f8151255e3f6a2c4c01b08aa07622a6c01b0276076444b805900021b3c46f94d7178e2f147478adb1a021efc22b815d0106130c11c87d31d660d2438387e91bb912aea6b8bc7093f34b4526805c88e3006c51d813a88af006c22acfc100b90e1ea39840e83b300040ec934f0bd256349a78879000207642e3805902760e1c0568741077204fc0b288f70fda1b543474387a69e21e400088df03b20e1cafc8454870f000402c813b015e3d741dd84a3070e498a0ecc0590276006c00086cf0c2e18440ec815d11be4d3c43a88790bd20eec22a800f05e200ec1b08463081a108427688f7044628c42b88ead1bbd115602c813b017a0ee447b815112522f1c1e08f07033a1f4c00984aa877310341c18eb50671076600086110c2e1b3c02c813b00ba4d3c43c85e91eba0eec2519263070e003c178803b06c207440ec823d081a115c991818924010e1e02e838706720dde47b89e486731034a98428d91ee054434741e7899e370202cc13b0036000401b86b700b2225c0f380e9023a178c19c809906ee0a34476862912561d345e38f5307821f8c0cd813f1bad0a3600085e305190dde00086b70cd10ce60f380e9003604ec02c889725b200da146c03700021adc00d86ab0d5e1f8c4058811027e37b437b8ea517d1079ea5d801b0276016444b803700020a34321833903ce2ff40418377102e0d64a58437780b2006c00081e7006e1d3409d8897174e50620f3c28d0672191c3218645003604ec02c8897006e000435b83770c4601a4085815d2972506409f81e686ef000435b85af0b6616c437b800f108220444bf86b300b61d2a19cc0011f45016600086b700b203a408e809b0bc60a2c10e831f97ee244210ec0010bc6026c01b86b700362fac35787e3102e202c40881811fae1bdc69a93b917d10166a5d800100b20a34323821d003d0a3600086b7022252aa145c0010d6e3cea033c73d001e210418f806680b300049a785e10d6e03c47ef8058843b24047d1821380021adc00d8beb292a20443cc41119016204453a86f681e3000435b86450c8e240464140c18026044200fc0010d6e4db200dc00112f60304000801f06ee587c0788b73043a017410996150d9e077c00d84a31cde268c4cf84f124f61f0462c884118fa217414680691ffe0ce405e90e516bd006e23883b9018200dc00d8001003e0ddcb0f80f116e608740af87ed00ba084cb0a813b11ee077c62c884126662174601879f051a0a2c19c8b5916be3cac7478abd14a6127c8e1907526ce394219cc213003e01740ef80c1006e) (ReplayFast.packedGroup 6 0x29c03389010c3a4162033c0590076000435b8059003616bc2d985b10c26444c3cc8b571c261ab4033403b80021adc33a86450c8e00ea053c0ed00021adc00980f10252029c4808b5720b21a745f0412980021adc6398cd50c5618a40078b570b5e177c136911307221bda076c059000203b4322864701e204a4480803a825300042d785b10c26444c2fb8bea8077000435b801b213e18943cc85e10bc61c4c420800f10ae00ea076c0010d6e443a02cc05d000202bc07686cf1fca04a402c80e9024645640d0820303d62ff4407911f24020b4c12b92630a7e32b42bf81bf155d07ae1018001015e396c76184db274a07aa02cc05901da000436780af273e06d409f80010b6604ec01b88f70d9e19d4316892917764a443124129800203b43678fe5015e049c576939f0b66074401d835719aa32b4163833481db016409d801b025203a410c80ed003e004c0948219026604ec02c805d0876000405790b7102e1dcc00086b71e6a2d5c113c03125a1086600080af1506080c76f925126422ff476182930532089c9cd412980b204ec009801b0252086407e80ed81da3c1c69a8ebb171a2f1440f87e92b01086602c813b025223dc02e8013087608641148dc90669086609d821900b908a600080af1aa6494418d805900ba006c09d93eb1cb60d9412a92c50a3e0cac0ea8a3126462802076c13b00ba006c0768f071baa34d44c78e1481db04ec47b805d003603b44c789e481db004c07680f900361d743a88151027623dc02e800113f2390ca998bc7177601146968df523fe1a3c3f28b6e8393205c00086b70d3a19d410e8fcf16cd04a640b801f0002017e34e80010d6e2da4358405986f2004c09d805d000202bc00d805f00b203a40948471039212a425a83a9103e1f043f487cd22ca3a14700822910fa2224520846b06e64fb449442298fd204ec1148b231a6a344490b819a8753072400d898f07510726000837900b203a402f801300ba160c0e48e1687530004057837900b204a423880e900be017440e801b0eba1d4409d95790f822dbc1148b231a2224aca9586d6845304ec00d80010b0615fc25484b5147213d4279822908d624ac7ab8ec1177a05140a58aad093108a6009813b00364fb4a9541298ae60004541820302fa301a02cc37900be004c09d801b000201641148889025203f4238881f0f821fa43e68e8508d624a45de8bc71e560f041d4447180260de407e805f00ba006c0008b8917262ab41e08d2d033e166c2c1857f002a12a425a8471147104a62b98129066b000419a43798002105c24b42298036016402f801300ba00043a6898f025203f4934858303932c7c5918f2b1a6a072202cc05f0276004c02e801b000201644958bbd178e2ab41e08d2d0bde08a47a987e30fd21f941bc80fd0b0615fc0cd819f095212d451c814b09ea126664f82908453017c009813b00ba006c02c892b178e0f042f78d2d177a2ab43a6812901fa160c2bf819b033e12a425a8a39029608a4238c4f505210ea60e4819e80b3017c09d8013003601643f187e90fca1a141bc80fd03363aec5e2952b0f9a11ac74243798ae6000405781f706460cd62de8bfc8647354c71541f7a4c609bc9f8829c80b307dc00d875d0ea21d3402f813b11e623bc0098001025203f402c952b177a2f1c9f38f2b07820726643859a825300040578d53025205dc0be84f68253480c9739322812b0b04761405f80021adc00f910e80b32904abb40138036016400980e9025204c402f80950b5a3b4402e80999a6a12fc70a40958276006c02c801301d204a402f88971baa4b6400d805f00ba12fc09d88972802006c02f813b002604a444b80e900b202543428726812b04ec476801b0026017c44b8573023a05f40008099012a210c0e483a91ebe01940fb801b00021d34313866f1ddd07261e18e1b06463dca04ac13b0036017c44b8c0902760164235805f002604c400d84712af1017e009812901d2016404a805d0b5a017a04ac013023a00f4094813101d2016400d805f0fda16b40a786db1da21d443ae8a791a6a368c59192490f82459456882b90b06150c62d405f8276004c09480e900b2400c08e800101360c5c206817d1d6a1034202925f0801004e02c813b0036004c476809500ba077c0e4805f012a017402c83350fda162219ac095002604ec02f805d11da16a42d341c9912e341404a805d0036130c09d889703be004c47680590b4e020c34c892b1e961fa43f28bc7177e05140a58e8f17be08dc11c89990912072204ac13b0036004c47680c50d6a004c476813b00360254062c897018712fca0040958276004c4768059012a1fb41bc8ce4812b004c02c813b00be23b424c80c280bf538c009c059012a1fb409d801b00be01740ef849f00be004c21380010d9e02b40de405f80b202543f6801300be04ec00d80c502ba13045518549066a127e44b9418866b104400086cf015a1d040b391bf0c49031604a80590276006c0628897097e3a44009858e818b004c00086cf01560cd204ac0130b4e025400980590276006c0628897093e23dc704449f80260004367841102e215cc0db8e1b07063ffa062c0010d9e421204ac00100261b3c02f80ab214e4e7a009c0590276006c0008095174e053c00988971d4a01741bc95208027000404a8ba7093e04ec00d805904ea))) (q (q (ReplayFast.packedGroup 6 0xdc09d88f70c05010602c801f006e1fb400080ad082e010403380f90246456448f83172c1e45e207cc001003e1b3c20b8059008202b40da8167237e04fc01b87ed04ea2e3471886750c5a426c3444067a752006a020c01f082e00042c3401f80b2004c09d801b00ce053400f87ed11ee08a402e85490222487c0208a6d103e1d7419887a70f46508c01dce330d19007e03380590276006c00f803b00a23f5c69a8ebb171a2f1453695808077000435b80f9043a191c0788901030a00ec31241858002191c48080f10b62184c488821281f3057402c8013000204ec19288ed0506016400980f900c7000435b813b00c62fac35885df0bc6061433a80db0b5e16c437b88e311621eea00fc05900ce0534009805d003e152490f828b043b07240748a831b9e0872145c13b003634fc5918b251a22340453687bf0f9641b20e4c06311b21dcc793406780b2019c0e487ed0451072602c801b00ce072402887d32b0e13042c193a916461fac3f38d350f9a564c74241c9923a00040e482838c8e03c448082130c2600ee01d85e31505072648e800129b2018c07cc0e9043a2a0a033c01300b2006c02e8067029e03e40288ed1243e1b6c69a85470a861d443ae8b230f82160c5b791fc81f3016402e806702221fb400d804114da207c3ae83310f3e2364644874d00b2072440c80f90ded07263a68001015e006c0e485b10cda316442085e52709072600088d918b221042f2862681f300042d781d50e3627744eb89611946280a020c059029e1fb402e813b0026006c0008b93171a0f0455e8e311a2217bc0cd819d2a5603e4a9980450082568434786890566150c36b9015155209a2088c7ed0276006c0e48a6d103e48543df875d070e3a145918d110221072609d801b17262e346968d1102534904088d52b1fed019e02e801300b2006c0338051022204fc3af921f1a6a151c2a18b23171a160c53684b5245d044648e801f00021adc05786b1101620449d340eda74a1bda033c01f00022474a6c840700c7000435b811080b3016400d806301da130401b813b06ee019a076c42d04c9019e1bc806380b2018c03381c900c6205c3b987d32a89019e00980630276016400d812900ce000435b866b221d019e031805901da019c0e4c2290fd21f943e6837c80cf004c03180fd0392000403340ed8026018c09d8059003603b4094c2290fd21f943e983e7098249a42c1807700d62c8c69a87cd0bde317a08dc6f505063c42033c64701e2240403340a780021adc3228dab0d61018e09d801300b2006c00080a701d22a0c01e8063023608a447b81511e0e37543f487e514f23aec43e88891a322f148998c6b1cbe2c3c5a78357159618fcaf5833b1765046e000809b0d6e178c0bf812880c700040538a830136046c02c801b062e05f414582290fc615cc16382d300c6083c1c883a90f3219c4a4a43a980022f5464143918ae620fc48989871ebe22f450342c78136179c1d4428b82fa000404d86b70bc604a614594971bad029e02c80a7058e04a21bec13b0026006c742906d1d7a411a163c13b11ee0f340a882290fca1fa4009800118b223644948841178e21741e08a530c7217bc7058a4718c62cf45a88acf0bb60d5c8bf95eb072108a609d801302ba08a400d41298276004c053805902ba006c09487e304533acca0c8ddf172621f444488ef06f904a600d80590ae60f7c09482c704522364644884103d625fc4c08799195e3b62114c3df025204ec0098059014e15cc16388e310ae08a420a910506ce31542c592ce845304ec009822900350b1e00d813b107e244c62c82c711621cec4c38a031b3a124c518841506c90f7e09d80a700d20f7c47b8151033a3aec5e2952887bf029c000890102ee04ec00d801300b215cc13680bd00d2057416887e30c3650647518ddf01f221f4444814b11de13aa1bec3c118d618e42f78e0b18c508664598674825301640538001043204a41be866d0c510f3609d801302ba0f321bec151027623dc009815d0b8e0df41ab87e512522f1c1e08a530c7217bc7058c6322fe2b3c41b836f072327bc19dd4b507bd04a600082190b6216cc2d780a70ae6322499181290c52198419d86f70752003c0bb826d07223c448dd884087530c5c0be8e62872305dc136838f01cd0cee09d801b0026016413887bb137a271c420831922221054114c4c1045104a600082190b6604a210cc0010432189a19ac33b125108662e3813b0026029c02c815d0002086447b837d0fc61fa43f283570c5a0cd42f28929178e0f0431c85ef1c16291c8bf92151142550a1abc151027623dc009801b01821a2c43e888916be37d41e08bbb0c7217bc705913309d50cd609d88f7002624a45e383c10c72411c2f78e0b148e3a1490a86f90dee0c6e13889bd0f750b5618b83190be9086600085730252086440a87470bca1d14163884111b2215c16982d507e60ffc1b042d5902a1bd42b9801b027617545038a31050e2732163c9131162281a10cc009043104a62b98001025220543a385e7001e05dc13682d48253029c02c8129043204ec0098001062e17a442088d910ae0d846148415094608a669885fc8433029c09d801b00b204a42b980130bea20ec48c887511c60f9c0f587e3275107ae50389d3140904a62b9883f122622d42fa831702fa102a053c0010d6e) (ReplayFast.packedGroup 6 0x1dc02c89b113a243dc4a282eb01422afc43e8d21016325ac4cc40598c86004c3fc801f0f76016413f409b80be004c0008c410ff2018c08e809b2976529a02fc013100a04ba02cc91d003e006c2b48280808f04ec01b801f0036004c0008a4500b21d343c78c4109821e7c03180e90b062c845918cf31f3e2f7c69a805f112e3a34b008195133208dc1a381c5090e011c3998e3a80bf01640098a4500023104031864300be047401b86cb02761dcc887843b014e2d5c6f68226814f004c0008c410c861b2c3588dd71222184c30c88571b19028603b806b05d62afc1d983751619017e0098a4500021b2c05340598026092200fc001002624ec050800100261b2c02c91b5003e02c4411817d01f9016600d8059097e017c09380a101d203c2058c01300021b2c40488288143004c000893b0002017c54185e3025a049c07480590026006c050878f18823dfc09f8b570302492c7d640a180be000454185e300261b2c4f580130002017c54185e329fe1b2c335960c80bf004c000950300be004c00086cb0276028440087fb141a1bdc2d7821911c620ec9a540a18026028406f805f00021b2c40087fb0dee16bc10c86750caa308c0718ccf077a0a82050c0b101be053c02c813b0036225ca5c806901060282058c0b100bd037e0c2805f8026000449d80df003604ec02c88970026000402f88f702621524097830d0f1d04c602f80df00b2004c00086cb0276007c4148c410f0209c472682a108d20aac0f48009156206248ad849680bf006c02c84bf0276037c44b80130002017c097874d0f1e31043c0879f026227545268b21164633cc5ef8d11188626647ec905d124a250c2358c3b151208cc11b81c9802a073a098c013025e016409d801b112e053c74694b8825f004c00086cb1051037e00980010d9620a4031c00100261b2c62086430d3a19d430986aa80bf03f400f40598026000449d80590002018c02f812702622a0c04d82290002004c36587f90ffe178c62085af0c45017e031805900be006c09d80df0a9252245918d111ca6061206fc06300b2004c33181850452004c03180010d96103440087fb18821bdc10985af120219d41c180df269e2464097418580262012031c05f00b2004c00086cb00c603a40938a83013606142f1831f17d5061600d84c101e3053c9fe406380b2017c00d813b030a1524a448b231a22394c00980010ee64d3c078805f006e000434e80630391061602c80130cc6061410e82298276006c2608583164634d468886391c1617bca958334843b004c000821d01e3190c62080f0843b000434e94d8830b0614114821c8507328c6448a051406271c4e588411302113a114c013050600043c0822918810a0e000801318821b2c963890084531034009866300be0164114828b0506237464482ab030e002495981e9076a0a92155c00b03d23272145c40d05de14b495c82a48507538c7a84229881a328c1ce9056843b004c331818500be053c02c801b0982084c0348d328427000400986cb11964d3c48c83190772320a0c2c001269e178448d8bea80bf017c091c001002624ea02fc12300be01640bec13b11ee04ec00d84c113c9048e02c8013101203f600d84c10002004c36588290e9a310413880ed150605f42b982d081f333cc0df823281db09c472682a1037e11a42c184051642581480340b18026202202fc01300021b2c1248a451882190c02f8a83014f178c0bf8dd680bf000400982491882190c522805e8143007c00080130f1e1b2c41488010ff61bdca9f81d525da2fa2033c8010ff603b202cc001015e004c3c786cb10524bd4315873f0b5e461a00fc00100261e3c17e40138276007c00d88970026019c3f6805902ba5062033c0130276007c00d8897006e0164261806701060574155941880cf006c09d8d29003d004e09d8013003e006c44b805902ba130c05087d3014e00dc03383e711ee1a6449587e90fca2f1c5df8adb17be266c4cc87cd16de132c5ec883305ba4e5c4b84067814e00dc050801f00360164261815d0276225c03387e528e62c845918bdf1a2226649f0892b294a1f34a5040a78276004c00f8059003602843e984c301fa020c7ac92691bca0f9a050c01f00360164261815d0276004c44b80a7016223dc34c892b0fd21f945e38bbf1d1e294c6968bdf13362664382947306fa0cc47428a691a4202847ec905d15222a1409f8dd118ce004424181cf2b9902c600f805902ba000407c86cf02e22bb435480b0822306fcb0040f9814e016409d801f0036225c041811106b203e2088c2290fca1fa400f801b0986057409d8013164e3d245f38c430e0a0cc2053c01f00360164261815d0276004c44b80370106029c0888bc707823a3c56d8639208e08e43a18a891c8d044602c8037014e044409d801f0036225c00093e10a4224aa088c01b0276007c261815d112e04443d08b27178e2f9c9f091331256310c4cc87052941044600f801b0986057409d86991d4a0f6455140a7803e016401b80830276004c0c180f9087e029a07cc01f00360164261815d0276225c2b094d728322f1c3f18e8f1a920b4a053c18300021adc00f80130ae6205c887910d123a0f0c70d80a71786191c2f091a90729016600d8455003d010629f9558803f016409d801f006e1fb402088f701f201740ef8dde81f3)) (q (ReplayFast.packedGroup 6 0xe941bf82eb0c62168c32f40e7800213c407b8daf04f2039c32786f30f5e1ed4a1685390a2503de0008069020202cc02880df1cf2004453d853d08ee3cac6b59305074903ae40d8dae81c7128c93180df810a385a053c38f001d019e1c6838b10822cfc96b4051800202147f14013802601442ec8319011a0f9c2068067014d0236177808c814f08841af851d188e2b64931406780a2176418c88db002610341da83b1263e0d7c44a80a71912019a046c2f305e23644644928880a3004c0288001081a0234acc82f3244231541af8d9d07f2037a046c561081a24140469091080636446ce82f101bf2e6c110408d800210341c1838507020ed47be83b1001e238462a8d9d10a60d9c7bd844e80a30004009840d00a223b4acc892905e62f1c5df83c11d1e34b470e8bdf01be08841c083f906be0d8498f84a324c601a444a95890eda45cc07780fb01fe0afc04640df8002103459f8c5706be01a46ce89031b8101460008013081a014406f80e325120bbc26e82211b0a0d9c1af838311c20c5c52a8bb681c710346c882f104420fdc98f40df8002004c028840d112a019c17782211b0a0e0c4708853014e0d9c1af8473062e2952053c00108a222544968bbf1c3a2f1c74783c10946136c04295890eda45cc07780fb01fe023611c8e071495019e009840d251204fc6c882f104420e041fb844f1f2a52e2028c001076a01443ed852c80a300042068405080636743ed8dc0806f376470d40139ada00043e78012803f28a46dc40138026234468a8a171ce5006e000876d0b42321471f8412802700043e7800128ba0c6449889370026103405c902900363c0c75787db0549006ea2e8319081a10147b78eab05e20d7c2498a0480271034009840528ba24c4a3f83190762100a009c2ef28fe5172000c12300363f04000801301c603ac09d801f00a234fc58e8da3011a2c8c6888df51a3200dc47b815f003615241278001014e02b400986cb01ee2f244f7836d2a4a1f6443e8a4100ce18a42e385ed1d0a1fc4348408d803e014401b825d0fde508a033c001014e02b4028813b003e03ac2a4803711ee03dc5e480671a7e2c8c688801b2a4a21f458e8d1902be27bc41c8a4914821f64127836d10d2037c1f18b2119e6004c3a68c4121c61e7c0218e85062207cc04640678002004c365878f00ce20a207bc0a70e4103ae05380130e420994404801f000202b4028813b003600dc47b86cb01be20a43a6878f18821dd43cf8583163e2c845918aad1e5633a46798d11124a21f407b80e922b2068401e80eb0382477a07bc013006e0004365813b036a37440b585b304321894471883b0be903ae119875b0521037e00080a7015a004c365801b094613043c78253105207b43f192bb00a200dc7f78da51a7d029e053801f006e01440a8813b003623dc2c18de3163a2c8c6fa8d351a223c1c721952509f603dc075887d15aa31ac146868b169e08ea053c01301be202400086cb00361304053405180260004028893a81fb0c0c205409b88d65432028c0511f82006a028c01b00a200dc00080130d9602b420b809b01fa246464485b10c56427c312878f0bea0194260816d06c2160c78b81b681fb026c02884170036000400986cb01fa03a48ac816d062e473473584c106d247a207ec05108a5026e028800100261b2c35c4051806e007c00d813b01363b4475d8bc5023a225c493811d01fa006c09d8897006e007c04d8ed114fa3e7c06f805d0986020c1a482dd26923aec5e294a500a24b240a78f2f14f2368c009810f0ac6286c00086cb11da23cc2358cb1162a310441787e3229611fca7c854f03de096c159411d821e41c404d80df082a03f40878563006e007c0098cb1023a04cc09390bd1f09049e00080130d96026c06f8a1b188220bc8ba831926950476009809b01be286c000810f0ac632c48ba80370d9608641908674821f026c06f856300ba007c0288037029e006c09d80fd1da229ec53c8ebb1e56368c5e287c707461f6449484fb29ae54ac1b488ed11e6105423592b31c3620e4742818715c607cc3f880bd0566096c1bf40fd8276006c04d80df00ba007c02880fd1eb2538ca7040fd8136037c09d801b00ba007c02888ed29c203c644b92d881bf007c01b800100263b4453d8d351d7633a45918bc501be038e506950281bf006c09d8037003e1f1c1c3857f09f649045f98543137243dc2358ee71071026e00980010136286c86e409b806e037c114801b01be130409d801f006e160c5918d351a22382c27d80e32a4a24ac43e809a81c704ec01b801f01be098c2b988ed11e6537c09d80370036007c06f84c10b062c8c68884fb1a6a04fc6c8819b002203ac087952c81bf004c40480010d96029e3c7882881433ffc15a409b98d6084485740639e560e8201bc0370245017e43e84ea80b33cac67483a313a22514540404784b60964aa840378026201400d8059097e011c01b801f00260004097874d0f1e3104746879f28e658045908b23038a07046798d351caa05044cb4059808e00dc00f8013000204ec02f8c410ff2018c04d813300b210ec99480a680b304ec01b801b003e0004009805f0f1e130404d8583163e3cac023805118821b2c3fc882d141a0e8c1b483a519d21f6429c8773164634d45908bdf00c6190c3cf874d123a1ac409f80d3032a) (ReplayFast.packedGroup 6 0x96e0098251038e00dc12d425d9fa61bda12dc00101fe3c1c69a8b230af2128c511825b12a6255c4aa902911fe494475b8a0484b7288c7624251838e00dc5118013199609741508531195e134412887911042096c29f829484b7071c01b825d054232bc26882510f22365c009815104b6365212ec26f04e2311c64b825084b7004c01b81c71446332c2518251192e20841388e4d054211a4928829484a3288c41593611731071e00080371446071c52286c5156640ac128853f1d06342c6588a05154a3232128c0510982364a0e3c001006e288c009825d0202071c783880904a214fc2a2854104b620ac74a82799e8632c212dc4c104b509460a8921e838f000412e81010026054401b8a23101220ac3a68243010a0144260826514f629e453e853f0a8a15047958df519e6387411b823903da3a04169826d031200f40e38a910402172439682510c0e1a242d18633148d071e57e81c708b24984003424384862d8a132c0851b65098e0428e6884bb00dc6b6425b800229f46798151010a1db48e2860b046e380412887c50ddd0946000876d14fa38747368a791bea4da4396888f2b9220e2124d6190dea1bcc3cd882a806f004c01b805714521b14665423f94521e44ab44037806e018c50b8bab00021f6c40480630026092429f8245045201a4a9e8e81053a08fca51422980020544080921b14f629e453e8f2b19d237d470e83a307a20f2412882290dda1d542e48e6d0c0e168c8ef42298002040479583a502a208a43e187d505d21fd471b42518002173451b8da10d161cb43d487d50fe90916404926304de3a0412294a2849300040318101002608ec034806f00f602c4251953d053a528c0e9823f24a23c82058c57b163e2c847958ce904522f7c376875523be220c058423b8002040490d8a7b14fa34d47958ce91c3a2c8c80990a3074a15ec92b853d1c0235ac5f98abf2c760bac41c85a31106172c30440e79052039c74a422980023cac1d1836d0f86508201bc0010fb600da113c0010b42167c62e421d840a37047c94219948a41ac6d7953d1b1d084e1779170806f00dc212821124b2084c6d780b904da40a4a1782cd24a214b449a421386ca12546e08b62842308449318053042237042278f9315ce3ff2108c51b04de3e4c107c26b1d0100de01b801283af361482f40378982021450b8de31565004e0008013020200dc02e813107ce083c3e9958903ad083e000813100ba0404ac48590826304c4a424133882a4842098c0010f9e000451787db220903ae2b98809191204b2073c23f1c99018e00084c101cd00de00080370832018c6d4801301d604c409987d102fa07d4657417d96b647dc150820f012e1c92098c0eb006e10640318013026204ce00081011c1e2ef45e38f2b078234b40cd857f0b060e8c05f84f308ee3b72075c0010f9e15cc0008063006e10646d480eb0f2249fc3ed813282ef29140c182d0826749e40bb826d10360c9c16840eb8002004c01b841900c636a40808e0f177a3cac1d283a305ae0da409981eb02fa0fb4614831501d507ae3ed800082fb20247af82d106a654f2099cd9107d630f2033d161033654f48bb4063802600dc0718418806f15cc000801300ce018c6d48101006e23b44948bbd178e3cac1e08fe300d23c3a01bc03700ce018c6d4813302fa282454e8e1f264637fc37b418581463aaa0bec0012162004c08091610fa20d945ad813b9b3a32ba099c06700c636a485880370ae604cc0008809141a2474b1f86e30cc904ce0008013020204c47078895177a3cac0998b2f18da386a099cb5b195e0e8c6ce8369080504c60008791143e31ea031c90d0002004c01b8067054610140808c8d0632100c1e186bb06d204fc6d7819b28fe29ec16b8062825f0b5c666412d9962325c72b4127800220242b984dd188e31fc65a8cb913421b8ca2f40678026014475d8bc500ce34d45918a7b1e56021408741238002278c0f589bf1376275c4bb8cf7185a23942278713176d04760008a1f0542332c13886e3192e4f5a087c001020239e433e858280cf019c01b82a3080a004c77980f7a18a3232073c10101bd00de009803701ee048c858811d1a2a243c6278c571086215c96b806906be02f40bb8d9d07f20ff4073844f08a2043a08ec0010202049c29f8f1b06be0d9c1fa811c824f000409682d710ae23a445a81271c3504b6000810106ce01a408e836907464a5457541238002004c08092630ace2cfc58f8b231e5634d41d1836904a20004009810123e503de00080130202014453d8f2b074a0b5c03380a786be0d9c18b80010202014453d8f2b074631e404280df1cf214f423b84f3088e03dc56e88352aa629741bf40678002004c08084a301bd00de0008013020200dc4768929177a2f1c79583c11a5a0e9416b8b3f024500de000801301c6040403380a7023a0d9c16b83a51e562c7c01b800105ae049e09f8cec823b01a46d781771d32386a071c00102020214028868301bd029e00080130202128c07180df0ace139c70d8e0f027e3afa033c001002604041b483a315d63cac75d8b1f177a014470784e72162049c08e8d9d06320d3c033844f05ea029c17b411d800204741b241278002139c091c367023b01a47f1410f80023454421890f0202385c7f18e7908ee29ec2bb8e291e5631e456f8ac30746))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163e47380008b172cec0004589aaa600022c3d03f00011616ae480008aef3d04000454faab6000229cd53b0001148630080008a373e2c00044fd9de2000227bd4790001131ea2c80008973513c000449fa726000224cd3770001125ea388000892b3ef4000447f8972000223dcfed000111de7f1800088e33ec400044698ca60002233cc19000104d609a800088ab170400044538dd20002217c6e30001104e36f8000880f1b8400043ff8ca200021fec6e500010fe6470800087e7239400043ed91d2000209bc13700010f7e64d800087a3324c00043cd9bce00021e4ca57000103fe07f80008203040400043bd8cb200021dac65b00010ea632e800087231f5c000438f8faa00021c6c59f00010e2e3e48000870b1f14000437d8f8600021bcc7bd000103d607a800081e703cc00043778c6a00021acc633000103be077800086af1684000433b8c620002083c10700010416082800081f703ec00041098212000219ac7cf00010a6632f800085033084000423b8b8a0002013c0010026009c09c823b1ad9098e16882d327f20814a1f423b80021f6c013422985de071e26d836680a70c64a2e40278002004c074802714462024416882b0d8a1d341148d6d1f7a014c26082630a7e0b4c042805103da4eca029c8091056014c0e38e95195e4bf492842299446106448685730546102448289bf13763de42ee844e838f02c44158779052e2b9a058c80320523c7c14b81d504d6071c1e54027802603a40138a17101208ec0a8822900d20214037807b05163de498e80b10a7e0914a9e82d08163000418a80b1094614f425495b52a7a2a04902829f05022ac4233962885170a2c101930084772eac0318ab28453004c074823b0a7e08a47bc85d105174c841228e951cb508ee00980e904c608ec7bc809704063b7c928820e85034bdc1d1420f9e423b0c14c8293041d035e9009262804f004c20c890d0ae6285c4048905140a3de40318053048a009c4158d911bda1de4018947f130d009e00089051c36035c01392792a7a3c7c16841c3874a0e8c0e182eb06de53ca026c4210a5244a2009c001005e01740428013050213f419a80e7153e2e3440f87bd09721f3c3e487d128f206fc150828b046209b4251847b0e5a38ec01e804d270e003c53e81dd1c3a3f14306889509890cd6017828100021f3ca4242fd945a332c2b294530efe362c2918c9712ee491c138869b15610ad6516882b2a2e325c2c292a885030004017805d00260a0407f82b51db63aec5e2892d112a28b44c58928856b0004017842f145e1f6c4694281800200bc02e808502fa0a042718a2d1cca332c7f186e31d7629145e2892911da1594a29861514090a060008013005e05f40738a9f00ba021444a876d13be1594438417d885e28bc96e402f800200bc3e8817c815300040738a9f0f7a1f240428b8d02ba207c15a8a7d1c3a197405482810c0e08c43988e84856b00040ae8d1b033e3a14054907c851702140ae823882fb004c17e80e716460cd4146857f0b0615040be8caf03ea3714145417d80260bf40738b230b06128c2bf8541066a0ad40be428d851a046219ac89504a2548217ec001005e1f4417e43318fa20002193c15d047208dc1929017040201343034325847208dc80b87310c0d0c86303901704610bf6000801305fa00bc18f8541006e235417a81f50f9e0c3217ac08500a2037c53d8a7d09663cac70e82f4863f00042a085450ece09445a48b93103e1ef43e488d5063e000403d806f020209445f38b7f1e9a291c8ff900f0dde2c7c25a872b1e56265422d83a4863f0004080819f1c2e29ec25a8f2b201e38a45b78ac30e521834303888f0b4657d2186ccaf23ed0bf600082fd061a139c01780130afe2c8c69a80371cf20a9c7838069027e50c4889942d0f9e05f42989250806f00dc000430d80020bf401780130ece09442bf8b9316461f3c40f8d350fc6235408082a71e0e04fcaec82a50a622e7217ec02f010a047217ac4a702ba096e0008e2915860e941d1836f04b6183c3a985a105d5096e00088491a8a22742d188610c0d04760008e79006f040446a402f802600dc017811d04b60b1e7cb80010a8203fc06f82b589660a2a14ac8db043d0476017803704b614fc14a8a13199604747b28163195d0a5601b802f0026096c146c5410a8a00040738b230b0614f4263828b8502231a073c0e700010a060008d1b1d762f143d8892c84b700dc0098119800215fc59180e79a6a344480c8696805f00dc009867b000200dc0098895125a2f1c1e08bbd1e5604642a2853f01ce2b641088101074643c41e7819900f600bc2288a8084a3000469683c1203247fa08cc037002619ec0738037112a004c4968bbd178e3cac6969489000215ec2518219043a040421d83a505ae0d9c9a88dae81cf000401b889500261b8c12d82510a7e2024073808513f1039e07382d31d023c8406d826f0312498c08c425b800203fc6ea4251806e22540098cfd1c85071e1379262806f004c01b81c704a2291411f825b0a7e23347df425b94462acc0288d35164629ec63c8f2b281615e4253825b192e1e7c0008101191a21745bf83a320260dbc7008e2914822d44320955284b71b14511882e84a3071c01b825104b614fc14084a304fe139a140c279144626b213cc279192d09fe00080ff01bd) (ReplayFast.packedGroup 6 0x33cc95e82d30472125476a40f18266017404184c3112e052c0ef80f101d224b451e84f6829704cc44b806d00ba020c4fc9546826701b4027852b029604cc1db8a0f28a6315413783d5937e1e521dbc05d03be0edc07780fb07aa01ac9db8d6715ea2f146808eb314da1f9c1c58e8487ab05341048d371d760de41c587eb2af50ede0a6819b1a6a3aec1bc838b171a2f146ba414b80da013caa38a27029603540be414b8296165a1a8d011148d052e080900280db01b4027814b038a14ac06a8a25083a15842b641c580ba077c04184c3112e1c241f3414b80ba01b404184c3009e14acaa38a270ab6225c1f38dad14f629f475d8c7919e63e7c5e28e7f0692158ca5481012c560b742fe8927166223b4479854f19620f4462086f9231220aa036c133009e01b404cc101141e12ba036c3e700da01740ef852b0db6283c2b183ef123a12bc58d85e480db289c882405f81fe02640cf404f866203fc02f8a0d009e01b40e2814b192a0d447838a7b1e5634d4591902b010612fc53e8f9f2b4e35b407f92551d410d46404913a829712fc44b8dd50296020c9648f5907aa389a0e2c05f00da013c07f81c48617002411d41c58a924c5c7eb406d809e017c0368c952282017c027806d01a904be0e287650471046e3ba883080db017404180ff112e01547ab404f941a017c07f85e7097e0edc64a811b1ada04bc8158ed114f634d45568f2b164615e42a38543009e01e40368391074a0b6494d92f2809f3b4453e8f9f14f237d453d8c791e562ab40a7878f192a03fc1c8882f0fc60d449a4834706923cbc714929b05ba0a44744830b009e29046d088a50d110d4607f8885112233347d785a70666403c7968b310676153a097c5e7076e017c25f890d01fe020c0cf8d35164615e429f812f0bce017c25f83b70236020c64a890d029e28346ca853f1962465a08dc90d192a283440285d7023614fc2bc8b231a6a0d443c7882e86a3265c09f8350876f179c02f86110c260edc3c78fd08c27225c7688d351d762c8c5e28e9f0a9a49249f0892b0a8611ac71446118bce017c25f8a0d01fe201408d853f1c4e3a3499645e7941a017c07f805d0ab6158c2618083112e0f9c0cf8a7d1d7633cc7cf8bc51cfe0d2408d838507222dbc2f385fd85ba17b636b89268bcf14a4a54411b923a046a2ebc90f030629141a8455b94460fae64a80d523690ede07f80f085871afc1614281a5b2017202fc33100bd050e36080bb191a23342f08576825f20245118c951962450a02fc05f192a04bc0a180ff05023c1ca418d3520562c8c79b4281992a342c40280bb191a230446685e10aee1aac140864d12010d4664a946b1919050e02f813381aa5212097c05f1416017c20c8133054603fc0a1890d194632346b68319250a04bc2f3433d8832325451190cc8267017c06a81328287243c360893c811b21f44448c6a80bf0cc407f83b70c2202341a8833d11da2834488814b108613041f5855b164634d4688819f033644cc495807700d6050c02f455ba4ae15342c085411c510fae2ea8ebb178a44cc824435181fe400a19ec6bf148a283408d814b0a7e52245918d35033604fc96a85d70d650b0e3c7880682971afc3c78f70823728342ad408d8c220edc07f811b081a052c634808d067a0d820a5c40d0a7e17f4202411b8bda0edc07f811b11da24a45de8bc71e560f0469683a5033e066c2f78583002e052c2609532823703fc1db83510c2215cc5068809140a32c420489bf13760b0c08d861486a301a49aa80ae858726ec6208257058620ec4c387450c250b0e4dd83f284af124c4c095fb1851046e07f835307d6367418c8351089e261c42084512b6a3c4408d88430982095c05e92690b0601ac03b8b1f18c62b1416146159d62367418c89870e920f5a309c8550c4d18461db80ff29060edc2f68ed10c0f34d475d8b23178a04a22ffcc690b6917b61db85ed1f7617fa300c52f299917fe20680ff141a156c29f8ca30bfb1f7c1778c6906c117de63483c28bdb247450688050d7e156c29f921f027e177683d86b10baf17842db85d68ab7201465885d6876f03fc1db83e72006289c35f8f46876f0edc20a85dd0bda27ec28c85250ab6367426485f711da24a41b28bc700d20f0423b45f79d6220f472045ed876e289c32b45e991560dfa2f3c6bb1f0d179662a89bf276a20fc41d83f28bbb0edc513917c895f14a458d856307de31544df88db191241549da43b780ba289c07f814d1fae29ec53c8a7d1d763cac6d18bdf178a44cc1db952b15ea404c496892923462db443e88f714822f2c2ee853f19de114470081f1095e0ae415887ab0fe61bac3ac896d1829177647b88051f42175e620932c876f289c2cb40a7804e28a400980a7027210945598057121a15cca2e83b70632100a09ac4251d2e231417b40df843604d2053c0271452004c0748ccb0d8a015c20c812b1e0a014406f8a7b09463cac1d282d7014d04ae20c812b1ef2364418b8ff51a2a0bcc1af84dd24da311a000cced0001032e0658000897712ec000453d8a7a00022eacd1b000117164da80008b83398400045bda03200022ddc851000116ce43680008b6331ec00045af8ea600022d4c9df0001169e3bd800084bf097c00045a39e72000228ac51500011686acd80008b3f16ec0004139827200022c8d6570001)) (q (ReplayFast.packedGroup 6 0x224438295d6867b243420c82a301da2a3c22740f982ba08da07bc90d094612fc076c41901ed02fe04780031ada01b42a18547000604040768b231a6a02fa076c101000601b42a6900f05822e4c1e080bf88ee066c034814f0285023e001833d192a288c817808300da46d425f84af1a65000e036808f178e34b42bf806d01da000c0478bc71a5a2f1468083c1177a3cac0278549017e3cdc07c824d8ab647fa05fc10103360f3c1d1408f800603b4036804f15ea02fc12683d9163e2c8c5928f2b1a6a34042ad82c101f22bd4531810108ee066c4949559007e023c1e9959c87b301b405f857e858329b40e4875d06f22dba0e4c81f0fce0722126c24b09820574a448aa316420de41c58cf317be2dbc396872b046608dc4ca8077021711740e740bf800603b4036804f0a9202fc72980f90202042c4948b2307b23c0207cc53301f1042e2a085452a5624a42c18c5b234503e6467810a817f15042a2854915ea2db4260815d2752160c5908b23164a33cc5ef8d351a02175422b8e2906f21fdc396872b046611744ca4003809e01b407680f9000602fc1608bc71a5a293412642c18ae60fec1608b251a020aa42adc3792caa115e40f87e50fd207261c58b6e817f000c07c80ed00da13040ae83d1039252245518b2106f20e2c5ef8457017e4af444b962288af1fa42ee43d18b262f1a0e4d4d701da057403684c107a2000c07c804f017e382c22b8a97151a2c649d485830fd21f945908cf317be0e2c5b78bcd0ab608042a995cd046e110c0e4455b8882120c4cc89951112254222bc0f90006064c05f410b9e1a0a7c152810b04e23de45fe930c87a3013c00180f900da34d475d8b23178a3cdc160d4d7049b14cc12680af0b06128c12a8df1064509362b9878917fa0e8413893212c8e36420c9c457125902fe2068573030624742fb400381f2013c0808003163e2c8c63c8d351a22066c0cf892d1252225c2b980bf07f6166c33f8019053102fe0018b231a2224a408080ed1a6a066c5928d01163e3cac07c8eb30d0a02fc9e0400380da15fc08080f901da01b4027853f0326000c0cd819f027e01a41d08789049a07547618d5f240632bc160829e87434c8ca1640038a7e29ec53e8ebb1e5631e45ef8bc52a5624b4494887d07f611ac36b88ef162a2f2c598924310722b8c2a984410952120c2ad80032afe0e840128299071630d41e887511329156e1d1854f019e0dfa1fdc81703060eeea16824d2405064e79b806c81f303b40c980fb07f650442f683fb029e04fc1dd8193020203e40368e9f015e18421fdc3bb0326040407c806d0ab60674aac806907f5156e1dd8193020203e40368d3516463a7c05783fb881a236c644855b194617a41fd85b48777064c07d80ed0bae2c946808a6d077650442f243bb8bae2c8c68880ed01f2064c08083bb0a7e067403494d70ab5175e036819301f6175ca0892408baf01b407680f9032604041dd853f033a01a4526855b881a175c2ff855a877714fc69a8ebb171a2f1453683bb07160de42eecb6f055324b449488890dad064e07c806d0326066c0cf813f029e01a415485dd0bfa3a7c308cfbb0bd117f603680ed01f2064c0cd819f05521774034813f164a340453694c90bd20b3c2f245e9881a17fc7a845dd8282051caac9533002e3c62154c06d01da064c0cd819f01f214fca6485dd0552225c167892d0bd22f122eec5430bba49042f6cb250bd334042f3ca6d0bcb0e2c1bc8e848bbb0504a088019002e2b7c2ee8bbd1e5631e41d085e905311776a95892d125221f452088a5114e2d5414c419380da34d459181930afd175e48e82a8832703b40368d35171a29b459192491d762f1407c853f0a86064c1dd86db0eba0de45b7900f08a2156c44b93e10bd9156e46d83ef881a3224a8e8d5d030e176418c86ba87772474a6b82a9815e10342ec8319077609ae201838124c5064e69a8b231d762f1453d8f2b2a5624b4494887d032629049204193914e0e8a07cc0ed00da13040ae80cb01de03ec0c9948906f20e2c59084991d0e03e20c9c10101de05741358193055e0aa45c9881e84d7150c2a3853f02ee0fbc0ce93b711b6403c64484511aba09ac1ffc7ed275109ae206915702f6003c2ec82f106324afa065c177033605040cf80772b2a291c0ae84c104d62a8ca44838b0fd63374065426b855e4ea2076c04f04d603b407481010a660a841388c411fa103b60768a0d20062c1a135c0ed009e01b450682570f1e20ac583918903aa126480142578a9252245918d351a223f5c10480ef276e2bd204ad02904d6075404a40ed809e01b412b8897141a03b425783ef0f1e20ac8c481d509321c9a1f7c897010652e212bc04f00da2834076855b04ae1e3c24c882b03aa462212bc04f00da03b42ad8101081a236c6448a0d095e0fbc0ce8069063617644648319172a21ec5ff8eb504ae13b218dc40d19460bbc63492be81db28342b98809160e20ac3a6878f18821304076831b1962036445c83fe8ab72834027806d095e066c69a83ef16461e3c057882b10021fec59f9204895f04fc0a794c9100a1afc2ee43ef80da05de2608d30829706fcb0141338d7e29140bb8ff1105103c6448938280db013c078806d0ab6035402e81df144a04cc04184c30a5615947ba810120b64e8c9de8a7d06f20e2c3f1872d03da) (ReplayFast.packedGroup 6 0x13c001878d03123d940a780c103362f1c69a892927c22c8c23586d283130624001878d1ec90626001878d028e013c0f5814f2006066c53d8d351d763cac5918bc5125213ec49688ed11e65464509884310920e942068b3f1a3a348c49c897712ea25cc7bc8dc100da210410989011b0a328c1a786ba80db322c036908a8293066c0cf813f00d2095426f83c524a209bc1684147866a000c0a0ca13160d033e35f954f100d013e0f5800300ba013c04183351b0e033c0d58151267d033e027805d01060cd400191d11b0e1e349f3819f1d762f1449484811eca223436b8b3100ba020c0cf8a7b18f23cac53c814f0b4e0e8c1d2854f019e0ccc33c8a4703de0632027c1eb0006013c801820c82672854271805d123a158c20a8939209e0bec10a92dc82532434508827328b903760018a2a803f325400f40cb883240f2060c3c11a5a0b3c369406d8e2a11ba02cc17b189100665988b4f18c6153c0f790150c81000e00181290032013e19a8c4c8033006407f800300b203740278019066a095c0608101081a03a4094817700da04fc0bd8181033a003c17892bf00ef10346ce83f71b820882036c8050d7e103448e86b10d663d442f1844b05de14b41c4822105360e0c0ee800e803304a406e8059009e095c48e800301961afc402806d027e051c0a086b10c5a00640cf8077148e2ccc79b8b1f164631e4688952b0a9d00662608a7b14fa34d475d8c7919e62c8c5e28299070e24b41be838f1666222437780190b5501b606e8059009e095c26081290006066c53d8a7d1a6a3aec63c8cf316462f141c3892d12522ccc43e8889176a22941be838f0a9e0a643778019803239fa027c18902020304001804f066a5402027c18901fe04a4027806d0ae604ca036c1f700b201b40ce8189029217144e282aa80db04a402786bf102e0374260818901fe04040778059276e0aac5908b2319e6344457a818300da201a155cf3701b907de0bb80dc8313000c0f58003066a04a452286bf1052310413887750f022c1c06e91410982500c16882cd0ae227b410b949b0a3504a609480dd0182000c02c818903ee400c19a841503d6462a0fbc0ef020203fc210918b02ba434c8208b8d276e344415441898252037406080030aca0cd40f58a1b101244144158c410f021dd4990827126360b4410b818901a61124155412981ba130402c812907a20372094c2a91a62382c2e290ae81bb000c19a878f0762000c19a81eb0f1e03040578d53071e0df40fb805900ba053c3038129033a066c07780fb076a54cc01e80450d120c8c3f880dd0dde24b467d8386847b18b435840dd8c0e053c0cd810101d23b4443e888910720e1c5918d11125223b447b8f51081a328c0c380db01ba0ee46ce83191b82113c110851305e6272442041f780b20304001833503d60b0c1d98929177a3cac057878f067a09bc02e88090ad607dc9cd821105a2040424a843b074a0a7416b823d06cd0fae7bc821c876723dc0fb4211867a09bc2b582112a964e6a0fbc5730f1e02bc19e900103ed0ec635f85ce864723bc19d868a82532d7c6fa8d2d177604a20fbc0af067a159c1378d5310120c8c9018a8f03ee364428280330c4e4a6448c911a832b26e44e840c18006016444b892d178e2efc7478adb17be0654261808306920d1c0608fd920ba266c4a193e7050303bc07d810101fe0bb455f8ac50766092c02581cf0469030602c8195018205748f58c4c849b2514176419589560162060c0590006225c4968bc707820cd40ca805d010636b4126810101fe2cb4126810101f603bc02c8003112e24b45e38adb032a0174261808306922efc5ef8db1206617145238ac5167a03047ec905d05d9030602c87650eb214542ed80c0849b065402c8897050106568f5805882971e3caa040f7814a1c0c79580a5074a3ebc2d3884f1d9902967958c791f5e0e8c14c844714ba0cec05240bb8de208ea036cc4100da09c4a438dc080db1d346208271059a052c14f405b80b637ba035cc95142e10944b140598006016450c833507d50166001804f142e32548da902f098201b42c18b1f164634d402c890d00d6106449e406b8202416c817405982023cac1d283a319d20534851901306da06547d693b700d601dc5f88ac52c760bac22080590f4a4342036cc95142e36e450b8c8f0982399c499404f866a000a01fd45d063235bc4868eb528fe0ec419c400381ee01b401f810129060404036803f0006013c05d8f071a6a2c8c5c6824c81771b0440b80bb16ae43621ddcddd0be103de0018d6c811f2d5c169948f2439013e5118c95236900fe0018d6d007e023c001806d009e04041fd857301ee16047138b2300d234d40cd814306f204fc2578083125e0eec1d087e30df24e3c55144af921a106477083c287f7000c5058101007e023c03684af08320a8c1fd8ca3029e03dc6c9819a895f3a7c5918b251a6a340416785e687f71b0420c8efa867b498c9f5403f800600fc6b640bf959e0c4a01fc0bf0a7e023c001806d009e04042578b1f16422c8c5928f2b17be34d46808477033601a409f803f121a03dc0a185ef0ab60de458b84ed0aa611d42208483195e0fec19e83a109720f3c37c92b489db040492144af8a7e000c03680f70b050fee080800300da416c20c82a307b313b407643cf86f2207c4cc89950fd2))) (q (q (ReplayFast.packedGroup 6 0x3812021cd2f00b9007600f804f020235b4001804f01fe040400f85331412010c00e879309ce481a021ca0900860b3c9e6895726464944794835b1a45010e26e925107550076021815d0006013c08080ff003e01ac504801d0a6603a4111806d059e4f344a989571222261437b82a11742077c40582771dca15d2036c549141203a42518c4715464b4c4df87e3073a3492035c4e3009a3e94167401d808601ac0ae804f020203a400f80ff0a66236c0018a091912095c1d9820d20824bfc167831b003901ae0278101081a000c00f84e7015e47d2021c01f009e04046b68003009e040407f801f0a66287ca9a878d008607dc5d08ca111ee17644aa892912e646245e38d23140234b42518c748087007c02780ff020214cc0018ba11985007e19a806b003e010c02781010006284464a81dd151652cc817406b8086013c080833500d5007e021804f0202000c515801f0f2604a200fc003009e04040218a11121a51744b981891456007c499808302ba259482087870ae64c8c5024043866a010c02780ef00061e34509806d160e01e47b2406d8006010c036804f01fe01740d58bc7078251142b280dc80870cd4001806d009e040407d80ef0f1a284c187814111ee24a45e383c114a634b4a5181510a9236b494783e30b02010c25d847906c501b619a814700da013c07f810101de000c3c68a130666528c03cca13029e0ce41918bc727c224a436b807902c2128c6994323878234b41914339829e0d2a199c40f1fcd0c8e24b86d28617504436942739a3a348c4b98db4842b03fc080805d0a4e2854207856301061c5a036c33500d904ce11083f506bd01b6001878d1eca013c074810101fe000c3c68a13160e10340a78133164634d4688819d125201a4476806d041b103426884dd188e37046518381069a0882099c04f01d2040407f80030f1a284c5838133081a083403489011b5a0e0c75d8bc5125223b459f8d1d1a4625dc4b98dc1139e08841a78338841b013c08080ff00061e345098b07081a0834036cd1d1a4625d4036420d967e04ce2068527142a158c94640dd945a03fc08085270b2a39bc1378538809f000c0278a090266037402e879307f6453c226820d042a09cc7838d3516460c2c81888ff191a25cc69189ff09463e642b5430b86620522139c933086a3bf210ac003009e037409987931412139c4d6420d8006013c06e81330f26453c1fd8a09121a15a48b640dd81ba4ab4001804f0266052410680dd042a3c1c2d68d3516460cc46ec83b0842b28246858efd028632341a98973244505267a1814881bb04cc06e420d809e04cc0018d6d14564ab45c2414994122de464641338292400c001804f06160fec5048215026607d42b990311912280c199811682670c2c0a4827302660834001814f0db6066c53c8d351d7637d45918bc506f24f8486f86670646290436944158ae60f421fdc79322b90f463c98a090726453c22589bf0a3a376c88e939926d50c2e13992ad026505261398133041a013c001830b0f2608541dc83d107f6205c4678d3102910fee7eb8cf91f310f4650484a30f3a56c448843b98f26282448e83d107720ff46be83fb1946255c26f95b10b3d0ff6504880b0dee2554142819129850fee3c98a091f7e280cab795b0877324741e8879307710f463c98a0922ba44da1dcc3b90a3a453a1dcc91d141217648ae89732bd10c2e0ae84bd0106067c713838b06f229f469a8cf3171a08dc40f872d055a4af2139c20d009e000c50482730f26139c0578c2d153a4f34ad88d1d1a4626bc226897307720ff47b0862b061617d21dcc97310821bdc488880b0c96188479494bd1fa909ce106804f0006085413985ad20060ece2b983b1875632bc28f84d112ee30b4167862f06b50eae5d0911d13c60cce4aa932284e70854001804f1412095c13988170c420b3c17dc285188d0b3e50493cd058733dc4d34273a90604ca12bc91d03be328c2988957174244720efca0905f6077c7c78cae83bf2e8488e95df13c504ce106804f00ba077c09986db20060f9a099c04f00060854295805d041a077c0998083033e34d475d8b8d178a207c9f087e304ae158c2b28259903e1fac0e494b684af278c4df89bd1cde300c4614133809e0854295805d041a077c001813309c64b0c7eb8d35171a207c3f18ba1223a3ca4409421586620836001804f04ae0acc10a820d03ee096413942b38f1a2824155c82b23122554142914e84e71e34404941c84b33b440a78d351d762c8c5e28a1d27c2534415385430a11095e10a92ad04190856001804f03ee400c106805d0106067c75d8bc500061e340278a0907ce474410a892911da303499942158006013c0fb814f041a020c0cf8ebb178a4f8453c8da314f63cac2d4892911de1b5c1c2839117da2dbc57181f30fe2084e15982b909ea09641bf83a2841b083402780030f1a30b44df844d089607dc8018a09194632cc68e81170946160c5918d351a223b4449488ed08110836001804f03ee1e34801944083ef1e3450483aa80f301e47844145828a0d6434440c1987e10346fe404f8006013c50881f7066a030402780d50006284464a92ad205d07de19a81dd992a332a0c6ca291995030619a80c083131064508890d127a23ac30f803e8183000c0278c951452332c06a9483083231ba027c335028e) (ReplayFast.packedGroup 6 0x3a544158801231207541528e591b5e04dc004953e80030cd4018805d0036285c5d5814f054e000c018801b0196285c5d5814f0002065c69a8b2314f237d453d8f2b121a017420c853f0a86151c0ee92410746153456f8369201e4acc70d8187017a0dfc41b8835114e0e3c2d041dd921a106401f8097014636bc7bc8e751d560e0c6e0834f04410006018801b142e2eac0a7805d000601a403d803f0002504c0cd8bfb14f634d47958b230746077c1ba81dd09e60a9a0eec38717e615349208ac321a90716113860e828b000c03d806f0dda17240a28d7281970cc406541ab9d120e4494d8290819700c402e80cb02ef4bc400140cb8062017400d841903d60a8c0658d6d1da229ec7958c8d07460c6488a40cb9446032a018c01b0062040446a8031003604046b78099000602140bb8a171b5a40f20a3c41d0ac624342cc856d1b16148c2938493091e360c4ff88bd218d044620c82a3191a0e641ec409980360352018c01b028e035200dc01b006203a408080ff0a6602640e281ab03ba0a8408882a510b209b413781d103a610f49b28397107a0bfc6c241dd838a00c4001876719ae2efc1d48e1d2455044604c80030eda071404380310036044424c41ab8132071425f80310036000c0d5821903ba1524b034219800607140438099112a1d9caac94b9055e50620eec0ff0006283424c90b503aa074c2179189194607744df8cb8838b026401880e9000600bc0e281e38a9204620eec0ff0202000c5068499216a20ac0e9842f1d2a113c4de8ee511b624420e2c03101d2000c04c802f0356006c07d80ef112a07143b381e32082077459b94ed000d078e001801b006203a404c802f035607143b380fb01de01bc7a68a47167a07743f68ce705510776001801b006203a404c802f035607143b38101112a1764496941910ba2efc1d487eb1c3a30720e2c10101fe236c6448003141a126485a81d103a610bc7a8951d216506ae04c83ad0005026601880e900060174042876d013206ac26181c501ce2a1c27b41c5806203fc00d81010a66283c0e294530aca06ac02e80e900060a84404849922823f441388463085e1c4c27786f7092256e472541c580ba06ac261809900061db4042803101fe03ec0778895041234ac53e8d6719e63e7c70e8a8904720d248b58459202d06ae04c803101fe04040748003002610841db918a813300c407f801b020214cc074840f0132071451384ac8133006c04c80318062000c043915e8163035c10c40318006225489c81dd0062000c0738b230b7a47fa018c0310446000c0d58013112a3d5c2d488ed081a3de42b989048063088c00181ab003622544968003010a01a40098bc7178a0f04680819b027e02c43b3881f0fc6480c29881d309b63b7c97e8e590406081c00786f70062078a058c0b1240614c40e9855d1aa5088e001889504464f9a126c809141a58fc2048a0519620f5c3a486f684470cc4001808500d206ac00d8809141a15cc1068183085e20b2106ca0d10120b4c131820727f226244de81da835706ac0ee41478ba2000a033c003010a067c53e8ebb19e63e7c70e8bc50472097c49388f11b95006e0018895028e08344968bc7177e2b6c70e8bdf00ce03a407d8101005e021c25f83470692006c8198a43060e17145628bd923da1d544b889931282093200dc33500ce03a407f8101028e006c10e8003101215cc6718f21085e20a200dc003112a08344968bbf17be051c03380e9005e12fc98a8bc715b6021c1a483471d1e1db400d82bf05010626137833c80cf000c44a820d125a2f1c1288003112a24b45e383c1033604fc9f380870312051c0f58335101215cc90184db00cd08360a38003112a0174042876d03ba03a400984c319ae006c5e38bbf1d1e2b6c5ef834706923f6498a828083bb1c3c0014147800622540a3805d125a2f1c69681dd01de03eca8f81df800601bc6b3924083bb051c02e81aba3de000a0a3c003112a02141d681470312040429383352972286c0a694a8831356240014147800603fcac4413381d204ca02dc2d100b63a020a0cc0313423d0c9a64129a23a214c1f9895712aa22bc6778ddb27321bda06ed11d12a625541f99189115e3ca44fe4083a23a278c4aa918880f31e3403c806d13f621bc266897727ca462203cc9bf1cde230a036d11d12ae2554677918913c5013e22f84e8803f46245d689550f1a330c2cf89f32989007600e89fb099a45ba00ec5632796330a001c04f0202007c6b6804f01fe040400f853301d2000c036879307f6236c00e804300f207d4186407991ee01742a480dc808728247c1891107fa57a4794911c803b000c00f804f01fe01b4159805d003a04041dc8415029e1fb403c808300862d7c1bc83b50df503760218ce481071fb48208aa3067e506203cc53f07a101b600e804f01fe040400f853301d2000c0368079010602bc1a580dd02a219ca06ec4bd01f647049698b23110234449f040af985e4b0a041c15d288a34d475d8b8d178a4f8412c407980da007400f80030f1a07dc7b288f708d901b600f8003003a013c07f810100da057403c83e70ae60d2c0418b9319ca207c3f186850b71020e95783e680f3057404180fb01de410448e8215097a0e2c1bc8e8701f22a7c6798d3516422e2c9a2832d238101b650485330f1a330c1c9806b9c5a)) (q (ReplayFast.packedGroup 6 0x11dc75d8bc5113226dc4934013803a1594000801b1442002400184e3002604e4b10401d8002006c510801d01aa00c429580090006017409489bf1cde26ec4eb83f310ae230c69c89a70f2e25dc798404b93ae269c4fa89f113e6048a018c331003b00045158001003628840048003003a1da48809643085e138c009813905f90076004801b00060174042800108ee3aec5e280311132249c476801d00aa10e4380401d9442158c6588c97003900c6000801b1442002427180310a56462c06e8723098a31fc4fa8c9712ae57f2018c001003600c4004800300ba021423b8ebb178a44cc000801b00620024001805d010a11dc53e8cf314f63cac08085a907220e14445887f283e2dbc3ab81f3046207040e1403189c62884a20904f192e170c4de886e804f28146f4805a80370004515858f0013017400080090096006c5108529006236ec732904d0aca02bc7aa80e9004d012e02e800902ba000c042800101aa00c400d804b11320134031944514fa38741d4860e80c7013400080310036012c1c98214809b000c00480d5000200c400d804b113201740ae8085033e29f46798e1d20ea097c0268027096e0534001815d010a067c53e8e1d0c1e3aec5e28a791b46249c03191a30ec22bea031c003124e0de42d1402780060574013404d94424132025ca2109c601346778d5912ae0784161403398d23aba018c3310011009e44c806680370cd4004c003000228b40049053085200c42938ccb085e29145168ccb00ba1594a29801b09b239bc0bf869b050e37bc923401b945a16548d893da8013009c0008a2d00ba002401985270e0210a402584a31eaa14fc67780630e46255c0368c970035018e0018899288a3aec5e28a7d1c3a29e46d189271c8620140a68003010a0df4415874d0c1e18342d181f30e520ae2025c027001200cc00087010852017451680031132511453e8f9f1b6202148198ebb178a38744938e4311e2012c07780fb29aa161c3ab825e8097000ca228ebb178a226472188050d9a019a019c05d004e0024a228ebb178a0004515800300aa4532018c02700ba000c07f93de804f00045168596803727d44d44009a3a200060008033097e000400480310036047400080270012006c18f80028067012c08080311c2e000600480030ece00c4013804b0202067c53e8e1d1f3e000402e80331136130c91593bd0dce14846d8838d0e620de471d403380120cd4000801b290900c601380090036000c042808700ba00c469a8b23063e15fa018c0270006021402e8031095201ec025806f096a2a040008087002603a42de91ff147e2c7a018c003010a017469880310002000c04280870026012c09c80e9004e0174004807b00d21d9c00d8f070b7a066c4679347063e09442c18aa317ce0e2c1bc8b1f1d0a3cac38e872b052e266472c8883111e04dc635803306de1a8a02fc2031cb632b4149871322260b32013c003004e012c08092f10036009c20c80310546002400080031e8a101c286404b803635b4018c3350011009e00180090ece000400d805d010a009c080813120b6226c53e8521277a4b2470e873100962f0424291e28013002403184bf00be00c408080031136021c23b8a7b14fa3cac7cf8a4301d9018e02e80090986000c3b6805f0062040444d80870002006c8348151033229ec53e8f2b1f3e38745ef90130145017e004801b000200c40a384bf142e0404001808700c649a40bb91e500bd05de00480310006006c0008147097e226c4868a170ae62024502896917be0b244cc41479012243450b8573140a017420e81470b3215b4877849313f505167f590390af60b6458f8b211e563e7c85190132cb503b6ad38ea08063000400d80310012009c25f8003010e378c83440cb81323c849ce92a91d29028e1a49035068d026610183ea80bf2c8453e857b033214fc09f805e812b1e140ea80b91056357c6e0809480bf40a4a16403180be00040188009004e12fc0018087101215cc9788d3301d204fc10e82d280bf006c50b80010062006c404890d0ae62814204805b04e209bc00d88c5139a35b201bcd6f207900c600480270006021c02f402780362a2a004c0010036000c01380010006004c00d8a2f02fa04e473240018002000c0048087041234d459191a101310026000801b0012035401b94828013000400481010061002600d8a17156602640518d6d019603fc07d80ef000215240a6800304a215fc5af8b1d1646368c68c8d35270e36b46b38a47152600240768e4f1fde07fc2e9814511f613e48fd40ed8fde1fc41c786ee801311042228008819700042a4814d04ca000a051c0010063520c04c40098002152407f810101f603bc0a6800300de077c7a68d67163a2b848078aa71b463464a7484851fde0ac43f782688003000c018805d0002002425f80a30b062c8470e83a92291028e018805d001212fc0018087003656bc0a78d328013006c00081011ade03fc01880091b8214b42678d9d074e360a004c90d020235bc074945d063200fc0518daf1d560e0c8398ca2800300c402e8177019600c402e801b0006106400082a31416243465180090ece35b4a098b93103e34344df926301d9002600d803100ba10641518ca3121a282c73d80091d2a32bc41584cf1b3a20040c292048013006c505803100ba10641518e7b1ada) (ReplayFast.packedGroup 6 0x3c05181010006021c0cf8d35164629f46798a7b1e56002c004815d097a15e42a18470814b3adc052406f9d6e0294651856f09be01ba052c90d13fe26fc4de8a59229d028e007800b001200cc000807b866a2e12019c00f000600cc04388990b5100ce019800b06620004273806d14122a7470f806f0dee15bc4bb89bd19565152037c00114122a7470f86f7137a045c4a989571912328c874406d866a002a021c0e30005002e007810100de002a01bcd2312e6407a005c0010016287c01b8791008601b44158eb7231225544d48285078901b6000800b00da003c01b807b0946013203dc003010e49a40044043801e010c036c001006e002c273804c806f00040058a1f0012003c001808500a229ec53e8d351d763cac7cf8b23178a00dc25e85790a7e01b468b82791d6e27fc71689a480db00240808003113210fc1d18347124e0da4ab840438202006a01bc00f0012002c0008b850067000c00780e3001100a664b8ba8801700240078101290600a400781010006021c0cf80011a6a2c8c00480330af2128c0058e8a806700a400781010006021c0cf8ebb178a00cc0048a7b1e56169c7d78a791bea0004509800b0f22150c2a3950d1c0250445d580a5071a0df41de8d0328721bba014c0010016139c00580011d15002e004800f02020004001808501c6014453d8a7914fa34d47958da31c3a2c8c005814d0a92404c6ca940b04c2129c25e825b044a1d8c3ab82b91ece0ac2005c00b0012003c080800300a229ec7958d35164629f46798a791bea021425e8faf0b4e15e42a185472a1a35aca088a85005202941c681eb202e08bc11c81ef03e60ab42fc85150d1100a60078101000600240288a7b1e563ebc69a8b23097a15e42a385431ad62a1480780e3010a29f470e8cf300021b140f5839b0e9a325c11b83250f3e07bc2c5400b8006002400780e3010a2434080805114f63cac1d18369074a0b5c53c8da3000228a420c903d029e002c25184a709660d7c1b38303062e010c0598e1b002214fc01482b124ee50a2014c00f0202000c0288a7b1e560e8c1d28c7903de07ccad5838f157e14542c482ea8017003c00080030012038c0428a29083240f4486810100a229ec79583a306d20e9416b8d35164629f467985790a7e150c2a38e1b256607ac021818706ce3cf400580bd01a6036c26e8455005214146de8a03133e26848c486f90e3606fc11781f306fa1bbc74382e51c0100a60048003001e014469a8b230af2150c29f814f010a040453d8f2b07460da453e8cf30a260a6c4e481bf03d20fb411786f9108607cc15683c9114e0df46cd400f801e35b419a800f1ada00a4251800100da003c50881608053002403d80290006021c733803680f700040368791001e284403d84a32916348a03dc0090052000c0438037029e36540078001142214fc6b7890d0f2251744b9898d1a3e348c50283c523120e0405c87192566122a036c00f1ada002401494b3001e00044868009005212f40018087006e36b453e8cf314222594468945d192e170c61b897303d60a0c0df89fd0a5a57da01bc001001e284401b95af0006002401480870a9235541044029801e00040018425005201ec000806d09ce00a40078a290f22203401f406d8052003c2128001000601b403dc407221501b600180850052053c0078009007e1524036807b0946365203dc001001e51744b98a29001249bc691844b0892170c789406fa9060022036c425000255b201fc0011452000c6b6890d28ba00fc4b9898d06320d52021c0030436293a014c001001e23545148ab280274574021400f802603ec00780031132021c004803329722f1c696830a801f004c00480030052003c037806d03c603fc0008a0909ce236c2ec8c89153a29ba037d0450005003e00980ff01d20004037800f0012078c001400f89ce10346ab818102f6003c6d782f100ee0d72037c0030052114c0048013000201b4504806f01ce2c8c0548f9880df03fc0008a0901d2000c48e820b1192236c139884109fa25cc7e3406d866a00a60008a1309fe00a40048003010a0f92014c001142600a427f40679426236c2ec891116f100a600180850012256c0048003010a004c07d891d00522f1c1e08d2d033a04fca088f510afe1144a864029802603fc07480010416247420688051426000c4968929111621fc5da88a100ce328c8ab8cb9140a01644bb80c1001e0aec6e080290535019e20680ff01d20004001852d05de303c17b89cf1d2604cc10d802922ae003a009c01b002500ce66b8002803b0a6433c860880270024a41806d00ce004c01986db0e9a236c00084e7135e00741f7406d866a004a033c0090026000c042815d033e34d45918b8d103e0e2c1bc87eb00c70be4377404d8f22284c76589af2b621a7a009c0010026139c7454033800202d2018c805123a04b200ec40d194600cc6ac4013800602149f380090006078c0048003010a067c75d8bc5125223b443f8013003a34d45918001006223bc4028dd9025900c61978008803b00240018085033e3aec5e28d35164624b4494801310fe0cbc0048003010a067c69a8b2321da29ec674800111460e3c00e84b303b22f3c4a789d0803b000c0428e170011006e41380028027000c44593e6801300045158013003a000400d8a210012000c02e808507ce)))) (q (q (q (ReplayFast.packedGroup 6 0x3e42112c0010ed5054e0008152844700046bd421d80020eba10dc001077d08660008c30842b000424e420b800217ea104c0011f55048600081208207000408141ff8002358a0fac0012101063e000818e83e30004adf41e980024d7a0f1c0010d41077e000960a83bb0004a3a41d98002524a0e9c001199d072e0008c60838700047ff41c1800251b20dec00128dd06ee00094268373000497c41b78002464a0dac00127f506ce000923a836300049d741af800237e20d6c00127c506a60009144834f00044be41a58002467a0d1c00123990686000907e833f000483c419d8002435a0cdc001203906660009076832f0004842416f800205ba0b6c00102d9061e0008e2482e700040b9416b800205aa0c2c0011ba102460008090823f000408f4183800231c2092c00102490606000842282ff0004208417d800210b2049c001012502ae00080aa815b0004056417b800206920bbc0011dd905d60008d0682e30004363416980021b620b3c0010d85059600086dc82a30004490414f80021b220a6c001034d052600081ac828f00040d841398002331a09bc001039504d60008e388267000471e4131800231da095c00119b1049e0008cbc823b000420b4119800210c208ac0010369044e00081b8821f0004213410d8002247a080c00102d103fe000841e81f7000421540ef800210ca076c00118a5039e0008ea681c7000460540df8002106a06dc00102e9034e00081708183000484940b98002369a05ac00119c102ce0008166815f00040b240a9800206a2053c0010345028e00081ae814300040d0409f8002044a04ec0010139025e000809e812b00040d9408f800206ea043c001036d021600081bc80ef000409284110366247c17880772c1501fe1c687630c1d019e03f807318c5017e0009081022a32f461f4057800202ac8924051800204941524043800242e200dc0010822006a01fc44103e211f4386894e80270004293842720c6004c2b0402f8a7a5132015c7572a11006e00086d90012045405090808027000409284271aa215b47e2855708c611840eb400f8002109c5169052801700040ba86c70371002600086d923ad000e00086d921050006007805100160004001803f03ea015c657801303aa074c9919251089e09bc2c840038012003c08080510002000c25192ef09cd004e005805100020a9414f82db0795003e0178003010e003c0098151033a3aec5e2946100ae35b2009c0510016000401f81f51b82006c02b88db0025006e0058051000229643c5827116ae05fcb23400f801e0004001802b080e010c01f8051001600040fa802f00ae006c074830c808735bc885402b80a2002c0008183007e4ba40218dc10ae6205c671808f07422dec901824100562574239404380160144000820509a64c946ad402f8012010c001800b005e03a4000805109ce003c02f8f071a6a2e3401f8f791cb6025c101874d14b23b7c02b881f0fc62bc202fc00100a2139c0048003001600bc01f8f79012e05fc02f40518012000c04280511a6a2c8ca398003001202140288d3516460404033800f000202542bf854105e90256001800901c6021602b8009010a019c0078003021a35b2042c00900ce003c0ae8003010a002c01780e9033e34d475d8b8d178a015c6b69133007e207c299838b06f2236c04a8457283e27e204ac7e30002003c001800b00ae28243108fbf257a0a1488e871d188e27d47e340678012019c04a810125590256001800900ce014475d8bc51a6a2c8c53d8f2b001e02140008335021e2e12033c00b0ae6003c0ae80090002010c01f8057141214cca3b881f0fc6236c4f18c891376028a02bc335001d010e0058573001e000c004802f081a00fc19a8f790726241201fc331001d009e2259050801f0004033800f004e00fc00484bd0006014469a8b2314fa3e7c53d8f2b010a04048099255012900fe013800b001200040018a13199600fc3628057029100fe00780430011009e01f800f0012000c0718026812b428c750888709ad00fe004800f0006014469a8b23001604e4a39802e801f002c000800f0f22029c01f8a29012a555a053c03f03d635b2007c0a7000200fc004800f0006021c00584bd015206343628151268a29f469a8cf3164615e429f88091eca002c000874d192e08dc0f690068153002400784bd04fe000a013c00b000228a4404890d0ae6009a053c001007e28a400588c5101224342b988d101472bbc502406d871e0df4377403f807e0004033c00b1f2d00fe004800f01a2000a007c00b00120004001802f001e139c93f8f7900ce28a411f803f00ae43eca1d825c807f002c007800100ce00fc11f40678012000c005802f001e000493f8f790f2207ac50f85b0801f002c00480010006003c5148ab300ce028c03640678002003c5148ab30012000c005802f01be028c000800b0012000c09a8d15014e236a007c00900060214005802f01d200040cf8ebb178a003c5098f79199610bc03390cf1cf20a34476853f081a2412007c0090006002c017800101be07ac00782c70231028e02b8d6c80df586c714406d8012000c005802f000204aa007c001143e1034005800301d6049c6b2400b8012003c0809483001500ce65589a71a463f1c47f873713ae27f2005c00b000200cca31806d014601bc198800a8147) (ReplayFast.packedGroup 6 0x4be404857301a604d416884c10eda26644b48a051402244c28887b9139900ae007802b025e12fc0be816502da1524104857b163e2c7479585b31a32169c792815f121508260be816512c5079e20189ff140a0e047fd41e58186003a0bec00f025e00ac061c89b018504be015812f02fa05940f581e502be003c2a48d3f163a368c68c8df507c2174c270838f105a03343f1942283cb0594485417d801e180c097c12f02db0594637412f8056003c0f580b38166002a05cd0c30a6d02ce44a8923177e38745dd8df5178e34b456c8387248229840368001912a1d542e485d30002582203cc125025607a4140820902da0bc402881e72bd900ae0078169005612fc03c85490166258c2bd8b1f163a3cac6748d190b4e02bc583815f2372093c4348f251ace0dbc5f7963a8167003ca068dc280f307ac004402b82d202b4015802f18a224f447f885710aa4b441b080650c4900be301800e805705a40f581d2801f017450d802f001e0b0c172807902260224059810f01de22644938bbd178e2efc7958adb1c3a1b9c03f802b0e864da4880880905ea02e2015c05d0112057c081810900563ebc17a40b394360b6c2af855913f63ea2007c02f14360174059800f1012450418f81b502ca05c40b480891132249c5de8bc7177e3cac56d8e1d0dce1d0c9b4807f05ea1c0405cc0a901460ad2059c0b302e202e419180de817300bc0f58700816700bc855403b934219da017ca1b005e00ec4048565228202cc295856d1fa202a405182d105a60a94138873d221102ce50d803b101206d401781132282059402e80b30112226c18d80b90aca130c09780a905a6390c0f695f0825f02cc2b28809143601742cc933713f614642488248816705a42ce403b80ba00bc08984c30636286c059816502d222543b6808902fa0734081815f0056062c01d810f03ca390c5de8bc71e563a3c09782f4807700bc089805d14360c6c059816502d205f40e68103112a02243b6818b02be130c99b853f228e0c2401d810922a900ee044889502be00ac261803b0fde1db47218bc7177e3a3c56d8a531c3a472c11b8239025e0f8412f8e8706f6372a0e6c56301be15b20bec05d01121db444a84c30a5614a44fd810903ca11d44939039177a2f1c5df8aad1e563a3c70e83a3070a39fc0e640b381aa017418d80b3020600bc2ce81131136057c044802b0eda130c50d8385072220b437787e30076152c31e8550822705f426a40b3863600bc2ce805d0eda286c2b180df045615b42cc889b011214ac29489fb0a4a042408984750926123c09f80b3195200ac85d90c71b063224421892703ca2ef45df8aad1e5638741d18385039b39b40e6402f8636286c02e83131012159405c914102ca05a444a8923177a2f1c5df8adb1c3a2f7c2d78555005e06d418f84c301124c544cc8c8526d239b43738f3312d225c45008bd3158226c45348b0f000e0ac4176431f8aca202450d805d02fa082c62a84c916c2140c2828d3b02e906d62b280df036a034c2b682d308be12444e0431381aa0c6c50d805d063e05a43b6889512462efc70e8bdf0aaa07ac08191050ac6037c26180890ada39b46c5847519e247b41898a4917b50c7e18d831f064707ac081431f80ba16743b6831b112a248c5df8e1d0b5e2eec6fa8bbd1e56286c2b180df0ada07ac88285271b1620b404484750fc618340648d4119e10c6e50d8230861f05c4416430d8d1e1a1c0ab833b09d50c2e2e4874f0c190bfe54a824b064d0bf6087905285eb0424809838516090b9651080df05b63e24292902285b728845f193368593053c07f890f1e450b1e0b89036858728840b890268573054415642b79d8603040c142b39882208c13882d085630dd41bb88ac855f05a408a811f04ed0ab607f90cc8227044c04780b708f50a9e047816b02ed02160a88084854305a404240d78256081c06b95b4853f04640a78efa80030004306419f82e2067a14bc5e303e900ee0af876d1afe173401d829715722adc7188b4519e613842d7812f1ca90a5e15b936707be438c3078293968a2a7a146c159241504ee095811d034e04ec1b241a7823a06f48588177041106660cc81a702da07d20e6c109039a0e445208b6f06e6403a143c39f020e0baa141c5c90eae07cc39a428183a2082209ad27303ea04d201dc35923a6055401d422b823a289c140822b19b6195a140ca270b324cdc26489fa84ff3674200420f825604d40bb82031dbe101410741d3823a069c04f8177024e05b404740bb823a034c13f4039815a04740b484a303a6130411f901b06ca0d9c42d82d5007202ea0e9c11d02d21e3c0ce8d6904fd02be07a9010810b074c05781850386047c042427f82d202b4047400982d200240e9811f021905162bd8b1f1e56169c5908f9f028a03d494e42798c3220a213bc1a902e204540bb85e30a3620f42bb4273a3222e4a134c14f023209960b9822d01260762116c085011e05bc0bb400b82e2047400581ff012605da029c1250225009e013822d0809009e06980fb043a009c093838300a61002013c0d301f6009c04389312511098e0c08095027e06141788d8884c305c431481150d4e20a20d0c1810342049c042408b8a5a039a000c001011509760008e3484b7000438540e180020382128c00124cd0906000871e847f00043b742318002)) (q (ReplayFast.packedGroup 6 0x38745ef8187101200d44168fd102e2028c3a68243098216bc2aa8c45133225a405792570af6291c6b3853f0a8238a45008a0508b6251c4dd83c7073e21743684035830e20240008119030204d444a8927177e38745e38d2d14a62ef4795800f023a001c506810915b2472492b9013216a58fc0b880a901ae0e1429f925108a23f443a683910481001e0628809000e285c01a4007800e07ac062800f026a000405380bb086e02f409280991c9a3a5415b40a7801e00040038dc3178e34b45de8f2b097e07ac0628809026a15cc069817f05a60b440f6826d04e2169c2bd80a72406081c10282030306076c0bb845f23ed0396404817102d6060c0488178818b003c09a800103d6061c25f80c501f603fc2a4857b163e2c745908f2b0b6634646798f9f17be169c0578f2502be56bc3b680892b4e28ca062c0c5030d0196358806500d2060c1a380e501f901960e0849f00ca35e20c3c00f000204d408c81e9023904d609a816f941a08420b6d0e3002e318c17581ef21fd05ae0b9818705a6080c0fa414b82d202ac3c7948d02de557ca9f4137815605a40a58138818715cc06980c2826b001c0078a4d164634446e1812f942e0842061c169236a20241598828804302bc26080e902ee428c1d2803d18e602343a68c63002e008411c4007800204642c781808003003c0008a17018622544918bc71a5a293400340bd862a07440c240bb897e22544918bc71a5a2b6c5de8f2b02da022405786e726de15042bd40a7912a248c5df8bdf097e4c5470e8bc71d1e1db404482bf19e208d45e08f9d039e46bc8f640078186029c0008a17141a003c05d8007025e02f4095813502d606140bb81d1026e209415281dd0a060cf209ac12b1012094404781af104a062205ec89512462efc5ef8e1d178e34b45de8f2b098202f405792570af6150409a40bd898222544918bbf17be38745e38d2d024a495c2bd8541026a02f4093809502d606141788fc307f220ec96840bb8002285c50680a7101215cc06980bb05a207ac092826d024e0972061c0a7000228340f582a0814f003c0008a170c06000450b800f014e001c06180088167049404a806903060d241a3838305ae0c0c11084010a5a328a053c0070012000450b8a0d0166003a003c001000707ac50640018006000440480070103059460b4007800600044048211001e0204053882d1fa205c43a6800703723a52003c89512562efc5ef8e1d178e2b6c26085af0aaa31144cc800701123ccc373834704be2f0403f91ed08b62d944a84007912a24ac5e38d2d18ea24fc0dd8969112a24ac5dd8df5178e34b45de8f2b140a28044dd83c710ba20ec439859f195e14c492b857b015e39042a0800718c612445e9900f05a625c44a48947027e1cac1e641bb8a6604940dd8d0904da3e040938221012a0bc40c240a7801e000c0008211112a24ac5df8bdf254e029c0e384bf10123f443a68e95133226f457c41c7912a24ac5e38d2d0a7e3a7a06bc24505a5029e001800f0002084404092a7216a05c444a892b178e34b45298bbd1e5604ac0538109074a0b5c06b813f02d636247e1853f049a08ac1e340d7825608340e39250814f003c001800104220204953812b216a22544958bc71a5a294c06b8185014e0bc4131853f049a1764115c87306c1035e09588092c7e025406b820d03ea1bdc9288203137a136c297919a8453034c2b9812704ba05dc0928317120a100448983948103000c00082470ae6202406980cb112a0b4c0f6800f045202041154247901215cc06982d32c7e09164c4820722a108ae25f876d1aed08a6069857315b204ac106421d8af22c745908df51f3e03c41e64001800600040b28f0a842305a4852420f8a66049415281d503a24624086882b048e0252000c0c5000100ae44b8f4e8003000c000816501d900060158001001e07a62a48895179100060158003001e0004953812b00f204ec651856f09b639da09dc09f195e133c09d409f83a6027c08680a703a20a9204fc1e9013e05dc18b84010786244c1ca91db07a90006007802b112a24ac5e38d2d249215345df8e1d177637d4107857f2482150c5308e01070a0e4402180010ddd066609582290331083e79b800e8413174c5b741998332083c6518211021a029c1788209072609ac1ae4211994602540fa83171c920d92107c127029a0e4c15e4209821a0bc46ce83f70c0208820bec21d012900ae015800f0a9205a449486a5205d03662db80d908d100ae0078b0700722792001c02b1012000c062803482db370c5df8bdf1c3a2f1c56d8897097e1db40448f330b5e097c15f903314860bb465b91ec818b0314007400380562024001803582ca20b2001c02b001e000c05d80cb1c1e2ef45e38bbf1e5634b470e8bdf015e495c0f5816d0af6128c260812b051600d20b6c12f0a7e150409a812b0516091401ac1772a7a09441b38185006a0a7209ac8950eda16bc2aa82bf06c504be0b88264819720240b4882c8177003c404857301a602ec168889512522ef45e38bbf1e5607ac6968bdf041e09b4260876d024e15ec15f899908ce120c9218a38800700ac0078197000605c444a8923178e2eec5df8d2d1bea38745ef812f03d6032c260876d0af60afc2aa85af24ae15047148e011ace055c1ac868d0d161ca403640cb824a202409580cb0421) (ReplayFast.packedGroup 6 0x1400088ed11ee047400e80171436158c32b820b18aa13242828dbd0a024ed443b9096802f042447788f70982160c56c8385163e2c745908b231e5631e46d18cf31a220e94a9582a903262cc4571839116de07cc3f88e7f0426005c33f854e803b000447b801d143645f200ec00111ee00d40f5801d015a1764014c31903bd007e44a9060803b2b64002c01d14260014000803b11ee066c85580d102d100765098005000200ec47b819b215605a447988ef11da0074051838f06fa007c4968bc7177e34b417c90ed17b601b44b7805e803f00a4674888b226a20e484c8bef17962f5c74282f90eae07cc3f88b1d16422bfc679896f088a00fc0ca401d823a00d403b8127029a022c15e4005800207ac0178005058607dc25e88990112007447a8549003e1d3414a818b02124fba00fca131dc500760f5800502e22014509800111da036c3588ee3192e32c432591ad133a143a002c02f03d6284c00088f705ca00740848385000a1e340b4882f003e494c027803880632b4c58f83430af20b7416c85432b9d007600088f7005e07ac00e878d05ca284c00088ed0072334403590c0803b00bc0f5800111ee0b9425e88f311de22641c28031000b12f444c8089006e23cc47788f7000a31e425e8089006e012400e8b21169215e47478adb0a86151c02d8dfb16dd016e63582e1201d00c61c28089006e0414079828f1d0e08bc54f8ad7168a0d249b48030809302247cf8e1d06924da400e80f30061001604484bd15a62c7c5a08347069215e49b480310a8e2dbc00280be806f182c149807e8063089c61982e2805f07ac509800111da00bc40280311dc6325c7d089bd13fa087c4ce9122806307ac0178171100a284c00088ed01b6047401886b10ad2328c6238ee3192e26f43268693024e0d9a017c1eb000223dc47788f305ca020c0178036803b4da4113801c806f000447b811d142623b43c68169047e046c616882f05aa15a400f8501080500be0148f2b18f200bc4968bc71a5a15fc17c8099107100be08480291e560e8c1c88385111644d441c909917ae3a1457182f90eae07cc3f88b1d1b462bfc109896f02aa1114abf4029963e2ef417c892d111620e2007d36903890006000800f005205940c64029801e000401b8f96801f00040178001142600dc3c88ee3000200dc3c88a1300520aac01b800f12522f1c69680290b06128c0008791031e284c00790b5105620043fd9189240a07549e8814925b500a60078029000200dc0c78a1303d606dc44c8927178e04245de8f2b0b4e0e147d78bbb1bea34b455687911056462437c89551a3a128c1e2857909e2151c0d5900f02b6082201dc1711426409a01bc00f2bfe00a60008029005f05948554029805e20240008a13061e00bc0008f97000200bc0148c470ad62e7c6694029801e000401780291eca37244048a13199602f464b877704e2401ca8b817501525792014c02f000207ac0148809188e26fc2b5803b283900a6000802f005207ac01b8a1300b649444ab89af134e27d40248d0880b70004017800f005207ac880805b028e02a401b88091426031416982d1017637bca0e883d00c2325c4ce859f185209f4960405b800200bc01481eb006e284c02d925112ae269c4b989f50d263bfa02dc001005e00a400781eb006e44044048a13018a25cc02d8eff0176507441e89bb192e26742cf869304fa14d2062ca13194e348a05dc80912e650741e38cb1192d00de4048a130ae6034c08e812d01d60b4c168891312a6476c2008d9d062e085c6f787771a3d00a601788090002284c0c08029017607ac092803709a2311c6e0856b04de0b4410d805b030a280417892a4817b049c0a68ed2806f04940148181032e2024509825b0126049c0a6826d05a20b34928857105de00dc3bb82168177202405d84d1188e18047da941c8177232405d80290302065c509836706be024c19589a71a46255c9288ca68177202450982f305de21049288c7f12e62802014c1811012284c2b980d305a205f40938e4504f6311c01440a79226380a017c001142600bc0b28c988103284c27387910256128201cc1690f1a284c9e69189105d00be017800114260204041803903a6028e051882b231225540c882fb1351028e5098c97137a0374657856f02c500e601c89e5001d026608483a309e60e9441a82e70b12543452e91528073000404084a30072026402640398002003c01c81f68133003c25984a7000202040418109001e24a45de8bc717762efc7958d2d1bea0e8c2bf82f909e614fca868bdb00622b7c1c283910dde017c3f8896f019220dc1bf40838132134462386010ad226fc0414099806a038c2ec4081801e24a45e38d2d0b0607ac005811d001202040008a13001e128c25d816112522efc70e8bbb1bea2f1c6968bbd1e560be4876890917b6150c807806d00be1fc44b780c910fe019c9b44081823a00d40f581d300ee049c0a6838301ce14b46e08ca304fd017e3f8828280771e0c01d403585e20bcc177810d19123d42003c11d01b6247402c805f024e021a000c0070002202404c8080800304d401a889b001e12fc0038a0d000202640b280fb01fe42d42a4876d011220b433287e3100a1be40af8d7f0b96087204cc13503ca00d60038a0d026a00040078119023a060444a8927177a2f1c5df8f2b1a5a))) (q (q (ReplayFast.packedGroup 6 0x285c855801921ea000447c8017001d0066001812e802f130444d80890289004600180d4801f000c0b28a17000223b408c893c8017000c0b28a17000223b4004c0ff127900160018165142e03ec4b140038002000c02e8005001223dc0b88173001e002c008843703460762008c00b000a000400488f702e605c44048003025602c410181c08017000c004800111ee05c40f5800a801f000c000800911ee05c4476800502e641ec007829700ad003e0028001001223dc01d800300ba05c40cb84bf19ae03945e3853f1a7900260028003000223b42b98009049a07ac004c003000a20242b980d305a6080c16883a1240609b4137817716b61e140c1845f05890016001805d0002001447b854902e2002c0048f15001e12fc21b857b1646344466b81eb0395003e0018001000a23dc0b8800b03d6003c3c780ce801f000c000800511ee3c540b8800b00ba00244028549112a383c5de8bc7177e3cac6968e1d17be02bc2bd9257096a003c1ab894106fa0e3c2dd882905d21d344c8860f0c0a01143978c5e801f468c5638e0106d60a1c809400b941a42d2004c001000a23dc00188ed03d60024055814b055d0026001818f0002001447b819f0302017425f854921910016001805d000a003c0088009141a06dc44a8e0f177a2f1c5df8f2b15b634b400584bf002e210c16e835701e22c4403a893f128e167c657857b25f611d42a180f5098d005e008800300ba0004002800f001228340db800b097e383c5e38d2d177a3cac02188f311de11ac2bd85430031002e08e813b0ade15a46579263034d0026001805d0022003c0028001001212fc00b813729ae2ef45e38ce91a5a15ec2a18547001603dc1d4930a802f004400488970006017425f8005001e00044768e0f177a2f1c7958ce90b662b6c696857b0a7e002c402817101b6019409c400b91de11ac00f4009800a000c02e8011001e0004005811d11de002444a8e0f177a2f1c5df8ce91a5a2f7c00b93150af6150c00f801d08d61d54b1d837d2901005e02e8e0f177a33a447784a3096a12a40d3801709e238a4700963d08d5005e095811d01720172008c00f0006284c3c88011002e20ac1e2918912aa0a12008c00f0006020485581691132000401d88f311de01740028cd7177a2f1c5df8f2b1a5a00442bd854300364bec16e835701ea0e7c588837f12962b7ca86401b8a86290400cd50d05b23ebc1cf80f52afd0046002800300ba003c04090ab02d2335c5de8f2b0b4e2efc70e8bbb1bea2f1c56d88990076000447988ef094a031c00892fb05ba0d5c07a83451a821822008c0c700ba129425885a718d629045b58e290022056c2e694650c121bf43b887f1077a1a22008c5c118c60dc41d1400f801e000c02e8011000a00047078bbd178e3cac63c81eb1a5a283485a857f248205c404c846a8023000c50981b70022000c3c88a13000a0174084800111da22640f590b5058e23bc47980170946137c1e284d3194626fc65989ff12e644742808ceb0152051c2058303065200c401e8061155a3cac76185a7074606fc0238290802f000c02640118006139c0f5804c800b000c0bf80050022283410740118006063c02e817f000a01e425f801b112a067c10c800119ae2f1c56d80b3021a053400b874d0021005e0e88d5f1b820142008ccd7177e2f7c5e38d2d097e00742bd40058006006c0028cd7178e34b402e8a4d031d00160bf800303d60662001c001000a20240018a1b036a23dc0b891408007001400088ed000623dc0b8817320f6171c01d8011002e00640e585e3086e05dc0568114803322543b68e0f177a2efc7958e1d0c0a18342d7835700e6468c8b385c106a1005e008800111da001400188f702e605c483d8809024a045413c800111da001400188f702e605c40088125022a00ec0cb81a50be602dc45984688023000400188f700762b64007c1eb02dd000e0028809000223b42b980d305a200442608003018609c413788950eda383c5df8e1d17be26644b48865140a281c50689cd190a228445e837d176a386c00780890239000e002801115b2000c0654011901215cc06982d1000223b450984090f72334a002c00111da005c0028a1b002223dc11840118ac6037c0e685990a4e362c28b848f0926562a002c01128e600448f3800480230094002854929122c8c688892d0002009447b8017000a05c40158ad9015a1524a448b1f1e5602bc5908cf3163a368c63c88f1098223b4444808d004209dc5b68261022a00443a68c41027e318c3cf801903de21341448232805704940d04025800a005c08e8ad90011007e2a18bef2a1a2514b1c401d990a0afc04d4017800a00044768017003a286c02a81cd0ac6037c2cc845f09de11342478493212e1aec4ff88bd072a079c294401d800a00ac00bc0170636005c0b88805000a0004260801d11e21524a448b1f163a2c847958c791b462f7c00f802f021202bc1d183a507a6009401b8c6505ce0ba44cd914b0eb21d941c28b80806f001400e802f03d628342a49489163e3cac08483a5202602bc5908cf30982005c00091a322ce2b1c0b6874d1dc500964768889011a00640088025035208f414c402f802e007400f81810241007e0028549003d0076002801702e2201400088ed01b604e43588ad9015a177c2f081eb026204f450680d8802f) (ReplayFast.packedGroup 6 0x32bc0258116803b0004253800f02ba00746b5900f177a2f1c5df8a851e563a3c70e80af00ce0c82010c119005d006600b8003001e006200ed133094e01ba00cc181001205cc40b812500a602540498127012e02f483592510ae215ac10b8def05de137429681d70e7a30044d54017802e1f8c0018019001e002c08c8009010a28441518eb724a200ac50089bf188d0066000815d11ee24a45e38bc51a5a34042c18dc50afe115c2538b00802f00040ae800300220464004800f010a207c5c98d2d0b06128c0058eb700550046ad68000800700040048003000f1f8c198811d01a615cc168826d04de08a2001c001023a0024069857302ba004440b891d1c360da4001800700022d0c40f4007823a034c2b980e901c1000e48e811d01a615cc00380a70b4a000c17b4011800200440ae928a8023000425180090022006400b800b06620eca00cc11d0012034c2b9890d1c360f0c45a91db1b3a0b2a00bc00102ba207c5c68d11172634b45c48f2b023a002406985730826377c2bf88ed0cfa241408481d88023000408e800901a615cc0138035014e038c420835f04460c5c209833103b1002600080110032035400e84c10042518c016800923422c7c5908f2b19e6005c01987eb004a00dc00092150b4e02bc52340378fc6342c0a78efd028632340bd946a804b000401987eb003a006406a8021001246845928d0116422f7c7cf8cf30982057444d82c1004900ce00080210032035401b8009800200640168d0b029e518c004402d8002006406a83ff0039008600080190042053c01640218002006406a801d098209d45c98d2d00163e6400c890d0232035400e80110546328c088401d80421f8c00c80391a16007450880d500163adc4fe8a05137e15d4246942a8043000401c802100320cd4019803b000207cc00c80d5004212f400e85491cba03e2019c00106f20e2c0198e84807701a404481428067006406a8021097a004400e8549006500e60008019004203543f6801d006f152418e40338af200c458e8da3051900c62bc8b1f1e5602bc2d38d668043006408c8021005f053c7bb40218042000400c8151005b0cd407640218002006408c8a11066a0cc47a28eb7005613446238caf050a24c47db8020805700045088032803b000400c8a11003a002c16487ed1d6e035448680210a7e0c72010c00113fe28144de89d710321cdc68f401d8002006406a807b00210066000815d00320074010800f0206085444a892d28320cd41c58379178e2efc3f581131d1e2b6c5ef8b6f098600964cc8bd9232900860008019066a11fc50781cc803f0cd4089401d8022006400dc00f0002285419a847f025226fc73784c519de27d4ab94019803213046a380010036006444b8895066209d4160808d11420074a068af4803b059c05680db123a04c428d817680330064a3b80010032006c446815d003a503412c401d8002006c00c801f0fd605740e48c2b11421f8c44c801d02ce00440058a090662036c48e8d7d0d661ac428d85df02ee0fcc4a982cf050a44741c489bd0536300c37b81e1298a25dc274401f80020574a3b881e803b00740004019800200843f587e70036057400c800b0662007c12b940d1d8e21244948549071634fc58f8b1d1e56368c00880af074a0e7c08383d3019a5412010c0010036057400c800b0662007c6098256803f000450487ed1bbe23b447b88ef10be5464421801f09a2311c26e8caf0ad22cd200fc001023a28240568365059e367418c8957195e210465189bb0a0d006e000815d125a50645e3838b06f21fac69680628033006c5c98d2d1a7e0004008801b171a3444494887f111600640058331176a2284504801f1022202c37b8955050a0644693401b800221fc445801900160044198815d103e0e2c1bc87e30fd63a145668a411142007c2a4913300360dbc5e38a531a5a27bc1ee90ed02b20c4200fca09123a35f409183f30ad2254c2878d26803300040ae87ed04ea1394a0c4011801635b4000800b00220cc42948a0f021e04940fc8fca8023004400c800f024a008400f802902fe0092014c5492ab100960b3891d03c6070c0208058804303440084019801635b40008019021e0cc43804019802212f400781250032007c0b38021172634b42c08f990a7e05fc48e81e300b2070a010c0010032007c0b3800b0022057440f87e311b624447df853f23822c8c68893e104b2232406d946b1081007e0008011003b51dc13a40198002002c00884bd02ba4324a3b853f04ea207c3f185b8802f00040ae80712c650046008800b02250046000800b02ba00442a48017098235b4a448aa307160de459187eb16de1a5200bc011001606045048017001e04942998019015a059c04381a902020bc45a58367044200b42688f811346045a00cc001002e002c0088a09053e236c0ae801904e6006e00088f111ea207c1c583790fd62dbc74285a3283e2ce44968b4718390066000891114120a7c2a4815d1bbe24a43f187eb178e2f147df8d2d1a02160487681c9094612cc80784f10aea11244bb85be802f002c0088d6d00021fb429d4011801600d400785331192236c0738841024e00a2007c3310001002e19a800080070604093814d189100060018a1702ca46ac0018165142e000485a400580fa463a000c00b000a00442a4800302ca)) (q (ReplayFast.packedGroup 6 0xa8c651809f195e147c6ce8d83035a3ac445e81dd1dca1ecc7084011801e004c001801f00122844007800b1d6e0044055879302a24f14a6281b102a608ea008c001000a007c00c87ed0016008c0af838b06f200947958027163a2c845918da31a3237d470e8fef2846004401585c90ba607ec34488fb076a3a82015c0050a92057c00c800f1d0a03346cc80308023001400180010046007c2a4815f0032031c25284b1002243f41b5830b066e0f6a013c0051a7e007a012c005163e34fa008c001168a38c4011801f02be1fb400c8e291c0200445e7889305ba097c37f894d0b75008e00280030012003c75b8a11003204ac273811906ce0a8c6558b53060227840de4021801e004a00fc00100060024508800f066a3adc00f895716a5007e00180091422328c05240198002002446a4017949a0012008c58527560062004c00300020044055833506620054000800506f20e2c00487ed003e0b045b78b93171a1d446968d11002e377a00fc00500120aa45e38d2d24921534a1a4017aa5611ac920401583722ff40064011800600140008413001e004400a8007002e0cd40608183003610dc15381328037000c00380c1030607c465684cf24c632bc99340178002003c0088007024a0cd4a3e4007800607540034015800600040048895001e0044069892d178a34043b38573066a07c491682d2802300041f480098002000c0078009066a0de400987ed002a23dc0af83f1002100560018793229e000c00083fb1412112c22685690a3e40c46448506801b000c0f8800d000e3b0a004c001000a00240078cd7178e2f146968d0107160de40098a1d03fa2dbc2c1857f0962150c80740138002000c19a81b903e2296415b8007001b000c0ea81f1056d002600280030002003c09584e7286200243c98255000e1fb400688f702be1524612400d8006047414090b102ed00260018001001e04ac27394310826074c47b8929178e2af4004874d14b20cd416f81b88013000c000800504aa094c0f680070fda3fba003c00303a24c8c0c295d8800b0174001c007002a000c50c80ef029e242a001c001000600342618009002a205c003856502e60b4c0f6815d112e004c198892d042a2f1c5df80891d1e2b6c70e8bdf046a00143a1834700fe18344cc81cf090e21ac3978a8517a225c200ac0010012001c2b28015143203bc23f856c802b00040078003001a130c003800902ba225c009892d178e2eec5df8adb1bea2f7c0028999133624fc0058a0f0a560f9c47b8db107160de42cf884309961fa44b5872f0619004e000800f000e00240098335141d00360008007001228540068335044900360038009142a006c17e40078012001c0b98817001600540b390d900020de41c58003001a001c25e800902ba225c49694192c4a2efa00ac00106f20e2c0068009000e05cc40b8003097a0574044889b003e053c79f85c7211a183495e8b490e5a4d4a006c01700060054003800f001a10dc00f81ca801b000419a8a090012001c0b98817001e053c6858eb71e7e069450289fd269a15c44dd8469191a003483585eb042d007e0688002802f0004004800702e6205c0078573123a338c6e982d104e20cd4004881714123a0c5028469267237ba00ac001001e04940038009000612f40ae947316422c9419a838b06f233cc6808533103e0a9495e81bf0e5a08ca003c001001e000c25e815d002e4ea42c1800b0fca1fa41c58b21164a1bbc6798bdf1a022a340038441079e12248db80f8800f00040018015002e002c0038a0b27521f943f4838b003e0ae43778aab151a2a5c25e858316423e7c6798e85163e003c004815d2b9a008403e8071039e14546b3844306da055c07a826714b50086000800f02ba002400184bd0dde2a5cae68ddd046e0d041838e3a803f000c25e858316423e7c007808911360eec67a40178002001c007800914220cd475b8017003d00761d48ea0802f000400a8009001e001c50883351d6e005c00e800301120de41c584bd02ba160cb0081fd164237743778cf31f3e0d0454b8237060e0c14100401f8c5e007c9288957059e050468f401f9422280450289bd299623fa00ec003011212f45c48b93171a3cac7478adb1a5a2d142bc92550a82007416c80230681007600080030112003c25e800905fe403a00bc0090ae6034c48680ff1c360f0c65491db1d36126c1654015800e235400040078002000c0ae947316462c946888d0127c2115c78e40038002007c000800700061304004815d002e003c13493a90b062c845918cf317be344457a838b04962db41bc87f70e5a1cac07c8233132a005408540178002001c00184c10012057400b801d02324ea42c187e50fd22c7c5908b25001e3cac6798bdf1a0202142ad833507162f345ec8a0b05461bbc54b8a8d004211d44ac95cd08ba30d46328107039d0086004844f195e163200ec00100061304003801711a9006634785851ac1005e000858316462c946888d010ab62bd2003c0010006002400393a88007005c0048173001e000c0568167022a05dc08f85e30c4a21542bb40038032005c010800f0012205c0058621000637145918d11004a24b2001c001002e002440b8003003200840058621001e0e2c1bc8025125a299c5e392bd1a5a1cb439485830afe150400e402594120a146238d2712ee) (q (ReplayFast.packedGroup 5 0x4022826d00c900060038037007a226c017801f00d20024002803b00ea335c0008077004e00945e38bbf17b2403c56d8bdf12b2116c1a44009800e00dc01e889b005e007c00b806300d200541d480571692183a003c00b001e0024021804500ca001c03d8067001a09b401882d30096018429f925119b611940098e0f178e34b400d4013801600e40278a0b002634244dd846880130064016802b001200ec03b86ef003a00cc591401d80de021c700802500390066004808d00810026007800b0072013c04480291416002400c8059006a018c050802300e201b415287e305763b946574059801635b401c849f00be0056007802b001600b4014808900b22c946808b2117be3e7c58f8c79003e00e46b6804f005e226c03b8015133626643f184cb002618b42c4405b937a01e202ac05b13f900ee5c680339a22383c496803b007a225c03f402981fe00e4019808f00520152046cb93011734b402e4089807203b202fc03d011101060008af5178e34b402f4029808205da002c02900090026004822c8007002400183fc811300240a140878a9a0012000c2c10001021600180090771020e00180090d01020600280090f3901fe00481fe80fb000c0c7407b800607c203cc0032bcd01de536800080eb5564002407380062962038cf6b000101be924800480db000c0ee406b800650c2033c0030371019600181b280c700240d4406180062ff202fd1ff0009017669f800480b700244884059a342001202bcb2700090156001819c80a7002440840518012202a027c0091a150136004891c8097000c65640498006139a023c003078901160048816808700240b940418006024201fc003030500f600180aa807700240b340398012053a01bc003025500d600481008067002406d4031816a0012017c767000100b61c5800080570de400040278a8e0012012c5430009008e00181d0803f12fc002401d8afe001200dc57d000900662a48004802f000c04e4015903e0002009c0090d6100460008005086e0cc40e58009800200140018009001e00440098151066a0e2c1bc8a0b01da005415684bf0fda46840af854915462c743a88da31a323fbca1180cd234d005600180130156003c00a4013800a00041bc838b00360044009889b097e00643b38017163e2c847958e1d17be169c05794651332359c74285c912d625b400e8604802f004400b8012803700040018009121a03fc0078019066a006c2b980d303e2386c74d88c123b5006e00080050022004c25f87670fda4a2a009c0050002004c0088767001e0cd4ad9801a8027000400280030012243408c8011001e006419a801b1416) (ReplayFast.packedGroup 3 0x6000402e8006800734b45e380028003013400040038006003466b8004800300040024003807a000a002c037000700340038009000223b4026801312510006006800b0002003c00180051afa02140418cd70102015c5e34005800a001c006801119ae004e0458bc680130004007804900d6004c00480030016000465580550016001c00480010092016a009c0030016003c0008f2919ed0036001800b000200240278eb7140a27f428589bd008e01cc69140038002002c007805100a601cc00140098002002c504400780020082002c07d0003002c0078007007e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700635 : (runProg 6 (evenMask 217) (s700635,get4 s700635 0) p700635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  intro h16 h24 h30 h40 h46 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s700635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z2414 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z538 u9 9),(R u127 Z3260 127),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1195,Z3896,Z1195,Z1195⟩,Z1834⟩,⟨⟨Z157,Z2635,Z157,Z157⟩,⟨(R Z666 u73 73),Z3397,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u25 Z1353 25),Z1994⟩,⟨⟨Z263,Z2816,Z263,Z263⟩,⟨(R Z934 u81 81),Z3559,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u89 Z1478 89),(R u41 Z2121 41)⟩,⟨⟨Z345,(R u127 Z3043 127),Z345,Z345⟩,⟨Z1070,Z3753,Z1070,Z1070⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2260⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2466,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z569,Z3303,Z569,Z569⟩,Z1238,(R Z1865 u116 116)⟩,⟨⟨Z180,Z2681,Z180,Z180⟩,⟨(R (R Z721 u80 80) u110 110),Z3437,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1392,Z2017⟩,⟨⟨Z285,Z2840,Z285,Z285⟩,⟨Z980,Z3616,Z980,Z980⟩,Z1537,(R u41 Z2172 41)⟩,⟨⟨Z382,Z3088,Z382,Z382⟩,⟨(R (R Z1118 u24 24) u54 54),Z3776,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1724,(R u46 (R u41 Z2277 41) 46)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z599,Z3324,Z599,Z599⟩,(R u25 Z1256 25),(R Z1897 u33 33)⟩,⟨⟨(R u1 Z199 1),(R u118 Z2762 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z763,Z3489,Z763,Z763⟩,Z1413,Z2062⟩,⟨⟨Z302,Z2957,Z302,Z302⟩,⟨(R Z1010 u24 24),Z3653,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1555,(R u105 Z2208 105)⟩,⟨⟨Z470,Z3139,Z470,Z470⟩,⟨(R u118 Z1139 118),Z3829,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z1761 u97 97),(R u46 Z2333 46)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2578 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z632,Z3355,Z632,Z632⟩,(R u89 Z1316 89),Z1951⟩,⟨⟨(R u65 Z237 65),(R u118 Z2781 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z898,Z3524,Z898,Z898⟩,Z1437,Z2078⟩,⟨⟨Z321,Z2991,Z321,Z321⟩,⟨(R Z1038 u116 116),Z3697,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1587,Z2237⟩,⟨⟨Z504,(R u118 Z3202 118),Z504,Z504⟩,⟨(R Z1172 u24 24),Z3861,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1797,(R u46 Z2354 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z2418 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z546,(R u127 Z3291 127),Z546,Z546⟩,⟨Z1199,Z3902,Z1199,Z1199⟩,(R Z1841 u40 40)⟩,⟨⟨Z161,Z2639,Z161,Z161⟩,⟨Z676,Z3417,Z676,Z676⟩,(R u25 Z1357 25),(R Z1999 u40 40)⟩,⟨⟨Z267,Z2820,Z267,Z267⟩,⟨Z943,Z3581,Z943,Z943⟩,(R u89 Z1485 89),(R u41 Z2125 41)⟩,⟨⟨Z349,Z3052,Z349,Z349⟩,⟨Z1078,Z3759,Z1078,Z1078⟩,Z1643,Z2264⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2483 u80 80) u110 110),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z580,Z3307,Z580,Z580⟩,Z1242,(R Z1869 u116 116)⟩,⟨⟨Z184,(R u49 Z2699 49),Z184,Z184⟩,⟨Z741,Z3447,Z741,Z741⟩,Z1401,Z2022⟩,⟨⟨Z289,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z289,Z289⟩,⟨(R Z986 u81 81),Z3620,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1541,(R u41 Z2181 41)⟩,⟨⟨Z389,Z3101,Z389,Z389⟩,⟨Z1124,Z3793,Z1124,Z1124⟩,Z1729,(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2526 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z607,Z3328,Z607,Z607⟩,(R u89 Z1272 89),Z1906⟩,⟨⟨(R u1 Z206 1),(R u118 Z2769 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z768,Z3498,Z768,Z768⟩,Z1425,Z2066⟩,⟨⟨Z306,Z2962,Z306,Z306⟩,⟨(R Z1015 u24 24),Z3660,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1561,(R u105 Z2212 105)⟩,⟨⟨Z474,(R u127 Z3146 127),Z474,Z474⟩,⟨Z1159,Z3843,Z1159,Z1159⟩,Z1770,(R u46 Z2340 46)⟩⟩,⟨⟨⟨Z141,(R u49 Z2589 49),Z141,Z141⟩,⟨(R Z643 u9 9),Z3363,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1320 89),Z1957⟩,⟨⟨Z247,(R u118 Z2785 118),Z247,Z247⟩,⟨Z902,Z3531,Z902,Z902⟩,Z1441,Z2082⟩,⟨⟨Z330,Z2999,Z330,Z330⟩,⟨Z1042,Z3704,Z1042,Z1042⟩,(R u127 Z1594 127),Z2241⟩,⟨⟨(R Z509 u73 73),(R u127 Z3243 127),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1179,Z3866,Z1179,Z1179⟩,Z1801,Z2387⟩⟩⟩,⟨⟨⟨⟨Z35,(R u127 Z2425 127),Z35,Z35⟩,⟨Z556,(R u127 Z3295 127),Z556,Z556⟩,⟨Z1230,Z3908,Z1230,Z1230⟩,Z1845⟩,⟨⟨Z172,Z2643,Z172,Z172⟩,⟨(R (R Z692 u16 16) u30 30),Z3424,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u89 Z1370 89),Z2003⟩,⟨⟨Z272,(R u127 Z2827 127),Z272,Z272⟩,⟨(R Z960 u17 17),Z3594,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1492 89),(R u105 Z2146 105)⟩,⟨⟨Z353,(R Z3073 u64 64),Z353,Z353⟩,⟨(R Z1090 u81 81),Z3763,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R Z1653 u80 80),Z2268⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2487 u80 80) u110 110),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z587 u16 16),Z3316,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1246,Z1874⟩,⟨⟨Z188,(R u118 (R u113 Z2712 113) 118),Z188,Z188⟩,⟨(R Z745 u16 16),Z3456,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1405,Z2027⟩,⟨⟨Z293,(R u118 Z2869 118),Z293,Z293⟩,⟨Z992,Z3639,Z992,Z992⟩,Z1545,(R u41 Z2185 41)⟩,⟨⟨Z398,Z3105,Z398,Z398⟩,⟨(R u118 Z1128 118),Z3803,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1750,(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z113,(R Z2548 u54 54),Z113,Z113⟩,⟨Z615,Z3337,Z615,Z615⟩,Z1288,(R Z1920 u97 97)⟩,⟨⟨Z218,(R u118 Z2773 118),Z218,Z218⟩,⟨(R Z774 u80 80),Z3506,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1429,Z2070⟩,⟨⟨Z310,(R Z2971 u57 57),Z310,Z310⟩,⟨Z1020,Z3670,Z1020,Z1020⟩,(R Z1576 u63 63),Z2229⟩,⟨⟨Z496,(R (R (R Z3180 u30 30) u54 54) u64 64),Z496,Z496⟩,⟨Z1163,Z3850,Z1163,Z1163⟩,Z1775,(R u46 Z2344 46)⟩⟩,⟨⟨⟨Z149,(R u113 Z2613 113),Z149,Z149⟩,⟨Z648,Z3378,Z648,Z648⟩,(R u89 Z1324 89),(R u118 Z1966 118)⟩,⟨⟨Z255,Z2791,Z255,Z255⟩,⟨Z921,Z3538,Z921,Z921⟩,Z1447,(R u105 Z2101 105)⟩,⟨⟨Z334,(R (R Z3025 u57 57) u63 63),Z334,Z334⟩,⟨Z1050,Z3726,Z1050,Z1050⟩,(R u127 Z1598 127),Z2246⟩,⟨⟨Z518,(R u127 Z3248 127),Z518,Z518⟩,⟨Z1183,Z3871,Z1183,Z1183⟩,(R Z1813 u97 97),Z2400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2430,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z564 u73 73),(R u127 Z3299 127),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1234,Z3914,Z1234,Z1234⟩,Z1853⟩,⟨⟨Z176,Z2647,Z176,Z176⟩,⟨Z714,Z3432,Z714,Z714⟩,(R u89 Z1380 89),Z2012⟩,⟨⟨Z281,(R u127 Z2831 127),Z281,Z281⟩,⟨Z969,Z3612,Z969,Z969⟩,Z1530,(R u105 Z2153 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3077 u64 64),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1095,Z3769,Z1095,Z1095⟩,(R Z1657 u80 80),Z2272⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z591 u16 16),Z3320,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1250,Z1886⟩,⟨⟨Z192,(R u113 Z2719 113),Z192,Z192⟩,⟨(R Z749 u16 16),Z3464,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1409,Z2058⟩,⟨⟨Z297,(R u118 Z2881 118),Z297,Z297⟩,⟨Z999,Z3647,Z999,Z999⟩,Z1550,(R u105 Z2198 105)⟩,⟨⟨(R Z403 u80 80),(R (R Z3131 u57 57) u63 63),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1133,Z3825,Z1133,Z1133⟩,Z1754,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2557 113),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z620,Z3343,Z620,Z620⟩,(R u25 Z1296 25),(R u46 Z1929 46)⟩,⟨⟨(R u65 Z227 65),(R u118 Z2777 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z894,Z3514,Z894,Z894⟩,Z1433,Z2074⟩,⟨⟨Z317,Z2986,Z317,Z317⟩,⟨Z1029,Z3682,Z1029,Z1029⟩,(R u127 Z1583 127),Z2233⟩,⟨⟨Z500,Z3191,Z500,Z500⟩,⟨Z1168,Z3856,Z1168,Z1168⟩,(R Z1786 u33 33),(R u46 Z2348 46)⟩⟩,⟨⟨⟨Z153,(R u113 Z2617 113),Z153,Z153⟩,⟨Z658,Z3392,Z658,Z658⟩,(R u25 Z1343 25),Z1989⟩,⟨⟨Z259,Z2803,Z259,Z259⟩,⟨Z925,Z3543,Z925,Z925⟩,(R u25 Z1464 25),Z2117⟩,⟨⟨Z341,Z3033,Z341,Z341⟩,⟨Z1057,Z3742,Z1057,Z1057⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2256⟩,⟨⟨Z530,(R u127 Z3256 127),Z530,Z530⟩,⟨Z1187,Z3877,Z1187,Z1187⟩,Z1820,Z2410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2415,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z543,(R u127 Z3261 127),Z543,Z543⟩,⟨Z1196,Z3897,Z1196,Z1196⟩,Z1838⟩,⟨⟨Z158,Z2636,Z158,Z158⟩,⟨(R Z669 u73 73),Z3399,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u25 Z1354 25),Z1995⟩,⟨⟨Z264,Z2817,Z264,Z264⟩,⟨Z936,Z3560,Z936,Z936⟩,(R u89 Z1479 89),(R u46 (R u41 Z2122 41) 46)⟩,⟨⟨Z346,(R u127 Z3044 127),Z346,Z346⟩,⟨Z1071,Z3755,Z1071,Z1071⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2261⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2467,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z573,Z3304,Z573,Z573⟩,Z1239,Z1866⟩,⟨⟨Z181,(R u49 Z2692 49),Z181,Z181⟩,⟨(R Z722 u110 110),Z3439,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1394,Z2018⟩,⟨⟨Z286,(R (R (R Z2861 u40 40) u54 54) u64 64),Z286,Z286⟩,⟨Z981,Z3617,Z981,Z981⟩,Z1538,(R u41 Z2173 41)⟩,⟨⟨Z383,Z3094,Z383,Z383⟩,⟨(R (R (R Z1119 u24 24) u30 30) u54 54),Z3778,(R (R (R Z1119 u24 24) u30 30) u54 54),(R (R (R Z1119 u24 24) u30 30) u54 54)⟩,Z1725,(R u46 (R u41 Z2281 41) 46)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z600,Z3325,Z600,Z600⟩,(R u25 Z1257 25),Z1899⟩,⟨⟨(R u1 Z200 1),(R u118 Z2763 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z764,Z3493,Z764,Z764⟩,Z1414,Z2063⟩,⟨⟨Z303,Z2958,Z303,Z303⟩,⟨(R Z1011 u24 24),Z3654,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1556,(R u105 Z2209 105)⟩,⟨⟨Z471,Z3140,Z471,Z471⟩,⟨(R u118 Z1140 118),Z3830,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z1762 u97 97),(R u46 Z2337 46)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u49 Z2579 49),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z633,Z3357,Z633,Z633⟩,(R u89 Z1317 89),(R u118 Z1953 118)⟩,⟨⟨(R u65 Z238 65),(R u118 Z2782 118),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z899,Z3525,Z899,Z899⟩,Z1438,Z2079⟩,⟨⟨Z326,(R Z2994 u121 121),Z326,Z326⟩,⟨(R Z1039 u116 116),Z3699,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u127 Z1588 127),Z2238⟩,⟨⟨Z505,(R Z3207 u110 110),Z505,Z505⟩,⟨(R Z1173 u24 24),Z3862,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1798,Z2382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z2422 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z547,(R u127 Z3292 127),Z547,Z547⟩,⟨Z1200,Z3903,Z1200,Z1200⟩,Z1842⟩,⟨⟨Z162,Z2640,Z162,Z162⟩,⟨(R u46 Z678 46),Z3418,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1366,(R Z2000 u40 40)⟩,⟨⟨Z268,(R u127 Z2821 127),Z268,Z268⟩,⟨Z946,Z3586,Z946,Z946⟩,(R u89 Z1486 89),(R u41 Z2126 41)⟩,⟨⟨Z350,Z3060,Z350,Z350⟩,⟨Z1082,Z3760,Z1082,Z1082⟩,Z1645,Z2265⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2484 u80 80) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z581,Z3308,Z581,Z581⟩,Z1243,(R Z1870 u116 116)⟩,⟨⟨Z185,(R u49 Z2700 49),Z185,Z185⟩,⟨Z742,Z3449,Z742,Z742⟩,Z1402,Z2024⟩,⟨⟨Z290,(R (R (R Z2865 u24 24) u40 40) u64 64),Z290,Z290⟩,⟨(R Z988 u81 81),Z3632,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1542,(R u41 Z2182 41)⟩,⟨⟨Z391,(R Z3102 u116 116),Z391,Z391⟩,⟨(R u118 Z1125 118),Z3794,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1736 u33 33),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2530 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z612 u80 80),Z3331,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1273 89),Z1911⟩,⟨⟨(R u1 Z207 1),(R u118 Z2770 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z771 u80 80),Z3500,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1426,Z2067⟩,⟨⟨Z307,Z2964,Z307,Z307⟩,⟨Z1016,Z3665,Z1016,Z1016⟩,Z1567,Z2221⟩,⟨⟨(R Z480 u9 9),(R u127 Z3147 127),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1160,Z3847,Z1160,Z1160⟩,Z1771,(R u46 Z2341 46)⟩⟩,⟨⟨⟨Z146,(R u49 Z2591 49),Z146,Z146⟩,⟨(R Z644 u9 9),Z3366,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u89 Z1321 89),(R u118 Z1960 118)⟩,⟨⟨Z249,(R u118 Z2786 118),Z249,Z249⟩,⟨(R Z907 u17 17),Z3533,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1442,(R u41 Z2085 41)⟩,⟨⟨Z331,Z3007,Z331,Z331⟩,⟨Z1044,Z3706,Z1044,Z1044⟩,(R u127 Z1595 127),Z2242⟩,⟨⟨(R Z510 u73 73),(R u127 Z3245 127),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1180,Z3868,Z1180,Z1180⟩,Z1808,Z2389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2426,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z557,(R u127 Z3296 127),Z557,Z557⟩,⟨Z1231,Z3909,Z1231,Z1231⟩,Z1846⟩,⟨⟨Z173,Z2644,Z173,Z173⟩,⟨Z702,Z3427,Z702,Z702⟩,(R u89 Z1371 89),Z2006⟩,⟨⟨Z275,(R u127 Z2828 127),Z275,Z275⟩,⟨(R Z962 u17 17),Z3608,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1497,(R u105 Z2147 105)⟩,⟨⟨Z354,(R Z3074 u64 64),Z354,Z354⟩,⟨(R Z1091 u81 81),Z3764,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1654,Z2269⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2490 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z588 u16 16),Z3317,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1247,Z1875⟩,⟨⟨Z189,(R u118 (R u113 Z2713 113) 118),Z189,Z189⟩,⟨(R Z746 u16 16),Z3460,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1406,Z2028⟩,⟨⟨Z294,(R u118 Z2870 118),Z294,Z294⟩,⟨Z993,Z3641,Z993,Z993⟩,Z1546,(R u41 Z2186 41)⟩,⟨⟨(R Z400 u80 80),Z3113,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1129,Z3818,Z1129,Z1129⟩,Z1751,(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u118 (R u113 Z2553 113) 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z616 u80 80),Z3339,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1290 25),(R Z1922 u97 97)⟩,⟨⟨(R u65 Z221 65),(R u118 Z2774 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z775 u80 80),Z3509,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1430,Z2071⟩,⟨⟨Z314,Z2983,Z314,Z314⟩,⟨Z1021,Z3672,Z1021,Z1021⟩,(R Z1579 u63 63),Z2230⟩,⟨⟨Z497,(R u118 Z3186 118),Z497,Z497⟩,⟨Z1164,Z3852,Z1164,Z1164⟩,Z1782,(R u46 Z2345 46)⟩⟩,⟨⟨⟨Z150,(R u113 Z2614 113),Z150,Z150⟩,⟨Z652,Z3380,Z652,Z652⟩,Z1340,(R u118 Z1969 118)⟩,⟨⟨Z256,Z2793,Z256,Z256⟩,⟨Z922,Z3539,Z922,Z922⟩,(R u25 Z1458 25),(R u105 Z2102 105)⟩,⟨⟨Z335,(R u127 Z3030 127),Z335,Z335⟩,⟨Z1051,Z3729,Z1051,Z1051⟩,(R u127 Z1599 127),Z2247⟩,⟨⟨Z519,(R u127 Z3249 127),Z519,Z519⟩,⟨Z1184,Z3872,Z1184,Z1184⟩,(R Z1815 u97 97),(R Z2403 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2435,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z565,(R u127 Z3300 127),Z565,Z565⟩,⟨Z1235,Z3915,Z1235,Z1235⟩,Z1857⟩,⟨⟨Z177,Z2648,Z177,Z177⟩,⟨(R Z718 u80 80),Z3433,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u89 Z1381 89),Z2013⟩,⟨⟨Z282,Z2832,Z282,Z282⟩,⟨Z970,Z3613,Z970,Z970⟩,Z1534,(R Z2169 u110 110)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3078 u64 64),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1101,Z3771,Z1101,Z1101⟩,(R Z1658 u80 80),Z2273⟩⟩,⟨⟨⟨Z87,(R u113 Z2506 113),Z87,Z87⟩,⟨Z593,Z3321,Z593,Z593⟩,Z1251,Z1887⟩,⟨⟨Z193,(R u113 Z2720 113),Z193,Z193⟩,⟨Z750,Z3465,Z750,Z750⟩,Z1410,Z2059⟩,⟨⟨Z298,(R u118 Z2882 118),Z298,Z298⟩,⟨Z1003,Z3649,Z1003,Z1003⟩,Z1551,(R u105 Z2199 105)⟩,⟨⟨(R Z404 u80 80),(R u127 Z3133 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u118 Z1134 118),Z3826,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z1755,(R Z2326 u110 110)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2558 113),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z621,Z3345,Z621,Z621⟩,(R u25 Z1297 25),(R u46 Z1933 46)⟩,⟨⟨(R u65 Z231 65),(R u118 Z2778 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z895,Z3515,Z895,Z895⟩,Z1434,Z2075⟩,⟨⟨Z318,Z2987,Z318,Z318⟩,⟨Z1032,Z3684,Z1032,Z1032⟩,Z1584,Z2234⟩,⟨⟨Z501,(R u118 Z3193 118),Z501,Z501⟩,⟨(R Z1169 u24 24),Z3857,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1789 u33 33),(R u46 Z2349 46)⟩⟩,⟨⟨⟨Z154,(R Z2626 u116 116),Z154,Z154⟩,⟨Z659,Z3393,Z659,Z659⟩,(R u25 Z1344 25),Z1990⟩,⟨⟨Z260,Z2806,Z260,Z260⟩,⟨(R Z931 u81 81),Z3553,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u25 Z1465 25),(R u46 (R u41 Z2118 41) 46)⟩,⟨⟨Z342,Z3034,Z342,Z342⟩,⟨Z1058,Z3745,Z1058,Z1058⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2257⟩,⟨⟨Z531,(R u127 Z3257 127),Z531,Z531⟩,⟨Z1191,Z3879,Z1191,Z1191⟩,Z1821,(R u127 Z2411 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z2416 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z544,(R u127 Z3262 127),Z544,Z544⟩,⟨Z1197,Z3898,Z1197,Z1197⟩,(R Z1839 u40 40)⟩,⟨⟨Z159,Z2637,Z159,Z159⟩,⟨(R Z670 u73 73),Z3412,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u25 Z1355 25),Z1997⟩,⟨⟨Z265,(R u127 Z2818 127),Z265,Z265⟩,⟨Z941,Z3561,Z941,Z941⟩,(R u89 Z1480 89),(R u46 (R u41 Z2123 41) 46)⟩,⟨⟨Z347,Z3045,Z347,Z347⟩,⟨Z1072,Z3756,Z1072,Z1072⟩,Z1634,Z2262⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2478,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z575,Z3305,Z575,Z575⟩,Z1240,(R Z1867 u116 116)⟩,⟨⟨Z182,(R u49 Z2693 49),Z182,Z182⟩,⟨(R (R Z723 u80 80) u110 110),Z3445,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,Z1399,Z2019⟩,⟨⟨Z287,(R (R (R Z2862 u24 24) u54 54) u64 64),Z287,Z287⟩,⟨(R Z983 u81 81),Z3618,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1539,(R u41 Z2174 41)⟩,⟨⟨Z385,(R Z3099 u116 116),Z385,Z385⟩,⟨(R (R (R Z1121 u24 24) u30 30) u54 54),Z3780,(R (R (R Z1121 u24 24) u30 30) u54 54),(R (R (R Z1121 u24 24) u30 30) u54 54)⟩,Z1727,(R u46 (R u41 Z2282 41) 46)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2524 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z601,Z3326,Z601,Z601⟩,(R u25 Z1261 25),Z1900⟩,⟨⟨(R u1 Z201 1),(R u118 Z2764 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z765,Z3495,Z765,Z765⟩,Z1415,Z2064⟩,⟨⟨Z304,Z2959,Z304,Z304⟩,⟨(R Z1012 u24 24),Z3656,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1558,(R u105 Z2210 105)⟩,⟨⟨Z472,Z3141,Z472,Z472⟩,⟨Z1142,Z3831,Z1142,Z1142⟩,(R Z1763 u97 97),(R u46 Z2338 46)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2586 49),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z634,Z3359,Z634,Z634⟩,(R u89 Z1318 89),Z1954⟩,⟨⟨(R u65 Z239 65),(R u118 Z2783 118),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z900,Z3527,Z900,Z900⟩,Z1439,Z2080⟩,⟨⟨Z328,(R Z2996 u121 121),Z328,Z328⟩,⟨(R Z1040 u116 116),Z3701,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u127 Z1589 127),Z2239⟩,⟨⟨(R Z507 u73 73),(R u127 Z3240 127),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1175,Z3863,Z1175,Z1175⟩,Z1799,Z2384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2423,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z548,(R u127 Z3293 127),Z548,Z548⟩,⟨Z1228,Z3904,Z1228,Z1228⟩,(R Z1843 u40 40)⟩,⟨⟨Z164,Z2641,Z164,Z164⟩,⟨(R u46 Z680 46),Z3420,(R u46 Z680 46),(R u46 Z680 46)⟩,(R u89 Z1368 89),(R Z2001 u40 40)⟩,⟨⟨Z269,(R u127 Z2822 127),Z269,Z269⟩,⟨Z953,Z3589,Z953,Z953⟩,(R u89 Z1490 89),(R u41 Z2127 41)⟩,⟨⟨Z351,Z3066,Z351,Z351⟩,⟨Z1083,Z3761,Z1083,Z1083⟩,Z1647,Z2266⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2485 u80 80) u110 110),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z585,Z3309,Z585,Z585⟩,Z1244,Z1871⟩,⟨⟨Z186,(R Z2705 u54 54),Z186,Z186⟩,⟨Z743,Z3452,Z743,Z743⟩,Z1403,Z2025⟩,⟨⟨Z291,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z291,Z291⟩,⟨Z989,Z3633,Z989,Z989⟩,Z1543,(R u41 Z2183 41)⟩,⟨⟨Z392,(R Z3103 u116 116),Z392,Z392⟩,⟨Z1126,Z3799,Z1126,Z1126⟩,(R Z1737 u33 33),(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u49 Z2531 49),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z613 u80 80),Z3333,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1277 89),Z1912⟩,⟨⟨(R u1 Z211 1),(R u118 Z2771 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z772 u80 80),Z3503,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1427,Z2068⟩,⟨⟨Z308,(R Z2969 u57 57),Z308,Z308⟩,⟨Z1017,Z3666,Z1017,Z1017⟩,Z1570,Z2223⟩,⟨⟨(R Z483 u9 9),(R Z3156 u121 121),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1161,Z3848,Z1161,Z1161⟩,Z1772,(R u46 Z2342 46)⟩⟩,⟨⟨⟨Z147,Z2600,Z147,Z147⟩,⟨Z646,Z3372,Z646,Z646⟩,(R u89 Z1322 89),(R u118 Z1962 118)⟩,⟨⟨Z250,Z2787,Z250,Z250⟩,⟨(R Z908 u17 17),Z3534,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1443,(R u41 Z2090 41)⟩,⟨⟨Z332,Z3009,Z332,Z332⟩,⟨Z1045,Z3716,Z1045,Z1045⟩,Z1596,Z2243⟩,⟨⟨Z512,(R u127 Z3246 127),Z512,Z512⟩,⟨Z1181,Z3869,Z1181,Z1181⟩,Z1809,Z2391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u127 Z2427 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z560 u73 73),(R u127 Z3297 127),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1232,Z3910,Z1232,Z1232⟩,Z1848⟩,⟨⟨Z174,Z2645,Z174,Z174⟩,⟨Z703,Z3428,Z703,Z703⟩,(R u89 Z1378 89),Z2007⟩,⟨⟨Z276,Z2829,Z276,Z276⟩,⟨Z967,Z3610,Z967,Z967⟩,Z1528,(R u105 Z2151 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3075 u64 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1093 u81 81),Z3765,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1655 u80 80),Z2270⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2491 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z589,Z3318,Z589,Z589⟩,Z1248,Z1880⟩,⟨⟨Z190,(R u118 (R u113 Z2714 113) 118),Z190,Z190⟩,⟨(R Z747 u16 16),Z3462,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1407,Z2029⟩,⟨⟨Z295,Z2876,Z295,Z295⟩,⟨Z997,Z3642,Z997,Z997⟩,Z1547,Z2195⟩,⟨⟨(R Z401 u80 80),Z3114,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u118 Z1130 118),Z3821,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z1752,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u118 (R u113 Z2554 113) 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z617 u80 80),Z3340,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u25 Z1291 25),(R Z1923 u97 97)⟩,⟨⟨(R u65 Z225 65),(R u118 Z2775 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z776,Z3510,Z776,Z776⟩,Z1431,Z2072⟩,⟨⟨Z315,Z2984,Z315,Z315⟩,⟨Z1023,Z3679,Z1023,Z1023⟩,Z1581,Z2231⟩,⟨⟨Z498,Z3188,Z498,Z498⟩,⟨Z1166,Z3854,Z1166,Z1166⟩,Z1783,(R u46 Z2346 46)⟩⟩,⟨⟨⟨Z151,(R u113 Z2615 113),Z151,Z151⟩,⟨Z653,Z3384,Z653,Z653⟩,Z1341,(R Z1972 u110 110)⟩,⟨⟨Z257,Z2794,Z257,Z257⟩,⟨Z923,Z3540,Z923,Z923⟩,(R u25 Z1459 25),(R u105 Z2106 105)⟩,⟨⟨Z336,(R u127 Z3031 127),Z336,Z336⟩,⟨Z1052,Z3730,Z1052,Z1052⟩,Z1600,Z2254⟩,⟨⟨Z522,(R u127 Z3250 127),Z522,Z522⟩,⟨Z1185,Z3874,Z1185,Z1185⟩,(R Z1817 u97 97),(R Z2405 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u46 Z2436 46),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z567,Z3301,Z567,Z567⟩,Z1236,Z1859⟩,⟨⟨Z178,Z2650,Z178,Z178⟩,⟨(R (R Z719 u80 80) u110 110),Z3434,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R u89 Z1382 89),Z2015⟩,⟨⟨Z283,(R u127 Z2833 127),Z283,Z283⟩,⟨Z971,Z3614,Z971,Z971⟩,Z1535,Z2170⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3081,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1116 u24 24) u30 30),Z3773,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,Z1712,Z2274⟩⟩,⟨⟨⟨Z88,(R u113 Z2507 113),Z88,Z88⟩,⟨Z594,Z3322,Z594,Z594⟩,Z1252,(R Z1892 u33 33)⟩,⟨⟨Z194,(R u113 Z2725 113),Z194,Z194⟩,⟨Z761,Z3467,Z761,Z761⟩,Z1411,Z2060⟩,⟨⟨Z299,(R Z2891 u116 116),Z299,Z299⟩,⟨Z1004,Z3651,Z1004,Z1004⟩,Z1552,(R u105 Z2200 105)⟩,⟨⟨(R Z405 u80 80),(R u127 Z3134 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u118 Z1136 118),Z3827,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1756,(R u46 Z2331 46)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z622,Z3347,Z622,Z622⟩,(R u25 Z1298 25),(R u46 Z1942 46)⟩,⟨⟨(R u65 Z232 65),(R u118 Z2779 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z896,Z3521,Z896,Z896⟩,Z1435,Z2076⟩,⟨⟨Z319,Z2988,Z319,Z319⟩,⟨Z1036,Z3686,Z1036,Z1036⟩,Z1585,Z2235⟩,⟨⟨Z502,(R u118 Z3195 118),Z502,Z502⟩,⟨(R Z1170 u24 24),Z3859,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1791 u33 33),(R u46 Z2351 46)⟩⟩,⟨⟨⟨Z155,Z2633,Z155,Z155⟩,⟨Z660,Z3394,Z660,Z660⟩,(R u25 Z1345 25),Z1991⟩,⟨⟨Z261,(R Z2813 u63 63),Z261,Z261⟩,⟨(R Z932 u81 81),Z3555,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1471 u30 30),(R u41 Z2119 41)⟩,⟨⟨Z343,Z3035,Z343,Z343⟩,⟨(R Z1067 u17 17),Z3749,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2258⟩,⟨⟨(R Z533 u9 9),(R u127 Z3258 127),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1192,Z3881,Z1192,Z1192⟩,Z1826,Z2412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2417,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z545,(R u127 Z3263 127),Z545,Z545⟩,⟨Z1198,Z3901,Z1198,Z1198⟩,(R Z1840 u40 40)⟩,⟨⟨Z160,Z2638,Z160,Z160⟩,⟨Z671,Z3415,Z671,Z671⟩,(R u25 Z1356 25),(R Z1998 u40 40)⟩,⟨⟨Z266,Z2819,Z266,Z266⟩,⟨Z942,Z3577,Z942,Z942⟩,(R u89 Z1484 89),(R u46 (R u41 Z2124 41) 46)⟩,⟨⟨Z348,(R Z3049 u121 121),Z348,Z348⟩,⟨Z1076,Z3758,Z1076,Z1076⟩,Z1637,Z2263⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2482 u110 110),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z579,Z3306,Z579,Z579⟩,Z1241,(R Z1868 u116 116)⟩,⟨⟨Z183,(R u49 Z2694 49),Z183,Z183⟩,⟨Z724,Z3446,Z724,Z724⟩,Z1400,Z2021⟩,⟨⟨Z288,(R (R (R Z2863 u24 24) u40 40) u54 54),Z288,Z288⟩,⟨(R Z985 u81 81),Z3619,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1540,Z2177⟩,⟨⟨Z386,(R Z3100 u116 116),Z386,Z386⟩,⟨Z1123,Z3784,Z1123,Z1123⟩,Z1728,(R u46 (R u41 Z2283 41) 46)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u49 Z2525 49),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z606,Z3327,Z606,Z606⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1901⟩,⟨⟨(R u1 Z205 1),(R u118 Z2768 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z767,Z3496,Z767,Z767⟩,Z1418,Z2065⟩,⟨⟨Z305,Z2961,Z305,Z305⟩,⟨(R Z1014 u24 24),Z3658,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1559,(R u105 Z2211 105)⟩,⟨⟨Z473,(R u127 Z3145 127),Z473,Z473⟩,⟨Z1148,Z3832,Z1148,Z1148⟩,Z1765,(R u46 Z2339 46)⟩⟩,⟨⟨⟨Z139,(R u49 Z2587 49),Z139,Z139⟩,⟨(R Z641 u9 9),Z3361,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u89 Z1319 89),(R u118 Z1956 118)⟩,⟨⟨Z244,(R u118 Z2784 118),Z244,Z244⟩,⟨Z901,Z3528,Z901,Z901⟩,Z1440,Z2081⟩,⟨⟨Z329,(R Z2997 u121 121),Z329,Z329⟩,⟨(R Z1041 u116 116),Z3703,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1593,Z2240⟩,⟨⟨(R Z508 u73 73),(R u127 Z3241 127),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1178,Z3864,Z1178,Z1178⟩,Z1800,Z2386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u127 Z2424 127),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z555,(R u127 Z3294 127),Z555,Z555⟩,⟨Z1229,Z3907,Z1229,Z1229⟩,(R Z1844 u40 40)⟩,⟨⟨Z165,Z2642,Z165,Z165⟩,⟨(R u46 Z689 46),Z3422,(R u46 Z689 46),(R u46 Z689 46)⟩,(R u89 Z1369 89),(R Z2002 u40 40)⟩,⟨⟨Z270,Z2823,Z270,Z270⟩,⟨(R Z958 u17 17),Z3591,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u89 Z1491 89),(R u105 Z2145 105)⟩,⟨⟨Z352,Z3072,Z352,Z352⟩,⟨Z1084,Z3762,Z1084,Z1084⟩,Z1650,Z2267⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2486 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z586 u16 16),Z3310,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1245,Z1873⟩,⟨⟨Z187,(R u118 (R u113 Z2708 113) 118),Z187,Z187⟩,⟨Z744,Z3455,Z744,Z744⟩,Z1404,Z2026⟩,⟨⟨Z292,(R u118 Z2868 118),Z292,Z292⟩,⟨Z991,Z3637,Z991,Z991⟩,Z1544,(R u41 Z2184 41)⟩,⟨⟨Z395,(R Z3104 u116 116),Z395,Z395⟩,⟨Z1127,Z3800,Z1127,Z1127⟩,Z1749,(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2532 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z614 u80 80),Z3335,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1918 u97 97)⟩,⟨⟨(R u1 Z213 1),(R u118 Z2772 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z773 u80 80),Z3505,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1428,Z2069⟩,⟨⟨Z309,(R Z2970 u57 57),Z309,Z309⟩,⟨Z1018,Z3668,Z1018,Z1018⟩,(R Z1575 u63 63),Z2228⟩,⟨⟨(R Z484 u9 9),Z3158,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1162,Z3849,Z1162,Z1162⟩,Z1774,(R u46 Z2343 46)⟩⟩,⟨⟨⟨Z148,(R u113 Z2612 113),Z148,Z148⟩,⟨Z647,Z3375,Z647,Z647⟩,(R u89 Z1323 89),Z1963⟩,⟨⟨Z251,Z2790,Z251,Z251⟩,⟨Z920,Z3536,Z920,Z920⟩,Z1444,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z333,(R (R Z3021 u57 57) u63 63),Z333,Z333⟩,⟨Z1046,Z3719,Z1046,Z1046⟩,(R u127 Z1597 127),Z2245⟩,⟨⟨Z517,(R u127 Z3247 127),Z517,Z517⟩,⟨Z1182,Z3870,Z1182,Z1182⟩,Z1810,Z2397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u127 Z2428 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z562 u73 73),(R u127 Z3298 127),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1233,Z3911,Z1233,Z1233⟩,Z1851⟩,⟨⟨Z175,Z2646,Z175,Z175⟩,⟨Z705,Z3430,Z705,Z705⟩,(R u89 Z1379 89),Z2008⟩,⟨⟨Z277,(R u127 Z2830 127),Z277,Z277⟩,⟨Z968,Z3611,Z968,Z968⟩,Z1529,(R u105 Z2152 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3076,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1094 u81 81),Z3767,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1656 u80 80),Z2271⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2495 49),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z590 u16 16),Z3319,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1249,Z1885⟩,⟨⟨Z191,(R u113 Z2718 113),Z191,Z191⟩,⟨(R Z748 u16 16),Z3463,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1408,Z2057⟩,⟨⟨Z296,(R u118 Z2880 118),Z296,Z296⟩,⟨Z998,Z3644,Z998,Z998⟩,Z1548,(R u105 Z2197 105)⟩,⟨⟨Z402,(R (R Z3126 u57 57) u63 63),Z402,Z402⟩,⟨(R u118 Z1131 118),Z3823,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z1753,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u118 (R u113 Z2555 113) 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z618,Z3341,Z618,Z618⟩,(R u25 Z1292 25),Z1924⟩,⟨⟨(R u65 Z226 65),(R u118 Z2776 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z883,Z3512,Z883,Z883⟩,Z1432,Z2073⟩,⟨⟨Z316,Z2985,Z316,Z316⟩,⟨Z1026,Z3680,Z1026,Z1026⟩,Z1582,Z2232⟩,⟨⟨Z499,(R u118 Z3189 118),Z499,Z499⟩,⟨Z1167,Z3855,Z1167,Z1167⟩,Z1784,(R u46 Z2347 46)⟩⟩,⟨⟨⟨Z152,(R u113 Z2616 113),Z152,Z152⟩,⟨Z654,Z3385,Z654,Z654⟩,(R u25 Z1342 25),Z1977⟩,⟨⟨Z258,Z2797,Z258,Z258⟩,⟨Z924,Z3542,Z924,Z924⟩,(R u25 Z1460 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z340,(R u127 Z3032 127),Z340,Z340⟩,⟨Z1056,Z3732,Z1056,Z1056⟩,Z1606,Z2255⟩,⟨⟨Z529,(R u127 Z3251 127),Z529,Z529⟩,⟨Z1186,Z3875,Z1186,Z1186⟩,Z1818,(R Z2408 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z2460 u16 16) u40 40) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z568,Z3302,Z568,Z568⟩,Z1237,Z1862⟩,⟨⟨Z179,Z2652,Z179,Z179⟩,⟨(R (R Z720 u80 80) u110 110),Z3436,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u89 Z1383 89),Z2016⟩,⟨⟨Z284,Z2836,Z284,Z284⟩,⟨Z972,Z3615,Z972,Z972⟩,Z1536,(R u41 Z2171 41)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3082,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R (R Z1117 u24 24) u30 30) u54 54),Z3774,(R (R (R Z1117 u24 24) u30 30) u54 54),(R (R (R Z1117 u24 24) u30 30) u54 54)⟩,Z1723,Z2276⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2511 113),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z595,Z3323,Z595,Z595⟩,Z1253,(R Z1896 u33 33)⟩,⟨⟨(R u1 Z195 1),(R u113 Z2726 113),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z762,Z3488,Z762,Z762⟩,Z1412,Z2061⟩,⟨⟨Z300,Z2946,Z300,Z300⟩,⟨Z1009,Z3652,Z1009,Z1009⟩,Z1553,(R u105 Z2207 105)⟩,⟨⟨Z459,(R u127 Z3135 127),Z459,Z459⟩,⟨(R u118 Z1137 118),Z3828,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1757,(R u46 Z2332 46)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2576 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z626,Z3351,Z626,Z626⟩,(R u89 Z1315 89),(R (R Z1947 u40 40) u54 54)⟩,⟨⟨(R u65 Z233 65),(R u118 Z2780 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z897,Z3522,Z897,Z897⟩,Z1436,Z2077⟩,⟨⟨Z320,Z2990,Z320,Z320⟩,⟨(R Z1037 u116 116),Z3688,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u127 Z1586 127),Z2236⟩,⟨⟨Z503,(R u118 Z3199 118),Z503,Z503⟩,⟨(R Z1171 u24 24),Z3860,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1796,(R u46 Z2352 46)⟩⟩,⟨⟨⟨Z156,Z2634,Z156,Z156⟩,⟨(R Z665 u73 73),Z3395,(R Z665 u73 73),(R Z665 u73 73)⟩,(R u25 Z1352 25),Z1993⟩,⟨⟨Z262,(R u127 Z2815 127),Z262,Z262⟩,⟨(R Z933 u81 81),Z3557,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u89 Z1474 89),(R u41 Z2120 41)⟩,⟨⟨Z344,(R u127 Z3042 127),Z344,Z344⟩,⟨(R Z1068 u17 17),Z3752,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2259⟩,⟨⟨(R Z536 u9 9),(R u127 Z3259 127),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1193,Z3893,Z1193,Z1193⟩,Z1827,Z2413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700635 ok700635)
