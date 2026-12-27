import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s688759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136355885252788) (lf 90117) (lf 90117)) (node (lf 253969) (lf 3473755) (lf 253969) (lf 253969)) (lf 139101174472891) (lf 66526963769431)) (node (node (lf 92918464454791) (lf 16980598973) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653513) (lf 3473789) (lf 11879653513) (lf 11879653513)) (lf 55530505183301) (lf 68725987057749)) (node (node (lf 1171471) (lf 3211529) (lf 1171471) (lf 1171471)) (lf 106114751783085) (lf 58829040082955) (lf 141302345441489)) (node (node (lf 100615582834823) (lf 3473719) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558569) (lf 123709085573321) (lf 16980222125))) (node (node (node (lf 11074084997) (lf 140204310323415) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 3228003) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 7379454317793767399556) (lf 115457101795695841518534718) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 1638472) (lf 102815948431499) (lf 102815948431499)) (lf 112163609419908) (lf 1008927827197329612)) (node (node (lf 96216999387275) (lf 3162395) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827497320616) (lf 1679437) (lf 1892455)) (node (node (lf 119309428007063) (lf 3260741) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719529) (lf 8855378520966094717072) (lf 69826438094895))) (node (node (node (lf 4764852231) (lf 9445854497302812229816) (lf 4764852231) (lf 4764852231)) (node (lf 30239724216359) (lf 3457393) (lf 30239724216359) (lf 30239724216359)) (lf 105015911243935) (lf 9150593986187843240136)) (node (node (lf 11476787339) (lf 141304358904033) (lf 11476787339) (lf 11476787339)) (lf 103915460059301) (lf 127007486189767) (lf 105784551419033653416149022)) (node (node (lf 1140973577) (lf 3227943) (lf 1140973577) (lf 1140973577)) (lf 3557072917) (lf 121510062301325) (lf 16711999657)) (node (node (lf 119859250970779) (lf 3244363) (lf 119859250970779) (lf 119859250970779)) (lf 1531963) (lf 5704818709) (lf 9372026984762366017742))) (node (node (node (lf 22541666164743) (lf 140204578660539) (lf 22541666164743) (lf 22541666164743)) (node (lf 1035927981128999046) (lf 3408249) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691421873) (lf 14832853147)) (node (node (lf 3020005381) (lf 3195139) (lf 3020005381) (lf 3020005381)) (lf 11142328842320922066958) (lf 1477229061188665352) (lf 122609976598687)) (node (node (lf 936845489248239752) (lf 3440941) (lf 936845489248239752) (lf 936845489248239752)) (lf 7986421815) (lf 114912858300559) (lf 1958123)) (node (node (lf 87421577519247) (lf 3195219) (lf 87421577519247) (lf 87421577519247)) (lf 1548349) (lf 7986733143) (lf 1974449)))) (node (node (node (node (lf 1138823) (lf 69827109511255) (lf 1138823) (lf 1138823)) (node (lf 6509813785) (lf 3293535) (lf 6509813785) (lf 6509813785)) (lf 139101174472877) (lf 53332287332425)) (node (node (lf 84122371432581) (lf 9445872513900345000124) (lf 84122371432581) (lf 84122371432581)) (node (lf 32438747504683) (lf 3408255) (lf 32438747504683) (lf 32438747504683)) (lf 55530236715013) (lf 8389402717)) (node (node (lf 43431850270727) (lf 3244303) (lf 43431850270727) (lf 43431850270727)) (lf 106114751783057) (lf 12175328513094859710474) (lf 1153045214564942032)) (node (node (lf 963870386017198214) (lf 3211583) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524279136281) (lf 123709085573265) (lf 138554170245292))) (node (node (node (lf 13221601413) (lf 2039929) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 3391845) (lf 55528088969221) (lf 55528088969221)) (lf 69823216607263) (lf 119311441666201)) (node (node (lf 5033271307) (lf 140204310257855) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578930204810) (lf 1966192) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 56630151028807) (lf 1826911)) (node (node (lf 113809185431687) (lf 3326235) (lf 113809185431687) (lf 113809185431687)) (lf 168229171806260) (lf 51132458639373) (lf 13208400242012120989734)) (node (node (lf 972878684850667668) (lf 3227975) (lf 972878684850667668) (lf 972878684850667668)) (lf 136901614297241) (lf 1761493) (lf 140203907735783))) (node (node (node (lf 10134560903) (lf 69827377979451) (lf 10134560903) (lf 10134560903)) (node (lf 56627600613383) (lf 3178869) (lf 56627600613383) (lf 56627600613383)) (lf 140200551833775) (lf 6376104027)) (node (node (lf 7453250302387237781643) (lf 141304224751809) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 127007486173319) (lf 140202833862875)) (node (node (lf 114908697059469) (lf 3375401) (lf 114908697059469) (lf 114908697059469)) (lf 12685090997) (lf 14832738445) (lf 16174882985)) (node (node (lf 172045) (lf 3375437) (lf 172045) (lf 172045)) (lf 3959775259) (lf 14564368533) (lf 24696987758))) (node (node (node (lf 40133315338245) (lf 1144052309766652090) (lf 40133315338245) (lf 40133315338245)) (node (lf 31338833174537) (lf 3539321) (lf 31338833174537) (lf 31338833174537)) (lf 106115557171377) (lf 16846119115)) (node (node (lf 95117487743115) (lf 3293443) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510351) (lf 119310502125705) (lf 9371950412022486253726)) (node (node (lf 10182981059645284720644) (lf 3359023) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 93696104730989123407757334) (lf 131406606491847) (lf 16846282987)) (node (node (lf 122608365592731) (lf 3342675) (lf 122608365592731) (lf 122608365592731)) (lf 68723570860077) (lf 14967054551) (lf 68727597867109)))) (node (node (node (node (lf 4630585349) (lf 66528440148023) (lf 4630585349) (lf 4630585349)) (node (lf 794649) (lf 3408225) (lf 794649) (lf 794649)) (lf 1564735) (lf 66526426865689)) (node (node (lf 110511187370117) (lf 69827243532351) (lf 110511187370117) (lf 110511187370117)) (node (lf 58826892337163) (lf 3539327) (lf 58826892337163) (lf 58826892337163)) (lf 55531042021381) (lf 8389369933)) (node (node (lf 25840603750407) (lf 3457297) (lf 25840603750407) (lf 25840603750407)) (lf 97318390276241) (lf 129206509478091) (lf 876645)) (node (node (lf 48929945346057) (lf 3375425) (lf 48929945346057) (lf 48929945346057)) (lf 66524279119913) (lf 132506252353741) (lf 62129856897071))) (node (node (node (lf 7231862348606289805445) (lf 1693419988264583224) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608644) (lf 3424615) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 106115691405471) (lf 123709622493337)) (node (node (lf 2885902347) (lf 9445881521099197104318) (lf 2885902347) (lf 2885902347)) (lf 33538124849165) (lf 56629748359175) (lf 69825498701911)) (node (node (lf 96217938911371) (lf 3522845) (lf 96217938911371) (lf 96217938911371)) (lf 12483739828) (lf 1495245658989871116) (lf 1892519)) (node (node (lf 2080595979) (lf 3375433) (lf 2080595979) (lf 2080595979)) (lf 101716973658265) (lf 1744981) (lf 132507191861423))) (node (node (node (lf 11208351879) (lf 13946297033705294348346) (lf 11208351879) (lf 11208351879)) (node (lf 56628540137479) (lf 3309941) (lf 56628540137479) (lf 56628540137479)) (lf 9371806279240076607646) (lf 6376087627)) (node (node (lf 5167489035) (lf 141303956250849) (lf 5167489035) (lf 5167489035)) (lf 25841409253391) (lf 1035945575865442438) (lf 123710025162911)) (node (node (lf 97316510998665) (lf 3506473) (lf 97316510998665) (lf 97316510998665)) (lf 12685058197) (lf 43435743043599) (lf 131956832010408)) (node (node (lf 761917) (lf 3490125) (lf 761917) (lf 761917)) (lf 12685107355) (lf 14295802005) (lf 24696987758))) (node (node (node (lf 22541666230281) (lf 1711436586065756220) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333088032240467976) (lf 3244411) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 869299194305118384) (lf 1810525)) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 131404458746023) (lf 14027399305) (lf 123710025212113)) (node (node (lf 116558434312324) (lf 3162419) (lf 116558434312324) (lf 116558434312324)) (lf 16577405111) (lf 8191291231262545068174) (lf 16175161549)) (node (node (lf 122608365592719) (lf 3490135) (lf 122608365592719) (lf 122608365592719)) (lf 4362575917) (lf 14967038151) (lf 66528306044981)))) (node (node (node (node (lf 4630814725) (lf 13798732086115580952630) (lf 4630814725) (lf 4630814725)) (node (lf 6509764625) (lf 3514795) (lf 6509764625) (lf 6509764625)) (lf 69823350956087) (lf 66526426767385)) (node (node (lf 110512261243017) (lf 14093884496544902529086) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380318601226) (lf 1376296) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 112713432342661) (lf 123709890928845)) (node (node (lf 81604190059559036492267526) (lf 3277077) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 106114751733905) (lf 129207314800843) (lf 7852564549)) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 123709085524113) (lf 69826438324271))) (node (node (node (lf 2617319431) (lf 16712130745) (lf 2617319431) (lf 2617319431)) (node (lf 98967590600869) (lf 3285391) (lf 98967590600869) (lf 98967590600869)) (lf 140200686117047) (lf 136904298930377)) (node (node (lf 10403029131) (lf 141304359002337) (lf 10403029131) (lf 10403029131)) (lf 1351112876580225036) (lf 12027664488512367419398) (lf 69825364451359)) (node (node (lf 113811198828687) (lf 3260709) (lf 113811198828687) (lf 113811198828687)) (lf 3825639445) (lf 14832738507) (lf 16712081639)) (node (node (lf 102815008776331) (lf 3490121) (lf 102815008776331) (lf 102815008776331)) (lf 136902151184537) (lf 5973385237) (lf 140203773452495))) (node (node (node (lf 7305658333200028598407) (lf 140204713140411) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 3252619) (lf 96218610196615) (lf 96218610196615)) (lf 4362592313) (lf 104576584825608357357895706)) (node (node (lf 42332338626565) (lf 9482770506747171700960) (lf 42332338626565) (lf 42332338626565)) (lf 34637770711055) (lf 48933166964745) (lf 140202699612367)) (node (node (lf 792713258540826760) (lf 3309867) (lf 792713258540826760) (lf 792713258540826760)) (lf 9002857885867424645268) (lf 12322848423038629232654) (lf 8255266891)) (node (node (lf 1302559) (lf 3457359) (lf 1302559) (lf 1302559)) (lf 12550758555) (lf 6376071255) (lf 141303419363505))) (node (node (node (lf 79790579942186610048679940) (lf 16980599029) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 3375485) (lf 101716168335497) (lf 101716168335497)) (lf 1153027620231119024) (lf 68725718605901)) (node (node (lf 918813498284261508) (lf 3547567) (lf 918813498284261508) (lf 918813498284261508)) (lf 8781505959783715651726) (lf 58829174317131) (lf 141302345490641)) (node (node (lf 10256632915856673923078) (lf 3309875) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 12282290327) (lf 8781650092016033906830) (lf 15772262573)) (node (node (lf 999903581552459918) (lf 3293529) (lf 999903581552459918) (lf 999903581552459918)) (lf 68723570810925) (lf 16577650839) (lf 13724936101521842143284))))) (node (node (node (node (node (lf 141837671120900) (lf 138554908508340) (lf 141837671120900) (lf 141837671120900)) (node (lf 532511) (lf 3490139) (lf 532511) (lf 532511)) (lf 139100906021037) (lf 66526426882121)) (node (node (lf 110510650499207) (lf 17249050813) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524425) (lf 3539325) (lf 12416524425) (lf 12416524425)) (lf 42336097181701) (lf 6510321749)) (node (node (lf 25839664226315) (lf 3260681) (lf 25839664226315) (lf 25839664226315)) (lf 97318524526737) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 118207768879239) (lf 3178809) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023607) (lf 132505178595529) (lf 138554573144268))) (node (node (node (lf 13221568645) (lf 140204310323383) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391493) (lf 3260771) (lf 24741763391493) (lf 24741763391493)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 1138699) (lf 141304358887647) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 1671244) (lf 102816082649227) (lf 102816082649227)) (lf 116561655931012) (lf 1135030266232520908)) (node (node (lf 113809185431691) (lf 3244315) (lf 113809185431691) (lf 113809185431691)) (lf 8855234388183685070992) (lf 51132458688581) (lf 7986864231)) (node (node (lf 119309428007049) (lf 3293509) (lf 119309428007049) (lf 119309428007049)) (lf 106115288719513) (lf 712789) (lf 140203907735787))) (node (node (node (lf 4765048839) (lf 2056315) (lf 4765048839) (lf 4765048839)) (node (lf 25841275035655) (lf 3482023) (lf 25841275035655) (lf 25841275035655)) (lf 140200551866543) (lf 9150593986187843240088)) (node (node (lf 13624270987) (lf 141304358904001) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 113812943986823) (lf 105785658228184424664186910)) (node (node (lf 1224988445433233416) (lf 3260711) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 7852171301) (lf 14027432077) (lf 15503794345)) (node (node (lf 119859250946186) (lf 3260747) (lf 119859250946186) (lf 119859250946186)) (lf 4228358203) (lf 102762974726248130400518164) (lf 9372026984762366017710))) (node (node (node (lf 40133852209159) (lf 1144052860663447770) (lf 40133852209159) (lf 40133852209159)) (node (lf 1035927981531652230) (lf 3424633) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 141300197744829) (lf 14967070923)) (node (node (lf 5167489029) (lf 3227907) (lf 5167489029) (lf 5167489029)) (lf 11142328850567594852366) (lf 1477229061188648968) (lf 140202699579551)) (node (node (lf 1220629) (lf 3457325) (lf 1220629) (lf 1220629)) (lf 4228309031) (lf 131406606508239) (lf 2056427)) (node (node (lf 105014032031895) (lf 3227987) (lf 105014032031895) (lf 105014032031895)) (lf 35738222026797) (lf 6376054807) (lf 17248952529)))) (node (node (node (node (lf 9262121092) (lf 69827109511223) (lf 9262121092) (lf 9262121092)) (node (lf 6510092319) (lf 3318163) (lf 6510092319) (lf 6510092319)) (lf 139100905971885) (lf 66526963769429)) (node (node (lf 92918464454789) (lf 2089087) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841543503883) (lf 3441023) (lf 25841543503883) (lf 25841543503883)) (lf 55531042086981) (lf 68725718556749)) (node (node (lf 43433863553039) (lf 3375377) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607919) (lf 12175328519691929477130) (lf 1153045214564909264)) (node (node (lf 963870386419851398) (lf 3244351) (lf 963870386419851398) (lf 963870386419851398)) (lf 35737953542185) (lf 132505178595473) (lf 138554572898476))) (node (node (node (lf 11074183301) (lf 66528440393785) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 3424613) (lf 55528894341157) (lf 55528894341157)) (lf 96111964126363120197550110) (lf 136903762043033)) (node (node (lf 1812062219) (lf 9445881521099734106334) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 2031736) (lf 1417261) (lf 1417261)) (lf 43435608825863) (lf 53332690034767)) (node (node (lf 96217938927759) (lf 3391773) (lf 96217938927759) (lf 96217938927759)) (lf 1499317) (lf 1495245658989871172) (lf 1958119)) (node (node (lf 972878684850667656) (lf 3260743) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288703145) (lf 1794261) (lf 132507192058063))) (node (node (node (lf 11208302727) (lf 68727732002907) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 3195253) (lf 30239724199943) (lf 30239724199943)) (lf 140200551833759) (lf 6241869899)) (node (node (lf 1155085) (lf 141304224686305) (lf 1155085) (lf 1155085)) (lf 6936768500368374268044) (lf 1035945575865450695) (lf 123710025195679)) (node (node (lf 97316511015049) (lf 3408169) (lf 97316511015049) (lf 97316511015049)) (lf 12416622757) (lf 8117504253868195217548) (lf 16711753897)) (node (node (lf 499733) (lf 3391821) (lf 499733) (lf 499733)) (lf 8254873643) (lf 14832804037) (lf 24696987758))) (node (node (node (lf 22541666164741) (lf 2072701) (lf 22541666164741) (lf 22541666164741)) (node (lf 31338833158153) (lf 3162491) (lf 31338833158153) (lf 31338833158153)) (lf 141300197728441) (lf 14698504347)) (node (node (lf 112709673787531) (lf 3318163) (lf 112709673787531) (lf 112709673787531)) (lf 131404458762415) (lf 13490512009) (lf 1843297)) (node (node (lf 99516071190661) (lf 3408175) (lf 99516071190661) (lf 99516071190661)) (lf 12819308727) (lf 122609439662223) (lf 16040943787)) (node (node (lf 105014031999119) (lf 3391829) (lf 105014031999119) (lf 105014031999119)) (lf 8389107771) (lf 14564384967) (lf 68727597867093)))) (node (node (node (node (lf 4630618117) (lf 69826975162455) (lf 4630618117) (lf 4630618117)) (node (lf 532497) (lf 3440993) (lf 532497) (lf 532497)) (lf 35738356244527) (lf 66526963769417)) (node (node (lf 92919001391241) (lf 69826975096895) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831894059) (lf 1179664) (lf 58827831894059) (lf 58827831894059)) (lf 11953940565910847266820) (lf 123709890977997)) (node (node (lf 43432789794823) (lf 3490065) (lf 43432789794823) (lf 43432789794823)) (lf 106114751766673) (lf 113813212455051) (lf 194620672491620)) (node (node (lf 5973155865) (lf 3408193) (lf 5973155865) (lf 5973155865)) (lf 66524279119897) (lf 123709085556881) (lf 69826572574799))) (node (node (node (lf 1105927) (lf 1693419988264353848) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 3506535) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 136903762026697)) (node (node (lf 5033385995) (lf 9445881518900173848766) (lf 5033385995) (lf 5033385995)) (lf 11068316684945203691532) (lf 56630687948871) (lf 69825498701903)) (node (node (lf 113810124955787) (lf 3178789) (lf 113810124955787) (lf 113810124955787)) (lf 1482805) (lf 1495245658989821964) (lf 16577847527)) (node (node (lf 3959676955) (lf 3408201) (lf 3959676955) (lf 3959676955)) (lf 136901614280857) (lf 6241853525) (lf 140203773485263))) (node (node (node (lf 13355835527) (lf 13946306040904549089338) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 3342709) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1581121) (lf 8255168603)) (node (node (lf 42334217674763) (lf 141303956250817) (lf 42334217674763) (lf 42334217674763)) (lf 34637770743823) (lf 1646665) (lf 140202833862863)) (node (node (lf 114908697043081) (lf 3522857) (lf 114908697043081) (lf 114908697043081)) (lf 16443220149) (lf 52232104534031) (lf 136354878521512)) (node (node (lf 4093812749) (lf 3539277) (lf 4093812749) (lf 4093812749)) (lf 16845873339) (lf 16443416725) (lf 3014769))) (node (node (node (lf 40133852274697) (lf 14020088513050675216444) (lf 40133852274697) (lf 40133852274697)) (node (lf 1333096278779019272) (lf 3277179) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 9445602264933595545776) (lf 53332555817037)) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (lf 7010555477762724118670) (lf 7969930299079227113608) (lf 141302345490653)) (node (node (lf 116560313360516) (lf 3195187) (lf 116560313360516) (lf 116560313360516)) (lf 12819292327) (lf 8781587041621250719886) (lf 16175161517)) (node (node (lf 855771350710796430) (lf 3178841) (lf 855771350710796430) (lf 855771350710796430)) (lf 68723839311917) (lf 16577716439) (lf 68727329300565)))) (node (node (node (node (lf 78582687194285503361908741) (lf 140204444672231) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 6510092313) (lf 3539297) (lf 6510092313) (lf 6510092313)) (lf 35738356146207) (lf 103971162662587912732344344)) (node (node (lf 7379454313395251101828) (lf 14093884496544902398014) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 1409068) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853765) (lf 139103322218709)) (node (node (lf 81605370651179753903570950) (lf 3293461) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 132504104607913) (lf 120410416439435) (lf 7852564517)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (lf 66524279021593) (lf 132505178546321) (lf 61030076637231))) (node (node (node (lf 4764803079) (lf 17249018073) (lf 4764803079) (lf 4764803079)) (node (lf 94569275629700) (lf 3375473) (lf 94569275629700) (lf 94569275629700)) (lf 106115691307167) (lf 123709622395033)) (node (node (lf 11476770955) (lf 141304359002305) (lf 11476770955) (lf 11476770955)) (lf 11068316684945203691532) (lf 12027736550504451858438) (lf 69825364418639)) (node (node (lf 7600842263877932630150) (lf 3309861) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852204085) (lf 121509793849485) (lf 16175128777)) (node (node (lf 120407194820747) (lf 3539273) (lf 120407194820747) (lf 120407194820747)) (lf 136901614182553) (lf 6241820741) (lf 140203773452463))) (node (node (node (lf 1122313) (lf 139105067163835) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3309943) (lf 127005338443943) (lf 127005338443943)) (lf 4362575929) (lf 14967087323)) (node (node (lf 3020038157) (lf 9482770506747171700928) (lf 3020038157) (lf 3020038157)) (lf 61026049777679) (lf 48933166948361) (lf 122610245034143)) (node (node (lf 936828446616682632) (lf 3326251) (lf 936828446616682632) (lf 936828446616682632)) (lf 1499191) (lf 12322920480632667160590) (lf 8255266859)) (node (node (lf 34636696870927) (lf 3490127) (lf 34636696870927) (lf 34636696870927)) (lf 16845856939) (lf 5973401671) (lf 132507191877809))) (node (node (node (lf 79791760533807327459983364) (lf 139105067245789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416524455) (lf 3391869) (lf 12416524455) (lf 12416524455)) (lf 1153027620096901296) (lf 6241869901)) (node (node (lf 918828891648401546) (lf 3358983) (lf 918828891648401546) (lf 918828891648401546)) (lf 8781505959783715618958) (lf 43435877294091) (lf 123709890961617)) (node (node (lf 87421443301511) (lf 3326259) (lf 87421443301511) (lf 87421443301511)) (lf 16577388711) (lf 114912858317001) (lf 16980517069)) (node (node (lf 999903581552427150) (lf 3342681) (lf 999903581552427150) (lf 999903581552427150)) (lf 8389107765) (lf 9076798002144061472918) (lf 139104933028053))))) (node (node (node (node (node (lf 1106053) (lf 2023543) (lf 1106053) (lf 1106053)) (node (lf 794655) (lf 3211615) (lf 794655) (lf 794655)) (lf 106115557138605) (lf 48934106505241)) (node (node (lf 92919001325703) (lf 16980549821) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 68725987057741)) (node (node (lf 43431850270731) (lf 3293449) (lf 43431850270731) (lf 43431850270731)) (lf 106114751783081) (lf 58829174300683) (lf 1013431976714764496)) (node (node (lf 118209782161559) (lf 3211577) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 114912858284177) (lf 138554573144236))) (node (node (node (lf 10000375941) (lf 1117028512710705334) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 3309923) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 1006739467) (lf 140204578824383) (lf 1006739467) (lf 1006739467)) (node (lf 129204361715851) (lf 1687630) (lf 129204361715851) (lf 129204361715851)) (lf 1630279) (lf 1135028616763703500)) (node (node (lf 87420906365063) (lf 3277083) (lf 87420906365063) (lf 87420906365063)) (lf 450613) (lf 42336231399437) (lf 7986798631)) (node (node (lf 828746454143238280) (lf 3342661) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184567) (lf 745559) (lf 132507192090831))) (node (node (node (lf 79187223900077411688054791) (lf 69827377979499) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628003282983) (lf 3506545) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 9150562459341049888920)) (node (node (lf 11476885643) (lf 141304358772929) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 118210990497927) (lf 105785658223678075989245982)) (node (node (lf 79724190736521) (lf 3309863) (lf 79724190736521) (lf 79724190736521)) (lf 7852171285) (lf 121509793800333) (lf 16712081609)) (node (node (lf 499739) (lf 3293515) (lf 499739) (lf 499739)) (lf 4228341803) (lf 14832836821) (lf 8855513644349823500462))) (node (node (node (lf 40134925950983) (lf 1144052860663447738) (lf 40134925950983) (lf 40134925950983)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 16846151899)) (node (node (lf 42334217674757) (lf 3260675) (lf 42334217674757) (lf 42334217674757)) (lf 11142328850567594819598) (lf 14027399367) (lf 140202699514015)) (node (node (lf 5704425477) (lf 3506477) (lf 5704425477) (lf 5704425477)) (lf 7986470967) (lf 131405666967695) (lf 1925323)) (node (node (lf 122606218076311) (lf 3277139) (lf 122606218076311) (lf 122606218076311)) (lf 4362575931) (lf 7986667591) (lf 16174948529)))) (node (node (node (node (lf 1089541) (lf 66528440279127) (lf 1089541) (lf 1089541)) (node (lf 204817) (lf 3342687) (lf 204817) (lf 204817)) (lf 1135012671898730676) (lf 66526426865737)) (node (node (lf 110510650499205) (lf 69827243728991) (lf 110510650499205) (lf 110510650499205)) (node (lf 58827026571307) (lf 3473791) (lf 58827026571307) (lf 58827026571307)) (lf 46734412128261) (lf 6241820749)) (node (node (lf 25840603750411) (lf 3408145) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849681) (lf 12175328519692063694858) (lf 1153045214430691536)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 123709085556937) (lf 1957999))) (node (node (node (lf 13221666949) (lf 66528440164409) (lf 13221666949) (lf 13221666949)) (node (lf 55528357404677) (lf 3457381) (lf 55528357404677) (lf 55528357404677)) (lf 96114251527134608856891422) (lf 123709622493385)) (node (node (lf 2885804043) (lf 9445881521099734106302) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 2064508) (lf 33538124898341) (lf 33538124898341)) (lf 56630687899719) (lf 69825498701915)) (node (node (lf 113810124972175) (lf 3473693) (lf 113810124972175) (lf 113810124972175)) (lf 1532085) (lf 12249052438445024641036) (lf 2023655)) (node (node (lf 972878684850651272) (lf 3293511) (lf 972878684850651272) (lf 972878684850651272)) (lf 106115288703129) (lf 1794263) (lf 132507192058031))) (node (node (node (lf 13355786375) (lf 68727732002875) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 3228021) (lf 56628540203047) (lf 56628540203047)) (lf 140200551768223) (lf 8255152219)) (node (node (lf 1140957195) (lf 141304224686273) (lf 1140957195) (lf 1140957195)) (lf 1433647) (lf 1035941177416278150) (lf 123710025162959)) (node (node (lf 114908697059465) (lf 3424553) (lf 114908697059465) (lf 114908697059465)) (lf 16443187381) (lf 1695823) (lf 136355549855944)) (node (node (lf 499725) (lf 3440973) (lf 499725) (lf 499725)) (lf 12819341499) (lf 16443482325) (lf 24696987758))) (node (node (node (lf 40133852209157) (lf 68727732084829) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920724715757726105608) (lf 3187075) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728433) (lf 16846119067)) (node (node (lf 112711552835723) (lf 3326211) (lf 112711552835723) (lf 112711552835723)) (lf 131403519221903) (lf 114912455598217) (lf 6510338137)) (node (node (lf 117108257235077) (lf 3506479) (lf 117108257235077) (lf 117108257235077)) (lf 12416639143) (lf 131405532684431) (lf 16846250155)) (node (node (lf 122606218043535) (lf 3359063) (lf 122606218043535) (lf 122606218043535)) (lf 35738221977645) (lf 16577667287) (lf 68727597867061)))) (node (node (node (node (lf 2483200005) (lf 69826975162423) (lf 2483200005) (lf 2483200005)) (node (lf 794641) (lf 3473761) (lf 794641) (lf 794641)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 110511187435657) (lf 69826438225983) (lf 110511187435657) (lf 110511187435657)) (node (lf 58827026554891) (lf 1245208) (lf 58827026554891) (lf 58827026554891)) (lf 11953940565911115702276) (lf 139103322218715)) (node (node (lf 43433863536647) (lf 3522833) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607917) (lf 129207314784459) (lf 1925351)) (node (node (lf 84628054252196339615170568) (lf 3440961) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953443865) (lf 132505178579089) (lf 69826572574767))) (node (node (node (lf 1006706695) (lf 1693419988130136120) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552453) (lf 3359083) (lf 95119098552453) (lf 95119098552453)) (lf 106115691372719) (lf 119311307448473)) (node (node (lf 5033517067) (lf 9408965512754617893054) (lf 5033517067) (lf 5033517067)) (lf 1351112876580225060) (lf 56630151012359) (lf 69825498701855)) (node (node (lf 96217938911367) (lf 3195173) (lf 96217938911367) (lf 96217938911367)) (lf 4094107701) (lf 114912724082885) (lf 16040911047)) (node (node (lf 6107160603) (lf 3424585) (lf 6107160603) (lf 6107160603)) (lf 106115288604825) (lf 5973385285) (lf 140203773485231))) (node (node (node (lf 11208417415) (lf 140204713140459) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912193109417990) (lf 3211639) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 35738356260921) (lf 8255135819)) (node (node (lf 1140957189) (lf 141303956119745) (lf 1140957189) (lf 1140957189)) (lf 61027123585067) (lf 48933166964805) (lf 123710025097375)) (node (node (lf 114910844559501) (lf 3244331) (lf 114910844559501) (lf 114910844559501)) (lf 12148056213) (lf 52232104501263) (lf 136355549610152)) (node (node (lf 6241624085) (lf 3359055) (lf 6241624085) (lf 6241624085)) (lf 12819325083) (lf 9003002018649834291348) (lf 1974511))) (node (node (node (lf 40134926016521) (lf 1711436586065559612) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333096278779002888) (lf 3309947) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1153027620231151800) (lf 68725987057755)) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (lf 8781505959783715651750) (lf 1663051) (lf 123710025179345)) (node (node (lf 1237015) (lf 3227955) (lf 1237015) (lf 1237015)) (lf 12819292311) (lf 8781650092566125297806) (lf 16980467917)) (node (node (lf 999886538786652302) (lf 3211609) (lf 999886538786652302) (lf 999886538786652302)) (lf 8389140541) (lf 14967038103) (lf 68727329300533)))) (node (node (node (node (lf 9463472261) (lf 140204444672215) (lf 9463472261) (lf 9463472261)) (node (lf 6510092305) (lf 3162467) (lf 6510092305) (lf 6510092305)) (lf 69823350956079) (lf 103972048137830297584173080)) (node (node (lf 7379454317793297612932) (lf 14093884496544365527102) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218878664843) (lf 1425454) (lf 96218878664843) (lf 96218878664843)) (lf 117111747289221) (lf 139103322218701)) (node (node (lf 81605370723245044522893318) (lf 3293463) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 132503030800529) (lf 129206509461643) (lf 6778560549)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (lf 94300641436780481776877592) (lf 132506252353681) (lf 69826438291535))) (node (node (node (lf 1543626759) (lf 17249018041) (lf 1543626759) (lf 1543626759)) (node (lf 98967322140804) (lf 3408241) (lf 98967322140804) (lf 98967322140804)) (lf 140200686117039) (lf 136904298930329)) (node (node (lf 13624254603) (lf 141304358969569) (lf 13624254603) (lf 13624254603)) (lf 1351112876580175884) (lf 12027736550504854511622) (lf 69825364418591)) (node (node (lf 7600842271574514024582) (lf 3326245) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094074917) (lf 13758980237) (lf 16175128745)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594024) (lf 7852499029) (lf 131407143362735))) (node (node (node (lf 22541129293831) (lf 139105067032763) (lf 22541129293831) (lf 22541129293831)) (node (lf 127005875364007) (lf 3342711) (lf 127005875364007) (lf 127005875364007)) (lf 1441187619047702584) (lf 14832853195)) (node (node (lf 5167521805) (lf 3162371) (lf 5167521805) (lf 5167521805)) (lf 11142112669538808283150) (lf 1477229061188665412) (lf 140202699612319)) (node (node (lf 936845489248256140) (lf 3375405) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228325431) (lf 12322920488879339945998) (lf 7181262891)) (node (node (lf 34636696838159) (lf 3539279) (lf 34636696838159) (lf 34636696838159)) (lf 16845856923) (lf 7986683991) (lf 2105585))) (node (node (node (lf 79791760605869319544422404) (lf 139105067245757) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 3416479) (lf 11342766217) (lf 11342766217)) (lf 1613893) (lf 8389369947)) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (lf 8781505959233624260750) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 100615985504407) (lf 3522869) (lf 100615985504407) (lf 100615985504407)) (lf 16577388695) (lf 123709085573325) (lf 16980517037)) (node (node (lf 8191210140077751713934) (lf 3359067) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8389107757) (lf 1777753) (lf 139104933028021))))) (node (node (node (node (node (lf 1138821) (lf 69827109511271) (lf 1138821) (lf 1138821)) (node (lf 4362330137) (lf 3244383) (lf 4362330137) (lf 4362330137)) (lf 139101174472885) (lf 66526426882073)) (node (node (lf 110511187370119) (lf 16980353213) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 46734143692805) (lf 6510321741)) (node (node (lf 25839664226311) (lf 3211535) (lf 25839664226311) (lf 25839664226311)) (lf 97318524493969) (lf 12175256455500821782538) (lf 1153045214564942040)) (node (node (lf 118208171532423) (lf 3309881) (lf 118208171532423) (lf 118208171532423)) (lf 66524279136297) (lf 132506252353743) (lf 131957100478636))) (node (node (node (lf 11074117765) (lf 1144050110474928310) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 3342691) (lf 29139809902597) (lf 29139809902597)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 2885787659) (lf 140204578693311) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064430763) (lf 1835104) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 1135030266232471756)) (node (node (lf 96216999387271) (lf 3293467) (lf 96216999387271) (lf 96216999387271)) (lf 483383) (lf 51132458688525) (lf 6912794663)) (node (node (lf 972861642219094152) (lf 3211591) (lf 972861642219094152) (lf 972861642219094152)) (lf 101717107875993) (lf 185823505596500) (lf 132507192090799))) (node (node (node (lf 9597689991) (lf 69827377979483) (lf 9597689991) (lf 9597689991)) (node (lf 56628540153895) (lf 3539313) (lf 56628540153895) (lf 56628540153895)) (lf 105015642808479) (lf 1794139)) (node (node (lf 13624369291) (lf 141304224751841) (lf 13624369291) (lf 13624369291)) (lf 11611185293) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 97316511015053) (lf 3326247) (lf 97316511015053) (lf 97316511015053)) (lf 93091568025198314593222676) (lf 13758931085) (lf 16712081577)) (node (node (lf 4093861901) (lf 3342667) (lf 4093861901) (lf 4093861901)) (lf 8254906427) (lf 14564368581) (lf 1974385))) (node (node (node (lf 22541129293829) (lf 1135045110511911098) (lf 22541129293829) (lf 22541129293829)) (node (lf 22542605918217) (lf 3473785) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744817) (lf 14967070875)) (node (node (lf 5167751181) (lf 3285391) (lf 5167751181) (lf 5167751181)) (lf 91277957943849737030778894) (lf 14564270279) (lf 9371954918371161194702)) (node (node (lf 46732801122309) (lf 3522861) (lf 46732801122309) (lf 46732801122309)) (lf 7986405415) (lf 113813078204559) (lf 1925291)) (node (node (lf 122606218076303) (lf 3293523) (lf 122606218076303) (lf 122606218076303)) (lf 4094124077) (lf 103367511432038939215052822) (lf 2007157)))) (node (node (node (node (lf 2483101701) (lf 66528440279095) (lf 2483101701) (lf 2483101701)) (node (lf 532505) (lf 3375457) (lf 532505) (lf 532505)) (lf 1135011022429913260) (lf 48933972287513)) (node (node (lf 92919001325701) (lf 69827243728959) (lf 92919001325701) (lf 92919001325701)) (node (lf 32438613270539) (lf 3506559) (lf 32438613270539) (lf 32438613270539)) (lf 55530505150469) (lf 8389369941)) (node (node (lf 43433863536651) (lf 3440913) (lf 43433863536651) (lf 43433863536651)) (lf 106114751766697) (lf 120410416455883) (lf 843877)) (node (node (lf 31337759301641) (lf 3350935) (lf 31337759301641) (lf 31337759301641)) (lf 31339638497305) (lf 114912724066449) (lf 62129856929839))) (node (node (node (lf 13221798021) (lf 1693419988264583256) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599102173188) (lf 3359079) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 106115691405487) (lf 136904298930389)) (node (node (lf 5033287691) (lf 9445881521099733975230) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 2080894) (lf 24741897609229) (lf 24741897609229)) (lf 47833655336967) (lf 53332690001999)) (node (node (lf 113811198713999) (lf 3490077) (lf 113811198713999) (lf 113811198713999)) (lf 1532087) (lf 1495237412451287052) (lf 1892551)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 14631485652) (lf 140203907735727))) (node (node (node (lf 10134610055) (lf 69827243630683) (lf 10134610055) (lf 10134610055)) (node (lf 56628003266567) (lf 3277173) (lf 56628003266567) (lf 56628003266567)) (lf 9371810785588751548590) (lf 6241869851)) (node (node (lf 3020005387) (lf 141304224555201) (lf 3020005387) (lf 3020005387)) (lf 34637770743847) (lf 1035945575462789254) (lf 140202833862871)) (node (node (lf 114910844559503) (lf 3457321) (lf 114910844559503) (lf 114910844559503)) (lf 12685058213) (lf 52232104534087) (lf 136355549855912)) (node (node (lf 761869) (lf 3457357) (lf 761869) (lf 761869)) (lf 12685107371) (lf 14832803989) (lf 24696987758))) (node (node (node (lf 40134925950981) (lf 1711436586065756252) (lf 40134925950981) (lf 40134925950981)) (node (lf 1333096278779019300) (lf 3219847) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 141300197695665) (lf 9224371956933029609626)) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (lf 105015105872015) (lf 14564335817) (lf 1585320401457348696)) (node (node (lf 117110136316053) (lf 3522863) (lf 117110136316053) (lf 117110136316053)) (lf 12416639127) (lf 8781650092566125297862) (lf 16980517099)) (node (node (lf 122608365592727) (lf 3424599) (lf 122608365592727) (lf 122608365592727)) (lf 4362575925) (lf 14564384919) (lf 66528306045013)))) (node (node (node (node (lf 4630683653) (lf 13798705064517816729654) (lf 4630683653) (lf 4630683653)) (node (lf 794689) (lf 3490145) (lf 794689) (lf 794689)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 110512261177481) (lf 14093884496544902529118) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994736881380184383498) (lf 1294366) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 117111747322053) (lf 139103053766861)) (node (node (lf 43433863667727) (lf 3178773) (lf 43433863667727) (lf 43433863667727)) (lf 132503030833297) (lf 120410282221707) (lf 1917158)) (node (node (lf 84122774184073) (lf 3473729) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023593) (lf 132506252353737) (lf 62129856700463))) (node (node (node (lf 1543577607) (lf 16712130777) (lf 1543577607) (lf 1543577607)) (node (lf 99517145063557) (lf 3391851) (lf 99517145063557) (lf 99517145063557)) (lf 106115691372703) (lf 136903762026649)) (node (node (lf 9597722763) (lf 141304359002361) (lf 9597722763) (lf 9597722763)) (lf 1351104630041640972) (lf 56630687883271) (lf 69825364451407)) (node (node (lf 113810124955783) (lf 3227941) (lf 113810124955783) (lf 113810124955783)) (lf 3825639461) (lf 114912724082829) (lf 16040911015)) (node (node (lf 10404369013426501148682) (lf 3457353) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 136902151184553) (lf 7852466261) (lf 131407411798191))) (node (node (node (lf 13355901063) (lf 140204713140443) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 3228023) (lf 100617059377319) (lf 100617059377319)) (lf 4362592317) (lf 8255135771)) (node (node (lf 24740152582149) (lf 141303419248833) (lf 24740152582149) (lf 24740152582149)) (lf 61026049810447) (lf 40136939708425) (lf 140202833862815)) (node (node (lf 114910844559497) (lf 3260715) (lf 114910844559497) (lf 114910844559497)) (lf 16443154581) (lf 12322920488879339946054) (lf 1925227)) (node (node (lf 10478164998019837231116) (lf 3408207) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 16845889723) (lf 1761367) (lf 141303419363537))) (node (node (node (lf 40134926082057) (lf 1711436585662906428) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222823) (lf 3342715) (lf 101716705222823) (lf 101716705222823)) (lf 1153027620231151792) (lf 6510321755)) (node (node (lf 774698310208405636) (lf 3522821) (lf 774698310208405636) (lf 774698310208405636)) (lf 8781442908838841073806) (lf 50033081294923) (lf 141302345490649)) (node (node (lf 30238247673863) (lf 3277107) (lf 30238247673863) (lf 30238247673863)) (lf 16577454263) (lf 8781650092566125265038) (lf 16980467885)) (node (node (lf 999903581552459926) (lf 3277145) (lf 999903581552459926) (lf 999903581552459926)) (lf 4094074925) (lf 14430036119) (lf 13724918087123332661300)))) (node (node (node (node (lf 10000343173) (lf 140204444672183) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 3195235) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 103972048106303450790821912)) (node (node (lf 7379454317793767399558) (lf 14093884494345342271550) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129204361732267) (lf 1572928) (lf 129204361732267) (lf 129204361732267)) (lf 116561924391109) (lf 139103053717709)) (node (node (lf 87420906365067) (lf 3522841) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607889) (lf 1053962173263995018) (lf 1603345245796859940)) (node (node (lf 119307280507017) (lf 3227973) (lf 119307280507017) (lf 119307280507017)) (lf 94300641405253634983526424) (lf 8855446076609906966728) (lf 69826438291503))) (node (node (node (lf 2617368583) (lf 16711884985) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 3441009) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 136903761928345)) (node (node (lf 10403045515) (lf 141304358969537) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 118211393167559) (lf 69825364353055)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 14832771277) (lf 16711999689)) (node (node (lf 119857371897994) (lf 3195211) (lf 119857371897994) (lf 119857371897994)) (lf 9150418326558640242840) (lf 7852433477) (lf 140203773255855))) (node (node (node (lf 40133315338247) (lf 140204578791643) (lf 40133315338247) (lf 40133315338247)) (node (lf 127005338427527) (lf 3375481) (lf 127005338427527) (lf 127005338427527)) (lf 106115691421881) (lf 16846135515)) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (lf 11142328850567594852390) (lf 1477220814650114056) (lf 140202699579599)) (node (node (lf 936845489248256136) (lf 3391789) (lf 936845489248256136) (lf 936845489248256136)) (lf 3825655847) (lf 12322920488879339913230) (lf 13355992209000575352874)) (node (node (lf 52231030431767) (lf 3162451) (lf 52231030431767) (lf 52231030431767)) (lf 9224227824150619963546) (lf 6376054855) (lf 1974481))) (node (node (node (lf 84122371432583) (lf 16980599005) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416589993) (lf 3441021) (lf 12416589993) (lf 12416589993)) (lf 46734412161093) (lf 53332555767885)) (node (node (lf 918828891648401540) (lf 3178761) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524526761) (lf 50032947060747) (lf 141302345474257)) (node (node (lf 118208171548823) (lf 3424567) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 114912858316945) (lf 16174915757)) (node (node (lf 253977) (lf 3391835) (lf 253977) (lf 253977)) (lf 106115557187757) (lf 53332287348809) (lf 139104664330421))))))
set_option maxRecDepth 524288 in
private def p688759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27e0508005013d306653789e091d31c4c4748002982f1aa43824b798c32138a4a3c73b16f123be4778946982b227444f8845108e304e4048807178130462538c00981f0a6c1794c0d977a299a605c55d16df050c5b789d4981300740054c07810a023c00541a983522a52602c2c305ed300e36a8704980313dc27c8bc18b4e1c4c5e089e497ff11f429185d50fce21da5fec6d711612fee4588aae97f316743854bf78e4e13823f2c7e515512fd61fc82bc97e7090421282e497e30a2421082e297df1adc27b855c97db0a2c1714beb91e2272c2984be987fe10141984be78b5a16a420386a497cb13dc27d8be3960214ca5f0cbdf080e10041988acd17ad2f7e23d847708622b32511ca230e252f7621b83a508f12886510871297b71b545524bd9875a0cc25ebc43708f12f560d4801f02de026c004804717a12f4e200843108e92f460e18331086e07ca5e7c15d02c2047c045469f8d3e1a5c2d7491b810e024400548eb91d6246a5e6c4bd0006269c53788e08ea309943a8497b92f6169c47789e89797244c47a8a450fa525de4bb8328916722cc5574ad595aa0ca23a2caa90e8a2a825e4c997148323cc52087ce978f06e41ef4b95823e2e52476c00311de23b25e2c4ab09c11ee63dc8aae888f111c1984bc386521c4c4bb8bc19472288a5dfc12d0db615d25dec8f3136d2b560018ad512ed0be617c8a9c97770df40c44bb98f2e1f425dbc093176b0c1c5d64a25915a2aba474c8e9141628925d9c6370ff617525bfcb7f155d2ec652189d8975f04b40ad4bad825605625d5ca6513691d2632988748e8b1d243a28a99072e2aaa584c411083610745848a969743000c5d0899c903b20745574b558d66227a1cfc39f13070ca45aa89828f031e0454d4b9f95462e7c54d4b5b96b605a2584caaf0dc62c22560c74115812ea619488ef12f52e9e5578ad111611a9e2dc860113bd1a8e35385ab0d45277e4ef8168974b2a1c4ea4ba3807609c25d0ca6d11b92e7e3bf8aa8973b2aa45568aab0e721dba597cb2f0f9d2e6e3c987d0970f2e1c03f816097331cbc267429f853e2a723bcc77915352e5e2b88aa4964701fc5914b9197222a525cac1250015022e040808a972722bc458873315752e46315817f03512e3e3cb8b8d85ca2e2e3e78b8992d22a1c51d4b8782ba058408f8b22970b0c2418f8a9d15522e0e3ca87ca9107220c5564b818e721c5a5bfc3d3079a22b25bec7710e2d2dee39e8b798ee61c5a5bbca75124f282c4934b758b2e2a825b9c3cd06612dc62fe86190e1616645504b1f86920f3458f4b6f91fa242a5b6ca55102d095e54c825715392dae3b98a9a90fb210443e88ac91c7238c0014b69886610e41984b5f96be238a573caa315522b9c5504b678f4a1eac38b492991de24a25b2ca5913c52d8e4ea8a8713612d765ae8aa096c31df454d4b5f94b2248a5aec745155529ae5368a6a8b37166c550474b95321d2c550497192e20ca25adc91916b32b5400149df8b4e245c53689de96af069c1b781ac96ab29b44b847a78f5a1e9c38b492194da248204cc09915312d4e5378a0496a3222c3734b4f8bf217cc0fb4911948624424ccc8f91331253e521894e91bf237c4ef85a696431ea45904b4d950e25a2045c08b00152d2e4918a5912e92d2659787d2968f290c5204b4583ee07e40928188968706a40d680490315285e50c8a169683291c1398b3f91f2254a59ec3a3030a2ce259dca8715092ca63178b28967318940d44b3791e629043e94b35947a2cce53e8a7a811b02345504b318dde2cbe5208a4314292cb64578aae96571aa435981f9025a2a92594c8410b9a200a593c65b0b8a2c962f485ae964702240054b218f461c5a58fc36b06612c760498a98963728f43e94b198822107c54b812b03f50dc61b8836b115d2c5e23b847b086210dc1d78330962b2c5438587090d2a18ba58ac6cb0da218bc586870c96271c2c38486610c5d0b2e1658a9a95ff1e343c98aff05f12c4640d871688931fec3fe85af06621eec367881d089222ca581c8890ffa2c1c221c44316052c3e456881b15812c1642b8b04961b1a6c34a85ae96171b3c584c81d115d2c1e58387bb103a22b257dc3f115f608c44b88a6d12652c1e3fd85af0f762c1636488b08e071b4c2c48702834b069454a462f8c4618ba581c44906612c06241847f15af000c56b85a68bf720742fd4aff825e2a9257ec7090e1a17a4364862f8c5e16ba57dc3ef07ca0ca257cc1270242002a57bc74915311d1e3a38a988edf1dbc38b4af58e7e1c5a3ddc7b50f761c5a3a3c74715552ba63a2874715d12bce3f4883495e324b44b1ca4312c52bbe43b883514f629f45304aed887a2a72575ca7d13952ba654c807715411dee556877b15452b9e3b88ae58e761c5a571c28705712b865128712957b1a2455e85bd13be29b45244adf8d2616ba56ec71b05792b6e00188eb11d12b6655e800315af279456aca3911c92b4e4558aae8eeb2a8c3ba8aac95a31d84567c72b0e2d2b361d083ab06612b2e556876f15931cf438b4ac78f4e2a72562ca11125729f44954ac389e61cbc560c7750e2d2afe310862d0b5d2af633b86830b4d16f62de87f895770df40bf88249573184c417425b9532096c54e4ab78c26137255ac56f0aee030c28f4ab3906a20bc1b088189563138c26e803b0979) (ReplayFast.packedGroup 6 0x2a8c0768a9a81d72a8c0758a9281e32a8c0788a928b1f2a84549858f1545164e5518aa70b262a4a3bdc77b155116465518aa90b222a9a2cacaa915261654551462f955618bc55345498a922a8a29cc539154514ee29d8aa28a8b1514551469b954e1a6c5564b0d955a2c3455346fb8df62a9a34bcaa30d2e2ab2349caa30d262a9a34ccaa30d322a9a379c6f3154d1bfe37f8aa68a831504551469d95462a9c34e8aac8d43148437586a08d4721ac37585210d451b7e55786df15491b3655286cd154d1b3e55786cf154d1b8e55786e3152d1b2655786c9154d1bc63788aa68deb1bd45534b518dd615345a846db952e1b6c55246e1952e1b8455246e5954a2abc3728a968dbb2abc36e8a9683db07b454b46d7954e2abc36b8a96962b2a9c5ed8a968da32a5c3688aa68d972a5c3658aa68e1b1c3455347058e0a2a9a385c70b154d1a9643585210d49236e435882908a6222c3e388da91ab2a5c5558aad162a2a9a185ca9d153e0c2c5544305860a2a7a184ca9f15260c2454e48bf95562abc45f8a9e8f6f2a7c55588d5154d0c6e54f8aa906362a6218fcaa915260c7c54f46e78f6e1ef438b41f383f607cc33386e698b321dc43a87ed10920ca2531ca131163299453148ab91620ddc45548af915e22c440d87610e2d07de0fb81ab03f602fc48d430595320c1454e4c578c6218942d74c5580ea01c4550863b8c762a52629c5810c763146385870d0d9a2c32627c34102d121f620084070662207c43e4c198d3a18ec3864b6f96de157a17dc2f305f61dac60c4c4d875e0e941984c198e561f024d3c809100e12ec2d38c19134d312e3f587e9182531264658b0d0e11311e122824311d115c62898570988b1f2c4788a4717e623e647c896e898b151407880eb0016020c26284f2988712fc2b841a7834e2a52620ca45122728644894611986a20c441783930c2225ea478c7cb147a23c453d8c3f90ea21dc61bc849108e30d63f587ed12f5302605b8c0895bf1a6456f4c2f8e2a1d3a614c58d0e121c2c3498abe981f2f6402a81f297f3083410781ff15262a7c54b8319012e22260b080f1172a057a400c801111125ee4bd832897b307cc0fc85f503112f5602380c100152e1e3a18716928f1c5412e82f505f6030415448fd85720af4144828d044208945e148f387462f620f4c1e9152d106e208841b0dab07cc54b4597950223cc4e7853288ef04c40dc844103f102763ef809c887b303c54e414598522b341ff843308ed027661b809d01262a7c46b8bd7185e051454a409d986e251c2cb85c5013a05140f48a9304262a7c46b8bd5187107a659180e9170d051661b85970b8a16ac2d48a970402080c5498a9f1646235c074870b1856057409186e8813b30dc54a820f03fe2a7c54b88d7013e02740d98b16813f11ec47e8478813b251c61b809f028a057400e809d0092032c5558597152a07fc54b85c5041e2a7c46b8bf90dae2abc36a8aa518421a6455185a9161a2ab433885b10b5610f4202847708762a743d08a9515421864354805b03d230d45e8c9d916c510f61df832f17a1051654a894715422aac30c85970d322a8c04f85c5041e2a7c46b81ff152e2fe436a81450879247e47c891e83670e945f441b1836606c456a49e593ca169a61ec9b910e90d2e1a5823c83eb07d454b4c3b83ee2a5a3b9caab0ee62e0261cc8d70e1530de18a8317153e084c549409981322a52619cb87152d051600e80b7028a03e2511ca23036d024e1078213152a024c54945978fba165a618c9cf14862a024dcc845108e2f0247ac8f513712d2e1948b4b036d30be10781ff153e2a5c5ebcb5317ad301620e889c97af2fa45ef4b5387422f5a47ec43717d11b0e2d386c316a627823bfc4a909c11df624085328b2f2dec2d5877d157e165c38641e995421aa404f8a9500b604040ae80cb003a0b2461a877f013a23f40248a85180a30540f4841d18393016080815d03e6032c61a877f08222fae59d8c148eff26c44e484e10aa214c23becc2f013e167454a87090efa1b540ff8a968efb30bc04f859d0e1a1dfc5518aa10b5618bc5558a950bfa1c2418b85b100b62a94618843d003a051404e804b0efa1d4a5b1c55f16c613824ecc4a9094e30cc6008beb13ad1df606586a90e421cac602877d05922a7455684770d22104461a81ff152e1b5c55787a1182a2a1454688fd11e626c44e489d909c214c42a88c32986b12045bc8533115b2bac4d9443d95422a645558a950736027c18b859d0b6216ac2d4805b02ba011c04e80070ea61c5439087310e561cb43be8aad0d2230d409586e9087a22b261ac101154a1aa454e813d0dae07c455784770f420f8461a84810fd22de443b8b33136530d661989d513b223f44798a5f14f22a344198875111e3052619c55d1822157a618cc2f152a083c54f48ad85ea22b414d8866985f18c43ef870c985b07b40f782fa985730a41d183ad17d22da423b4c2988f611e42028b68984f13ec27b84a715ad30964448aac97ab307c31885ab062a30940f881ef08622f441d68bd4984b11dc23c83a317d1308e17d8a9c91bb23740014c21800e002404e4c1f800e002404d47a78f4e2a72223ca9d0882111a60ec477153d306e1d483b306612d7e0a1891591f2245217bc2f715390bf617e8a9c94472d7c00148e78fd221da050c8e71445)) (q (ReplayFast.packedGroup 6 0x2a82315ca950c562aaa312caa70c4a2a52310caa70c422a8255fcaa1157e2a9a274c4e9154118f65558aa70c7a2a52319caab0c662a82273c4e7154118b6553862d154118e65508aa70c722aaa321c18d0dd620a432146418dd6134c41486408ef31de455142c5858a2a6a443c887155921fe43f8aac910b2214556488191022ab243cc87915591dde54d877715591f563ea8aa88ee32aa43b88aa28fc31f8455447df8fbe2aa25b0cb6b155105260a48a9285870b0c54d42c985922a6a163c2c7153503a654d80e9152505560aa8a92828f051c5494695955a1a545534b1195522d8455644e589ca2a823edc7db155113c62788aa08b0b2a845498585154916065538aa50b022a822b1c563154915ee5518aa10af62a922c6caa3154e16345504599954e2a842cc8a9295f32a9c5ba8aa88b072aa455085831549161e5548aa70b0e2a922cecaa9154e16745494589954e2a942c48a928b372aa42cd8a928b172aa4549858b15491bde37b8aa6907720ec55547dd8fba2aa2231c463153d1be637c8aa68e031c0455347e38fc62aa23ebc7d715511bf637e8aa688d711ac54f483d907a2aaa451c8a3155d22f65558aa7117a2aba463caab155a231c55348b9955e2a9c45c8aac91a72aac55488d3153d23465548aab11a22a9a45bcaaf155622dc55648c995562ab44648a9e91772a7c55788bb155923365548aad119a2a7a461caa9155e230c54f48c195522abc4608aa691972aa455388cb1559233e54f8aad119e2a9a46bca9f154e235c55448c5953e2a9c4628aae8c8b20a4269818d0c891d3626988290f8e1d3207fc2ab027e148407f40f98a4204fc07c4827953a2be454940fb8556148409f80fa8f8315343e3888b0f811f1644588268ea3134c3e38750899f134c26744cb89a6153426544d18a9a1342266c54d09a61332166c2cd0f8e15343e247c3859a1f1c44587c28edf2aa43b78aac8f772abc3dd8a9c8f170aac43587c70a421e2a3c1c86b0f8e14843c1478990d60aac29087888f0b21ac15587c70f09200e43588028473099415582388943148426984a08ae715cc5524b05955a2abc5828aa685eb0bd454e4af595562bd45504ab58a422ad45524b0b95562c445574787855614843e3878690cf21ac433486390d6222c431486590d6222c4324869911621a245ac8b5155d114e5558aaf16162a9a206c86b08a610320e0c1d9038106fe0ec81be85530aac15442a7859a0aac153429f853e2a6a15fc2bf15350ba61748a9c853b2a6c14e8a9c85470a8c54e42a5854a2a72150c2a115352c3e5518aab155e2c3c55642f185e22a7213dc27b153109f613e8a9884f309e454c4259953a096454c426184ca098212fc25f1539098e166826284bb097454e427784ee2a62228c2cd03b2222c2284825905220920c5c1d9031506260c68188881f21ac155840e88872abc2218a9c877f20a4132818d077d0ef6414826508a60ef2201caad08062a6a1ffca9b07fe2a7a14dca9d05362a6a200caad08022a7a430c861155d217642e8aac837b06f454b4439953e10e4557446588ca2a7a230c461153d117e22f8a9e88672a7c2198aae85df0bbc54e442f953a10bc54f4435953e10d454e41ef83de2a5a0f5c1eb152d07c60f88a9688cf119c54f444f859a114c445844e889b2abc54b844d153911165578445152d110654b8441153910fe54f8a97087e2aba576ca9f15da2aba21dca9f152e10ec54e4437953e10dc54b4431953e10c454b456f8ade2a922bbc577154915e62bc8aa48a8f151c55144979546125c550449d893a2a8a24fc4d30a42127a24dc49b154112665518499154113b62768aa091b321ac41486eb11161f1c46c4aff95262bfc54e484190822aaa0d6c1ad152906ae0d58a9488e311c454f447988f22a7a581caab155e2a745568b03154d11ee23d8a9e88eb11d454f447388e62a7a2d0c54d0f8e134c290813f0b41167e375854d0a421f1c269859e8eab099441484d30f8e1d5204bcaa11526025c54c415382a62a4a0a6c14d1525024655080911529067e0cf8a94812b2a845498095152902360468a9281132a4c0448a94811f2a640478a9482a30544549409981322a82040ca9301022a620abc15715250c8e16687c7027e099415583228643099422982cd05561f1c190423d84ca08f211dc265055608ea3a9c82909a609943a9474f84ca20a43e3874e8a6f14dc55145618ac22a9228ec51d1549147e290851e8a2f145c55145158a2a2a8a28dc51b154914f629e8aa28a272a8c2898aa48a6b14d4551409b827e134c132809a81fb0aac29080fc81ef0aac09f80f682770b342a6813f027505660ac8a9283f307e454b41fd83fa2a5a0fdc1fb152d056e0ad8a9282bf057c54945758aea2a920b8c18d02e1128e26984a28c4f2a843138aaa8c472a9c3118aaa830f061c54b417f952e05fc54a478195461e045564409955a2a7c2048a9a81e72a8c54980f315350c4654d8a9906222a4a17fca9d15360bfc54c431595362a7c18a8aa886272a7c549831315350c0654d8a9f06022a7207aca9b01ea2a8a077ca9301de2a6a181ca9b15260c0c54e46e98a9a222c0ec86e8827b0b342a681d9027905760ae8a9282c305845494b1795562a5c58b8a9e8a7f14fc551457f95462a4c2bf8aa48afb2a8c553857d1549150e2a18aa281db) (ReplayFast.packedGroup 6 0x315c5534aa998aa2a9a551ca95155a2a845538c5315492a7e5528aad18a22a9a43ecaad155e2aac43e8a9e8f8f2a8c5568aa7152a306455042fb8a9a1f1c54e888b05f52a6e5558c4d153d2a665548aa718922ab22b8caa30ae22a92549caa915ca2a82262ca9315461314550452195422e1c54c434b953e14845f3426584ca0d2a0d9ca9f153606cc555409d95522a6c04e8aa68f4f1e9c5544c17952a306c5554bdd95562a5c5ee8a9e981f2aa454f8c39154d2fe654c8aa117f22a8a049c09315312f8654f8a99155a2f8454b4bd9982e2a9a5b3caa518862a82590caa516ce2aa2564caa915922a623b9caa90ee62a6a414caaf16422aa2400c82910022ab20c6c18d17b22a5a5fec18d181e2a5a223c447152d2f1e5e38a96887b10f454d4be9953e2fa454d4145953e2abc54c8145153507a65498a9503d22a6a5ebca9b153e2a5c5eb8a98928f2a5c5538bfd155d0aae54e82ab128d301e54b8c2d153911de54e8477152d027e54d8a9f013e2a5a5a9ca9f152e2d4c54c4bdf953e2a5c5ef8a9892372a8448d8a9497a72a7c5568bd3152d222654b8aa311122a4a479ca9511e62a7a601ca95180e2a625edca9b153e2abc6158a94979f2a9c54b8c0315492b7e5518adf154d2efe3e3882904ca30ba269c26509a60634610413f84ca134c09f8c1e97772a8c5538c2915412ece5558a9517662ab25c0caa917022aaa045ca9301162a62591ca9316462a52560caa3155a2a645608aaa976f2a4c54c8bcf152d2c265848aaa97272abc4148a9517262a5a5ccc4d317312ed65498a97177e2a925d7ca9518662a4a5d6c18d17752e5654a8a9d15322a4c5db8a9697232a4c54b8baf15492e1654c8a9d15262ed454b4b7d95262a745d68a9696f72aac5c88a9696eb2a7c5c28a928d3f2a8c34f8aac96872a4c5ca8a9683b32a540ec8b4296e32aa45be8aa296d32a7c5b48aae969f2d3c54b4b6b95262dc45534b5795322a6c5bd8aa8967b2d5c54a4b29952a2a7c59e8aa690d721ac5558b29154d2ce654a8b39154d2d16549818d168a2a5a1b8c371155d2c6654e8b1915252cae5498b2b152d1ee63dc8aa48f7b2a943de8a9c8f532aa43d48aae8f5b2aa43d68a9c8f672a943d98aae8f6b2a743da8aae958f2b1c55447a5954a1e9455447a3955e1e8c554485f90be2aba42dc85b155922964528aae90ab2ab442a8aae90432084557482390462aba40dcaaf10362aaa43dc87b155907860f08a9683cb079454b41e383c62a5a179c2f31539207e555881f155d1ff655587fd15591ffe3ff8aac82db05b454a416f82de2a520b5c16b152906160c28a9495772a5454b8829157505ee54a817b152d065e0cb8a9482fb2a540be8a96874f2a641d38a948adb15b455245698ad22a92260caa109822a92263c4c71549207640e8aaa960f2abc5568aab154e2c1c54e4857955e215c55647bf954a2a743df8aae88932aac5578a9d154e112455648a7914e2aba454c8a9155d216655788591559112e557844b152d0e8e54f83a315290ed654a8a9f076a2a621d4caab07522a521d6ca95075a2a7a1d8ca9507622a621d9caab07662a521ddcaab15320eec54a419d833a2a521d7caab075e2a7a1d2caab074a2a7a0ccc199152906860d08a9487732aac54a83b9153d20de41b8aaa85070a0c54c474395421d0c54c473f95421cfc555474195561d0454c483f907e2aaa41cc83915552ba65548ae915551ce6554873915551cee554873b1541102e556840b1535101654d8405153d101e5568407153d11a62348a9e89d713ac550463f95422aac31f8a9496bb2d7455442c185822a6a279c4f315411d2e3a58aaa850b0a1454c4233953208cc54d4235953608d454c4237846e2a621d5ca9907562a7a1d0ca9f07422a62566ca99159a2a7a58eca95163a2a4a1dbcaab15320edc54f47478e8e2aa257bcaa115ee2aa239eca990e7a2aa2565caa915962a620c0c1811529060e0c18a948993132455240839542020c54940879542021c54a4085952a021454c407f952a01fc54941b983722a5a0ddc1bb152d0bb61768a9c8acf159c55241e783ce2a5a2b5c56b1549048654e81211525049e54e8127152504a655281291525048e5528123152515962b28aa4823f2a4c08f8a9682632a740988a96826b2a7409a8a96824b2a4c0928a96826f2a9409b8a9682672a5c0998aa482572a5c54e812b15251fee55587fb155918d65508635152918de5558637152918c654a8631154d1b4e5538aaf0da62a9225fcaa5097e2a8228cc5191549144655285111545130e55084c3154904be5528a9d025e2a4a3d5caa50f562aa23d8caa515521ec454e4139954a2a7409c8a96825b2a94549812d152d1ebe5578a9d0f5e2aa20a7c14f15250bae1758a9c85030a0454c414b82962a4a13fc27f15310c1e54e8a99060e2a4a18bca9b15260c5c554430f95362a7c1878a98863b2aa454c831d15251f663ec8aa8861b2a74554830d15250c6654f8a9306322a62237c46f153d11b62368a9e8a1f2a8c2878aa48db32abc36c8aa48d8f2a943638aa68a97152c5514703954e2abc549870315492b0e5568aa315862a8257ecaaf15562bf455345fb955617ec55747078e0e2a9a589caa716262aaa384c709154d18ee550863b154d066e0cd8a9489df13bc55041a383462a52314ca950c52))) (q (q (ReplayFast.packedGroup 6 0x21dc43a87e90fd626e2132c31518b209945458b9d0fc607a60f482c89517316454582110b392a2e62c8265173e2c4418a805105922d5c5bf8211013a2a2c64fc6cb193d2a2e384870b15161a925bfc21111ad0b260af82c902c12d5e041808d1686002c074815c936b2edc64782c981de2d0a132c7df062a07fc3ee8c590e722f6c214805116222d8438b8721173e1a445498a7b0d7e1e84164831503fe1f7462c873914f6045c5ed87a10d7e01445ab8b61152608142148b9f1622016c0448b23013a028c07489b502ba23cc13280c107fe0b2a53dc9791646057c6558160939f03bc005497981d2048c0ae42c982be058406582c901d211ec09e837f11e600cc1e08b5d139e290c5468a671502227c44e88091016211c5bf8c3512f220d4505860d13cf279c2d349b58d222f6c23d847907c22fa4202837502e606a42fe8aa716c6191c25384ab1602138c4d98a7b136932e61fd8cb78fda21da65ac6d30aed2a2e2d6864494f729f45328a7b151621dc47387eb182932ce0748cab81de04a40054ca790862272647c15f02ba03a40454c59862a083410087dd173b027c47983ff0862307239cc34b11e60ffc39c4b7f98b20fac1fd832896f72c5409b857680a301443b94b5d8a6214cc27c84fb0902120c47441b3813e06cc58b4ae98e3a09d24ecc34b153606cc39cc42f18390d2e23d8479086a2fa2028c8d306960c2c0288739077208144eac43b08f11f56197832b086a323a39cc21100a32754469834b06161ce421d8b1708f20edc54d83cf0faa01424eac8d306960c2c5ce81ff077218f423c847b085e10d4207835106a6272e0d481d912a717e4420483993a620de4cd896680a311e417a82f9074a0144130445f94fa257c15c434b98c2117c073834a88bf20dc5ce88d3077218f422f87e1162e11e421f8431081e0d441a98b7b0e72329a22fc8370c7a2e7446987e1077211ec23c83cd081e0cac1a8835308a2076440e884086971f843ef81ff0e8e2e741fe8691106e234c5ee8b170faa2d745c0873915d21d5c3b2845f08f2104421f8431081e0d4c41c87090e162c4c1a589530ade15d40298caa92a717f43d0820d12a604045a1800d139629f44b589b305c60b94271828b0902311a4e5c95f13960af415c85330a620894145847f188e0b944b4896d150e28644d889db09c2153c648495383ea057c0248188907311e421f86cb0da218bc653445f962e2f741fe869106fe2a6c41f883908be322c1e8870d0e162dfc11286a90cb62c543d086a50b62254c080810b02be1b54024818c92a727646488b6313ae27543028a7d150e272c4a48952996309141394caf82c2057c05b80fd000a04f2656c2251917322c15e4ca788f2329c4204cab8c5e188c3638ca9973215ba619cc3305c5329e1bb87c4994b0b944b48a87129209ca651c6cb0e11327e36885ae92a709cc1228632855b1e8465186a912d2275417182e517e6327c12289d311fa266c156895304e9328e354895d12ca2a1c50c89d513a2327a650c3af08f5327e338865b0a6616bc23f84810da2045c6484c9d87d2326e14482b897eb08845fa4c9992f20ca264bc2090861325647689c698db016c636480390062102649cad311660f5c4334c9193b2157a647c40f08e5323600e80fc936f284450a8a7d1486272c4db84e10952129c3194837842220da645c27512be29f44a54c89870a09ca4b8ca6d12e120de10a831f173a0ff434488d3077211ec23c83cd081e0cac199835106a61ce45b880e70faa1f7c3a38b5d17021d5c3b28837108217f431586370b5e0814208843f176a2f9c3d086ef1422286c53e899b12be272c53d896f057a0ae42998c6510ee088c145847f188e1fdc1728a49190b045446eca6d11b920de1dc8837035a06a403f85f903163212643c4f50cdd2d9628685a716ca2702642c7c5087d30ce172828d1865320e0d48c8182e6007e0d5801f035131fe099857498fb18f43864c7b8d8e16ba63bc43118ed31e623d8bdd17a6101c1984c77886e0cc23b6c5311802089413a43db8eda0f6c153494d94ca253263ac05d134d0b6e08082db0aea1aa444e4c738cc615ca638c42f086a0cc2445c1fb11161b52604c047181131be0d581a50b9205ca14fc29f0e2d2f5617a8bd5184531b603a807118d718fc0d54c698e6e0982633cc410fa12bfe3ca8afe98cb1c6443b4c638fce20d2630c73916e1317e27a853098bb211c43a4c5b8dca15d262bc07704ea31563e8894d14ca28fa629c2bd18a3257c53e8b1a989b29f44af4c4987321d2a621c7750e2d30e653e895f057930ce1458c46985f17440b84c2d8bee1342615c20f040630a63658aa6984317d45864c1f8bfa1c3260dc8f91521306630986170131301635486bf168607ea5f3c6a90d661ad40968574970f058c1ac4ae58f423012557c349069e0a12556c82515a5127e11b849f00612aae0778826954b0a7407482ca95431f144204a9d900e227a54bc4a70aad18ce299847f0c652a5652189ce92e71bfc0af488b8cce070a414c0cb02b10bde537897306510a962b985750be22e6213ec27d0116053415282f68c6714cc29884811801189e31386330b5d1bae41488aa8dcf307423d842f1599153655286e7153907ce445854d0dd607cc54b48ab91562aba457caab115e2aba0fbcaa1152a07dc54b4aa7952a) (ReplayFast.packedGroup 6 0x181e3038a21901220ca50fc9e713ca2b841148b58943b1b3456f40ed81da03d4005402f805e128a50cc6350c5216ba505c4970c6a13ca504c51115e9263e453857490431c5441047c7919e1f1a49ec98f1279256e4c7895a93cf282c4f34a03941628224fcca0b13f1271650589c4935b282c4d649a39416268a482ca0b12092476505891c938728e44e149ab947226aa49cca391271240e51c890292af28e44ab49439472250a500ca59144123ee52c88fa8653296419448e394b2238a4ffca5914ad27f652c8a4c935329644d4499f94b2267a49bca59126d250652c894093d329bc4f448f794de23da001ca6f0005278e5378a4a937f29bc4df493594de24d24cdca6d13c50d1e4cd83468037266c00d4931933624c232cca190cb1179e50c85e693a328644e849db9432276a497ca19125d27be53289ee93d729944f5497d94ca25f2470ca6511c11d7e53e875e8e3f29f438f49e194fa27822e1ca7d0b8527c654389f093db2a1c4f6497f950e25fa4baca8712e9011654380448ebf28dc3af49f1946a1d7a394ca330e5127be518872893db28bc394471f94521c7a4f5ca2b0e3d1c4e513871293d3287c38949e3943a1c4a32cca030cb127864ff86589303280432c497f93fa19622f3c9f10bcd25f64f785e692eb27b42f345c393d6170a2d3c9e90b4d23ee4f185a691ef27842d3436993020da2470c97f06d10d1e4be8346865325d4194404591f6011200dc8f70035000e470800285b70b6416d487d916e21f2587c8b7161d20862d68820889322dc22448af916e22ba662c7cf0b0d09f60ab827c960f22dc5834b03916e2c0a2a1c543198931e666683a296ff16045bf4b5796ae0b22595c8c918f120a606f88288f8f16343e345418d6a2caa262c54109892c6620e8b1897b31acc5ec42ab865e0aaa353c6170d4d2dae30b8b6a95f70cf457d4cef872e20d264dc8cf1935307e2be8c1e92d322ec4b443ab91760eaa373c3050dcd26d618889b4991f0c44647473986021ce24ecc30113b10d2e180834a828b0c3c0a248d5918e2352551c8cf15452f5e1878bd695fb22f457e4b0591722c12552c3031549114e45e84529857085c6154c4f802a313a617c02d185d2eb62fc8bac99db10ec17c4ceb8346085418f8595111208446734ce994f21cf2673cbaf01d62c8a672cc1d08f610c44794ce3826a002a264c4c90ae533860be81fa99bb04cc0054cc58a7a30242b94cc18a2615ca0d1c7e1034532be32d85ae99370ab454f8695154d324e1208272983f0ab456f86250d9a1c2a410c6cf1042324a5e8c9c10a15018e255806309c12d8e1f38c9a9487088413a49698ad60e8c2038b6887570eac203840116d22b3423c41a38fbe068a4afc6710ddd0e8e60e8479080223ca177c3b508f5068e0ff81a311860e8c2b582ef0ee3101c20083308db31b642d7456b88f630741d68b6887470e8c4b441a383fe1dc410082650fba0bbc3b781a30e76257c657820519810ab638687090d8e2a9a0d1c2ef0ede1c843ee877104ca039c0ff820100a2016c03f8b1d16460254051856b0d7e0ab40d18a2d08fe12044af81170f422f424afc26500a2333466241a38d7e016c07386710d0e19ec38681a308f611e41f084070802333419881170f420d6c5b188fd0956129c4af8b0114fa26cc27142ad8c26307c3018a850ce2221c34d863308f630744e4837f082233345438117055915ae3d58a4285df1f743b8826503fe0804028878919ba057c0b080b701fa0014013856b0ea60bba542c5fd0c261c2a177c3b5150a0bba2b5c20119ba0584132877102be02dc07e8025005200143c487dd03fe15ac61682050c7530b62798c2d034d15ae0af82050ad533763b8805104ca1e240ff820119ba2c7266fc63b0e1933763a9809499b71c343848ccb8d922afa62cc5fd0c2e1c325f2c06b0446322a177c47905de0a12542c479050a0dcc13145978902165c4734a79983a11e41a4840f065e0efa1d5c47b183a0eac5b44a4382460a9405e815c945b14cc45684e292d310e423c47e397ca14c23b8c77b16e21dc40ff87e311861ea4396820519951f8e10081ff19b22b9c5b887210ef609940288429040a235c3f1815f02c20404065854901e203ac60f87090e1a0ff400586a90c622a9c094804f0c8e1e8439e8cbf11ca0dfc4b78a8712d22a145f9889f11fa312c4af8a7d14c220d24b7c95d14be23f44b3c80b1065239623d81a506a205ca3f1ccd908522c740448b23014603ac0ae81010246030c3d086bf197e0ff466d867115be1f8c2eb8a83150229e44cd8a43150e259c4b78a2d150a2fcc1718bf105ca227447e8243108e03841578c350006316438f88e5090a28e44f24cdb8a961c3431884a299b3335407880eb104e335e591815e99ab05840ae81211645334e10f803099a316ac3744ccf835a069455785ef04b2062a666c435085e23cc198840708f5332e6648adf0d261b3c6494cc98e121c34663c6c9154d1f8e56f85d707fa1f8a4deca6d1379331660e8479076a23cc3a987890801330e1e782a899832a7c55386250d8e2a622b5c63b0e1a1c2c32d856b0d4a172c2794cbf851a21143cc889d18360b8a65ec39b04e532ee2f485b10c8932ae12282411785316621487a117da311a5bfcabf09ce1b1c2b749a194722682545cbf311f91e2638a87888fc7)) (q (ReplayFast.packedGroup 6 0x375e112826e87c70f8c64c4a33894a157a4f0c08314650f561ea844e836b211c0da89e09bab2d0c0bd81f49ba7061c0fd4dd19092211c4bd4da58fd23692652c42504823292698c4211a61373e13a8273048635da302c4a70c0a1382665cccb17761b3c56f4dcd89522dba6aec8ed1ab9372e403880b04a9372657e8adf0d9e188c3854dc799921c2438686cf0c89371656d8a7515c2214c6e1c7e910e1332e5dd8ccb0e193706110839104e93496083810316b11f8651c87091a4a17ac56f45918fc216426dfc8731062201c4dc4dbd8c6e16ba649c387192536ee1ee81c29b7331dc198817d03e536de46f84af11b92db625484a716d936d653186ee967b069c59e818a9b6731346cc4db18c0628826d7c7eb0c1a20d26d6c4470da936ae254880713d936a625388090abe227c4ed8a8e9af735ec64c4da7982a1e7c5704da5844a1c7a6d1c1f30bd207ea6c1c57503ea07ec2878d829b330a3415c4d95844a0af26bdc28b15b51f7641b8d7a8def1bdc3ee4ceb8e62098224bc63b092e36422cac595179d1f762ba85958a1e2a9a2c8cceb0b2a1f741098201041a1642651cca3154d16462c88d991b29368658a87089b3f31344b54d9d933211720bbc8ed02ee2ea26cdc54b0ade127463d4d99954e1a4c6514d97908a21d26cac8d70b22303c38686d115bd364e404861a8c9f211c32788749b23327c3824d8f908a22725cfcb9f04a531ee3668c7a9b1b016c55480710e1a2b7c34c8bbb0bea17c62f88d07093213ca6c5cbbb0da21b2c56f8abf0e19362609c8c5a8d8b1b1447d8a069b0f304c4184d8583ea07ec6c1c3d503853606214889e983730cc60d8c149aff09d41398d7d844a311a6bdc8f90566099c16e4d7992e2245c0b44d778446088456a416591f605944714b6782f6098a370c6e116cd35d640b8845112d35ce25484ab15c2089413a827106be09526b8c22504e124a649489c69adf111c09882f89adb17f40d5444b88520b92222c44508960cc26b5c233050925be419896f09c135a65cf82549acf09d46b2c94d121d358e49e89a49ac316c42d74d5f91de09526aecd1d0b4d356e0d681a50bde062a6acc9a3128935563f68d549a23129c2558d109aaf202c64c4d55872220d256cc55f05c2129c1458ad89a670a340504ceb9a6633aa6a9c1c30da935460bf86e103f5353e0bd800a9a9b1b6c37085ae9a9723cc2384d4982f61b526a3c8cd1a8b0e8c6728d43886e1dc26a0c173000a04ea69fc7ed178721244228bc28d03103c23846758d0219d42d34d3d8b92190269dc28d05c134e638c8a589a6708742ca4d2f9342279265dc1fb07aa07d25f5c977127208ba5cfc003127d2dc6579883515c2268c52c4ae7894e2f02563c5130ae925be2f288188f572274697889e8ef72224041808d0dbe2d0c0ae459595ce349c2ca8d330ef623443d4c7a915be188c368870a8f531c3438486cb0c5d1dee6998b9f0b2a349c4448ce71a72235c3bd812b0876057423c8c1d01d61b7c1a4808b00960efc61182f3065e2b1c154477b9a6634e446b85951a4e339c30c8b9f1112016c3d48d3b01d6022c1cd877b0a9229e43868709082232ec1fe80cb0b2a2dc42a487ab195a1c8438487a112de1aa45f54d3b9a6634e446b85951a4e339c30c8b9f1112016c3d4815d0ef62edc0808b43025a0e6c00687a107fa29e420881f1194a1c24120867115be175c61f8aef15061fa447c8c329a731654693820f19cd34de40388fc9a6b0f641544d33842e33aa673cce71111317633a8c5c953b1e7454e4d3190922272697cc130eb60ae2696c16102ba02344134d079a0e06aa695c7a5152534a6363862e9a4f080c0d14d258e1214ec5cb4d238cfa317268bc07f02bd1eae5b887ab1a2d348641a8c4b1065347e14580cf057134763f5868f10ed346e3fc84951a33268c5284d178b2a13245b84d15800a001c09e4d1396460582688cb590d0219d44f24c6184460af23d4c7a90b2a31846898d1098c3080c63044c98a7a03c436f8a6d0991344e10b8c609a232304687c6d70e1134365d48a5d10311ea663082170f5120860968c5a8f532dc43d4877b1182208456f4d0b8a260a92090c16102ba04840454d09844609d2630c1a318c1341e0d383ad02e534162d686409a072b7c3678d018c4a1c2a674c9a112ed3186461859518c210fc4448ce70ef62e7c6748b7099ff1b3c36485ae99fb23146644cfb938a256267cc42f087933de47689c70a1533d650084b511c533ce0398b7899e31c3438486630c5d28de0238a368f830bcc17c87370f81295e3c8878f15c121ee34186770b4d03de002800901ee15fc094808102bd1b7e07880eb00150ebe40e86df119222cc52b856f16d221ec2f583af108133363e688fd10fb20dc52347b990ae16ba36cc4011536101c5b4887d0c561b623d9c7b90f661c5a543c47b08f210041bb833094fb0adc15a80cf07ce2b52537c05b02c128a61128a2894db04a4091800a94cb2b6c4768ae1109e169a36cc401080e0cc440f83b9119221f431b86d9116529662df849494af207436f8ad2828b22fc0a24a4d8f6e18bc51c4a4b8d8e143c5cb4a398e1a28743854a378046002a51ac15d02c204a40918a33811a002a518c15d02c2048c0454a2f8e561d3a515c7e914531f2c4f58a3e944f087c015827506fe06b23a0c7410e2d) (q (ReplayFast.packedGroup 6 0xa246bd4dd390ea35ce4b18a809a6b0cc400583c101462b5267dc5931172332c6e38afc98db1b8c6e94c678eba143467d8298977719cc2d34a878b0e2a62441cc2903e9117e3e9828706db117c51e42618ef21c5a0c3c7950f2604e2038c187110609840c3840100e223cc10a834c80e334d413081870ee201c410c843b02560d341b6836f18460bcc36a82c38ed60b0a1a6c43b061211e2130c1870ee2100446782610d962eec543834d041a2a9a543c43b02560c2436a847903860db406282f2869b09843688b0d119e1c345dd86d7162a327c2d886cb0d5201c40c38771150e0d6c20083e10876319c1a68b9b14762cec5238915147a313449580db0f2608340d581a900b6058c0a181010212041436a81af0386075c09f858d0cf60ae415e82251aee0f143d54c67830e01c406d82610da22c34467870d17761b5c58a87930d961dc4543840108762a6c63687cd148e2454106814303560404278813f1aa52eee0c38771119e10ec5dd4c1b8ff62102130c1870ee2233c21d826117770dbc0be8d3508f1216e4a28d7284c3061c3b888cf150e101c200843b03f630ec09881c30d2a19b4383885b04c12a1e1828b5290b704e43c980710256036c0808aa905db319c0a14261919e10ec4a38b2d06e20bb454341878876061c5dd8261183607ea130c18704c20c2403880db1c1210ec467847506fe0c1470086a90dae1b4464f8b150f262e6c5868a471476245459f8b3b041a23cc31883c10e1a36ec02d8075034e16342e98c2510b61e1a6ddc14304ea09cc01f81051aee0d8c405889e9777061c130830900e2036c704843b119e11d41bf83051c0200345dd86d7193e2c543c98b9b0b62291c51d8a3f122a2cfc59d88b1041a23cc0b686310782069c02d8091028609d41398db1007e04141128d77048e0d8c4058a6511312eee0068007030e0984184807101b6382421d88cf08ea0dfc1828e0103f630ec080813905da06bc1518b9b147a291c51f820d12562bac48a88b111e6050c1e0805b00ba2aa403a8707034e2eec3388b0d02c6075c29885330bae0fdc27d84f715b623b464c85a7101616fc41842a3928e2c146dd418784c20c240388e090876233c23a83051c02061c151820d128305fc0d0842b961a1c1a151c00506de036c1bf88cf0dae1b4464f8b15161a06240b68b9b11e60eb40d0819d148e28fc1e0870d122a2cfc45882a300ea16840a1827504e6127401f81051aee175440587e710610a8e003858d093608e20c3c261061201c4704843b119e11d41bf83051c02061c35486d7162a07943c98b9b148e28ec59f8b3b041a23cc0bd83c100160a8c1ef8843112e2274405842b1312262c17b8941044209d4137805d1b95061e704843b119e11d413083051c020c240c38477069b0834479418786de002c09a817b030e07e41df8b0d065a0d340e18e0d8cda3092705c4c10e9d08e607d82390061382613082150611381e4988a469c0b2c540fc4e01887623247008e03877211d2700c2611a6b08341844ceb959e289265ec79318cd301e197832d001204c41518d6f18d20bca5fec8e312111cde261800a89cb17dc0c442a98aea13942bc427b85e631a467642618876381412ec43b025611c460e88bb04ba2b34130827b0da909861d083b5159a04ac21d826104f70f6413d82f284c304ac0fc818d17fa301c024873702bd097621d8c1d11762324238812b00e209741308c230ed60b0c0fc86d506de32f41548d4b0012063265ec36f087604ac611832d05460efc66b873785f6158a130c25d087601c4238812b06da09846754473942e1bba161c0c51a69098600480550daa0f643b382a884bb10ec60e88bb08e204ac1798ced06da1cdc1304071887610241808e071c1209741798ced0e6e01c42388c1d06da22ec130c26100aa012c0fd815f0ac61d843e040719c120c0421d8e0704ba0bcc67687370f1a08fc20482c311921f445238b3f08e6352c0388cbc88e7381c180825d19da10ec70482f30e6e1024196832f04c200140048e0085871024239836d04c2001400482c3065a38063de80f90f011ef611e82ca85871024701425d8602102421d829b1a96380412e429f81ba1e0212ec29f081210ec180829b1a960a747038c1d119e097461187bd1c1a002c161815d02b2382c0414e0d81de05740ac808d1c17167c3c0425d84be09740058bfd01de05740ac8781011a167c0e185ad0db606240fd4e099c0e10ec18087770e2e096c3958c229c0f04ac180843b0812381660e8215119d380e6a58e01843237fe4678c1c9bfb196c5a84dfb86fe20ca6b3c65d0a3d338e35686b113cd306e0988ce29523305460d8a9100ce2d7a4a7c0670446359c0a14369929e0da2531c6ef14c62bca6f9cdf3193137e650c84e70cba15ba6fbcc931b9d37d6446886e9be7268c24946438b8a190a470c3870482202c4704a8f8c022a3a694c1e303512a3e40486b10bce2a3c44f486b8e1234a438646238c461c2c2f985f5035221ac1ab88409be32a9c385462d9bde18b43864def993e2eea6f6c6b70b4d37166cc8c9d05720a2c6e24deb8c5a327a6f4c04f001534063688d0099bb04dc66e41b58cfa1ae40da4de784e609d4122822515c137960be87709bc70a2c16e4de182f630ea6efcb431bbb02540ad4ddb9236069a45ac8671169376608a824305c9) (ReplayFast.packedGroup 6 0x28f45238309189a23e46bd87950e060b8416f8e290202104461481fa971301d4032806f11ae1c04462844b0d020c245ba8d7b1c5d1a06225807500ca01bc02d8a6f02be00944138a6d168638a45c48b9a889701dc03a805b062629ec537815f03d22e6c3c980ef0202291c41388f9089506c603b8075038209a4135805b06fe06c4312863d070e0e4470f88d70e02233c4628681062629bc0af80ef01d237a2340c07500ca01bc71a868106122dd46bd87950852291c47c82de8d0301d402d815f009e062c197832b06ea1a0271ac07500b638d4095830902bd38d6032806f1af61e5471a4e1f80ee18c40cd8aa70c7a01d402d8d351c3e0d3471c859d063e11e40f5815e9c7301bc0328e379af638bc3e94e358f9a38be51e8c4d14f9387e03a80771a6a0194037805b1c5e387c6e385890fa6291c47c8e319c520c2457684789c5335ec08b879705c131e61848c789b8f371c34a83fd0fa621f47144e2f8b3a0c7c23c815f06ea013c6ad4e1f80ee01d4032806f0fba1f4c51e8c4d1c3e0f84714c07500ca01bc15e82b5019635ec1848a6e9c3f11ec53e8d7b06111c0e64d8703183d1f762c487dd10fa2e6a69ac31308f6101445447dd8b2634d41848c790e070ff438141b180ee01d40e0826b00ca01bc02d837f035a06c40b5816d0fba22a4184831f062632bc2c485930f2e039c3e68a3d189a0af415b83e107ee11d46bd8b691c3e31da657c70d195e1c2a69ac795085238a42c448a988f611e41e6837506611f7603b80750382016c1bf81ad036200940b6816b02ea09a4135806500de235c46788c50f6e0e1c1c887dd1c6229bc2c485930d7e2e6c3488a3d14762bac59989750fc6073461f47dd82fe05f463b8c9f0b5e0cc40de83c103f23264080812b025a061c56d8b9b148e23e4170828b06261ba65f48470836301dc03a81c100b60dfc0d6826b00ca01bc0d8817f02f62d0c00580a315b61ba4199816f06a2327c2d781bb03f210fc21d88a911ae1edc2338795070e056464c80cb01d20f9c3ee48a988f61c1c385831f06262c3456f85890f260ff445447dd8fba1f2a374c17b001605f40bf837f18ee0cc40dc81f9193e1b5c2e986e90f6e2e3e42087c58e5a1f12374c387072234d20d8c07700ea070402d837f035a09a413586e903620ccc19a83910f6e2e3c386870b0b9e32be2fa8cae971f1edc2ce85890b262e3c2088b6906ea1e4c198842f1c53045c5c64e2194761f325c7c4790612367c18948a98f9a28f4626870381ce0af2374c07700ea070402d837f035a09a4135835b06ba0e1c3db88a9066238841e6817308f2173c3748309063e1c0c08b8b8e9c4311d45b486e902e5387e3ca8589022e2e2c5f946e98b5216ac2e787070e1a1ba42c448a98f6e0cb40b7835106ae38a423d84751c4221047178309062617e445483fd0b5e1c1c38586930b12367e0738bb90fbb21f415e41b180ee01d40e0805b06fe06b4134826b00ca01bc0d8832d065605bc1a883570fba16bc2eb81830bea002c0518adb130e32641ce8d9f11ae233c46283eb1c3e1c142c485930f2638ce34888f09c3f01bc0328075118a235c718805b0dfe38cc05b8a6e9b3f1c2c23d859d0b120c2418981171af61e5c1708d9f14f91f760ba807500ca01bc02d85ad0316013c70f86950d26196c719870b08f611d42ce858906120c4c2088bb9022e35ec1fe80e70fba291a719c8d7118a38c44b94e1f95e2387c71088d70f6e38c40af81590b12164c06586bf17361a4451e8a3b15d625d43f14e3186120c4c6bd8795085238c453e4e2188f611d422883089c3f233c3838665184906c603b80750382016c0ba826904d6019403781b095e31b24462870683630dfc0d68163036205cc2d485ab0b62173c70f8af11c42167446b870c9c43388438286e914da056c0af80cb06120c4c6bd879508520ff41598e319b3e0b7a710c5890b261afc37487930d221c1c3e887b7147a28ec5998b3b12ea3744437882b112d25d630184a7101225d2578c8c516d233f423c84750b260c4c1f0869101ce0af457881d69c3f233c38687070b3a16242c986e916d225a423a830906260f8408b8d7b0f2e039c15e8d9f05c10706134806500de01dc02d837f07020e5c1c582170c7a06ac0d681c102da05bc1018d3582fa05ec69a41bf801606fc0bd41c180ee016c31e81ad00ea06ac032806f1c523884196835702d638bc70f8e31038205fc2d74e31840605ec0dd800a9c5f18f44638e2d908238ae39687509c3f387c1fa8e290c7a1a443e98a3d148e2ccc47c820310ea327c0bd8b43001607e4051841115b6326442483cb117a113438582df0f2e1622714c63d0b2216744688e1718421c2c32d86a49c4301dc02d863d035a05cc0128075035601940378e1f1c421624101863d193e05fc0be83310782326456d80d109f6389c215c8c70855389e3488e258fa614c4711c9d11489388631e815b02021f4c52388f90406327c5c8812b0e161e5c45e8e1b05c9308631e88c718fa30843854e1f8c7a164c1018e1d9b2205fc56f4e1b883e10740954e19918e1a7463e4e178b3a23443864e158e561d42709c2bd056a21d406983cb15a92cde1818b7c925b2cdc49649cf81d2273a708c17b03c2002c07781589c1f04ac5be86d501d203bc6a74e09825a07e2700c1a50356172431585ae9af7))))) (q (q (q (ReplayFast.packedGroup 6 0x112a0c0c0ef01d2112c0c0800a8f671ecc3e88a3d189a1f742bf8e1f1143081403847dd8612039c15e83e107fa081412e47b38612016c3c687dd025e1ecc0ac47dd9c3e1e4c45d47b38292032c18487d3147a313415b8287040a33b229dc1b100ea070402d853b06121b660af8205025514ee0d8807700ea070429d8313040a07a229dc3af038209ac032806f0a7638f445f468186ba0d845f982df16aa38d444f453b83620ebc3ca87d1147a31340e0826904d601d4032806f00ee14ec3e88a3d1666313402d868907fa387c43a88a11a3e0ad41e58d488a7723241c383910e050ebe0d88075038209a4135806500de016c1bf87dd11ca1a0418483130a761a243418677075e1e543e887b314760a2c144828d16762b6c5ac8a7513ca2144358889706c2204c2a4c1d1039e33321d7c1b10a761a24338898d0a9201d40e0837f11ca1a0418983090fba01dc135806500de016c36c847516d2263c1d787fd114a30924c7c1c106fe01dc03a806f00ca09ac0d887dd11ca1a0418483130a9214ec34486d908ea2da419983871c6d1b663b8835b1c5e1b623d9ce410fa114ee4c6854900ea07041bf88e50d020c4c18487dd036201dc135805b1c7e14ec3c68795075e11d41f087d3147a313415e80cb040a2e421d7c31308c22da421c812902b6032c6e38b690ffa0ebc612853d131d14ee3ee87b30f990ebe34f853b075d04a60968a6d025205ac6ad47b3931a152403a81c106fe23943408313061206c403b826904d60194037805b1c820a2c1448d488db31ecc36c4d498006241c56d8a4711f2352464c835d05ca081408d4d49947a24ac1998339066a3524721c205025935260ad80cb0dbe075c0d7820518ee3522720ca4711f228f462682df05c21044080847502b60f8406582b29c7f01d40e0837f11ca1a0418983090fba09ac032806f1c7b0e1c717c3911c6d379623a8de503f5263603a81c106fe2394340831306121f740d8826904d60194037868701ce228458d8c4d15d60adc299828b09022b6c52b48a181ce1f3451e8a3f189a2bac15b82bd0a660a2c14683f70902135c56d8d7b11422b822a4c07503820dfc472868106260c243ee81b104d209ac032806f0f2e152434380e71b3e2ee41fb8a3d147e313457582b716ba35ec25488a186c227ba2a4c98d0822070403a837f11ca1a0418487dd0f2e09a42a48101171915260e0837f11ca1a044c68461082201d418487dd00de019413581b10626387c03b826900b6056c07886df1c7606940d585c902e60ccc1ab80cb0f2e15245dc8c25147a291c51d8843189a23e459d82b71af60d8471786b3114138ee102817a98df0cac1ba8c6e931b01bc032826b03621f7403a81c106fe239434083131c3e0c2403b805b08ea0f843b88d9f131a056c22581810dbd2636080806f00ca09ac0d887dd00ea07041bf88e50d020c4c70f84750ee20c243cb87cd06b6070403a837f11ca1a0418487dd0f2e0c4c0d8807704d20194037805b148e28ec47c8ba505ca0b841458289051a35ec1c8820515b626341ad842d02fa1acc700855d0c8e33da71cc4f5019138d605686b50006241c08d4e319af60ad415b83e901a62b525c4c33b066a21da472c37f00ea070403b88e51a6a1f740d8826904d601940378b890afe387c7188c789c432e947104e3186fe34d43e98797148e28ec47c8b3b040a05f43b88475082210fc718836116a938c616f82e51af6045c199817d17a60cc2717c37f06b60d743b882e508ea045c21f4e1f8d120ff43e98a3d147629146268b33174a2cec50b82bd056a21dc43a80cf06761d6c1e58adb14ea256464c829906ba0d843cb8b5510a61aac32a86ef09b2155a5c4c37f00ea07044728d350fba09ac0738b891b8f0ff46294b8986fe01d40e0807711ca34d40d887dd04d201940378d1102fa0d343b88b889a2308140d84a6f88fe2d6a472c7dd036201dc03a81c104d20194037805b06fe2394184831314de2e265c48474915b14cc45684dc97131f4c5c483330822291c51d88f91676081421f879505ca0b7c0568d7b00060d84483889f0d66046a5c4c20518ed29be03a837f00b601dc13481c103621f74472814f034a11841a88a6f06620f4410286d494df016c1bf807700ea070413487dd11ca11840a7832f00ee0dfc02d81ab034a172453781b094fb2cd43e94a6f86a205cc10280071115261e68886ee91cb069423d847908960d4420883cd02b22da41988101086a1e545c647dd836201dc03a81c104d60194037805b06fe164418f847b08f20f34340858b0fba06940d5844b0b920d440ac8c77066210d468a88e492fb1a1437747dd86fe11ec1f0805b02ea34d4454833306a2101c0d6868901ce17f415e896112ca274429885330fc62d7427d84d70d5e2b6c4be898706c220341ce468180ee01d423c847b00b629bc0af844b11520dd40f5804f06a2356a225c1a5035617241a8834b804a05ca0d8c07700ea0704134826b00b60dfc0d881a50356172431e838707222e241a5859d063e29bc01288e48697016c03b8075034a06ac5c485c90d020c4c1a58bdb013e112c4728589004a34540ac468180ee016c03a81a503562e24032806f0d0216243e98a3d148e313447c87dd1c6229f23eec7dd14fb0d34381cd7b14f91a0603b8b89154e18f42e4807500ca01bc6e387d30d02) (ReplayFast.packedGroup 6 0x146c2d7423789ea01cc0bd817f00ea0ec409c8b1500b618f4553819b0a36143c335800b03f208dc5cc82eb0aee161c17882ff04b60a12178c05b0fa6037c51e8aeb0a5e11f407d803085d70bc417582849a9f06b40d5816b1a9d15e62a68b990af114165ac850501413a3e389880b17513a3614c895b0e2503e6002800901f136f63158dbc9d171b4c3854c198bfa30640d5828500aa395e398826284b7096c3a642c1860a0ed414282331cae31c4160874c9d1326b456d848309be138c30184bc999f0cac1a88cce9d0f15f43824bcb9796050a742c0d900ce050a55ac5810d9a12fc5178bbf156931ee2c08c7a9d072e6c46b4e818f260bb273fc52f0a6216ec2494dcd80ea373273ec5bf0925373e1bf8dce85df235c18d82ee9cf717042994d8793ce1a3423f8532845708ac1a18d869cf3183c2714e778cae227273acadb12b139ce348887490e71a444394e7187ee0af2737c5bf0b6a20ba736c245188e1c4c0338dc117511af640486bd113d39ae405835f106539a63b0878498f731ec3824e6787fa0ae262ac24304822b6c5ac897712b20e4414b8c551afd0766195816f03b13996240852a9cc70ddc3e24cd18b523342620cc41028539863e78e230a65397e39784d09b972274546ca41151935a625584a91ad134be45e8dc88d1f1c543a8407d91ba23fc03e41858d322b7c37e81848cfb19f434789e694b31fac43b42f58fd634bc52c42c185821cac17a4c3d9a3a30f2665c23f050932062c68cca8a13238c47689c10a12169a594c94d116209cc6e588308123126404884f2830b2fa4202846b1652061464045098a1206d2705c63b1236382c2794e5d89be138472dc5b50929188e31c858d0f6e0ee43868adf0d26188a72cc30105360b2a72bc301076a08cc63884709cab16443ca8797118a307a729c3eb07f63262728c3e507de32625e8ccf517a12f361398271066e08c2559c40306610a7e06d829e8e4f1c9c0218bcc896327944f389a116b2296c24a84b10e322aca727c3f50f0139363c986bf0abd17062e0801713bd392e1cb83950c79392636b870695cf12a45734df58c021bba6e9ca67150237d4417473790920fa46e98c9c8473001c11c451d8aea15dc28e87369c8f3534722c1ef02de06a25bbc85316ee38d2720c6850a6538fe04a82688bc7065c2ea456d8266146c0dd866f03f210c44324569962a1c2a1f6c8090bc6227a1bac5690ada0dd21f1c3ed07c50dd60fa837503f138f64f289a1092538ee4f38a749c6f0c7c0af4e359a3e2d8c0db4c39843e30e2717c1a3063e09a2714c4930a1a26f44ce4e1f94a2314a494c9290a19384e0db8de98926267c4914dc787fa21da639cc730aed3526121826e9a7f18242ff8d119ba221d24f1c9e314a9321e3bf896e978b01945e24c6794da056a629cbf517c72b743fb498f8196056a4c6cc991aee2b6c07282bc930f1fb441a41b1884e06c24a9c48309c523961aa8172914b02d4633489b89ee14c219cc33913bd21ce1fe86808a5b06bc2964617863e17f430b8613012a166c0b0815f0f6706b40d580b7004a37a236cc79918291a0647388751a7e21da2acca11141e2ccc59d8c5d10ee312c44f452d9086321a1d7c3b908f606a40d6804911520dd40c5835312a507061dc84788363108c64c4129840a027a055c37f00b601dc037806500ea09ac0e081b1075e04a42c888cd063e230c4698685070e184c1c8835d0dde284450a8a0f125631345758b3317622cec34086d90b161ecc45280ab109221cc415889b0822108c2388181166d02ae4b88977122e2d6427d80d10a5a11fc26b81690ab202ac0eb48a587c211c4102843a8f67384c1f4897716b213ec06985308db301d402d86d88d03164471883c30b1629ea1e1c7a11a6225dc5ac810f09f615721aec6b50d66162c134c12d02bd04a61d781b1038209a4135807500ca01bc29d87b302520c4c3e98a3d148e28ec6268b3311f22cec1ae88bb117e0e1c1c88e311af615fc15a87971c520fa416f842d0652262a1aec7950d020d741c88d7b05be0b84210897716b2029415b435d8f2a1a0446488e506ba0ad416f82e1066a0f0c0528ad486bb35ec3448b8882531ecc1d781b100ea0704134806f00b622940ac8101131e1f445c68a471476291447c8ba5142e0b8409488c9117e10a409686b30aba157c05a84d9130d04a63d98269131e016c03b8075038222940ac810103620ebc3e88a4711f20b845c6835d06fe04a4032806f0c260e446bd898c931f0dfc02d807700ea09a40e081b1075e1ecc4528159025214ec135806500de1e543cb88bb117e15fc1c38613072226343e9887d1c6104a60808411171a1e543cb8b69087204a24c6c47107fe10245f4868916920814377812d023e05f435486b3034a06ac61d88bf0b9234140e148a58f6606c403b8075038209a4135806500b60dfc06588a5131a03cc07780e90016263c2fe8e3b0355263e343847108221f4c5238a4511f2285c10286ef087e1ac4356879505ca0b7c05689d117c5263606587b3075e06c40e0826904d601d4032806f0fa628f45238a3b189a23e459d88e5070e0e446bd82b691cb22fc3ca8681056e0af419a8d7a914b032c1f08c53030306045f447b38a760ebc0d8807700ea0704135806500de016c1bf83090f6634443eecb37087603a470784711c22)) (q (ReplayFast.packedGroup 6 0x21dc1a187f68a23090c62388ed1096169a275c8bf16d22fea25fcd9510fa1f2a046c57f011a12fc275853d02b5143e0708be489d7023425f857f15a215cc26186df02b512fe568857f13c213ac660408d825a15142bf8ad114da023424c850f0a2203c42a5820915be2dfc25f84f28a1f29b424c80f1011a04b456885450afe2bd438b84c109e6151c2878209157d151e2b7854b16fe17a432145458afe02542b3815b0a8a159c287857f0dbe130c5cb85ab1a9a292c63985910a8e28bc58745478a8a159c2bf86df098631cc3b085208a8b28642a285471ab515162a28567012a15fc2c884f309861b7c2a58ac319d61d943c24545812a15fc34b8a191ab61b7c2a284c309e5356e2b380950afe056a34bc5670afe143c32d86970aea33ac73485908acf15fc53680f10932159c0488a190a1e152c32d8ad11bf1159e25f8a6d01e212642bf85670a96390c56f4d0d8f9628f45238b3311f2239c6194ceb8afe03cc6ee4ca9834a356c1bc828498cf0c1c58e815897d709141208816961f082c0ec489b8cea169c30486ee902b04441218b8c8be7211c2d38bf50efa20545d441d9913607621bec0cb0202056a0ecc205075e076418c831f06fa17cc2c983130d1e1e1a2f9c63d07723084386870b0d362c342f98c83114f1ff4420437d8c7a0ee404a8599184206aa0ecc1d9114e08141dc863f012a06ac1e688030bf20df40c5804f001200141d783130b32188c07e815a900721042e9880296171d74145850a939715fc63348a7875e0c6418f83130d1e1e12228c1ab02ae1c2a0ecc3b90656076423a835306a2081431e89ca879b0ee431f809503590766195832d075e0c2422883cd02ae08141dc863d0e1a1c2c367865b03b216ba1e6c3af063e0c641dc82050c7a06ac0d6816f06ae32bc4208e2b0b310ebe1dc83cd11360eba440c36104e50ebe0e0847b06a222041d74815902a26e21e6c3cd113708143db43cd879a2206102863c879b070463883b908f60f345b4845106ee22a41d788410ba6320a41cc2bd107214ca41fc241048a34321a0c7f913ce294200bc01706821c745f5476d84921db23ecc5a7175208846cf46738ce6226a3cdc4f90f36157216ac2d505a615720fec4d100a6015c0fe47318b0a15d40808c330f1e1e4452b8713138a2ea428682411bc51b263ba8b0b0fb21b2442b88810e621b244538859116e210460b883f0d3a1c1a41fc21b0fb11b2639887d9116e1b244208b1f184a085c34e46c98eea1f6445b87170e562b4c364821b1b7a082c36e4731916e1f6441f873110822c3c60b88b70eea1c5c39588b30436081c36b4c438b263722587c8b70e622164512872b188520fe3ec883f10ae2206317821b1b7920fe3ba8acf161d1b26364862e8fb31dd445b87310fb22bd43b884390e82220441f4b218f2e129c357855e907f164470a8a248fb320fc3ec8af4907f22dc39887170e562c8442b8dbd0c5e20fc65488b3041210fa654c8a708e92c865698c250bd21a7a560c859086628923ecc7310b2222dc560884115361a3c42c843319d51cc640d8c4284ef1cc4142425b84660c3c11bc2850e621d32039c23700e601d402f806900b609dc12d81af04260ed463b8c5f10c216ac0de86610cd60cc41ad817d0356069431e816302e600b40128e9701ba2c8434887d3147a24ac0eb83e10fb12c8632388cf160a2f5c23a879507c21f4451e8a3f1256313445881d705720af4346828d1af608ae19b822a90c30bac55385af035a06ac0b6817d037e15860dc833084b701cc03a825b10c201cc02d85610359218611b8e9304ee2c5403986250c7a2a9c74a817d02f606841988b2104260bf443087950fa228f46268aeb16663a743808ca909ea143c06e8e9f8d2214c274ec23700e601d402f8069183e2f5c06e869107fa347c2cb8877057a2b6c1a1893b045d21864628861128d3a6e72b82849d2701cc03a821318bf235c1da8c7714470c6c23c456595d6317a2b0c05b00e60bac58a8561161a15943838213119d15960398b150ac915860398b150ac215960cd8e948ac3016c03982eb02c609dc11b8b1500ea017c03481ab02fa05ec19885650b5e1584382865d1951158632383c1162a15f42c3869101ba3a4c0fc85611d36197c37f8bfb0f2a331451e892b189a084c5eb83fd1a3e288c0eb4e9b8afa161c348866f10860f4c4308795198a28f4599887507ea1f661fe830f08e1159658a816d19ba1f6213bcb1500e6016c13b82eb0aca2a9c2d781ab035a05b40be817b19ba0cc400581b90fb33a4c0fc456580e608dc58a87d9037a1984198817d0e563a6c2b28b2103f53a6e384821311ae33f474cc7610f853a5e2be854a8fb32c543ec8e9598762c861098c768fb316ac02d807304ee05f41988b21035a05cc039805b035a00ac58a8e9303f215943ec85689d27084c21847d980e605ec0be82370e5601d402d8263050a1f64109874d0f6d2c86039863d0e561d345904e918e6a133a2bcc72b0f850bf64678bd285e32c5463b8c9b0aca07ea175c17f0c4a06aa13bc07300ea096e10983b4846f2c54039807500b604e411b84471aa207ec0fc817d02f60cc423b83d9037a002c55385af02da06b42a682f904ee0bf211bc139162a08dc0fd8213087508de58a813900e605fc0bd857900e605fc03a83b100b608dc0d68d4f02de) (q (ReplayFast.packedGroup 6 0xf04171887716ba1fd44bb80a716b1192e2c98e1c8c570fd43ca841d0d221f4c51e8a47166623e44cc8d9710ea11744248381071625dc6558957171a0b7c05682968ac3051431e81ab05d6015445e86d71a6a1c1c3858671161a16742cc82c587ea1f4c51e8b3310ee1f9c7164145858a2d0c3c282c516860cb4195876b028a06b40d28dbd02f6002c07481bb02b21d340fc8c2b062505163b5832b065a15841628b43028a18ac0d58d4f02fe03a43ef81590e9a06ec0fc8663109918ae35985fd0c56066c0f9874d01e61a1c58887930e0505162b0876b0d660b145a18689028a353c2fe86ef142a2d1c5cd864a8ed70b145a1876b028a353a3b5c2c5168621543b581a490ab36f436e819b10a91d0645b8c248ac30b145a187410dca158442ac1fb042e10fa2b0c2c516861d04372856102f605fc00580e902b21f7c0dd851b109b0afc06447df9b7a1f762d786cd82de06b22b0c4450d9a07e40bd817d0ac2002a3a0c2c516861d043c2c6cd0ed705ec0a2800a8e830b145a1832d06560ccc3a0800b1a9e00cc0bd85fd1b7a18fc0d286470db6058c6ea81fb035e1d34065821700ae1a1c02a82650626185421d87950fa228f45238a4512562bac47c8a1703ae14c429986ef07d611fc35885a716022ea40578bf28e9b2cdc0ac844f06251d061628b43028b03a40a281588def1b942228ce106f7111419883d103f10b1637b82c506f51bde07786f706f62cdc0ac812d0f2e085c30a8b9d17d21a2445f817d0d6606ac392c5fd0e072cbc37746f781de0c5c3ef816083e328940f88ad28c970c5c10b88d317390dee077814502b2085c2388c7703d60b1e0b581a4828b085c18940558e8e0dec0a280e900160eec58e8311058e18f402a81aa858f2c3c325405580aa0b1a366c1a5035618dc0b9464b828a0dec074800b07762c74188817b089606ac31e883b042e2c5a1bdc145163a0c440ac8b4306e7080c0ec41458c960eec58e8311000a03bc11a8277050a08fc131832f06560dec1b98379028a1e5400f81591076040423c841d1719051658e83bb062208d43a0827701de051400f8e011076217c206876b14491036165840d0a85192e1dd86cd0406192a163c2c705091b3658e8311166e03a4077800b04b205ec14281a503561724472464b87762c7418883af0fb9189e0bd817d17d211c463b82331d3518561d78b2a8aff231c31e8841035a1ff43fd81728a871ddc38b42a990d62a7c34a862e81ef015c30a87710f0e03dc54d8c97077103de2a188c90eca1d8430a80f7025a2c5c2bf83190db61a3c154461581ee10da2bfc715025a2c5c18c868f0b0a1b843138aa08ae730943b187868a871ff407b8c768a771e545468d808a7335dc381412390aa2bd207bc20903b102361108e7080af01341028057042e013202bc12301e229b407586df009a2b44046857f00ae1b6c07b86151646292a07bc591009a15fc56881230dbe03ac0788a6d00ae1b946a685b10db61aa407b80f3019602341088b2319ce05ec1848b410f2a1f4451e8a47147628fc5228c4d167e2cec5d588b1142e1bbc33b81d1097e1eac2108425099e14ec69b8832899f1a246e084e11752294c43d85bd0bca2ae2091c04d0afe048c267821101122e42283c6130c2a0762267c2050099048e0268a6d13960844568808d0afe2c8c03f8d0a809b15fc02684cf0a0e14e40ad8b230246080c58a4539841e133a283cceb099f150c0268ad1011a15fc2c88507149a14e40ad8b2300fe144c09185730d9a133c38a87848a7315fc3638543009a14e451e8b330a0e29341fe8d1d183e23146918a3b1676291c47c8c4d01ee04040968a6d025e003472a84291a3e0b9435e824315ad141e2bf86c7011a186407b839b00ee150c2c8804d0a7228f45238a3f189a2ccc59f88b104ea09cc579883306ce1c9437b8b7f02ba0ff411183091a3e23f41218d7715b623b46bf82af109a295c4e3875f10ea192c28346f783fe04b229cc59115a215fc3e586f714da04bc3ca86d3118a28e43848adf0a7217ac50e46f78afe2b440ae8b750da623142ba85390e11150e046859101ee15fc2a187550d8d1a5e19087808a871a74568857f041e080c156812d0dee2f3a284c7f90462132649e8a52809b34cc2bf8ad101e229b407586df0d8e1a5c5bd804d0a121dd42644509861210a42c8879501ee03cc36f803301960ff45ba8a3d147631345998b3b1a3e366415e8d1d0d7a1422264c57f15a2132438b404d8afe2b4436f80f114da057c026854281ef15fc6608319146229ec07b86de8aef1c543a6405780ae15da660c217198128c62bf80f3062228c26cdc12f060e057a6c1c7e911ce21c432688529ab722e434e870899833304699c6df0afe2b4407580f114da080c5bdcb7b162a015e02b8d82998315fc660815b19d7080c0964cc18afe0a045184a1d9b3628742b74ac7968e2e0a3a4c6191a41048e568857f02462b1a324c6490e9129ee18c8a30949b0c4c53d46c7949a1edc36386930e1112f65f284bd18e7177c2f2889e97cb010c02082e496ff0c4c0ae4b4187723802525c6130c2a0ee40bd8e008fc30b9417182451a65142611185088d2f1b4c46287e08c87011c0268b968acf1f4426e88f51489151e52487f68a8b0e6c5a087ca8a7b279c52889e512ae212442282990f9628f46268b33056a) (ReplayFast.packedGroup 6 0x8f40a6815700aa0ea459180e90146016c10b837286ef1e343cb829d05f10dce45f87930fa2291c51d8a45174a2cec50b837307fe10145f484631b7205f46d185a919050dce3598471082231dc21d889d066634c42218847108a090464c8ba9138a226c2858a96858b0a8411e8145014e01340a68157012a0ea459180e90112015402b82c5042e22fc3e98a45142e28fc5d58a3b1676291c47c8b3f147a2ccc49586850146016c1b9837708e2104463b843b0f2a0ebc0fa81970806110c12282430482394c4d68adb097a120c26f444391f22cfc13882df043e103614382ca88070ccc43a887710921f9c1ac821f04e209d4120898307390ebe36d8dbd1c8d0dde5f4846302fa1b521b9c8bf0d0a028c0d780c5037206ec6de837307c210145f4846310ea21dc1ad817d03f631740d48c830d52158c0b185b10dde35bc0eb85ff01c6226c4f28dd116b224f43fa824317990dce3de82cb1a960d5469442c5961e0512150c0a7009a055c15083af17390a8610b8144847b029c0a2804d02ae0ea410b8614828b029c026814d02ae0ea459180e90112015431e8373058a1854463823d054203140a2833102fa1b546418377183508f60a287bd0886100c420823d0e5a10320a2c7fd028a2102162c0a706e601342c98589029a055c04a805500fe2c8c02d8691058a1edc45e86f907ea1e4c5cd8a3d148e28ec51f8b3313322cec5d5887510ee365c42485f5053a192c208844708ba0ccc1c08ba914a618ac38784a90fee11fc26f462b888e0ccc424841108ba0e045d48a5d12ee18ac0508817090221fe25384de8c9707ec17c82f302fa31a2315c8490822111c22e889f06660e0435d89771ba21fcc05045f58c561c3c32542c5809a164c05383a90c7a0dcc348815700aa0254162809e888722143de42298f1a1e4c22182f8809b08a410b804c8943354437281f9018e316c20dce91172d013602a80a700b60254591822901d2106c2fa887f014618f446a84a10f0a0fd43e8841d148e28ec47c8999167611741c0838b175225dc64c89c7141a29744ab804d116e211c42282970a1a142c16f82450c9522de44e88990ca217845f586c10aa60b9243fc3e5042e18f446a84a10fa228f451d8b3316761e1469888490d521c1433888748f0b22f436b870a8beb080c114c313075e07a2026c7d3147e2eac51d8ba5148e23e451e8b3315d60fd420e85f5009a37645ac82290f0a155c26f86bb090e37b23c2c4a9094e1c4c33e8d9684532eac244822909be138c69189eb094e16dc2d345f58d22399431544a18c7a1e5c3ca85f488370c0c66a43a98772029c43f831702ae0154591819d011201fc60b83b3075212840a5841b0406085c46a441b8772305c1bf83f50f0a1e5c3e88a471332080c22e81b908351e161dc87d3148e266410b878490ff0ee402a80a701122c8c60b83b30542067407487bd163e0f44101885596861b52250c2a10606209c0c58b1f047a2a920c5c43d18d20be2053c773014e215431e818b094216241eb8785132e2d1c3e58795117a3a2a3c2c3b907ea18f41bf845d040610742fac8bd0ad1128605388550c7a12842fa8593107a1c322fac0a70772062c42a8055182e0dfc1fa86910bea1e4c3e88a4713321174208841d1c360c0c14d83d70f0a1f02250c0a70772215460b887f07ae1bc41018441094121fe33885f50f26029c1dc818b07ea0dfc435c41d10bf2f2422e45f5814e0ee40c583f510aa305c1bf88bd0fa628f45238b331332117410184110dae21d44218bfb165a206c2508761059912861818e0f08ee04ac0de8e111b090f5e1818cd51556057a0c5c8550c7a231c0c5870b0e0e1624215885f014e305c20183b904062cdc0bf8797034e1f4452388f907ae2d0c65d43d78b5a231c0038d850202053c01582cb10fe0a1c58482e28317217c0538c1708062154463863d07720ea435483d7000a21ac0d385f518422c340c5858909422cdc64f86d70ff630943e8884314762cec572486b87ae215405383b902da22da250c7930f2e216458143d7814e305c2018855118e12840cc88fd0ff61a6c4358c2516860f5a47ec0a709420ecc0b944a1814e215431e83b9034e17d46108b0d0b32164c2508bb3116f080c64f485f814e305c2018855077203bc4e7820310bd060e2d4818302e6069a435c8c70766305c0b985cf0ba631f4612858919a2216242fc8c70c7a23545a1817b1976069c3788c9f0ba630941ebc3dd07ae1b5242ac0a7042e0ee2426c58517211d3642183dd07ae150444e40a786e6029a2b0ca7d10ed05163968542814f01540a2863d035605ec4e78561014e1d343c2c68f0b311d3638a863d035605ec0d682eb1722056c2688b430aff00b434784f28ac30c5c2ce8160814f051431e81ad035605ec4e78af505d62cdc2b087170e4201543ca80a70b2616243a68b4302b20c4c20e87d114762cec325857f085620143b5c6a9113d192e20e87950fa2291c47c8dd9147a2ccc575869107ea2d7443a80e31092192a3a6c63d02da327c3c1842a8c9710743ca87d1147a291c5758b3311f226646ec841d07ea1a44315845d10ee2d743fa838101a22b52053c05502f6273c59b879502fa18f40f48b9111aa056c18983f502022d0c0f68e1b0fa22e34006816d02d61c1451e8a470482090c32583310ce22bac59988f90c56)))) (q (q (ReplayFast.packedGroup 6 0xf1443f8622878b1eac40483c51516225a59ac2bd0572088c56d895911fa2124545c845053128de276805b0b22235c51b817d033a067c6578a2308f211d4607809d06160f843b886a90dae042c3d0814316de302c486890b09f631345a68c9d17ea2fcc54584b5131928de27688d71a02164402d8c3b0daa327c36b8c29020216c404e870d0ce22c342e783fd03520dfc1da83b902862434485890f189a2bac5998b4d129a22c415c85311a4602d43b6891b02621e846588a8a8edb14cc6d88b010eda09ca276c4ed15f22cd461d86d5193e30a4378809d146e0ed45114a37808e04042c8805b027e026c09d8a3702da050c18585d5121a351c3f38b330d22371a59ac4ed11ae06743f2847889db016c27688c50df207e40808e8089db13b461d86d50dae040437ac05b1d0113b60bf817d033a05ec0cb819f0dea11e423a83e117d21dc41918b4f0b1a246c2768691026207e464f86d70de217543c987e70fa22cd443b4b4f80b6168404d8adf001a008c72487070f26327c3e485d5147a291c3f38c4d1666245443882b90286212442280ad021239d414c4a2391ae288a37ac05b165e1bd43cb810b05d92cbe37c898f03f2291c0808b5e961f0c3c37446cd8b5e2a9c3664b09866206e40de8c0310c12c0e1da81ab034a17f46148aa70c7a18c438086f5158211d461d81fb06a206ec6a04ac182161e5c208843f18ee2e6c1998b8d148e28fc48a88f91162050c1718e6b00d2017c6bd45218a420ed40d586270afa2c540d6816302fa2c0c560870707fa1a444628975147a24ac6268aeb1666075c15c85311a460f2449488a496070ed40d586270afa161c0d6816305d619c458685cf0dfe1a9437a86470cbe24a451e87cd15cb1e343ca843f128d24a61fe892b189a2bac0eb8d991a3e14c44948e348a432c5403e83b5035a058c0d5862705d6326c3858705118a1edc33885cf15be0ff44ba85af0b2e28f451f8647125631345758b331162075c4f985330a62365c68e822b0166036600c850d045e24dc4e0407d80fa0ed417581ad0b022f3c2e785af0c8e06ac3138aa3162a0ff460785690f6e2b7c33881630a421f4c3ab8a3d125631345758b3303ae27cc299853111ce347405980191c5101f61da81ab02f60bac03e80d90b1a125c72f84f281b30ed40d5817d00fa2b040d681630c4e05ec17580d915aa1c1c46b88c50f6e1e4c3e78a3d125631345758b3315c616bc296c3fd0d2223f40eb852d0a612b8e0b185b102de05b419883fd0d22002c23b81d71a4614cc4738de91c692b560bd8c9f0dae07940f6816f02da317c1fe80fb0d22002c3c987cf147a31345758ae315a338e42984ac1919e1dc438381ef08e9036603e8ac10e1a1bd43838af90f2e03643e74ac1876a06ac31388d7118a1e4c3e78a3d189a2bac4f9801915731a44299407d876a06ac31382eb161a2ae437f8af90dea1e5c08587cf147a291c03e8c4d122a27cc007814280fb2ae437f86f502162be43cb83b50356189c17581ad0b9e16bc3308647193e2b7c58683fd0ce2058c0bd8a3d148e24ac6268aeb122a23e40eb89f31a3e14cc0a18e350e3a01f44918039126e0b941178411066607e40b9800702752ae61da82eb035a173c2d78647193e06ac3138adf161a0ff433881630e161edc4c78a3d125631345758b3303ae27cc15c85330a62347447380b307920064709462782fa0ed41878be90c4e10ec23849f387fa0af206cc0d9148e245451e8aeb189a2c5410689f30216050c7428011001e2f5c29981d1057927ce06c8a47167e28f4626873908761bd411182bd07c211d4033837f1a111bd621d8305076a11e215fc401119e10c415f820d1c050afe37a8b150802233c2188c1d17a60cbc1968c9f077e2ae42e982be90f3168427b861b11be27ca15fc431080221e43f2807106461e0415f85a107be2f1c0f28dda95732c5420088cf0862307464f869b0b621b5c3548c2510861f9403887931736042c1918a4714761e0448a8ba5167616842af855d112e037427b8c7502852aae64f869b0802233c6128763086230745e9832f065a0c64189831f15561e1c2c94aab993e1a6c46a870d077e30a2552c7ff18ed21a6612876310d12a5e21b832f02fa30ec3308a7d987607ec05f81c294af1f043b082f894970abc2994a398512104c1714a3589f214c2518c53109f214cc339847f15ce324437684e0944f2d3c59640458956019402241c1863e076463b81c08be70c5c2cd8b5689ab161c2b444cf909217ca07fc613099d03ee07d800701fd12c626a84b0944b373c1da44a18266128250ec5811c1515b636d856c93d71aec6d449cb8042289a0c5c32f0315060e0028182931f3a0c46242f58e320bd24c1c58d1b1925d63e988d684531e5c11448fd87fa39ca472c0df131d238635d8974916f109447048858d3a33ea316c58f0c590976184825c8f8f0dac63744978b1a125a2cac57d0b291ece6818cc88f5322f4621477b91762b023b9c3ff1cb11c3e60487b28d8f161471f46238c461f1a220c441180d18ae2c987a88c2b166466f45f5918a343a2b1c0051ba90ab62c482ac897b23145ed44038f7e36221d4c58d1b150dce1808cf8858b15f43634121860e0482150c585146908f62c7877a828b00ac47240a78902138a02ac773028a2c3c02680a7012a0514162859f0542) (ReplayFast.packedGroup 6 0x4045a1812d001a1e5c3e78a3d148e28ec522892b189a2ccc47c8ba51676285c68f8d1d10ee21d428586ef0a821abc3558c3513ce169c53a88ed10a6092c69d450b8dda1a2443b87ed11ce21d468e8d1f0aba157c3ac865517a21a9c285461f8d12215461d86d5001a1aa4080812b025a1e5c3e78a3d147629144958c4d16662e9459d8a171a3e347443b887511ce15742af8df50dde1fb43ac865513be2f44285c4eb0a1515fe1e88215086215fc36a861f025515fe10a843107a20c7c2bf84790bc61c8c1da81c9079e0f4c197877117d20f840bd8637025609ea391c58b1c5d18de18f8479034206640bd85e30d1218dc5088a610e46184c6fd86ef100a1aa41ae8b2c8e47166c0af8baf1686195e014873b185918de0d0819902fe164435180e7063e1a246268aeb1666366429985310ce6347447384f517fe16bc33786dd0d5207b4609815f0b36184c6da8dfa8c3f10c410a83d1063e15fc23c85e3076a0cbc5f4859101ce1dc40e4868907c20f0442a8c3b0daa1aa4080812d0c3e069c0128baf0b36184c37789b71422284c0328aeb11621f8c5ae880d1bf5187e354837f01ce1a242fe86ef14c6284450a8a0f142631345758b3317622cec4588d990ce6347443b887509d61b744298a1914e237ec64887231401178e044819d10a915fe19787710b221a8c5f480e7042a0c7c0e48689079e0f441f08431078211ac46186170a821bbc5088a15141e31345758b3317622cec299887708fa1f9c2bf812d1c12162c36a8d4d02be067c2f1457f91ce21dc2a3c8c30b220c7c275812b0f4e33b2275c0e70572347469187a10f5610941698c3510e612cc2af41c9842a0cb40e481c191a607020e4c32f0ee21a241e78be907a20f8410a8431065a07240968e0900ae1bdc6a686a30c6e0d2c09683090a9a33b21a5c0e70f2a1f3c51e8aeb166614cc2988d2317fe07f60b1892883930cbc3b8868917d20f4c1e883e1042a10c41e0832d19f207242fe8dbd0c7e191c3e98a3d147e29146268b331756285c43a8bc50dde1aa42a081f909d622fc0958b43165a347c006881b11c60b345388cea839333e410a83b9065e1dc43448be907a60f441f0843107820cb44c1834b117e11e41a687970f9e28f459988770fce210440d81c90d5207e427581fd029e2d0c0a582cd0afe06b20e4c6890f2e1f3c51e8b3310ea21dc6268d1f148a285c51d8ba512561bbc2db85470392169432b86550aba045457a80e116b227dc3a8861e95eb0af404681d704462d6a0e4c5b710a6142c53881c9068a27f45f145479a3e1c443ab828d0eb2212c6cc8af5056a155c0708db70442151a285c85314e229cc53a88fb1386249c2ed81b70aae075c073850a86970ee4196898319f20cbc3b8868917d20f3c1e883e1042a10c41e085410f261f3c51e8a47147629146268b3311f22e9450b8d2310ee21d46cb86ef0fce1f640fc86d516a2198c67d834b08da2e3a67dc5b7012a2c8c2ff80c913ce032c70f434b93060d2c0d647d98b6e1e4c080812b168615742af8bf31a3e00342ed8dd10fb21fd45e84cf9865e1dc41dc868907a20854218832d06322c7423c88bf0a821e4c3e78a45142e1bbc2fe8983035606b40bd8cf9069607e45a1802b1d350d2e0f68b5102b216ac1a54cf982562e540fc802516a216ac0b94ceb8eae214a670c8bf1c0530ae21884011855337e35986850dde28445098aeb116228d43398d20998328d46904caf9a4a25da1b4c241101610941b48c9293a30fe45fa8d7310ed1ca64d08cab0142124c403879f0a66274439447638ec60f7a64bcaeb166614cc43787e9092531f6655827298eb13cc639c72f185931be42188fc98b70ed4218830513aa11c446c83cf114633b2621c4f709f62b5a3a7c72f0e9d30ae4648e028ec71d8c4314c2197f62cb43998260980f1e343ca8bfa97d716440b6849b04712d7e50c891b16be260c0d585af02da06fa5edcd511ac12f4e601891b037e2f2604d804703f52ece191807096bf246c50c81ac93f706f40dc83ff08ea0cb41808315061e1e0472a88c50f6e2a9c430891b0fa228ec4fd87050afa042c0e781cd169e07ec0ba88e118892d3e023813a930716a44c149fb95be1a644c1c17f1905186e5ce83150e721c1c338870b0c36037429f461b8f2a0ee43e88a3f11622eac5238b3f122a23cc1e0837f08ca160460f80751b62050c6498cb104ea23c408181071d120cf464c44658f2a0ee43e88a3f1162291c47c8915147a2bac47983c106fe042c0a18bf300ba019c03a89830a6214cc27b84fb09f223b456d8d2113f632642da861b0fda202441843ad919e102439c8b9d062a0c4c3ca82bf154a13c44798465075a0ee44a08c3b03f606e40de81010b5e2a9c383869d0fa2291c48a814300b601d455a8aa3830604ea278c2bf0f2a233c23a841109e217f4553863b1552191c3e88a47147628fc48a8b3b1756050c27184e10216040c0838c1f18e62c02278c8cf0e161c1c586869d0d2a05fc175801f09e22a8c66e813f1b0913c62d084f0954b18c434d8706857f233c64f86cb18521a6c38682bf11e62a2e4348aa508e921fe43f88cf00e20c8c23c8d4308f521fe64f85b10d521e4c3e78a3d148e28ec51f8c4d1666245459d8bab0286042c084810507fa365415e82b9166a088c4768adb134a256424a8d230b4e)) (q (ReplayFast.packedGroup 6 0x2fea0bcc4310f2a1e5c45d88590dca301a01bc21503060c64189826704ba10c40e487d1147e29144588a17006e22ec42c847506fe20cc41a88050fce2cb461286a912bd00de3e88a3d189a0f0401b824105661acc096805702f2039c0468c988567090412287d1148a285c2a486ee806f1f445228a17147e22c452388f9167e28f462683c1052a0e441c38c991752294c01b82e105be04040f9882f02f21bbc0e885bd039e36520bcc5410d66338c0de8bda806f0f043e88a47167e23e451f88b1148a285c14a838707222ea453b8c99135a247451d8b3b147a2bac146828b056607cc01b82d102f235dc13880ab059e21ec25c82d58d661bba167c5a50d62214444b4179859e2e8a01bc179059e00dc13841f39012224c0f942d1942e20bc4f687130fde338c37785e710f50b3e52988b1044a1c4c40389ef105e12d425b87f9157a015c2df8a4a85670a2c143837f0fa228fc5d58a3b1676291c59f83c1065a1d345c683df178e06f45af80ab04e213840208d76852b20cc41a827304de202c00782b306861c6c61982df006a35ea0c1c26704ba10c40e4821507820cb44b484710f2a0dfc1da87d1147a291c51d8a3f148a24ac6268aeb167e23e45d28b3b175622c450b8183052a20d441988071012202c167827304de003c1598343171a3264056803515b50b3e1438431039211c41da825d042a25a43ca83c104860b44167874d07be2f1c0de8b2305aa04b402b86c71aa2056434385af01961bbc2d8877d0d52338c57081fb051a384216ac3b512d21acc377855d0d0e21ec05a823d11da1e040378a24852b1e543e88a3b16762e9430586130d8e08f4359829504860b44167855f0aba2d5427b89a6852b184c36387d114762e9452388f9167e09cc137800f052a37645c6807b015a0cfa14ac2d305aa157c01d82948307060c17082df04e609bc2128035001e0acc30986c700f6043c19fc8dd11fd0ace41a8833068620244498ba903e721ec377418384860914120818319322ea44d681f31066202443d86ef0d66338c02b86c708fe2ac20f9c9ad0c1618043098ce313ce12ec363823d09ee155a0c1c365067e20d42fe8613012a1b1c0ac80cb0306273c11083f70565060e0bd818303e50cfe19f8345068609d402d815901960acc07789cf01e605ec3438855035e075a1b2c101168604b400686b30abe157414a86ef106a20cc33b86830fe2179428289e4852b182c3008613188608f2133c25d0862072410a83c104ce04045a1812d001a1e5c2bf8471183a0dfc1da88d90fa6291c51f88f911620a5417182e106c60914216898913160bdc4ff87ed1aaa20c43008818852b1f4c5228a17147e22c451d8b3b174a291c59f8a3d16663134495800d0d120a1c1b280ef0596087c13a826f0486090428583fb1ca6241456d807b052a184c5798caa8a1721dc43a87ed0fd21d6c65543658f2e1a241fe8d0d0a1621dc43a86ef1066194c3578365186915fe3cb868906320c4c3e783fd147a291c51d8a451256313459988f9174a2cec50b8d1f11ce21d468e850b0dde1acc32986af0a22279c1708a75051a214a133c68904ba10c410a83c10afe0c4c1fe87d3147a28ec522892b189a2bac5998ba51676285c133828707b20ae40fc86d501c2039c354817f00ae37d437787970c6d099e3448431039208542bf831307fa097418c87d3147a2ccc43a884310ee1fb468e88e7148a285c52388f9167e31344958a3f07820cb41ef8bc7037a2c8c133847516be236430986ef0d52194c0fd817f037e16bc0b681ad0b8e187c1468cab10a629c447d8a01065220442ef86a78f2227ba30fc2b9056a032c6694267842a07242188bc716460f7c0de831304ba347c4588bab06320f041bf846f1bee187c15c82b50196039c133815b00ae163c3cb8613178a37ec16f83651aed187e68f8df7035e0a34655826f055e088c57a81d7006e01940b18d79143222dc0d381e5172515fe344825d0862072410a83c108e230741bf83b511b21f4c51e8a47148a24ac6268aeb16662cfc50b857f0d4e0ff44738d1f0c3e21dc43a8d1d1bee0a343f6884300b632ac1ef815904de06bc06581d715ea313c0198065122e1b7c3638a6b0ce6214a353c32d0d4e1c9406586ec8e4b056404487bc8ddb1a2407989cf01de14cc298803302f631b442a81fb037a1aa437285af1bea19cc2d889e71886394c0088c928d4f1a2443b88750fda210c1ef8bc7035e2c8c708815903f6032c07986a90dca075c33985331bea170230fc3fd1a3e0ae46fb80cb00b605622bfc28707b21b542f1817b02b2273c0658e6684bb10c40e4821502560c2412e8471183a0ed41dc88d908822c8c5be80cb0afe0a1c14d83fd18a20ae22bfc431065e33b417988a318d20d2e0bd81fa8393085421883c1065e0f841e88be90ee20f3c0e4857f0c3e05ec1a5812b061233b417981f918d2316a1a5c57f065e1dc40e4868917d20f441f0821508620f0412581f90d521a9c02b86e51a9a1a8c3ca872506951a9e21883d1078208541f0832f17d21dc40e4857f049607e4354861f02fe1a243cb87cf147a28ec522892b189a2bac5998ba51676285c6fa86ef0c6e038415e821f04460ed418c8c188c6f184c04a868911ce21d468e8d1f0a1604545ac88ed13ca26943238655092616bc2ab852b094a163c505424b8d12) (q (ReplayFast.packedGroup 6 0x10c446b87b7119e1be4379818705d205b42e88053001602dc06180c10a960f7c34880dd0fa2210c4318a3d14761d5c5758b33167614c4437889709ee312a029c101008e014c09a81ab09e60ed403a8bb9148e28ec48a8ba50286157406580dd085b13d42a542e98202069c0d4805b008e30241bf83b508de2e6c5238915167e050c13a80db0859065e08f8b43164605b40d34179820200dc21883c1187605d40bc8197038e235c46287b7119e061c174812b023e2d0c0968b23001a12e42fe863b034211c418c83130fa60ff451e8a3f189a2eac45888b71a3e2f146aa8538897306b4382837f076a1f3c2cc8593147628fc4708691174a22c445b8c451b5e394c5f789e685d300dc2188c3b032e071c46b88c5030e233c3db81791bc20404174847106fe0ed40d087050fa228f45238a3b147e2bac48a8b3f174a22c41b280cb01b603742be858d00ea09d4216c21f05961dcc060813a86cb050c03a858d0b021a44299853109ee13e469085b510f2176c35d855e85d300dc46b88c5030e10c461d81751bc20404197846f05d206b4382805b06ca050c276836d92262914662436581b6037458783010afa163419fc13f169d0ba6237803711ae23140c388cf0f6e0404218832f065a17f4553863b0e02191c3e88a3d148e28ec51f8c4d15d62ccc48a8bab04ba0ba40a184e30196036c23e83010a96145c09d859485d32aa402f807300d22c3c18288e107fa347c6ae425d8d22037429885330286120c23f805f00e6238462141c788ea0684383419782f210c461d817f1bc2040401b83c10ce22c3456f81c701ba09740cb84751c060dfc1da81a10e160b3c26a8af9062a0c2c03a813b0286028c487894d1bed0b3e01b870b076a03741e087d3147a291c6268aeb166624542988e850286017403a858109ee13ec27c88e311ba29c44ce82cf10a621bc3f58c96859f00dc1da80dd0c3611941fe8b34832f040446b88c5032e061c02d82ec84bb00dc2188c3b02fe2b7c0bc81c701ba19c40808471183a0ed41dc819d0342235c46286ff030e1f4451e8a4715d62454299814308fa01d421641c7806e05fc56f8b0d0ce2040421883c10256047c0968b23038e11c460e83b50772231437f8baf03d2032c46b81c987fa1e5c3e78a3d147631345998ba51676311425f88770d7613aa0e3c14f032e11d40d0870a832f11bc37e81ac82f310c461d817f1bc200dc19681990336065c238847505fa235c46287b702f22b7c2e785af02e6197c003802d07be0a1c17481c706262dd41fe80e706d9071e0c38101006e037409d87cf0a42291c48a814300ea28720bcc037086230ec0cc8475118a0bf42388de102f216ac0b6800b038303043b14179806e10c461d819b0e0a053c46b88c5030e066417e819702c605fc6f0832d0b5e05cc00381790afa163409d8301060a036c03a8b2e82f3053c080803701ba1f3c51e8a4712562bac59989150a5a050c313830100ea04ec2c04037842a10c41e0832d039200dc2c8831f03821a1c6a38471183a0dfc461817904ba1acc3778a11141e284c5998a6315d622c416785f31b5e37ec6d88835100e202c60089b9186a25fc62e81c70ce50b3e01b8215063e351c19681c10862072423881790b221a1c60e88c304ba1acc3778a1311622844575837f16660ff40738c5d1981097621881c9042a00dc18f84710b161c8c2f181b9025a335a0c1c59101ce0ff415c828711861a1c35986ef142228545078b3317622cec2a341798bfa184c04a86c70b36057c5d78b43024a009432b40378392085421883c104ba00dc1dc80551856338423883fd0d121e5418c87cf147a291c51d8a45189a2ccc47c8ba5142e365c62e887510ee210c0c181790d521bbc2db8267050e0f7c5e381bd03ca2c8c70042679a3e0ae415a80e101ce0d0c11280570fee32ac5248c8505c105e61dc843102f205fc0bd8505011207e40de8dbd0b5e05b40d641838d120ff409686b30fb21bba0bcc43103f630ec0a581bd168100de12e8431042a0f04133818306320c4c0bc87d1006e28f45238a3b0bfa182c3008613189a2bac59f8ba5012a0b3c1b2850b09720cfc0fd81a702022d0c096802d0d6628cc279433f8782025428584b902f6141424c868701ce0cfc2998531025a11f427a84f30aea2efc39787c289331264561450b87820cb41bf8391070e260c0d681ab193205ec4f386470b5e05b4282cb43001606e40fc4365859e060c10a831904ba099c0bc87d114762cec51e8aeb006e180430585fd06260f0419686a906ca0dfc1c88387105a260c64c8ba9112e279c43d86470caa2d4402b80e70a610d9610a825d04ce05e401b8613012a060c18c87d1148e2cfc51e8aeb189a180430585fd06260f0419684b906ca11bc0d681ab03da056c01281730ba210b225cc585067e163a1b2c21504ba099c0bc80370c2602540c183190fa228f457585fd06260d9402b868701ce14cc25ac47d085b1d3c2794365859e085412e826702f200dc309809503060c640e487d1148e2cfc51e8aeb189a180430585fd06260f04196833f085a2d4442e8364885b16a40bf85f086cb2d446fe85ab10010b3e10a826703060c64218832f1176216416786e305a228bc3bd433f8d0e039c2988673011a14cc27d89e711be37dc64c899d002209046eb849285a31cb441242cf945e) (ReplayFast.packedGroup 6 0x8601b810100a606e40de83d907a2079c0f08aa7004204ac5a1812d1646065c00f81a7168216bc0a283b5004a175c0598797059e061c467846f05d20b2a0c3c18719c90ba61fe802b18890b3e462856b030f053c38540b38b3a303a015c6710d2211aa010c03700a606f455381e103ce06e40d7810108620cb405988d7118a1edc4678187075a0dfc01083b501b60ff416787cb147a291c51d8a3f125631345758b33122a2e94458808d057a348c68e822306ca1c143388adf03ae175c4ef4021816610c402981b9037a079c0f08037154e0eb4237837f11ae23140c388cf0f6e0f441ec8101065e0cb417882cf0042069c0158cdd1a0e1ef45cd8699019628f45238a3b147e0ba4382402b81ea00ac165402183ce30245e9802105950eb600f8bd303550bc61da8b0e859f037455387cf147a291c51d8a3f15d624545d288b10286016c43081a706fe0d9438285cf0d4902ce01b8053037a2a9c0f081e707a206e41ee810108620cb423a8707076a12dc05987390a1603741678b0d075a251c1788b4f1545142e01b80b30862014c1e88475076a06f455381e70e0e0f7434e861b184102ce218805307a211d41da84b7006e06f455381e70e16040406d80b30b1a1f4c03a8c40896f014c0f38037037a2a9c38383d119ca07840dc832d09aa0c2c5a7813b034e00142e781728167014c1e88ce5086211d41da8037037a2a9c0f38101059e2eca029c101006e10c4197832d00a60f845f4877107a602cc6148aa70c7a189431d8de1187605d40d0819f0336142c06d851508f22e4c29a84b7030e1f3c51e8a4714762bac48a825c896f1a4401b863d01b618ec2fe832d18be0c2c5548143145a24344878483189a2ccc5d588b7057202342708d7b10e612dc61f45358b222b7c0c3866f0e121f3c06185370a6a28f40058c3900611456059850b065e014c5f480db086200dc6148c3b033e06840ba8aa70c7618f43b883d307c20404196846d118a1bf43378975147a291c51d8c4d15d6245415e814304ba087c554851504ee1c5a285c03701661894614805307a60cbc3b88be9020204ac096850b15be164c673846d0e11142e2188037185230ec0d0863d154e0f0434880e702f211e45c9831903920c7a0bcc6fd131e19bc2b28a3c816700dc21880b306da30ec0bf81790a0b2b7c235c5930e090db664f81ed032d05e6059811f164604b45a1812b065e014c3b88be9020200dc2188c3b02fe05e438781ad02c605b42d7836d08da344c37f80e7131e28f44958aeb166614b21b6c70b029e11e20bcc32f17d2039c3b8869107a600dc21883c1076a0ee42358b930e1607242ce40b3865e014c5f483d307c2040401b843107820cb406d8179193e378461d817f0b5e191c05987070e1619c456f836d09aa28dc62f8af900ea050c486890f12563134575894d11620ae4299853108fe02d428281ad06fe0ee43b68b9286db00dc0bc8c9f01661c2c2188c3b02fe1c1c56f86710b5e191c6f0832f00a62fa406d877107c204041e0832d059e11e41b6890d1256313457582b90a6214140d684ed02723374191808e8a0b1d7405a816302e6075c00381b7124a255c4e18299027614321b6c101065e1dc45f482cf006e1c2c383867101b60f841e0832d0286016c1b6858100fa017474284b911c6248c0db81ad02c624b40eb42cf806e1c1c33882cf077112e627d8e2486db168403941c180b601f41b68492816710c401b8179193e30ec0ba832f00a62fa406d877107c2040419688d708da11ac46287b7030e1f3c51e8a47147624ac6268aeb1666245415c82bd1a3a050c10f800f00b606b40b181c10d22097452581d70a62239c03e849301660db602e8ba08383016c70e858d00ea08da0bcc32f00a62fa406d877107c2040401b832d0b6205e446b846b118a1edc0c387cf147a291c51d892b189a2bac5998915057a348c0a1800f00b606ac0d6817502f607b40b685cf19ba002c38280a303821634470805f15ad070606d825d15c505e6197805317d2036c1e98101006e0cb40bc84d50ad204e42c08ae500e60db40a14179865e014c5f480db006e10c40bc81c10b9e06a40d681ed09da1c2a0e0c32f00a62fa406d803708621c1c38681ed09da06aa0bcc5b1065e014c5f480db0ee20f84080803706fe0ed41dc817902c6173c3868e490382061c5cd8a3d148e28ec51f82e995d624545d288b106c9070606d859115f21a4403a8143121a243c4958aeb1666253445881d70a62348c059876c82f30cbc0298be9076a0ee406d8771020200dc0bc814300b601d40d383a903da1a4438582cf15f105e6197805317d20ed41dc837f0b6216a406d83d3006e10c4486890f12262bac4a688b1148a05e461d87070e162e4c3388adf173614c427b8af909f601d43b64179865e014c5f480db006e10c436b81ed173628dc0d34053820200dc2188179193e1b5c58a8c2903da065c0298475076a07040d3805b05d2050c65e8a3685d3011c01b80db01ba1ce41d4813f0275070601b81790dae327c61481ed032e10c40298475076a0afc701837f19ca2c542d886cb0d5204040b685cf0e1a07040058033026a1e841748b9b147a291c51d8a3f15d624545d288b106ca03743aa83a885d3164457c831501ba01d44a78c0b184e2dba029c03702f22c5464f8c2903da065c36b86cb0d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc47c8e8503ae2fd45f98d7883330ff434880dd0f42042c47e88e710ee211454887ed084a25dc6e888731b9a12cc4a78728831700dc0188b1504721e84029810b086211d41da837f1736062c5238a3f0752245447c88b100ea36c45f981c681eb014c01b8031162a1aa42188475076a0dfc0598239004205d40bd819d033207940d0810b0f4203d418a8b9b148e28ec51f8915116e062c1d48075053723840e3c143039a073c478418b876a0374348846481eb1e8408583c101b60ff40c580f90d2214c451a84fb01ea0a1c15c895d12c2258c5a6894d116e2a0417088e71cd903d619680f48343014c01b8031162a1aa42188475076a0dfc11c80b307821ce418580db07fa1e4c5cd8a3d148e28ec6268b33122a2cfc59d82b91b760a1c03a83df18de0ea2018c43108ea0ed411c80b300a6008401b83c103f607e40e3817502fe06740d08199035e06e40de867115be186c0df85af01ba03ec1fe800d0b62172c018821f057a25844b28c4d12c624bc51e8a8103ae21dc3f68d79116e1f4c1854239804200dc218832f065a1b5c462837b03f607e470183dd172502ce010803708620cbc196822901661b5c462837b0ad508a61dc81c98f6e11e2059c053004200dc21883c1065e0cb40598c1d173a11e41f083d1079e036c1bf83b51c0a07e436a86a9193e05d40bd819d033209ec08580f903161a4407d853108ca14cc27a847d0192002c5f5803100ea087c645418b8f42042c2c883a900ea37341b48ccc81eb1a4407a40f981b6274c4e68915106e22dc0a182bd1a3e01746bb40f581f6036c298853309ea11f40648239001502ce0298021006e10c4197832d11ae02cc07c817b01ea0ed458784711612036c1e78e0503f208a461487cf00fa28f462689f3043e0a1413b857704c61f0207ac0f902f605fc0ba80b3006e235c029802108620f04196818b162a38140dc81bd07b20f4443081bf154e16bc325837f001a1e543e88a3d148e28fc6268b3f116e03d406d83fd0572347c0468df700ba35ea07ac7950fa2291c59f8915147a2ccc07a80750936287207ac00d139632c416580cb01ea050c3488d250d020fec4bb418b81f205ec0bf80b3006e235c029802108621e4c5cd8a47147e2cfc45881c901b603741ff8adf08e20dfc0d08199059e0ba4085829b03150b3e2c682cf1b210ba606d80751b6209cc0e681cf047e31141b942cf8b1a125c6398a0a83932e6c51f88b114762e945238915147a2bac3c9817b02fe0cb40e481f9037206f41ec8861037e2a9c2d7864b06fe0664085814306ca01d424d8c7483932e6c51d8ba5148e245451e8aeb0f261aa464f8c290df21bcc0e48143030e01d423e8ab9092d07262d88b9b147e22c451e8aeb021604240828441001600340b68b5915b606b44fb894506fe07243f385d5093612746d886910fc507264588b29106220d403a8d9281f302cc01b88d700a6008421883c1065a07ec36a86a9193e1b2c58a8c290df206e41ec83d110c21e4c0d3837f076a05b42e88b9b0016291c51d8915167e2e9459d80f901b636ec0a0818681f31e4c3de80cb01f2061c08587790f81061e2af8143094a01d427940b3806e235c010843101661b540dc891b0eaa300a059c05b00a6008401b843107820cbc1968175033a11c41f083d117d20f3c70281f901b621fc1148c9f0f9e300c04c85b1147a291c51d80a311c2313459989150572348c0a189e7021625643e087570531014e010803708620f0402986d7162a02cc0c388d70f6e1be41678cd702be057467381e9014606e458e80cb0d220ff436a8975088207240ba8d9f147e045445b8d76859f00dc0298b150dae061c46b87930df21edc0598c9f0b6230a4010843107820c64189846f06120ff43e58a3d148e28ec51f892b189a2ccc59f8d2303ce016c04a8b23192637040dc8ba90daa169c0ba88e083cf0ff468f81ab035a056c0ba817b02c6032c36f88b7011a1a445a581d6830f02cc01b805318521b5c64f80210862061c36a81af03720f445918ce5034e0c4c0b185cf07fa1c345ba8593147a1a44073892b03ad061e059803700a630a458a86d7193e00842188187183a11e41f0819d0332057c0ac86f10b3a164c0658b9b0d2228f45758b330a622ffc299418780a607940ba80b3006e30a43688b150dae1aa4010843107820c4c18f8793030e0ee4701862b079e1f4434880e7147a2bac0cb8531035a13d459181510191065e197832d0f8a200a0c3c31f06260ff4184831916ea28f451d8a3f189a2ccc5d28b3b116e061c386867115be21dc47384ea830f1e4c2cc859311c238ca059c03700a6327c2d88c29162a1b5c1e088cf05fa10046158c7915561a6c672870d06fe0ed43d087e70ba61854189831f02ae164c07387cf034e28f451d8a3f02ea313457588e1116222dc04688311752201c2d3867b0c65014e0108037086207ec0fc817f037a16bc02988cf1549014e218802103f200dc0de81b916462a9c05981fb02fe14142d7817b001605b41e8805319ca1c1c38583130612172c0aa858907fa00c410f8d9e80a710c401081f9006e06f419681b9164621841dc8aa7016600ac1da837f03f605fc28285af02f6002c0b685b107b205d4462846f15fe384466b815912e620a41fe85990f9e162401485d5097e28f451d8a3f0fce2ccc47088b11b7d) (ReplayFast.packedGroup 6 0xd34018815701f603d40f781ab0bd202ca07dc15702aa053c00e88f3069a0c7c21f8795006231dc189867101f216b4330865d0f9e291450b80fb1a9e03243b382a681f70c7c18985fd0dde1acc2c2864101ed03e633887950b5e05fc0d585fd0d421f4402b8a450d6611ca07ac15708c231dc21f801d11e603d42d7886902fe0d5c0d240f582ae05540a7846118ee10fc189801d11e60d3401885ad00e6078c0598d4f035a0d5c612866907b60322059c31f0bfa014c2c2858f17361acc3438b3080a70c7c3ca846108220c4c3e8864114761ff407b8b3b184a1acc6534031919e00c40298c9f016603e40a780f5087e008207cc8cf1a8903d6467801d11e600c41a68053193e02cc2c4859d0f2e164c2cc83190626053c0ab802105d62ee42088c7708c22c342d78a3d148e28ec51f83330e0e191c6268aeb11f2039c31e8b631bb201cc0ba88e1116e1f8c64c868d13cd01ce0d281f506ae3832029c031119e007447985ab0c621a6c724870d15161dc421b817d0746055c0d54031919e00744798031193e1b2c36b8b1518521a6c386829f15161dc4204843702fa0e8c0d5801f09da070c0048053176603d2029c01d11e600c461488cf193e1b2c36b869b15161dc40be81ab086e0a041d14031853e233c0598073003a23cc029847518ee00c45f0830517ae0c6c552807d01f217f4553863d0df62b0460f810501f6078c336818b834a061e1ab8c2481f72a9c082830503ea05ec0cd80fb02e6127c00541738a3603241ed866e820b300c0cf81bb03e903e601888cf003a23cc5f08707161a0a04175407380620a7c039807d8c76026403e40738062233c5eb8be1060a0c6c00e88f300a611d414f8073026602cc2d0869d0e0e17f4560863c81673404586870880e707ac63b801d11e6300c6a781a50bfa18f431d816b15823372029c8cf00622f841828bd706362a9400e88f30ee2101c443846102fa0a7c6418709004230ec53e863b020202fc3368c0315ca2c0c03982ec8063233c00e88f3006210fc4b4847500421dc4204888702fa2ecc6648c3b0fb602fc1514031919e2a9400e88f300a600c43b88407081210dc0be8a7d074630ec2d681bb17662a1c1858d41016500de00281728063014c467801d11e611d46728c77087600c414f84f1016605ac01b82eb1a02011c07ac09b15f102ce59c81a9034a2a1c19f863a80a7233c00e88f3004231dc21d840719ca00c40fa8053053e13c2029c0370b5a0bac6808af9027e070a01bc7e5153100c64678c77080e339421d801d11e605fc5868709053e13c43f24021803a23cc6f2401d886200dc01080530472007446782fd08020ed415f894103f5007611c8053006e0f04059803111ae1edc23780f501f20c043ca801d02162e6c51e8a4714762bac599891511f22e945f98105019603740e681cf030e1aa437c855f0aba13d4379854b092e129c478418780a60f0401b80b30062235c3db846f01ea08e407c83010f2a00740858b9b147a2bac5998a47122a28ec5d288f917e6041406e8021086227ec0fc416d8e5e0982082c14300b62aa402e807500ce0bac0118adf0b1a125c38286a9030d008e348853109f62d6456d89771ca632da00ec0370062235c11c80b301f20c043ca80f508de1edc029802108620f041968b151c0a35440fd81b9037a21840ba81bf00b6003400e80230fa2041451e8a47147e03743488b33122a22dc0a18d25197225da07cc0f5016600c4237803711ae08e4029802108620f0419680db07fa0c8c07c8b151c0a35440fd8477037a21840df801d004625d451e8c4d15d62ccc15c8d23114a3a7c082cadf0b2a3a5a07cc0f901ea014c06d83fd016608e401b803111ae1edc5cd8a3d189a0af41118b331a4634745238915147611bc0108431065a06e40de886116be016c43f814303f60424082817516b223844f240f987fa02cc02980db047200dc01888d701ea1edc5cd8a3d189a0ae4143846d004210c40fc83df0d962efc43140f5816600c4237803711ae08e4029802108620cbc1968b0f060a2c2406d83fd0f2a38140fc86d502161aa4614898f147a291c51d8c4d166624545d28d1f057a366469181430abe157402d800f007606b456a8cf6806302cc11c8053004200dc218832f065a00c41dc863d1c06260c1e88be91c0a07e406d8197035a016c51b887f050100c6059823900a6008401b8431065e0cb401883e107a22fa470281f90daa036c3548c2902ea03d462f83050f261f3c0858a3d148e28ec6268aeb166624545d28d1f057a366469181430abe157402d800f007601f412e8cf681eb10c4010803107a21b540bd8175006e07e46148c9f00a638141978be901b602cc23483cf07c208e41e080f50b2228dc185869101f606b4085816d01f22b4400540f5806e10c4010803107a207e464f85b11852014c702832f17d2036c059846907c208e43c98b9b10fe12fc51e807500ce313457583a905720af43488a4b09720702018c2390166014c010803708620f0423a837f076a00c43548b15185203d436a81af03161ce418580db07fa1e4c5cd8a3d148e28ec4958915167e2cec6dd805b00ea069c1d481630d22075a0c5c431004203d436a81af00a600dc0188b15193e16c43548475076a0dfc05982390782042c3d0818b0b220c5406e869107fa066454189151262)) (q (ReplayFast.packedGroup 6 0x326427a817b0236291450b88b1148e23e40058d4f001a17f437786a90a821acc3568ce303c211fc737848b0b0a1cc44038b97014213043ab87c281eb00c400a88cd119222ec038802101ee03ec08d87950f9e291450b8a3f116228f45758c4d003a23cc2088421084a03d4059817d0ee211c40b98318816700c400a88cd119222ec038802101ee03ec08d87950f9e291450b801d11e606ac05985fd030e1a1c16a812c82e705f419880e70d0e02346a7853319322ea42fe81f30dde39bc67140b3834a06ac2fe85c9016616bc2f48a7c81671a1c05986ef03f61acc09640f5802a22ec4668071084a108420880311192008407b80fb02361e543e78a45142e28f45758c4d003a23cc08f8187063205cc07a815b0b0a1acc0cbc0e70d0e023433985330dde2ea42da86010b4d03d608f80cb01721a1c04686d50a8214cc5d4817f02fa1bbc2da83310c02169c32380f4830f00c400a88cd119222ec038802101ee03ec08d801d11e611c40ac877102fa112a0b9c015119223340188613014622ec038842508421e5407d80f70f9e291450b8a3f11622eac5238b3f02e602ac0378065106623b40f941738c26370427184e119322ea4241847f02e5046e3ca87cf148a285c51f8bab148e23e459f8a3b00b602545918b1d1b82324c30980a309c61384053848308fe046c2108c99175205ce56d8ce3095e2eec377411b97ca30cc4718d7b12120b7c08d8bf7188e129c2a88a6513e103ee07b8021002a233403888bb119200c400e88f3062610242388c77082207a434380fb01f205644e780e902f6353c0d285c901fe16146a686410b5a361207fc59f09dd03ee3ca805b012a2c8c58e81530c26167c05187d1148e28fc52284431756285c27184e10dde120c358872681ef1e0400a88cd00e222ec018802100ae1acc464801d11e603ec04a823d0b1e0c6407b87950fa2291450b8a3f116228ec59d8a4711f22cfc51e8c4d0dde19dc34181cf03a236543d58421084a0acc14a83911752294c0f987f9105d03ee00a88cd00e222ec018802100ae1acc3ca88c90c261f4451e8a47147628fc5228c4d167e23e459d8bab1162285c37786770d06073c0e880fb1b2a1eac210842505660a5405580fe81f7008402b8015119a01c445d88c9006200744798319163a05cc0ac80fb01d616b40bf8d850bd206aa0b9c6b30c261e543e88a45142e1bbc3418677147e22c451d8ba5148e23e40808b430abe2c8400684a90956279456c89431cd6094a07dc021163a0c6402b801511762324018801d11e636e40ac86df01d605ec6a78d3d034903de2fe81ab02f61b7c24c8dde81eb28643ee40538cda199461d40159a8a0054010c2150061005600e88f3069a00c418c8313063e014c23a83e10ee2101c1ad817d002a008453e86a90dc601cc37285af01ea06a40d5801f02c617440ab8b2302a221540d780c70a961a1c07381d71c0e2ee207ac7970bfa172431a85c7034a1f4402d808902ae2c8c0a88a3f148a21545d58a17018e138c3bf86ef0a9614a46664021802a0074479805308ea1dc418f8319069a215c36e8b2d17f60084411881f025a2efc1664015803a23cc02984750ee205f41ad840707c20c7c1898319069a00c43ca80150b56320c2fe80b300422a5c61d8b43025a053c0a3814b035e19ac35981a502c600b42a5868701ce1bbc56281d681671aa433386630cb61b5442a814f028e052c0d2802d0a961a1c381401594fa00545928c82802b1e542d485b116a204b402b86d50d0e039c0d787cf147a24ac62681d7011a2d8c15e80151af101ce59381a90b9e320a029c31306320074479843f18ee118402985ab02de1ffc54583590b8a06b4044823a80a70074479834d063e10fc3ca803118ee104418983190166014c33880730b5e1a7c330865b0cba039c2b187cf147a291c6268aeb11f22d8c29980f501ee03e60f582c7168503de189831f087e0d343ca87cf147a2bac2988533148a285c51d8b3b148e23e43238c77066610440fa817501f203dc3ab828d0eb228d417182df05b603ec5cb40f7863e1e5418987cf148a285c51d8b3b148e23e451f8411063205cc07b8b97116e129464c8ba9151e27142d3850d091a122c0578c3282e71acc5aa889d0dde21442ee85b51c7503e629986470efa11fc07c8b5502aa28d460987fc81f3106c5da40f5812a2c8c0a581510efa120c05180c9050e0a9c16f8757188d01ce33887950b5a03e404a87d11476291459d8a1701ea01cc0aac6b316aa1bbc40285fd0c26210207ac0950b5a19c43fe86130dde1acc039c6a100ad014e059801d11e60d3418f843f0f2a00c42308c7708220c4c18c80530b5a175c0bf886906ae06a40d285e90c5217ac0448b23029605443e881f50946031c51e8a470a962e5c57588f90d0e039c6ec87e280a702cc00e88f3069a0c7c21f87950062118463b8411062616bc02980731646052c0a887d1037628ec59d80f503de19940c381a881eb1e540b986b3113a210c33785170eca1e1a039cd4f035a002408f835702b615cc36f40538b5e02cc00e88f3069a0c7c21f87950062118463b85fd00a602543e88a3d148a2bac50b80f500e605ec0f581e302b6032c36f86870a621bbc27a86b317ce19bc5cb876901f713043e14073834a01cc0b58b4281eb07bc332818a816731dc21f801d11e6) (ReplayFast.packedGroup 6 0xee30986891a3e21dc68e82f513ca138c55b803b16b1054e00a868900ae00c4050831906260c241fe87970f9228f45238a3f148a24ac6268b3311f22eac50b8d1f10ea239c68e815302b604045a1800d0afe0f1c619415380ae053c2c786130dde2f1435486530d5e07e44f281af16b2038457a4031802a028421f843b0f2a05a43e78a45142e00c402b85930b1e1acc30986890ddd00c601883130876028421f8795002a1f3c51d8b3b147a2ccc6268461063231dc208801d11e6054c34280e707fa348c25f8d99057a21dc68e8c13043e1f9c5aa81fd06b1054e018831302d210ec050843f0f2a00543e78a3b1676291c47c8a3d16662bac51f8319082216642c48dd901ce1a4407c87e3013f0fb445b403182d200744798c7701ea0ccc21d80a1087e1e542088015013e056406580310d22054c2cc858905d61b3432387c9147a28ec51f8aeb167614c4299877d09f211fc6098c1515ce226435d89b91ba209344f74153802a00744798c77013e03d40ac80a1082210fc21d816900621a443ca88d900422e72018c0cb0f2a015c2c980f3047a1acc309868907fa00c204fc16918ee0ccc21d80a1087e1e54208801500b6025458e87d1148e28ec5228b3f1676285c649809f00ae164c3598b55113a34c440488471752226a04fc0a1163a016c21d843f0f2a005404a87d1148e2cfc6498a3d166628fc07c8b1d0876028421f87950822005404a87d1148e23e40b481830b12376402d8b3f192628f45998aeb1646028c0a98c77003a23cc04f84050df21c04221802b048a2d7434080e315b6394a0c1c43b087e005405088d902362e720b4c01d11e631dc07a818302d2057a0c1c183003a23cc63b80f5066610ec050843f0f2a104400a831906261f3c51d8a451676285c0cb80570d662d5444e8d311012202c5d48dd10cea182c37741978f2a1f3c51f88b114762cec51e8b3315d6313449586850236239439b8531032e0ff468e81e7097e366415e8c150bfa348411186b30d620ce44944183803a23cc63b80f50876028421f8795002a060c17586cd02be1b2c233831906261c243858adf0cc218ec3e581f5147a28fc0ba8b33030f22dc07c41838876028421f8795002a016c04a8b1d0fa228f45238a3f16662cfc649816908ce0c4c680816b01f22b7a0b5cca30e1905a60508b1d00b610ec21f8795002a02543e88a47167e324c51e8b33147e339c0f480f990e61a441fe8c3f100e091425689ee81eb047c59180f881430074479831f01ea10fc63b843b014216745d780fd181203e207ecc77003a23cc46b831f08f60d442ce8baf1c6e335c05c80fd110606a207ec1ef033e1c2a07ac31f003a23cc23c88d71186028407e80f50b3503f6095831f003a23cc23880151c6e2ebc0f48cd700fe2c7420780bb065609ea07ac01d11e60c7c23c88c311ae028409586170b2211c434383e1002a162c3eb86b319da308c377823f1422283c59988e701ea05d44708c3d0f3a36aa07ac6d51b46031459181aa8143099400a85910d0a0c7c010878d0f4204b439186c70b162c8c03f8baf017a0a92010c0e7002a0ff400e88f3014211e4672841118ee0d441a9833301f600843e7811b147a29140d68aeb1666285c2fe85331a461bbc35986b10b8224a2010c015003a23cc30b80310d520d743598021012a2c8c03f812d0b1605fc07a40fb802a007447983cd01661f3c02840f781ce0ff44958aeb166619cc43b87f71492294449088eb036e05a40eb40b381ce0ff451e8a3b148a31345758b331676285c6cc8d1f0a6214cc3be8d2310ee055423f850d0fee27f44e040a181ce00541fe801d014205f419883330166234c3e78a3d147631345758b33174a0af46cc8d1f0a6214cc69188770e3a00642df87f7149229444de88dd11be268c28681151642124a059c01d014205f4198833302f605fc00a88d901661aa41ae86b3012a2c8c096858b01eb2ebc05e841b17cd02ce00e88f3002a236430b80e70e6e0ff43778a11141e31345758b3316760af42998d1d1a46239c43b8c150032060c2128d791251028600a801d11e60284238840f06a206940d4808916462d0c42a8da3017206ec0ae8dbd11b2162a050c0e7002a0ff400e88f3082231dc23183330142234c3e78a3d125631345758b33057a14cc6918877043e1c743f385bf06b21fdc0b18a4903ae248471a40a1802a007447988d90c2e0084018c6ef142236cc2ac40218d520d743598b23025a162c0fa80b9175d005600e88f30062005446688c9117601c43ca802101ee03ec3e78a45142e046c05081a5035602cc2fe8c7708ce03e40b581590d0e03f405c86ef0d5207d2050c0f500620054466807111761e5407d80f70f9e28ec59d8a4711f228f45758c4d0042232400e817d0662039c343833316c614c40508467032e06640c38a7114e60ca44e1880b16aa22643ac850c830f065c0b981871aae22620ccc0af17d9065e35686551139061e0b9889d0d661ac46c386c682e71d6442840a181f603dc01080e700620054466807111761e543e78a3d15d61a1c2998531189a2d8c00e817d06620ccc3b8817f02ea03d4464811b148a285c51f88f308e20c6445b8c990142047c0b981ad02de16bc0dd854103f2065c6a641738d0e17f437785410d5a1ac40dd8d871431028619981750f2a1f3c51f88b712ee))) (q (q (ReplayFast.packedGroup 6 0x28ec52280571676285c0aa4021802a0284344843f002600c40bd801d11e631dc07a843b00aa234c23387950042015c36f86b30076056201ec01501421a2421f8013087631dc02a83fd0fce0d4c43b803d158e2a02050c013006207bc0bf801d11e631dc07a843b087e015400a83fd01fa1edc31e87950f9e00ac51e8b3310ee1f9c044ce63108100c663b803102de004c00e88f30112119c050863d193e1142050c015002601541fe843f18ee00c41a8803d08761e543e78a3d1666348c0b186890142015c07cc0e71251028600a86890112119c009843b18ee00c41a8803d087e1e543e78a45142e28ec59d83570822007447986b30076055463540898026015400a843b18ee00c41a8803d087e1e543e78a45142e00744798ce50f6e1a2401080570d6600ec6b686ee807b004c18f88d319c900ee21d843f0f4200543448c7706661044009805507fa016c04a8b1d00762ee451e8a47147629145998b3f1676285c5aa86ef1a7e0904440403b802a1a2421f843b002601542c8831f004100c600e88f318ee03d4199843b087e10440098055002a0ff40d281a9164617f431e8dbd0d1206ec0fa86a9075e1bbc3d08a11142a2ccc5a3887717721f9c2c888d301f5004e044803d0076004c01880150142007447988d908f20d3408d8312811300ec01e80950c2602245a180a100b6004c0188015003a23cc07c847101fe07a4202859f0ded03fe34280e70fa628b451e8a3f148a11fc5758b331756285c29888fd09c21bbc32a854f0bbe1b1207cc03b007a025430980a100fe2c8c02d8013002a1a1401883130612055c3e983fd01ce128451e8a3b147e165c3cb89b715d62e945d58a310dde1554270403d8026005401d8685014200c400e88f3007a11d423888d906320c4c18487d3147a28fc5228c4d15d62ccc50b83fd01ce347447e88e716c6366404682bd0a6614c465582230caa214c538899f11f628042498df5095a1784353403d8026005401d8685014200c400e88f307c200f407c8319061211b43e98a3d147e29144958c4d15d62ccc50b887510ee1fac3f6884307c21a14073840f1a3e2d8c15e853106a2088c32a81a5035a052c0ba85fd116e1bbc3548b9281f300f41f0803b014200540098031003a23cc073840f06a2069407c815f04d204ac0f0879704961f2443e8c9c81f300744798015007a00c42078351035a17f40d2817b069e0cac00980e7014200ec23c88d907c21a1407c812b01fe117c13d40ff82fe09dc2778abb0c82167c2bb85ab0dca1efc45a40f986660cac1f080f91cae2aba07cc0e70fa628f451f892b189a2bac59988b11a3e2d8c6cc82bd0a62347447e82230caa052c429838714e220cc40888fa807b004c01d80a1003a23cc18981e917d206040be8159035603fc096403b80620074479803b007a11e423880f903d22fa4380817d035503e600a8013006200f4348801d11e611e4462847100760bac05080e7081e0d4436681a5035a1b2c31d870102be09a40f081790aee219201ec0a1002a004c18c8313061203e44628b750f2a28f45238a3b147e24ac6268b3311f22cec34880e707fa347c5b18d1d011a0af46918223029622dc2128bf307da00f456b414b969635e40eb40f986120c4c18c803b002600c4050801d11e611d41f082eb002a1a4420783510d9a06940d686cb02ea18ec3e98a3d147e2ccc43a884315ca061c5c9403b81420054009805b012a2c7401d819f029605a418983090fa628f45238a3f16662cfc64981830e1615a436b879701f1060e00a87d3147a2ccc51f88c50f2a03e20b4c14b007605f40ba809501122d0c58e807f164600540098031003a23cc5d781e908f202ec05c83fd0d2223144ba827b1c0a28f451d8a3f116e2ccc4708c3e829700ec0ba80a1012a02245a18b1d00fe2c8c00a80130062007447981570b1211e423887d3118a1be41f08691147628fc3c988e103f223c406288b70c9500ee0448b430062007447981fb0076055c37c8478807700740448b43006207ec64f88f3185206a40b7833106b62c7404a8b150142004c00a86d7173628f45998a3f0f262c8c42a80b9175e2dfc07c8308802700c400e88f30026164c673803b01122c8c0a8814b02d221540fd80c7193e30a434c81a90ba2152a0b4c0a10026164c6738319002a015c184879706261f2c5238b3f0076016c6498dc1012a28ec59d8a3d166605d40bf819f15be0ff468e850519fa348c35488e11a6225ea01dc0a10026164c6738319002a015c184879706261f2c52388f9147a2ccc51d8031003a23cc1758adf19fa054c1fe8d1d02b6348c0808bf117e600b40ba817d03da0cc438283330c76326447089e6805b164c0ad8b4305d62b7c0d581a518522a9c0168c3b0cd6152a009c05700620054050801d11e61a240a9803b00b6022404a8b231686184c051816902fe05f419883330fa628f451f8a4512562eac4588a1709c6138437784a70d521acc35581f90b8206bc0dd85af0b6212c400981d707c20ff4189847082d3184c36a81fb018a1aa43778a15168e2ee4184834d19da2364451415381d61b7c0bd8125111500ee0a9815916860034080823d0c260284018801d11e611c41f08b7d002a1a2402b87d3147a28ec51f8a45189a2ccc5d28bab142e2c8437786a90d5600ec5f4817d034a06ac53e85c91a09) (ReplayFast.packedGroup 6 0x279205bc0dd179500de06f8021003a23cc05b8037060a03e407d8b0f04ae0b0407ecc0302620a7417940fb81be008407c80b7003a23cc01b830508e20054009840f042a30a455380fb033e300c08280bf187503ee1a7823681f303d40094037802600dc07ac2150c7500de0098215006d03060be8b0e806f037c01080b7002a004c2fe801d11e630a4553863101822ee451e8a47147e31345998915175622c401b833105e20ccc1fe80db16c6347c15e82b91b32017c03488e311ba03d4538893301ef360c1174037865605f461d81fb03762d3c09d8037034903063188625154e30a405b80df0042007447980c101ee2f5c18784bd0c4e1c0461d81fb034a19ac09b8145173215dc13b87c30add03de553864701be008400a80130bfa0ff406d87d3147a291c51f892b189a2ccc48a8bab11620af415c8d1f1b32347402f806911c62d6449189191c6a313c0eb8691183e231411580f480d301a400c84e281eb2b6c6bd893b101608bc38d882e816f008400a80df002617f4208843f18ee10ec21b83330f2a02dc1fe80db0f9e28f462682bd043e085431d8ac10192307c23380df0042005400e88f3154e18942be8adf01820a1413b857704c615b43e1813716f503065538c29180604cc08240b7886e31dc21f80df0042005400e88f317d22f5c187823311b230a4553863b04b6300c08280c1016e0b2a06fc0b30c7900ee00c803a81af16ec52c403b81ae0af2018cbc903ed0086132801d11e6008418589d50166235a010c013042a00744798031087e230c23c831b08ea004c01d83510042016c55481ac80770074479843f08ea103c00a4021802600c446186d7003a23cc21f8479063611d42c880df00a20054199835100762434010814305d61b340d28101172619b40fc403b8b221a4436b80df189a2ccc64e88fd0076210c5c981a8804300840a1819f020207ea018c0130b22037c00a8051003a23cc018831b01660bbc46b8a2300fa317c1f08b5308220ccc064890d01ea016c010814318522a9c080810481eb0d441a78aaf04ee2d9c0d2405f820e017c0a140c981be1a442cb8c4d15d62ccc68f82bd1b3214cc2988d1d1a4600641178933137a266c46e88df0a1a1e7c08389ea818b1b646d34031806202ce10a8012814305f419840318026164400a80df01421cdc01888d709aa042c3d080b30e162be403a8143121a242c6268aeb169a2e945fa85330a621df45f9847f09ee324464c86bb13cd02ce46b84d50b22004c06f801500a2007447986a9193e0ff42d880b315f21c342e781a9035a07bc0f28a36816701d46e68597181630445b740a18b221a4400a40318b22005434880130b22037c00a80510e6e00c401d87ed13a100ee31d85910bfa037c5548a2d08fe120c5538647185200f44dd89d309c214c425284f50076050c080810b0b0e2e5a01dc591121a243c4a68c93193235e44f384a701f100c62c880df0e6e17f40188a190c6a00ec41b88f917ea028402e80670b22037c5fa85fd028202cc3d08cdf17e609ac71840b39a562a4c6a685830a32139c2b740a1922a050c080810b0b06353401e8a93001a1e9428e403b8b2217f401880df13a6286c29886ef09ea1aa435985831526139c3d2856e8063037c39b8075145a120c018890d1296050c6498dc1195d00c606f8075145a120c2408737189a2bac5fa8531006200f450d86ef0d5a00ea01ec915167e050c6498cae807711fc03a86b119c62c0464c8107192635940a1403181be040c1458501028632ac4858911169a285416e82e1112a1bba010c143042a042c26a4013803a23cc009802100620c7c469847880631f4c0098055007a02cc0188021002a0ff400e88f3147a291c51d80a1189a2bac59988f9167602541e68d1f035605fc0be833106661f7c6a783510c8e06ec08f847519c207e43db87950d52198c36d8689007634c443b8d970b6e099c14380c9019603ac15e853315ba006407b40b3806200840098055002a00744798319163a11c40d68351081d02860098055007a00541fe8a3d189a347c0188021003a23cc05981ad035605fc0be83310fbe0d44323847519c21edc050803b00de019430485ff15ad02ce00980550062008400a801d11e6016c0508475081e0d4c71640a1948e2cfc51e8b330026015401e801507fa1edc45f86891a46365c43b803b0c1217fc47b88df13ce26145248de717120e741af8d710fed00f601880210026015400a83fd003a23cc0958309069a08a423888bf0d12103c1a8832b079a06a40d6817b16462c74051827b0fa60a1c0628a3d148a15046268b33142e0ae415a8d2310ea1bbc07382250c1217fc02b87930a7900c6009883b006100ee34483fd0f2a1f3c51e8a4515d62ccc50b88770dde1acc358805701f2039c1a28e7a8063004c6de8647002a18f4344863f0bfa008402a83fd003a23cc23c834d08ea0c6418f840f06a60ccc3e98a3d148e28fc522892b189a2bac59988f91756285c68f88750dde210c3548c0700622cb45fd881b0076015c5e286af059a1d5c01e8c9d05120f1c07082b51afa0b7a01ec85314e229d44718165124e03840db81d680771a2407386a301fe14cc296806f00ca29ba018c8910075008600a801300aa00744798411087e31dc21d8333006205fc050803d0042022431f805100771a243ca87cf0166)) (q (ReplayFast.packedGroup 6 0x15d202fc0dd0f2a1f3c52389150286042c0838691147a2bac29880af0a662cfc599892b00be120c0e2864f11da365c4e3850c80fb2b7c38387050f6e1d542c6403d803a00c40be8331066605d405980370042004c020800b0f2a0054007803d03f206bc03e87d1147a291c51d8a3f12562bac48a8b3f00be2b7c38387050f6e15f445b810b0535023e0e688f080bf037434880b70efa14cc02f8103090611fc46e8adb16b624cc0eb83fd1ca609045e6407d816600dc0108013008200f40fc801d001601f408585810e0a19840e180c718fe021e3958e9880fb02cc01b80210026010401e81f90062002c3ca801d11e601f40d6891b0172031c043403d806202cc01b80210026002c3ca801d11e60404387803d00fa06b448d80c3010f021c06e82ec810f2b7c24b858d0a9501f600e817d066202cc0108013006e05bc05b80738b1a387201ec0370202003c05980210026010405b8adf0e0e1d543db4031806e004c020800f003a23cc00f81ab006200dc00e88f3035202cc01080130082002c3ca841118ee0ccc0b7835106aa16bc03984670fa228f4523892b15d6245447c803d02860b8c06580db081900f600780b30f6e00dc00e88f30352058c0d58013002a040408581f5013206bc0dd866112361c142be80dd0a66075c24183eb007901ce3838adf0cc207d408080b6808302cc01b801d11e6327c0208e4518ed0106009800b01662c540858c9f0042003c01b801d11e601f40d4801f035601cc2e885cf0e1e011c5a780c3017e026c02083a90e1a0374276407d8026002c0598b150216023c35480210f2a0054007801d11e605d40be817b06622fa419984750f6e1bcc5cd80b7148e28ec51f80ed122a2e9459d88b7028615742af8d31019a035427a897700822d64255849680e7004c00580b3162a042c64f86cb0042003c01b801d11e606a40d586d500fa01cc2e881c3027e02e406380410752037437a40418df202dc2a5400b8166003c01b8021003a23cc21d800b0142016c48d808700820a7409883010452192c58a8bbf0f8102860d582eb007605f409883310d9a06ec36581f88083004c06d80a1148e24540a1800f0026036c00a83fd014228f462682bd04460ae4056804081431f4c01040418876023c08081f9035e007400588f3006e07dc0be833101660084009817b01b600541fe800f147a28ec4958c4d16662cec15e82b91b2a348c10f82870c9601043db846d1a3a030415c8793021223b456d85a712b21aec1e240418026036c00a83fd001602cc007803707521c2c59a81090b01002e21d8021002a02cc009800f006e0074479807500160cc402083fd01b61f4c51e8a47147624ac6268b33122a0af415c8143043e088c14380ad020201f40ba817b011e07e40d780a104f60d4423681ad0e0e04fc33081c28143348c23a87b71a3a0284060c09910ee075c3f38b86814323840848ad6811f004c06d80b3001e008400e88f310fe2c5203ec1a903f605bc64f404186021ba2005c00f006e004c00e88f302fa002c09f81aa80170074479803700760cac21b817d003e320c00585ab008e354a01dc1ab1a9e0282007c013001e2f5c01d82150f6d00ee00982150042004c0078bd7061e010401b801d11e612f43ca807d019603743e880c9148e28ec47c8ba50076023c2388b0f030a10140be8c83035216ac2e88a7d0d521be4216855c811f0c3c2088c7708c60b8c119840c807700ec0478c03001e337458a857d0a2615c42ba873504c101f60108041001e0c3c25e87950076300c051805b002600dc00a807d0fa228f45238a3b147e2bac48a8b3b1756017c0a1810102162c5404c80c90efa030429885330822120c06f88ed14190306007801d11e603040fd40df88fe1e5460a86510d82176407c84e08193004c020810b162a040401d8c03001e00dc2be87050ae22b7c2638260813319c43488e868077003c01b801d11e6189c0d5400f802600840208037002a007447983fd01b600ec0d581ad02ea05fc0be83310666353c0b780a30b5e191c059807d0a4202645dc810b147a291c51d8c4d1666245415e8d99193a34740a1805f001e23b446e8a770b4e24cc47080f6813300744798037007606b40d5817d066205bc0bf801301b6008403e8521193e1edc383870b0b422b7a01dc013002a0084020805b1806026405180c9042a036c1fe87d3147a291c6268aeb166624546cc814300be042c162869111fa14c429986550a1a00ec64a40c98026026460180a30042005402d821501b60ff402080370fa628f45238a3b147e3134599891516762eac45882bd057236640a1805f05ae0b4c080810b162a032421f88c503f6307c6378b9281932c541fe8b331a3a348c11580f5019228142be87050ce22b7c47385d70d823052020c0370042004c00a801d11e610ec182847908e20f8406f80db081e0d441a981ad0352016c6018085013205d40bf8215014604c44ba87b7118a28f45238a3b147e3134599891517560af415c8d1d1a46050c1438ced1d2203ec08480411c0a2c5426f81bb018e11f42d78b970dfe175207dc0f5120e04743e088e10eae27945ac8019045a2b9c26f40f5800623dc301806881bf0c1421d8037003a23cc587817d04ae03f40d54037802603d401b80210eaa037a07cc79501ba1a4405b877d090611fc6928c150bbe) (q (ReplayFast.packedGroup 6 0x19c44f86bd182a202c03a40678f261f2451e8b330d7e108c21380670b4601d63458c3e80cf1e4c3e48a3f116228ec59d8a3d1666019c33c8075112e21c44048c3480eb21b44478831105e0e443018dd080cf1e4c3e48a3f11622eac51e8b3310ea365c61f884715ce180c6d880ab09c101763c987c9147a017c51d8b3b174a2ccc5758c4d0d7e0ff401580e711fa348c68e853310921eac6488483084e044c011404780361e4c002800b001e076402087c914762cec51e8b3306121afc23c83fd040a104468e85990b26017c60a4041801e0c24002800b076a2c7402086e70faa11e46678b728083003c58e83b5000a006c3c9800b03b2236438085990b2606ac073869107fa05d43e48a3d14762bac59988e10c661f8c61f84a9100e09444f6401b8016003c00d8b1d008201cc6cd4041801e006c58e8319076a002c21487950f9e291c52288f9142e011c53d815f020229b417280271995006e007801b149a2d24023401b8016003c0ec800500ae1f4c51e8a47147628fc5228c4d15d62ccc47c8b3b1756285c023804108521e5435e88150036017433886850d1619e44f289e700be03143f086a9021a1c145808b590bfa01bc271405f8902369202ec4290f2a20543e98a3b16761af451f88b1148e23e451e8b3315d62d1c02e86b900be21bc43b8dd3111a0fe43068831070e374202fc7e90fd627943f0810d16022d64072853280bb10a43ca88150fa628ec59d86bd147e2eac51e8b331b0234c444e8807101630fc1fc802112ee374408689ab16b218342438ab0808f003c02b8005001616142c485070d6a25f2020c00f0612015c0028cd5019623f41fe86911092211c15c88a50a61006e02b809508521e543e58a3d148e313459f88f9003623945fa8c9d00420444086804105be0adc1208d76808331345fa8041000635ec480807b19250106626822313e500863ca87cb148e23e451e82e305ca2fcc0108243195635ec2478da480371e540808a6d05c60b940108bf1001a0a2c1218c550006240403d4013801e0c2466c4007851635dc5858cf713820ca447d83f90722059c1a340058016003c0ec801b00ba017c0028313063e004c08b86bf0f2a10a440a87d1171a291c51d824511f22e9459d82e300422fc42ae86bd113a0a2c32a8006807b182c33f86ee802700ec01e400790a229c44718a0111f61fbc2488a28800b01040058005008e11ea002c05f0036002c02e8429001e0764204877106b6001402d803b007a1afc08b80130f422e6c5238a3b167e23e45d28b3b1b822fc42ae889d1752195453b8172800b002c007804100ba019c3b88463080e22a43e3844b000a001c0b08159027a01ce102858880cf002c02383a280bf002c102800f163a0c6402e80410016233c01e847b08f2101c3b887c711523454225815880bb002c0078c79008f0814467404180822c4402088f30782006c005803b119e00f439c86bf0f2610a408b8b9b148e28ec47c8ba516760b8c2ae889d0eb602d432a8173052e01164ad8a768083002c0208205076a004c005800f03b2006c479840107820dfc4678615055a31e435f8793022e2ee42148a47147628fc59f88f9174a2cec45882e31c9a227414588431bee309426c8c628083002c0d1867111e60f041da801b0016003c0ec8205119e2c3434e8c790bae039c21487950f9628f45238a3b189a2bac47c8ba5011a00f408b8e4d1bb2010435f853a8083201c4058c99135a18cc25d403d801e162464d40378e560b3200fc8051659006e01b803b00361a54578401b801e25a401d8037063e002c18c8309062622ec00d8aa50e161c1c2d788850b32162433885d701ce045c3cb8bb9147a291c51d8a3f15d623e45d28bab0fc614cc3be82431bb22f142da8c9103be011200dc00b040a1aa401b800f12d20c7c005831906120c4c369801f0d9e045c3cb85930b3216bc07385b10f9a28f45238a3b189a2bac5d2855d0f36157c27b84fb094e12ac2548ae716021f8c6218a1f1b2a01bc0ea801a806f002c01b8205198d00de005803710ae08145534037801e25a418f83131176002c0ec8037087200ec5528625110a1e1c38a8761155900ee102800a806f22ec5d340318eee2b3a010c28d0f1e0b8a00fc8c519fa1c2c00ec6cf1619005665582708027068c005400f8402002e005843f003a23cc05988c508ea1b5c01b8707152e2fa400a802106620d440d4817f0f162b7a005c0b30042004c0078037002a0074479800b0f2a007c02d807500ce01740d581ad05d600ec0be800701460cc44768adb06661b340b789c70f9e191c36581bb147a291c5758b3311f201cc06e86910a6214cc01e810119ba2fcc0188421193100f627a879503f2104401885810a1a15d43ab857880631a4408584f905ca2fcc6238e5318c9007e059800f006e004c00e88f3006216b40bf82eb0da2007c01e809b027e011c6c2403d807a007405980310da223cc17585d70016003c01b802100260054311858d12361c1433880410202042c28986e080831e543e88a47167e324c48a808f028500f600e88f3006e00c44c18333016616b42d4800b00420054009800f00be1a9463d810b016d00c6010800b0f2a00540598013001e00dc00e8041006205f41988333007a07ac03e80dd0d221f3c51e8a4715d62454298814309ea042c02f8581010e) (ReplayFast.packedGroup 6 0x1e041918479183a1dc41b7805306e101a62c88005005e0e6c30c804b00ee1e5462b87d1148e28fc59f8bab116233cc034883515d203ae1a180998b7e346a017c05d000a00bc02588c9042218aa017c591005e012c46480eb0646080404c40eb80961e02017c04b119200142c88071020a015c18481090d3a041c2c9870919e23344075802f185e042c60e810d88f2100454d40eb8f0223241848057000a16442a587750dbe03c4075812702e208ec0858c1d19861f02085c42f086a31c454d87710ffa0d62084c8a10b21041e3dd8aed0d922c145838859089104162c8804b040201c2025c00500ee164402580ed0c320e6c05b80570fa61e5c51e8a47147e315c59f8bab116203ec65884e30c0a355441a801905ea34e45b8884b0a0626743af829312e103b602280050f6e02dc0ff862a80970174022843b016e164c184812b01da222436f80f301e201240258bd510aa0b0c179410380a62cb207fc7b7016e18aa07ec4a914b635d442d40fb8482322207cc0f70426164434e80f707ea14fc56f85d70d321a4c338805701f2327c095812102ba056c18180fb041e2a9c0bf8d01012a2c8c0fa8b1903f6236c3e980a3035e111c1d98a3d148e28fc19981a912562ccc4cc8bab02c621d443b845d03ae21241c080e11ba232642db8bc515b503ee095844d03f6083c0bf40f9840603de05b805d01d903d63db89d881db164c095830902b9037e10c821d000903762db887680c3090c030827280a730ec02983dd14f9036e20b838108b903563b8881f08722cb2066c8cb1a022c340b540c98b5a18f4365842a81870f240588b4a80fb01f41c5838d0e8e0cec19a80c2818b02140bd81aa81871a442b0407d86660dfc0028393071e01f40228c770f6e030623c80bf863202de106800480fb00141c7839306660dfc01087b700fa31c4182847880fb00141c783930e8e0dfc002839300421edc1c78201063211e41998b690d221e5403e8b888167129c2ec84e0815f18f470b409b863e026658b8bdd0ee1023e0368952810f1e5c171407d94822a0203dc851113101d60728c608013002408f818c80e719cc71e8532800f003c13a800704e5019e4d1895880bf03940698ada80bb07fc002404584220012021c313054216144bc80ef13c229b40af404189860622010c2090009006e3db86390e19004e4628c80801f0e3c521400b876e1edc23d4007844a32aa002c00b03460014005800f03b2001c00d83fd0042004c3cb8205118a010434880e70fa228f451f8c4d15d62ccc68f82bd16c63664298853311fa239c43b801909ee1fb44298a71126e238c5008cf5065208bc121880f13dd01062c987b28027003c01080050036001c00580130fa628f401d82050b2500ee5998aeb189a0ff434880e70075004e010800500360ff400380130d22039c3e98a3d189a2bac599803b857214c451a88fd016a0f2c27b8853008a0a62010c00500360ff4003800f00ae039c010830915da1efc097845f05f1008600d800f00ae039c002869107fa001c0058073007623143698df10fa6191c51e8c4d15d62ccc5b18d1f1b3214c447e88530a1a271453a401b801e001c189803b0979001e002800b001e0764003831300421ce446c80410b26002c00781d9000a001c010873911b20c4c020859900361e4c35f87c9147a28ec51f8aeb174a2cec5d5804300ba032c4e780330d222d743f184a90d7a23840ee8e4c80bb2ccc575800f0626001400581d902b21a4408088270abe157400684ab094e13ec27b8c4316021f8c3f5860d1a3a074c2e1404395d6002c35f8005001e076402d8b2301461a44021811300ba155c27084df09ee180c580405d82261a445758551094e06d4580852a8087157c2ae84ab094e13dc58087e309c6038c3068c42808333541eb80e91645008600d879300161afc2148dcb00361e4c546801b0f263884005800f03b2006c3c986bf000a360440588070852211442480070042045c2af855d00822e2c0214041800a211c005800f03b2211400d87930d7e3604625880708521af40038021163a0ed418989af0e26169c3e78a3d008212ec242871f008f087c11b404391de256c02382e70086094a023c0b5052d0106007800b03b2001400d800700422c741da8313006612ac4e781610b3223640944021822e10a43c986bf102a2e343e982450482291c51d88f9174a2cec171855f0aba34c435e889d0eb202d414b895513520ca44718a010976089c2448a2a800f006c3c9800b0d7e001400781d9008210a408b87cf0a7632fc51e8a4714762024403880b189a23e45d28b3b05c60b945f8855f0aba22745f28655186e011c003802117ea0fe42938c44808f08fc14580050016003c0ec83b506322c741428253173e087c49f89bf13d22c2c2478a2a8083006c002800b001e07641848041002633540658047076a2c740af8127104e009c0128ca8808f1e4c3e48a3d189a2fd451d8b3b16662bac35f83fd0d22348c68e84bf057a14cc3d580670446124c4d181b08083003c002801b00160764020804706fe23cc1e082050f261f2451f88b114762cec5d28a45147a1afc2cc85931b6236bc02f8c1500ce109c1fc8ba91ba2169c33c84f70aba076c32c404780360014005800f03b2010402388d90e021be42cc805d0b25019e3c987c914762cec51e8b330d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b60828057005e00ac2c88099042e164c08589b5060e1f4c51e8a47147e31344cc8bab116201e405986190732018c089845d15e610742098977175224e452e810700da321a083c22f1af60ad2059c02f0b2202640158105042e042c18387d3148e266403c8a3f11622eac47c8a3d1666313402b87970b2626d458e808511b61b5c08381131a3a347c01a89771932268408b845d15e6104408d800d168602cc0ad411b95b6125425584dc822f041410b8593005626d4085830700ae16443cb80990fa628f46268a4711f22c7401a802f010a236c36b8d1f1666347451f88b1133201e4083811317560dfc22c82eb002214143238aa6806b28e41be8c9c80231e5c4bb8c991206279c25384e10ace004401a8adb00720b92083c02b020a2c740858591060e1f4c51d8ba5147a2ccc02b87970b2600bc2fe86030a0a1c140bf82eb0ce2012c43b8875078232ec61a81070202194c2ae41138fda0e3441a40798706105c22e4035806a004403c40998b22041402b802f0056044c3cb82170b2634bc20e87cf148e266422e837f041e164c58e863d01320bac36f850506da056a089c02b020a0c1c10b810b8b2622245db80810dbd041610980b681fb0c1421d83b7039102166808adf02d501a6172845d047e0dfc142402f80560f84034802f000a0c645ef808501d70844467408580d200ac01783fd136a01142c94069805e02da02cc13504b20bfc034825902f604d4042805905d61cbc26540cf8c7a1c1a04cc3bb0c7a0312034c3b10096111c21e404b874e0ec4198402f87e2393a015c591005e012c1cb802b013203f4075805704161a742c980691172081c6644069883e01a45cd4099805600bc02583970b2203ac067809901c204142c98108813316440758057005e012c0678bb9147e22c45d5879700560e5c08580770c32315c41a84e3067a1c6c00c809882171644075802f019e00ac08285930d2e339a067c0eb00ae00ac017804b072e164408580fd01d604ac02b802b005e012c1cb8591020a164c673810906062e6c5238a3f167e26645d5845d0822105420c80cf02b6044436f8153185205ec65d40cf80ae00bc025839700b62c8c13a8dc11a12028c06741118b26056c36f815302f60cb419783bd035503f601580fd005d042e03b821b0c32164c0848b9b0f26291c51f8c57167e2eac45882730efe2f1427188351cd6095400c8d591a71042636b8d5a81fb0fc43c040e18f2a21aa067c225175203844d28e5c816322e472440699b3a291a015c02f040601a40758057005e012c1cb8591019e1f4c5238a3f167e26645d588b108ba104c20e802b00ee186430282731066355441f402b820a00bc067859100d2012c1cb80eb0fa6291c4cc845d083a1b5c2098a3f116236bc06d8bab14762e9459f8a3d1666015c3cb859319ce0c8407e8cb104e60b64058855f0aba129c083867d0056296c2fe896e820f21dc43a8655186903f607580f3005e033c2c8806900960e5c3e98a471332117420e8413147e22c46d780db175628ec5d28b3f00ae1e5c082859300b601bc0ad810101f220cc6aa8ba912ee269449c8af3092a08c426e826f094e20fa07cc60309b2157c2ad86510d85033e017820f01d604ac082859300d200bc02583970b22339c3e98a471332117420880cf0dbe054c0a8817b065a0cbc65d83bd185206aa067c591005e012c07581050b26339c18187d3148e2cfc1cb812b019e28fc5d5899900d2015c0ad80f9164605ac05188db01c21b5c27085fd0e09033e2c8802f00d2012c1cb87d3148e266422e841101d604142c9805b020e056c36b80b386961b7a058c0b30c921b0a034c3f5005d012e0588069005e012c10582070b263862025c0b100ae01a42c8802f019e082c10387a9083e1e4c35f87d1148e28ec51f899916762eac22e889f113a0e041c580ab0096212417b8b6d09c1033e0588069005e0fcc103805481630804034c02f041e00bc03480eb042e029200acd7700290296463862a80d3164401780eb00aa01a41908ce7042e164a034c591005e03ac02a87d3147e2eac51d8b3b174a291c4cc8b3f147a2ccc626892b07e6015c09581050b2618f46978793020e348c03484e309c22f1425380a5019e02b415c808d0d5202c42e0802b03ad029625383f301c20e041c580a50d5200ac43a88770b7e3742070c27504e6117411183631ad1029625383f30702116407e889d10920382034c591005e01543e98a3d16660fcc2c98d2f1a46015c3c9863d14762e94626892b00d2033c05480a5015a0ae46ca855b0d5202c4148802b15ce16e40eb40e195b635dc07082bc820f015c2c88793005e1f4c51d8ba5148e266451e8c4d00b602ac032815b08ba032c36f80f10822106420a82bd02f635dc60280ac820b085c01740ad81521574052c0ad014a0ae2054c0a9016a0ae2075c213005d037631e88bd1c9101a62c8802f0fa628fc5d58a4713322cfc1f9804b04ea09cc22e82230442089420c841512ee35a44d08e5b09bd012e3c987d1147e2eac51d8b3b147a2ccc1c0838b08b2116c02580b30bba227a025c793009616cc30e8dd113ea227435b88f680970374688402f80ba012c2c8807100d2015c3cb8005005e0e6c30c807718ae2ee45238a3f167e2eac45884e3106a2ba400c80ea80d3012c2c8807101be233c034843f0dae) (ReplayFast.packedGroup 6 0x21241b0839e8427054c0a185a6809b0ae408f81c5009908361f98c8b195a11741108993132a31344a68d99193a31f2104c13509bd01b60fd86d505e61b2c036412989ae04a2102c383101620c46d88833113e22642db865311f6281c36042018dae22e4552894711662c1402985f90b5d046e45c86d703f6046c0bf89411726215c36641fd95a622ac1684123919e2f7a027c1f9009e30ea06ac639024603540fe8b0d103a114c2198b691536229a06ac77101aa0e9440f8c1b19fd07f63a087fd0ff62da467f88ae80cf019c24941f78572229408f419d876606746d641f3967627220f7c4f5023d07b61f982bc83d727f44aa41e78cc22afa0f2cae10926201c7374117828e1adc42381171301071e0e3824902cd078e2da813f11da071c4d285dd09261fa441840418cba19842ba81f5172e0dd402040d7887629e2054c3f3082a106459980a901ae042662680a9057a2fd403a871d1be502a66268aeb17ea0ae40948329015204dc084404f809e2eb20f0ca210b4d077e0a3813083bb0cb41de41db838a001a0dac1d90d2a06d458641d98b0218ec5e741d588162aca0e9c8cf0b022c546d081cf8e161a5455f40139cc2004a03ec07d0025017e02f801283933904009403d807a004a01dc03b002501ce0398012811f023c009407580ea004a053c0a70025071e6218012838b28d400940238046004a0e1c78b002507066c38012837f39fc00941bd899e004a0ddc839002506de47e8012836b2ad400941b1931a004a0d7c8e5002506a63be8012834b0f0c00941a19c4e004a0cfce310025066e6b38012833322b40094197991a004a0c4c7e30025061e3c48012830b3244009418396ba004a0c0ca2d002505e62cb801282e3147c009416f9052004a0b6c6a5002505ae319801282d31e0c00941679802004a0b2c5250025055e291801282ab1a3400941538d16004a0a8c47f0025051e27b8012828b19ec00941438cf2004a069c0d3002503460688012828313fc009413f89f6004a09ec481002504ee27e801282731404009413789f2004a072c0e50025038e0718012826b120c00940e781ce004a099c685002504c62958012825314bc00941218d22004a08fc531002504765808012823707e40fd894102fa2c2208bc6b71ced044e59d83ed11c1044635b855c809732ec02540f3802630fc61887e281bf14cc00940b386860af204cca7d0b5a16ac34a86450e0d0246468863d09a90216009848108fe2f0202bcb15027207e2026c0a9053100ae00984f9108a27c2010c0130c3212045798c0d16f1004e015804d0122001400988cf03fe0ea2009c091000a015c2c880850f2e0134010802b01320e6c00980b307fa1f2c2878a3d148e28fc6268b33167e22c468f8d1d1a4602de030860715ad02ce04880b3000a07fc06f40b3812202da04cc091000a00ac026858d17f10246101804d005602640598adf0c42084c079858d041e377c0b68090813316440888213010a0c8410180988167080c0594111840600ac1098097009a02640598adf04fe083c17540b3809a02cc36b802b0b1a1c14085c20f0c7502ce101810b0166084c04285910d2e0262059c5910222015c0428797083a02cc1f8885e8223042c3c040b38056084c04b8057009a00841bf83990c76080c3a180b2821700ac2c88021009a236c0858699040637ba085c591004200ac10988db009a080c3164085809a00ac04280130406042c042804d089a1b5c09581fb041e0134015863b02fe1412085c201010a01340158213118a0ea2042c08503fe03dc042c04d010a1a742c880710216083c04c830702560134015858d004218ec04a8d910e0a044422381ef02de069a085c591010a084c0384085810a07fc085403993c200e2085c08501ef080c002408581ee021404c820f061103de10080f681ff201c74740f7841a0216015804d0b1a00842c8800511b6021202bc057016e084c02b40f1882a2ea2076c2090416001206fc313013101b614e81c2809b0844017c2170009008607682030426015c078802b005e163c0108591009a086c673832100d901362c8802b005e163c10d804c805f080410980df01fd00860108201005d0086085802b004218e42c6801b15be131407b410b840600ba084c9550531041e18286e708f210d43b840a587f20fa464c4021805e0084105802f805e029407f821301e3083c315802b012a20f401586390e7e02ce015858d03560bac0bd8e1d09a2282a052c21701be0c2404cc02b047901b6015874a805f00bc58a8139005615ec2a68a090ae900be06f8056805700bc00281ff005500e6093815e805f080c015402d876235aa015c02b020a00b418c8045021500b6082802f0056164403682170b2602940858109060e10743ca87d1148e266422e837f0732026401686df028e054c0bd80c5185232ea016c099042e00ac082810b005e164403680a5060e164c084841d0f2a1f44523899908ba0dfc1cc8b1d05d60e3403c8a3f175623e44da805702b600b40808b4303da0b8c172800d0a0a00e46bd4099805604140368217014a042c0178591060e164c084841d0f2a1f44523899908ba0e641bf8b1d071a01e451f8bab11f226d402b809902b61b7c078817b018a1f1c1ea8882813304045a181eb17e20b8c172800d035632641458adb007317f4255803909c1)) (q (ReplayFast.packedGroup 6 0x16c14184e1144626c45de841114ce044c11640a58c3202444d989d714c22a24031808f044e06cc0d286bb01e5002e04880810f42017405f800500421f4451e8c4d15d62ccc08e80a500160edc3db83e10182039c0908c77057a004c43b81a9066600640a8822f09921fda08ec0bf059e03640658289001a0ff4090874b057a239c00988771a3a0d0c07ec22f1ac6124a040c05d017e001409580fd08760364052826711ae288c0af8b53159a020404581b90319029630c809100421e4c3e48a3d147628fc6268aeb16662eac4588063031e023c11381b3014a30fc0a982131ba224f44768ba91b86034c147822f057502961f480a481b309c404b815e814b02945d4805f0426062205ec8451a4102d62498d1918a5028e02d8065035e0ae406f828b0239027e15c811f016a3a32048c091042e0114048c12100420ff407380d904f2028c0a5812d162a05dc05e841d0e6e0b0c048839708ba264c4c88995189a2bac5998b3b17ea347c6cc811f1a46347427a850d16ca15d44e0878d013e0ca2161c02101b2028c0a5820f02ed02f613c824b0f6203d40af8575017a065a0bbcb15025a09e40028245181e05740af8197017a134c2748b968297349c051c279024200841fe80e701b20864096817705861cdc3ca83211706004c0ae815f147a291c1078197012a24ac6268b331332028c09a815117ea348c06d814a85872c6c090802107fa039c6268aeb16660ae408f8d23036e2124452417784320364010812107fa039c00282c30e6e1e543e78013147a28fc6268aeb166601d45fa8d1f1b32047c69188770a1a16fc4e089c713fa0ca40bb88b718a50b0e0968279087608f4702815d02be02e40cb4219840601720fac22f126e255206cc0d9042e0b0a06cc2d1025a2c5413c802101b2094c130815f032e020404b80b9017a31fc0fa8219172d0366090802101ce0b0c16582d5083a2e0c3ca8a3d148e004c6268aeb166626646328d1f03da366408f8d2308ba0cdc06c42d584f20b0c169c09305910b4610182c3800a084405f8005004209e416182d1162a04b40af8197010202e405e8e0503ea2e5c21b84e485a3068c0e1802085970ff4010423584fe05640808289010e08d4143806907c20b2a167c271012e0272123cbf7048e183c6e84105820a2e1201ac1050069004608280108137041404d4009820a0022057c105015d0b260828d9a858f04144e74055820a0152162c10518cd0b0e0828a7a858304144f04269820a09a215fc10506990ade0828e108567041459b42ad820a386a153c1051c1d0a9608288208547041468b42a1820a25e214fc10519a90a6e08282c883d304140f44295820a26d2041c1050105049e0828126852704145c8412d820a04b2092c10502490a260828b4280ff041403f4281820a2c8a13fc105062109f60828302810304140404095820a025204bc105012d09ee0828b4484f304142c44271820a1662135c10504f9099e082859c84cb04142cd414d820a0532130c105176d09760828b9484b7041458e408b820a022a12bc105060d094e082831c82b704140ad415d820a0572128c105062509360828826849704141864249820a0c5a122c105063d08f6082830882570414095423b820a2c620b0c10516d5053e082814e829304140a44119820a04620acc10502b1057e082815e81df0414077409d820a0582010c105013a0154107802084730414045829d0606295a115c1511cf1045e0828095109902760108217020a08ac010820f013a167418b81e8813b0414010809d083a0fd411c812104561e543e98a3d148e28ec599899910ee21d422e8079186e0e5c089858913690276082802107ea08e4090822b0606027410781e90b3a16243c987c9147a28ec5a38aeb16662cec08981171a3a239c6cb8c3f187a304c57389ed048e09445ca80cb03110276082830300420fd411c812104561064024820f08b207a43e98589147e1e4c4588db111e10126082812b06061674164815d013a273c64f8049163108e6082822b004217cc2cc802b136a10743ca839710bd08ce3cc8d8e845b089c61f402b820a0c0c015422b840600860028211004106ce03e8986831f2384302818f0c0d00e62d6816c8043099408280210626001402e8229025e00e40968589162a057c4bc815d139e03a602486431b0a19ac0fa40398c3204843c987c9147a28ec51f8b33175622c4473887710ea365c6918d1d10921d246258ae707121844270818f11c100ae0828599008603a401c89ce8047041406589cf0066060a010c04504ca041402e812f062608a41f583fb005600143ca802300ee1f442a28a3f04822eac4b88933004104be08283130f6e06ca010c0770c320e6c010808f0462315a011c10506260174114802b0f2a0f84002800b025e18643e48a3d147e2bac5998bab1162018c0478023044f0e244b3402387d6394c01180d115b504be0828589191e32cc53d40f5820a04bc2c4815c808704142cc8d2c80570014015821101e900ae082805d07c20c4c21d8471044e0dfc60e83eb07f600141088105087604ac189800511ae010c3c987c9147628fc45882290c322bcc41980ff0eae00ac14387c0845304142cc8b56844f04140958acd06e6096413c89cf1709010e082875500850876082812f0b12323a10cc5f71d21085603e889d113e) (q (ReplayFast.packedGroup 6 0x14422e8b8300fa099c1298747010a0e645418a8104b620dc54a809d01960084005801b07e61cdc4b8893302f20af406f8135045d021661f86810d762a72040c02100160fcc0408085189a2bac599887510ee212404480e7010f01d45fa8ce9010d0226010800b07e602040428b3310ee006c6268d1f00ea2bac138841d01221e841c080db048226444ca8b4d129a37645f982df11ba04044ce808701960abc0ad805b04d9021e06f8add1cf9020613880210016006c20e80910f420fcc04b8081010a31345758b3310ea21dc42288490032032c072815b059e04041298b8d0f9e291c51d88f913322e94043845d055e01f40cf8ba917ca093c389855f0fe61aec6e8401981660062042c0210016006c20e83f3132628f422e8b830e89020604b82710042002c00d841d01221e841f9832500a231345758b3310ee006406582cf02b6094c08087cf171a291c1af8d9c80330af406f871b0b7e006407e40518042002c00d83f3132628f403c802997061d1a012c4db038e09ca00dc01b042e002a00dc091004a00a4133824b00a20a7c04081210036234431e80af0e16196c0b685a919a21734095815f050202e405d819d01120212040c1270545006e00d802500160e5c01482670496014414f80cb004202441f98083010204ac151815f00b60a0464580b90176088c042841108ba264c4ca8aeb16662534458811f1a3a09cc6d881c6810b04ac17c82f30daa0de463440818122008400583f3083e1afc22e8993132226545758b3b1162047c54e8daf1b62059a039c41901e100f63028c0d0c0d00a6012801b0052006c010800b0fa628f45998aeb189a02443c983f301ce048404681a1036e06a400982b9038a21dc09f884902a20a640f587f68053008400587d3147e22c45238999147a2ccc1f983971b62117420c8121187d00960058257004a099c028825b02be080c095402580a2048404887930042002c3e88a3b1676291c4cc8a3d1666006c1f9887510ee212401280cb058a097415686bf08ba227c4158214804b0fcc3e88a3d166621dc5758c4d0352004c0f6804d026a0d0c0fa401b8016006c10d80ed012a04ac012824b04ca057a012c01b0266008401280e70109009657b809704ae024400d86b30266008400583f30f261f441058a3d148a04ac0b78c4d15d62ccc50b81c90e9607b46fa803d18ca0064039401b84e2006c1258051012a18ec14f815f02560934093802500522cf40d385f709e50146107800a8037002c010801b04e20fcc04887930fa228f45238a3b13322cec028863901020214338815317b2029422e889d0702212408440a587e6106420a8108810b02443c9800b00421f4451e8b3315d631341f9887510ee2124033408181ce0082033c0751b2a004c02685bf00cd01ae5fe811880a302443c9800b0042006c3e88a47133228f41f9839708ba039c054401b8016095c013801b15ed011612b812b01b1009e1bf8c4904ae09c431d829f0e1e036200dc0910f26008400587d1148e26641f9845d055a0362005c04502420084048800b004e0144073800500ee1cdc00d8a83150220dc59f8a95177a2fd407d80df023e18145d48151028e169a00dc0210016009c0288091003601ac1fe80e701061cdc5c08757000a348c0db808110ed020e09e822503750206040807d070a2f0c5d484a914a61fdc0a8860f0331020603b87a1000e322c4a5894912a208846268aeb11ea32ac06f860502a202140de8ae713d901ae0c3875280a3048401080270036039c39b805101022a0c5408a7f167e2a54458806a81030084002801b048a235c005805114f210441cd802701220ff428780e715261d5c3d08d2310ee239c68e8c4b0102181c41989e713ca05844d086a903ca30540f980de8103008404887a114c229a452f8c4d15d623e459d811f1866154c3d540278016008400d88d7048a00140d180d700a1006e0058005012200843c987d1147a291c51f8c4d16662cfc47c8bab004e0b2c03a8d1f003601dc30280fb001e020443a821311da2ea42108dd8810301dc30288491ba206c43078bc48037008400580910f261f4451e8c4d004e0b2c68f8075147e22c45238b3f000a09c4040867102a6050c00d839b016d020602e8271001602443c980210fa228f462682cb00ea009c5998aeb10ee020431c87b70e16039c64f80df1b2a16c405a408181221e4c00580210fa228fc45880050736181c5238b3f147a2ccc43a8d97187e211c42480bd000e064445b406b800a002c1cd80610122008408f80df038a051c690800700d6078a013c0910f26002c01087d1147e2eac5238b3f147a2ccc5758005059601740138077001e181404087b7057e039c09081b706fe05ac123827281030014005807701221e4c3e88a3f175618144588619044e23c43bf854500c6357c109402780ba10ec09582cb047a02443c9800b00421f4451e8b3315d60014138804302be032c09081b70582020c06f8877109202e42df818d06b60422005c045017e0014048802100ba02043d0800b04ce235c13080e707fa04845a98af70e8e1cf4564861902f21d5c0528aeb1666348c68e80f302be04041448125004e098c142837f0e92299c5d88bbd030a018c35d818881e7008400583fd000a0204073812101222bdc3a380a51666348c0bc8ac90eae347457386190f42) (ReplayFast.packedGroup 6 0x2c31d8095007a06d45cd8a3d148e31345758999008a00ac07383f1011a01d46ca82b908ba106420a807312ee26944ab81bf027e04dc14c40458012001c5cd8a47133228f45758397083a11740e881cd096a037a01ec203000d002e1078007800a08440038267048a0144004800507360004073800b02ee015c03b803d00b2040409587a1008a2fc44b58c4d16c501161cd80770f42329430c80e7008a326411083f71915011607380450f4201dc030807d13ce05440c0407d828e0442030c9d713ba2bac59f81da80b305740af84d3032d015e13388cf00ae18843688c0e80af099c5868a991bd61c32005c1a3000f0024002839b00a2000402e80710f2a1f2c51f88b10c0e291c59f8061175628f45758c4d01ce2d8c046800b00ee18640478df7000e03ec6bd804700f9002e000805d00e21e543e588cf000a074c138800b02c2316434d8c9e801701440738009000a0e6c51f88b10c0e28f457588351066002c40380df023e16fc38c8166801700240028a3f1162089c1cd88350c0e01440738a3d189a0234000814502aa0d0400583e71b2901460008b11000a0844004800108120944002839b119e37fc23d836b077e0ccc02e807104521e5403b861918ae1f4451f8bab1162138c04780a7106a0544284402f84ce2352004c00115960864000805100ae085c00480010432014402b802f01022e6c51d8b3b148e266451e8c4d083a1e5407383f116c60af422e8337041e024c1bf839f0c7a0bac1b0876b0855015e05f83b716550146004879500ae00bc3e78a3b1676291c4cc8a3d15d6313410c800101ce2d8c028841d041e0fc410b825b057a0ae422e8079066e0dfc64c82eb161a020c08980590d6e279c042c15502a2004a041c25b05d618ec1388d91035a03142e884f30e861342028c0510009015e02b8005042e02060048057000a107410c827f03d2096c017879500022e6c5238a3b11f2266459d8235058e03bc0a4817b01021aa43788c290df2327c44e81ab034e174c42183a703aa3092040c00503f632ec3e3844e80af083c13f8219000210241088122805f0864000805700f600bc000821900ae084403dc27911a9015e02b8005042e0864004879500ae0014040825b025a000458a8279035e012c58681d9179e2a9c3e98647147a291c51d8c4d15d6266459d841d00020fc45b182bd0572117403c8337051a32645d481c114ee202403d404b84b605fc02582ea8103001413f81e9042e09e202bc20f00ad01f609c875e80af08640008051817e03ac5f04047909e0142022c14502aa279a014c4c3058d002600480011595002e5d481e08013002410b800a804f051c0b9400b80120004450400980022b2c01480010016095c02b8b9b147a3134004808100fa0112004c0290002002c02b8b9b148e266451e8c4d0012095c03e845d06fe009c1cc825b010204ac0b7804705790166000889f113a0f2c02c40818002080c005405992ee016449c87110eb60ae415a80e5045d01f6014800107e2002a02cc80b175229dc07f8851027a19340ef40578002002c13c82d280a3326419489e714e205440aa8173026100a6015821d0002002c101820f00370164163825c802b0f941f780fe8017095c4678015020e2c7c373400984ae0004208800b002a0ab420f801b04ae099c066826102be1dbc04587ad055602e4004401b8822000412b8015083e008400d800b173628f46268029008b231c073820f01260af431e83bb01920bac0d681ab043e09dc2d785d302fa2a82014c00104ae104400a84590002095c2088015083e01140058021173628fc4588bab14762e9451e8c4d0f26006c156802905720a1c52b404980e6169a014c2570196034c072816f058a016c30c84e31066018c0b2889300d61572010c25701ea09e402b82c90172022a00dc00104ae104422b8015919e11e46ff83a10ee1002e2088257001610246ff400b8822095c156841f0092087411c8105058e096417d40018016085c09080210016006c20e80910f420fcc01480510002313459980751a3e21d443b8845109200544c88995169a25346ec81b11aee01f43fa8c4704dd0056010800b07e6000459988751092006c6268d1f00a200a40488081083a1e8422e83971c960e2c0d88243095604546ec8b8d12da099c46889db0e161aa42af400180a200a404880810042002c00d841d0f420fcc4a5896b1326275c51e8a891bb211745c183971c960e2c055826711a21c2c35482331a62069400080e501060052028c02901220204010800b003610743d083f3064a0e0406d824101c2264c4c8899504ce31345758b33169a253403a8d1f10ea21dc6ec8bf3108a211c5ac8adb0202293c6f3826f014608942d181130fed00a6048800b0036107401083f300a22ccc04b80891322265c59d8b47010a00a2044c021010201446268aeb00160fcc599887710ea211c04480e5012e212400d8d1f012210743d0845d00fa25dc5ac8115013a0e7c3a381930f9e28fc5d58062813b0244005801b083a1e8401083f313d630fa044c02100160fcc15e83430111025e010800b07e601445998875108e21dc5758c4d01020c9407380898042002c1f9801b1a3e024420e87a1057a06a406f813502a208bc499893911be2374527811513d61fda028c09101020084005801b083a0fcc4c98a3d1512)))) (q (q (ReplayFast.packedGroup 6 0x117443a88e70822210c0118b2d03f62014080812d051220cc012800d0c0603e4068851104e500b6000802c8073000400187cb147a2ccc36b844d025607ec011c00107ea048443a820f10862e4a00dc0010dae09c438581e70e11005e00080090dae005c133870b0e12171457b816d0002171439e85ad0cbe191412d815f15921e8c375882503e1005e004800300360fcc01180138fa628f4523892b189a2ccc4cc807907e6048407381b7002621dc0d08b63057207b400b87ed0caa030c0eb402d8dae09c4085870a804700042268021000e1f4200dc0010006002411482950f9228fc458801b148e266447c8a3d16662bac13c83f5024221dc43a8843007e0e64415825b007210442228235005a008c11f84a913dd00e600086d7007100fe000829504f208a436b845d082200e64a38b2d0e6615dc166401b80020a5413c86d7089a04ac00d81f907321864419880511662cb43da83dd0cda219a012c7c9147e22c46d78bab148e2cfc51e8aeb002606a408f81350072180c0124039978a002a015c7c9148e2cfc51e8aeb002606a408f8135027e08c456d806504e9003e2bb8168801720cc0c1880d031100261018002800f00ec51e40038002001446280030012002c02680d5005601dc0078251000e0912007c001118a011c21c84330ee22a6c23d40098002000c462800500ba04bc36b8027007200bc133827904e201dc003c7cd147a291c0078a3e80070004462805d0dae00bc001802b007a099c002800900ee001c0b0843f073600fc128814f01ce07ec5dc8175148e247c59f8195196203ec0e58ccc807f0004004843f0dae231400284791bfe1dc4200836f013100f6000843f0dae23142fa870b161a17bc2f68102801309c4004402b800202fc1d540098002231400486950d362afc67f870a8007000400388c5000a017436b843f02c2009c13382710f9228f45238a3f167e2eac458808f00c606cc0178039073601dc6d7883315e618143bf80fb18ae201440c8b2d14aa24d442188f713d2000c01582308073000421f86d7118a001405f80c1159a0e845ef83d107a6289c13d402f800210fc11e82bf025630740fd834906de0dea013c001087e1b5c46280050bea1c2c2e2816d0002198432f804f1659002600088c519b5001e00088c50da609e4384870b000e1a5458685ef00ba000421f812d197629f2003c00104f2231436987090e161714002800700721912003c001118a09e4369870b0e12001402e8abf0c4204b4020400180ae085c0308057007a001c0048001118e00bc3c987d1147a291c4958c4d1332009c35486b70d7600fc0248055019e19c41f880e708ba0ae404680130702030c2e081d68093083c02b403f804e1aa40308057000e000411d803f0c7a05fc215403f80da00f401386bb0d6e002402b800100c2001c017879311aa09c43e88a3f17560e5462b80770456088402440278012015c0008061000e00bc01e879311aa09c43e88a3f175628ec59d8ba5148e266459f8a3d15d600fc44f889d00da083c035805f14ea296c0388027064e0162038c5570952205c1c0836708ba09bc13982b1025101ae01e800100c2001c01787930012235413887d114762cec01f889f147e2eac5d284a70bba204c2ab8bc50ace04fc09b8135027a23a201fc00900ae00040308007005e00f43c988d504e21f4451f8bab14762e945238b3f147a2bac626841d083210540368071007e017c1f18c9908b202b403a822104de35a413a855f00ca01aa02fc8d504e227e402f806509562f1426f81510c39017e46a8271118e017c0c48671019e327c2d8805113cd00fe5d584a70abe155c09f803f00d601bc104403f826e129c5d58065178a00fc26f85dd04e604f40ab816513de115404f40718fa228fc5d58a3b174a291c59f839518ae01dc1158273044608941108605038e25dc2ae8557128600fc254825480db015c003820f00a90186101805680b3205c390875080af00141088001000e232402e809b001201c401e8005025e23545cd8271147a291c51f8077001f31345758b3f1756181407d800f0456039c5b1897b00a305140a3811e809b232411e804718e2101c6504047919204346ff403d807a085c01e8007000201ec1038279118e18f454f403d800e000400282110017232413c82a8800f002c10b800680570a440a0875e8017001c000800b04ce00f400ac20f0199002e0048007072e0004015803d0016005402b80e707e21f4c51e8a47147e313457589991162023422e8db100e6104420c841514a625dc4ab8047009a05140aa85a6808f36540958b1504f2354458687050bfa2a9c67786470b7a07da00ac03d00560024003839700021e543e8841d01c228f45238a3b147e0f941f781d1039a2bac59f8b3b116206a46d88015040a01447288cab1406011c08f889d02761b0202bc03d005600240038397008a2e6c51e8a4715d6266402b845d03a207340d4801480af0024003803d008a2e6c5238b3f00160e5c000841100ae08fc139805b05660b1c12f8542802b00240038397173628fc4588db114762cec51e8aeb0f26000422b83ef03a207340e280151066227c418860d0d6e0d0202bc27d02560bcc21e829d00da0a0415b82a680a309cc137806f15f5011613e812b162a09e415080f5053603a4163402b8012001c1cb800104e2) (ReplayFast.packedGroup 5 0x2bbc0b687ed0b5a191c330865f0c8a00e4208845d041a264c4c8899500b601940378c4d16662d3445880351a3e3714419880f0361004e006800300160024007839702420fd43e5820f147a291c5998b3f1332239c43a887708ba0f1c3f6841100260c8403c8977193224e400b802b01c603445ac82311a91005e00086d704f20104140807f0941004e0008aeb024209f401d80e704f207bc201400f87ea094c12b801304fd0036000800d11720004023801d002d003600082710016000c007803f0c76002436b870b0e0a23043e58a4713322cfc51e8b3315d619c404a839707ea347422e887510ee239c20883c70fda00641908079175225dc4d28939008200c4144800d092608c406f813104de034409b8c46806300c40ad4041825a0a4c018c1fb02f60b1a00cc0010ce21f2c51e8b3310ee2bac6268095025609f40d7815b03f2019c05c8403177e066a007c00b04a6070c13f400b8002002c4608019001e22e200cc0010012002c45c88c1000608a41fa812101ce00c400c87cb147a291c6268aeb166626645b1887700f2021a00cc22901ce000c09083f50fa228f46268aeb1666006443b4031800209c436b844d0256010c0fc815f01720b02005c00300160024018801584ce0052018c0010006010400580090dae011c3e88a3f1162291c4cc820f004609e40188397003e104401b83f108b9007e00083970dae2a940118025029a007c0588695161a05fc175805314fa0dc40ee401f800217f4553883310ae007a01bc001072e1f44523899911f22cfc51e8aeb0822111422e8dd9066607440e683e5038a06a465582e505be09cc087829700de39d2012c001004a07ea018c0010016000c00486d7008e0104107802304f21f44523899911f228f4626825b0062039c1f882bd043e012408080690aee104401b82008093000412d86d7008e046c22283b1046d00c6000800300160024020820f04b6008c13c87d1148e266447c8049029208d4208803104010126000825b0dae2a940ac804b02360b1c58685af088a05ec42b83b10816062a023c271039e005a020c00b001200b401fc20f000500b600086d7089a04ac0fd8aa5004b2e4c0bf87b88047000466486950d3633fc6f84017800209c466d400b8002000c00486d7002e008c133870b0e12009401686710b8a17f41cb83f502da16b4330865f0c8a07a40738039082211741068993132a016c0328aeb1162002c134403980022e4c61d402580021b5c1338709089a04ac3d781f902ba057c4a386610172065c1ee8b6110cd008e00080030f9628fc4588397148e26640168daf007228ec5d28b3f147a2ccc36b83f50242)) (q (ReplayFast.packedGroup 4 0xada008c0011172008a007c0f7001b000400181ff0dae083c462802f0f2e09e4005c0270079002600080030f1a09e4152878515fa197431740038002000c0058009001a099c007400d800200240058003002200040068003001600fc02a80090c7a1e1413887cd148e266451e8aeb01ba19c436b80e701be054400a842b0bae05fc009816b0bf600cc39084cc802b000462680e7011a0fc4599803b01b621dc5b189711492314a009c7cd1c460622006c00b0e8e0004004800b00060034008c279001f1e14107863c801b0004004800b000600fc02a83bb0c7a037412d82eb035a19c42e78b0d02c6039c1f885af0c8e1f3c51e892b189a2ccc01d81d716c636645bb81b68017000c0078009002a000400580030022004c190800d0fa228fc4588009001e22e41078023003e00dc13c40138002002c006801100061f4451f88b11756291c59f8009072e003c45c802d04fa186403b8cef014e20cc2a2822b1b822fdc3fc836713c625ba008c00100121b5c005825304fe00343e68a3f1756291c4cc88f9147a2bac626800304ae003c45c83f101ce083c68f807916c6008c5528279029e0094028804b082211145868333016217f40428010801f000400486d70006003400583f50242003c1cb80131182099c124824b0e161c2454280e70b8a) (q (ReplayFast.packedGroup 3 0x2610181a3000f00040068007001e000c3cb827900221e3415284f50012039c0d040098002003400180070f2e09e4008878d001e04b465a800500260fd400440138052045a004c00f0006001c3cb8009001a001413c8295072e1f4c00b8a4708223672003c001001e0034001878d089a08040008013001e1b5c226812b03f2000c3c680150032001c13c82a50cd6031c5df8170800f000400340198002004c007844d0042001e00387d2802b000400786d7089a003409581f900061e3445e863d01ba251c589801b0cc20f7460b886701421a3c13540138002003c36b800d089a04ac0fd81f90006011413e83770502) (ReplayFast.packedGroup 1 0x6085c0004003800a0844000c00100061e3400388c104ce002436b87090e16002c6808df10c7a197c0fe400b800e099c004820f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688759 : (runProg 6 (evenMask 217) (s688759,get4 s688759 0) p688759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  intro h14 h16 h24 h40 h64 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2996 u114 114) u121 121),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z779 14) 16),Z3738,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,Z1530,Z2229⟩,⟨⟨Z173,(R u118 Z3193 118),Z173,Z173⟩,⟨(R u116 Z1034 116),Z3877,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1724,Z2341⟩,⟨⟨Z300,Z3352,Z300,Z300⟩,Z1229,Z1881,Z2478⟩,⟨⟨Z546,Z3577,Z546,Z546⟩,Z1399,Z2061,(R u118 Z2780 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z3769,Z894,Z894⟩,Z1568,Z2254⟩,⟨⟨Z193,Z3237,Z193,Z193⟩,⟨Z1076,Z3907,Z1076,Z1076⟩,(R (R Z1761 u97 97) u114 114),(R Z2377 u78 78)⟩,⟨⟨Z329,Z3441,Z329,Z329⟩,Z1249,Z1924,Z2575⟩,⟨⟨Z601,Z3637,Z601,Z601⟩,Z1425,Z2079,Z2807⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3101,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z941,Z3829,Z941,Z941⟩,Z1593,Z2270⟩,⟨⟨(R u65 Z232 65),Z3298,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1126,Z1797,Z2404⟩,⟨⟨(R u16 Z358 16),Z3501,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u25 Z1296 25),Z1965,(R u116 Z2663 116)⟩,⟨⟨(R (R Z667 u73 73) u78 78),Z3665,(R (R Z667 u73 73) u78 78),(R (R Z667 u73 73) u78 78)⟩,Z1447,(R u41 Z2126 41),Z2834⟩⟩,⟨⟨⟨Z149,Z3147,Z149,Z149⟩,⟨(R Z986 u81 81),Z3859,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1634,(R u105 Z2309 105)⟩,⟨⟨(R u14 Z264 14),Z3319,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1171 u24 24),(R (R Z1843 u40 40) u52 52),Z2426⟩,⟨⟨(R Z405 u80 80),Z3530,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u25 Z1345 25),Z2007,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z761,Z3699,Z761,Z761⟩,Z1500,(R u41 Z2182 41),(R u118 (R u116 Z2879 116) 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z784 16),Z3755,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1541,Z2234⟩,⟨⟨Z178,Z3207,Z178,Z178⟩,⟨Z1044,Z3882,Z1044,Z1044⟩,Z1728,(R u14 Z2345 14)⟩,⟨⟨Z307,Z3385,Z307,Z307⟩,Z1235,(R Z1894 u33 33),(R Z2485 u80 80)⟩,⟨⟨(R Z562 u73 73),Z3608,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1404,Z2065,(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3052,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z3776,Z899,Z899⟩,Z1573,Z2258⟩,⟨⟨(R u1 Z201 1),Z3256,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1093 u81 81),Z3911,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1771,Z2382⟩,⟨⟨Z333,Z3449,Z333,Z333⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1942,(R Z2600 u52 52)⟩,⟨⟨(R Z614 u80 80),Z3645,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1430,(R u105 Z2101 105),Z2818⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3109,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z946,Z3842,Z946,Z946⟩,Z1597,(R u41 Z2277 41)⟩,⟨⟨Z244,Z3303,Z244,Z244⟩,(R u118 Z1141 118),Z1810,Z2411⟩,⟨⟨Z383,Z3508,Z383,Z383⟩,(R u89 Z1315 89),(R u118 Z1970 118),(R u116 Z2673 116)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3671,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,(R u25 Z1464 25),(R u105 Z2147 105),(R (R (R (R Z2861 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨⟨Z154,(R Z3157 u121 121),Z154,Z154⟩,⟨Z997,Z3864,Z997,Z997⟩,Z1643,(R u105 Z2319 105)⟩,⟨⟨Z276,Z3325,Z276,Z276⟩,Z1177,Z1853,Z2434⟩,⟨⟨(R Z483 u9 9),Z3536,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1366,Z2020,(R u113 Z2718 113)⟩,⟨⟨Z766,Z3706,Z766,Z766⟩,Z1509,(R u105 Z2197 105),Z2957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3009,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 (R u14 Z790 14) 16),Z3759,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,Z1553,Z2239⟩,⟨⟨Z182,Z3227,Z182,Z182⟩,⟨Z1052,Z3886,Z1052,Z1052⟩,Z1732,(R u14 Z2349 14)⟩,⟨⟨Z317,Z3395,Z317,Z317⟩,Z1239,Z1900,(R u49 Z2491 49)⟩,⟨⟨Z574,Z3614,Z574,Z574⟩,Z1409,Z2070,Z2794⟩⟩,⟨⟨⟨Z87,(R (R Z3074 u52 52) u64 64),Z87,Z87⟩,⟨(R Z908 u17 17),Z3787,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1582,Z2262⟩,⟨⟨(R u1 Z211 1),Z3261,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1112,Z1775,Z2388⟩,⟨⟨Z340,Z3458,Z340,Z340⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R Z1948 u40 40) u54 54),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨(R u14 Z620 14),Z3652,(R u14 Z620 14),(R u14 Z620 14)⟩,Z1434,Z2117,Z2823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3130 u57 57),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z956,Z3848,Z956,Z956⟩,Z1605,(R u41 Z2287 41)⟩,⟨⟨(R u14 Z256 14),Z3307,(R u14 Z256 14),(R u14 Z256 14)⟩,Z1160,(R Z1817 u97 97),Z2415⟩,⟨⟨Z391,Z3514,Z391,Z391⟩,(R u89 Z1320 89),Z1990,(R u116 (R Z2677 u114 114) 116)⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z3677,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,(R u89 Z1479 89),(R u105 Z2152 105),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨Z158,(R (R Z3180 u54 54) u64 64),Z158,Z158⟩,⟨(R (R Z1012 u24 24) u52 52),Z3869,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R Z1653 u80 80),Z2329⟩,⟨⟨Z286,Z3331,Z286,Z286⟩,Z1192,(R u116 Z1863 116),Z2463⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3553,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,(R u89 Z1371 89),Z2025,(R u118 Z2763 118)⟩,⟨⟨Z770,Z3722,Z770,Z770⟩,(R u14 Z1514 14),(R u105 Z2207 105),Z2961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3025 u57 57),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z795 16),Z3763,(R u16 Z795 16),(R u16 Z795 16)⟩,Z1560,Z2243⟩,⟨⟨Z187,(R Z3233 u64 64),Z187,Z187⟩,⟨(R Z1068 u17 17),Z3901,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1751,Z2366⟩,⟨⟨Z321,Z3417,Z321,Z321⟩,Z1244,Z1911,(R u49 Z2530 49)⟩,⟨⟨Z594,Z3619,Z594,Z594⟩,Z1413,Z2074,Z2802⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u116 Z3087 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z3823,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1586,Z2266⟩,⟨⟨(R u65 Z225 65),Z3293,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1119 u24 24) u54 54),(R Z1787 u33 33),Z2398⟩,⟨⟨Z346,Z3493,Z346,Z346⟩,(R u25 Z1291 25),(R u118 Z1958 118),(R u116 Z2659 116)⟩,⟨⟨Z658,Z3658,Z658,Z658⟩,Z1439,(R u41 Z2121 41),Z2830⟩⟩,⟨⟨⟨Z139,Z3135,Z139,Z139⟩,⟨Z968,Z3854,Z968,Z968⟩,(R u16 Z1612 16),Z2300⟩,⟨⟨Z260,Z3311,Z260,Z260⟩,Z1165,Z1827,Z2422⟩,⟨⟨(R Z400 u80 80),Z3524,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1340,(R Z1999 u40 40),(R u49 Z2698 49)⟩,⟨⟨Z724,Z3684,Z724,Z724⟩,(R u89 Z1490 89),(R u41 Z2171 41),Z2875⟩⟩,⟨⟨⟨Z162,(R u118 Z3189 118),Z162,Z162⟩,⟨Z1023,Z3873,Z1023,Z1023⟩,(R Z1657 u80 80),Z2337⟩,⟨⟨(R Z295 u78 78),Z3339,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1198,Z1874,Z2469⟩,⟨⟨(R Z533 u9 9),Z3560,(R Z533 u9 9),(R Z533 u9 9)⟩,(R u89 Z1381 89),Z2029,(R u118 Z2770 118)⟩,⟨⟨(R Z774 u80 80),Z3730,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1518,(R u105 Z2212 105),(R Z2971 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z2997 u114 114) u121 121),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u16 (R u14 Z780 14) 16),Z3739,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,Z1535,Z2231⟩,⟨⟨Z174,(R u118 Z3199 118),Z174,Z174⟩,⟨(R u116 Z1035 116),Z3879,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1725,(R u14 Z2342 14)⟩,⟨⟨Z303,Z3355,Z303,Z303⟩,Z1230,Z1885,Z2482⟩,⟨⟨Z547,Z3581,Z547,Z547⟩,Z1401,Z2062,(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z3771,Z895,Z895⟩,Z1569,Z2255⟩,⟨⟨Z194,Z3245,Z194,Z194⟩,⟨Z1082,Z3908,Z1082,Z1082⟩,(R (R Z1762 u97 97) u114 114),(R Z2379 u78 78)⟩,⟨⟨Z330,Z3445,Z330,Z330⟩,Z1250,Z1929,(R u49 Z2586 49)⟩,⟨⟨Z611,Z3639,Z611,Z611⟩,Z1426,(R u41 Z2085 41),Z2815⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3105,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z942,Z3830,Z942,Z942⟩,Z1594,Z2272⟩,⟨⟨(R u65 Z233 65),Z3299,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u118 Z1131 118),Z1798,Z2405⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3503,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u25 Z1297 25),(R u118 Z1966 118),(R u116 Z2664 116)⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3666,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,(R u25 Z1448 25),Z2143,Z2835⟩⟩,⟨⟨⟨Z150,(R Z3152 u121 121),Z150,Z150⟩,⟨(R Z988 u81 81),Z3860,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1636,(R u105 Z2313 105)⟩,⟨⟨(R u14 Z265 14),Z3321,(R u14 Z265 14),(R u14 Z265 14)⟩,(R Z1172 u24 24),(R (R Z1844 u40 40) u52 52),Z2427⟩,⟨⟨Z459,Z3531,Z459,Z459⟩,(R u25 Z1352 25),Z2011,(R u118 (R u113 Z2712 113) 118)⟩,⟨⟨Z762,Z3701,Z762,Z762⟩,Z1502,(R u41 Z2183 41),(R u118 Z2880 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3006,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u16 Z787 16),Z3756,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1544,Z2235⟩,⟨⟨Z179,Z3211,Z179,Z179⟩,⟨Z1045,Z3883,Z1045,Z1045⟩,Z1729,Z2346⟩,⟨⟨Z310,Z3392,Z310,Z310⟩,Z1236,(R Z1896 u33 33),(R Z2486 u80 80)⟩,⟨⟨(R Z564 u73 73),Z3609,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1405,Z2066,(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,Z3778,Z901,Z901⟩,Z1574,Z2259⟩,⟨⟨(R u1 Z205 1),Z3258,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1095,Z3914,Z1095,Z1095⟩,Z1772,Z2384⟩,⟨⟨Z334,Z3452,Z334,Z334⟩,(R u89 Z1272 89),(R (R Z1945 u40 40) u54 54),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R Z616 u80 80),Z3647,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1431,(R u105 Z2102 105),Z2819⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3113,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,Z3843,Z953,Z953⟩,Z1598,(R u41 Z2281 41)⟩,⟨⟨Z247,Z3304,Z247,Z247⟩,Z1142,(R Z1812 u97 97),Z2412⟩,⟨⟨Z385,Z3509,Z385,Z385⟩,(R u89 Z1316 89),Z1972,(R u116 Z2674 116)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3672,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,(R u25 Z1465 25),(R u105 Z2148 105),(R (R (R (R Z2862 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨⟨Z155,Z3158,Z155,Z155⟩,⟨Z1003,Z3865,Z1003,Z1003⟩,Z1645,(R u105 Z2320 105)⟩,⟨⟨Z277,Z3326,Z277,Z277⟩,Z1183,(R u116 Z1854 116),Z2435⟩,⟨⟨Z499,Z3538,Z499,Z499⟩,(R u89 Z1368 89),Z2021,(R u113 Z2720 113)⟩,⟨⟨Z767,Z3708,Z767,Z767⟩,(R u14 Z1510 14),(R u105 Z2198 105),Z2958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 (R u14 Z791 14) 16),Z3760,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,Z1555,Z2240⟩,⟨⟨Z184,Z3230,Z184,Z184⟩,⟨Z1057,Z3893,Z1057,Z1057⟩,(R Z1736 u33 33),Z2357⟩,⟨⟨Z318,Z3397,Z318,Z318⟩,Z1241,Z1901,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R u16 Z584 16),Z3615,(R u16 Z584 16),(R u16 Z584 16)⟩,Z1410,Z2071,Z2795⟩⟩,⟨⟨⟨Z88,(R (R Z3077 u52 52) u64 64),Z88,Z88⟩,⟨Z920,Z3791,Z920,Z920⟩,Z1583,Z2263⟩,⟨⟨(R u1 Z212 1),Z3262,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1116 u24 24),Z1782,Z2390⟩,⟨⟨Z341,Z3488,Z341,Z341⟩,Z1288,(R (R Z1950 u40 40) u54 54),(R u113 Z2612 113)⟩,⟨⟨(R u14 Z621 14),Z3653,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1436,(R u41 Z2118 41),Z2827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3131 u57 57),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u17 17),Z3849,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1606,(R u41 Z2288 41)⟩,⟨⟨Z257,Z3308,Z257,Z257⟩,Z1162,Z1818,Z2416⟩,⟨⟨Z392,Z3515,Z392,Z392⟩,(R u89 Z1321 89),Z1992,(R u116 (R Z2678 u114 114) 116)⟩,⟨⟨(R u14 Z688 14),Z3679,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u89 Z1480 89),(R u105 Z2153 105),(R (R (R (R (R Z2866 u24 24) u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨⟨Z159,(R Z3181 u64 64),Z159,Z159⟩,⟨(R (R Z1014 u24 24) u52 52),Z3870,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1654,Z2331⟩,⟨⟨Z289,Z3335,Z289,Z289⟩,Z1195,Z1866,Z2464⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3555,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,(R u89 Z1378 89),Z2026,(R u118 Z2764 118)⟩,⟨⟨(R Z771 u80 80),Z3725,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1515,(R u105 Z2208 105),Z2963⟩⟩⟩,⟨⟨⟨⟨Z61,Z3030,Z61,Z61⟩,⟨(R u16 Z796 16),Z3764,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1561,Z2245⟩,⟨⟨Z190,(R Z3234 u64 64),Z190,Z190⟩,⟨Z1070,Z3902,Z1070,Z1070⟩,Z1753,Z2367⟩,⟨⟨Z322,Z3418,Z322,Z322⟩,Z1245,Z1912,(R u49 Z2531 49)⟩,⟨⟨Z595,Z3620,Z595,Z595⟩,Z1414,Z2075,Z2803⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u116 Z3095 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z3826,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1587,Z2267⟩,⟨⟨(R u65 Z226 65),Z3294,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1120 u54 54),(R Z1789 u33 33),Z2399⟩,⟨⟨Z349,Z3495,Z349,Z349⟩,(R u25 Z1292 25),Z1959,(R u116 Z2660 116)⟩,⟨⟨Z659,Z3660,Z659,Z659⟩,Z1440,(R u41 Z2122 41),Z2831⟩⟩,⟨⟨⟨Z141,Z3140,Z141,Z141⟩,⟨Z969,Z3856,Z969,Z969⟩,(R u16 Z1618 16),(R u105 Z2303 105)⟩,⟨⟨(R u14 Z261 14),Z3312,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1167,Z1833,Z2423⟩,⟨⟨(R Z401 u80 80),Z3525,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1341,(R Z2000 u40 40),(R u49 Z2699 49)⟩,⟨⟨Z738,Z3686,Z738,Z738⟩,(R u89 Z1491 89),(R u41 Z2172 41),Z2876⟩⟩,⟨⟨⟨Z163,Z3190,Z163,Z163⟩,⟨(R u116 Z1024 116),Z3874,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z1658 u80 80),(R u14 Z2338 14)⟩,⟨⟨(R Z297 u78 78),Z3340,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1199,Z1875,Z2472⟩,⟨⟨Z543,Z3561,Z543,Z543⟩,(R u89 Z1382 89),Z2057,(R u118 Z2774 118)⟩,⟨⟨(R Z775 u80 80),Z3732,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u14 Z1519 14),Z2221,Z2984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z2999,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R u14 Z781 14) 16),Z3752,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,Z1537,Z2232⟩,⟨⟨Z175,(R u118 Z3202 118),Z175,Z175⟩,⟨Z1036,Z3880,Z1036,Z1036⟩,Z1726,Z2343⟩,⟨⟨Z304,Z3357,Z304,Z304⟩,Z1232,Z1887,(R Z2483 u80 80)⟩,⟨⟨Z548,Z3582,Z548,Z548⟩,Z1402,Z2063,(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3049 u121 121),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z896,Z3773,Z896,Z896⟩,Z1571,Z2256⟩,⟨⟨(R u1 Z195 1),Z3252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1084,Z3909,Z1084,Z1084⟩,Z1765,(R Z2380 u78 78)⟩,⟨⟨Z331,Z3446,Z331,Z331⟩,(R u25 Z1256 25),Z1931,(R u49 Z2590 49)⟩,⟨⟨(R Z612 u80 80),Z3641,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1427,(R u41 Z2090 41),Z2816⟩⟩,⟨⟨⟨Z113,Z3107,Z113,Z113⟩,⟨Z943,Z3831,Z943,Z943⟩,Z1595,Z2273⟩,⟨⟨(R u65 Z237 65),Z3300,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u118 Z1136 118),Z1800,Z2408⟩,⟨⟨Z380,Z3505,Z380,Z380⟩,(R u25 Z1298 25),Z1968,(R u116 Z2671 116)⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z3668,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,(R u25 Z1458 25),(R u105 Z2144 105),Z2836⟩⟩,⟨⟨⟨Z151,(R Z3153 u121 121),Z151,Z151⟩,⟨Z989,Z3861,Z989,Z989⟩,Z1637,(R u105 Z2314 105)⟩,⟨⟨Z266,Z3323,Z266,Z266⟩,(R Z1173 u24 24),(R u116 Z1850 116),Z2428⟩,⟨⟨(R u14 Z477 14),Z3533,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u25 Z1354 25),Z2013,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨Z763,Z3703,Z763,Z763⟩,(R u14 Z1503 14),(R u41 Z2184 41),(R u118 Z2882 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3007,Z35,Z35⟩,⟨(R u16 (R u14 Z788 14) 16),Z3757,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,(R Z1549 u78 78),Z2237⟩,⟨⟨Z180,Z3223,Z180,Z180⟩,⟨Z1046,Z3884,Z1046,Z1046⟩,Z1730,(R u14 Z2347 14)⟩,⟨⟨Z314,Z3393,Z314,Z314⟩,Z1237,(R Z1897 u33 33),(R Z2487 u80 80)⟩,⟨⟨Z565,Z3611,Z565,Z565⟩,Z1407,Z2067,Z2787⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z902,Z3780,Z902,Z902⟩,Z1576,Z2260⟩,⟨⟨(R u1 Z206 1),Z3259,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,Z3915,Z1100,Z1100⟩,Z1773,Z2385⟩,⟨⟨Z335,Z3455,Z335,Z335⟩,(R u89 Z1273 89),(R Z1946 u40 40),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R Z617 u80 80),Z3649,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1432,(R u105 Z2106 105),Z2820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,Z3845,Z954,Z954⟩,Z1599,(R u41 Z2282 41)⟩,⟨⟨(R u14 Z249 14),Z3305,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1148,(R Z1814 u97 97),Z2413⟩,⟨⟨Z386,Z3510,Z386,Z386⟩,(R u89 Z1318 89),Z1977,(R u116 (R Z2675 u114 114) 116)⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3674,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,(R u89 Z1474 89),(R u105 Z2149 105),(R (R (R (R Z2863 u24 24) u40 40) u52 52) u54 54)⟩⟩,⟨⟨⟨Z156,Z3164,Z156,Z156⟩,⟨(R Z1010 u24 24),Z3866,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1647,(R u105 Z2321 105)⟩,⟨⟨Z283,Z3327,Z283,Z283⟩,Z1184,Z1857,(R u16 Z2442 16)⟩,⟨⟨Z500,Z3542,Z500,Z500⟩,(R u89 Z1369 89),Z2022,(R u113 Z2725 113)⟩,⟨⟨Z768,Z3716,Z768,Z768⟩,Z1511,(R u105 Z2199 105),Z2959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3017,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 (R u14 Z792 14) 16),Z3761,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,Z1557,Z2241⟩,⟨⟨Z185,Z3231,Z185,Z185⟩,⟨Z1058,Z3896,Z1058,Z1058⟩,(R Z1737 u33 33),Z2358⟩,⟨⟨Z319,Z3399,Z319,Z319⟩,Z1242,Z1905,(R u113 Z2511 113)⟩,⟨⟨Z589,Z3616,Z589,Z589⟩,Z1411,Z2072,Z2796⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3078 u52 52) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z921,Z3801,Z921,Z921⟩,Z1584,Z2264⟩,⟨⟨(R u1 Z213 1),Z3263,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1117 u24 24) u54 54),Z1784,Z2392⟩,⟨⟨Z343,Z3489,Z343,Z343⟩,(R u25 Z1289 25),Z1951,(R u113 Z2613 113)⟩,⟨⟨(R u14 Z622 14),Z3654,(R u14 Z622 14),(R u14 Z622 14)⟩,Z1437,(R u41 Z2119 41),Z2828⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3133,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z962 u17 17),Z3852,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1607,(R u41 Z2293 41)⟩,⟨⟨(R u14 Z258 14),Z3309,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1163,Z1820,Z2417⟩,⟨⟨Z395,Z3521,Z395,Z395⟩,(R u89 Z1322 89),Z1995,(R u116 (R Z2680 u114 114) 116)⟩,⟨⟨(R u14 Z690 14),Z3680,(R u14 Z690 14),(R u14 Z690 14)⟩,(R u89 Z1485 89),Z2169,(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨⟨Z160,(R (R Z3182 u54 54) u64 64),Z160,Z160⟩,⟨(R (R Z1015 u24 24) u52 52),Z3871,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1655 u80 80),Z2332⟩,⟨⟨Z292,Z3337,Z292,Z292⟩,Z1196,Z1871,Z2466⟩,⟨⟨Z512,Z3557,Z512,Z512⟩,(R u89 Z1379 89),Z2027,(R u118 Z2768 118)⟩,⟨⟨(R Z772 u80 80),Z3726,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u14 Z1516 14),(R u105 Z2209 105),Z2964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 Z797 16),Z3765,(R u16 Z797 16),(R u16 Z797 16)⟩,Z1562,Z2246⟩,⟨⟨Z191,(R Z3235 u64 64),Z191,Z191⟩,⟨Z1071,Z3903,Z1071,Z1071⟩,Z1756,Z2369⟩,⟨⟨Z326,Z3428,Z326,Z326⟩,Z1246,Z1913,(R u49 Z2532 49)⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,Z1417,Z2076,Z2804⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u116 Z3096 116),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z3827,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1588,Z2268⟩,⟨⟨(R u65 Z227 65),Z3296,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1121 u24 24) u54 54),(R Z1791 u33 33),Z2401⟩,⟨⟨Z352,Z3496,Z352,Z352⟩,(R u25 Z1293 25),(R u118 Z1960 118),(R u116 Z2661 116)⟩,⟨⟨Z660,Z3661,Z660,Z660⟩,Z1442,(R u41 Z2123 41),Z2832⟩⟩,⟨⟨⟨Z147,Z3141,Z147,Z147⟩,⟨Z980,Z3857,Z980,Z980⟩,(R (R Z1628 u24 24) u64 64),(R u105 Z2307 105)⟩,⟨⟨(R u14 Z262 14),Z3317,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1169 u24 24),(R (R Z1839 u40 40) u52 52),Z2424⟩,⟨⟨(R Z403 u80 80),Z3527,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u25 Z1342 25),(R Z2001 u40 40),(R u49 Z2700 49)⟩,⟨⟨Z741,Z3688,Z741,Z741⟩,(R u89 Z1492 89),(R u41 Z2173 41),(R u118 (R u116 Z2877 116) 118)⟩⟩,⟨⟨⟨Z165,Z3191,Z165,Z165⟩,⟨(R u116 Z1025 116),Z3875,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1712,(R u14 Z2339 14)⟩,⟨⟨(R Z298 u78 78),Z3341,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1200,Z1879,Z2473⟩,⟨⟨Z544,Z3570,Z544,Z544⟩,(R u89 Z1383 89),Z2058,(R u118 Z2775 118)⟩,⟨⟨Z776,Z3733,Z776,Z776⟩,(R u14 Z1520 14),Z2223,Z2985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3004,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z783 16),Z3753,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1539,Z2233⟩,⟨⟨Z176,(R u118 Z3204 118),Z176,Z176⟩,⟨Z1042,Z3881,Z1042,Z1042⟩,Z1727,(R u14 Z2344 14)⟩,⟨⟨Z306,Z3384,Z306,Z306⟩,Z1233,(R Z1893 u33 33),(R Z2484 u80 80)⟩,⟨⟨Z556,Z3586,Z556,Z556⟩,Z1403,Z2064,(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3051 u121 121),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z3774,Z897,Z897⟩,Z1572,Z2257⟩,⟨⟨(R u1 Z200 1),Z3253,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1090 u81 81),Z3910,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1770,(R Z2381 u78 78)⟩,⟨⟨Z332,Z3447,Z332,Z332⟩,(R u25 Z1261 25),Z1933,(R u49 Z2591 49)⟩,⟨⟨(R Z613 u80 80),Z3644,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1428,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3108,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z945,Z3832,Z945,Z945⟩,Z1596,Z2276⟩,⟨⟨(R u65 Z238 65),Z3302,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u118 Z1140 118),Z1808,Z2410⟩,⟨⟨Z382,Z3506,Z382,Z382⟩,Z1314,(R u118 Z1969 118),(R u116 Z2672 116)⟩,⟨⟨(R u14 Z679 14),Z3670,(R u14 Z679 14),(R u14 Z679 14)⟩,(R u25 Z1460 25),(R u105 Z2145 105),Z2840⟩⟩,⟨⟨⟨Z153,(R Z3156 u121 121),Z153,Z153⟩,⟨Z992,Z3862,Z992,Z992⟩,Z1641,(R u105 Z2315 105)⟩,⟨⟨(R u14 Z267 14),Z3324,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1174,(R u116 Z1852 116),Z2429⟩,⟨⟨Z479,Z3534,Z479,Z479⟩,(R u25 Z1356 25),Z2016,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z765,Z3704,Z765,Z765⟩,(R u14 Z1508 14),Z2195,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 (R u14 Z789 14) 16),Z3758,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,(R Z1551 u78 78),Z2238⟩,⟨⟨Z181,Z3224,Z181,Z181⟩,⟨Z1050,Z3885,Z1050,Z1050⟩,Z1731,(R u14 Z2348 14)⟩,⟨⟨Z316,Z3394,Z316,Z316⟩,Z1238,Z1899,(R u49 Z2490 49)⟩,⟨⟨Z573,Z3613,Z573,Z573⟩,Z1408,Z2069,Z2791⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3073 u52 52) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z907 u17 17),Z3784,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1581,Z2261⟩,⟨⟨(R u1 Z207 1),Z3260,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,Z3916,Z1101,Z1101⟩,Z1774,Z2387⟩,⟨⟨Z336,Z3456,Z336,Z336⟩,(R u89 Z1277 89),(R (R Z1947 u40 40) u54 54),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,Z1433,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2822⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3119,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z955,Z3847,Z955,Z955⟩,Z1601,(R u41 Z2283 41)⟩,⟨⟨(R u14 Z255 14),Z3306,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1159,(R Z1815 u97 97),Z2414⟩,⟨⟨Z389,Z3512,Z389,Z389⟩,(R u89 Z1319 89),Z1988,(R u116 (R Z2676 u114 114) 116)⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z3675,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,(R u89 Z1478 89),(R u105 Z2150 105),(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64)⟩⟩,⟨⟨⟨Z157,(R (R Z3179 u54 54) u64 64),Z157,Z157⟩,⟨(R (R Z1011 u24 24) u52 52),Z3868,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1650,Z2326⟩,⟨⟨Z285,Z3328,Z285,Z285⟩,Z1191,(R u116 Z1861 116),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z501,Z3543,Z501,Z501⟩,(R u89 Z1370 89),Z2024,(R u118 Z2762 118)⟩,⟨⟨Z769,Z3719,Z769,Z769⟩,(R u14 Z1512 14),(R u105 Z2200 105),Z2960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3023 u57 57),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 (R u14 Z793 14) 16),Z3762,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,Z1558,Z2242⟩,⟨⟨Z186,(R Z3232 u64 64),Z186,Z186⟩,⟨(R Z1067 u17 17),Z3898,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1749,Z2363⟩,⟨⟨Z320,Z3412,Z320,Z320⟩,Z1243,Z1906,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨⟨Z593,Z3617,Z593,Z593⟩,Z1412,Z2073,Z2797⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u116 Z3086 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z923,Z3803,Z923,Z923⟩,Z1585,Z2265⟩,⟨⟨(R u65 Z221 65),Z3291,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1118 u24 24) u54 54),Z1785,Z2396⟩,⟨⟨Z344,Z3491,Z344,Z344⟩,(R u25 Z1290 25),Z1954,(R u113 Z2614 113)⟩,⟨⟨(R Z644 u9 9),Z3656,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1438,(R u41 Z2120 41),Z2829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,Z3853,Z967,Z967⟩,(R u16 Z1609 16),(R u41 Z2295 41)⟩,⟨⟨Z259,Z3310,Z259,Z259⟩,Z1164,Z1822,Z2418⟩,⟨⟨Z398,Z3522,Z398,Z398⟩,(R u89 Z1324 89),(R Z1998 u40 40),Z2681⟩,⟨⟨(R u14 Z696 14),Z3682,(R u14 Z696 14),(R u14 Z696 14)⟩,(R u89 Z1486 89),Z2170,Z2874⟩⟩,⟨⟨⟨Z161,(R (R Z3184 u54 54) u64 64),Z161,Z161⟩,⟨Z1020,Z3872,Z1020,Z1020⟩,(R Z1656 u80 80),(R u14 Z2333 14)⟩,⟨⟨(R Z294 u78 78),Z3338,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1197,Z1873,Z2467⟩,⟨⟨Z520,Z3559,Z520,Z520⟩,(R u89 Z1380 89),Z2028,(R u118 Z2769 118)⟩,⟨⟨(R Z773 u80 80),Z3729,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u14 Z1517 14),(R u105 Z2211 105),(R Z2970 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z3767,Z883,Z883⟩,Z1563,Z2247⟩,⟨⟨Z192,(R Z3236 u64 64),Z192,Z192⟩,⟨Z1072,Z3904,Z1072,Z1072⟩,(R (R Z1759 u97 97) u114 114),Z2372⟩,⟨⟨Z328,Z3439,Z328,Z328⟩,Z1247,(R Z1922 u97 97),(R (R Z2548 u52 52) u54 54)⟩,⟨⟨Z600,Z3635,Z600,Z600⟩,Z1418,Z2077,Z2805⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u116 Z3098 116),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z3828,Z936,Z936⟩,Z1589,Z2269⟩,⟨⟨(R u65 Z231 65),Z3297,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u118 Z1125 118),Z1796,Z2402⟩,⟨⟨Z353,Z3500,Z353,Z353⟩,(R u25 Z1295 25),(R u118 Z1964 118),(R u116 Z2662 116)⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3663,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,Z1444,(R u41 Z2125 41),Z2833⟩⟩,⟨⟨⟨Z148,Z3145,Z148,Z148⟩,⟨Z981,Z3858,Z981,Z981⟩,Z1633,(R u105 Z2308 105)⟩,⟨⟨Z263,Z3318,Z263,Z263⟩,(R Z1170 u24 24),(R (R Z1841 u40 40) u52 52),Z2425⟩,⟨⟨(R Z404 u80 80),Z3528,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u25 Z1343 25),(R Z2002 u40 40),(R Z2705 u54 54)⟩,⟨⟨Z743,Z3697,Z743,Z743⟩,Z1497,(R u41 Z2181 41),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨⟨Z172,(R u118 Z3192 118),Z172,Z172⟩,⟨(R u116 Z1033 116),Z3876,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1723,Z2340⟩,⟨⟨(R Z299 u78 78),Z3351,(R Z299 u78 78),(R Z299 u78 78)⟩,Z1228,Z1880,Z2475⟩,⟨⟨Z545,Z3575,Z545,Z545⟩,Z1394,Z2060,(R u118 Z2776 118)⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z3735,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,Z1528,Z2228,Z2991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688759 ok688759)
