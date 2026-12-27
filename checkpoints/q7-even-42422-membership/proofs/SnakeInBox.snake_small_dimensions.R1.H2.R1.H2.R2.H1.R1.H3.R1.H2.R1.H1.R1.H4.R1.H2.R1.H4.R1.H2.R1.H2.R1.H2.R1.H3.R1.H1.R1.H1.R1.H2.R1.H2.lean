import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s688615 : Store4 := (node (node (node (node (node (node (lf 141837671120900) (lf 140204578791611) (lf 141837671120900) (lf 141837671120900)) (node (lf 127005338443943) (lf 3211639) (lf 127005338443943) (lf 127005338443943)) (lf 4362592313) (lf 16980353237)) (node (node (lf 900812294115631236) (lf 70926621089857) (lf 900812294115631236) (lf 900812294115631236)) (lf 34637770711055) (lf 58829174317131) (lf 7852564549)) (node (node (lf 113809185431691) (lf 3227941) (lf 113809185431691) (lf 113809185431691)) (lf 3825655847) (lf 123709085573325) (lf 68727060930637)) (node (node (lf 12684845205) (lf 3293515) (lf 12684845205) (lf 12684845205)) (lf 35738222026797) (lf 53332287348809) (lf 68727329300565))) (node (node (node (lf 13221601413) (lf 1153060609606975708) (lf 13221601413) (lf 13221601413)) (node (lf 12416524455) (lf 3375485) (lf 12416524455) (lf 12416524455)) (lf 1613893) (lf 69825364353055)) (node (node (lf 13624369291) (lf 141304224686273) (lf 13624369291) (lf 13624369291)) (lf 97318524526737) (lf 129206509461643) (lf 2023655)) (node (node (lf 1224988445433233416) (lf 3375405) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 16577388695) (lf 132506252353681) (lf 69826438324303)) (node (node (lf 122606218076303) (lf 3277139) (lf 122606218076303) (lf 122606218076303)) (lf 12953559221) (lf 136904298930391) (lf 69827109511255))) (node (node (node (lf 10134610055) (lf 115457138711704186634747966) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380318601226) (lf 1179664) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1026937276964839556) (lf 122609976598687)) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (lf 132504104607889) (lf 936861435992506508) (lf 15369576617)) (node (node (lf 46732801122309) (lf 3522869) (lf 46732801122309) (lf 46732801122309)) (lf 8120705081) (lf 7852433477) (lf 132507191861423)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 104576584825608357357895706) (lf 13872528070710259515480))) (node (node (node (lf 4899020805) (lf 70927023841401) (lf 4899020805) (lf 4899020805)) (lf 11068532857727317475340) (lf 48933166964745) (lf 141302345474265)) (node (node (lf 17043571204103) (lf 3457297) (lf 17043571204103) (lf 17043571204103)) (lf 7852236853) (lf 131406606508239) (lf 109412288176133265261412394)) (node (node (lf 5973155863) (lf 3260741) (lf 5973155863) (lf 5973155863)) (lf 8254890043) (lf 6376054855) (lf 202317723713644)) (node (node (lf 125905692565637) (lf 3457387) (lf 125905692565637) (lf 125905692565637)) (lf 140200686117047) (lf 68725987057749) (lf 69827377979499)))) (node (node (node (node (lf 9262121092) (lf 68727732084829) (lf 9262121092) (lf 9262121092)) (node (lf 1035927981128999046) (lf 3342711) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 141300197744829) (lf 53332690034767)) (node (node (lf 5033271307) (lf 141304359002361) (lf 5033271307) (lf 5033271307)) (lf 11142328850567594819598) (lf 58829040082955) (lf 2007269)) (node (node (lf 96217938927759) (lf 3162407) (lf 96217938927759) (lf 96217938927759)) (lf 3691307031) (lf 114912858284177) (lf 68726792429613)) (node (node (lf 14832607373) (lf 3440973) (lf 14832607373) (lf 14832607373)) (lf 68723839311925) (lf 8120901719) (lf 139104933028069))) (node (node (node (lf 7231862348606289805445) (lf 1139548161054572732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416524425) (lf 3473789) (lf 12416524425) (lf 12416524425)) (lf 55530236715013) (lf 140202833862875)) (node (node (lf 24740152582155) (lf 141303956119745) (lf 24740152582155) (lf 24740152582155)) (lf 106114751783057) (lf 51132458688581) (lf 16577781927)) (node (node (lf 114908697059465) (lf 3506477) (lf 114908697059465) (lf 114908697059465)) (lf 4362543159) (lf 745557) (lf 69826438291503)) (node (node (lf 855771350710796430) (lf 3490135) (lf 855771350710796430) (lf 855771350710796430)) (lf 16980123837) (lf 136903762026697) (lf 13798705064517816729654))) (node (node (node (lf 13355901063) (lf 115457101795695841518534718) (lf 13355901063) (lf 13355901063)) (node (lf 129204227498123) (lf 1425454) (lf 129204227498123) (lf 129204227498123)) (lf 43435608825863) (lf 9371950412022486253726)) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (lf 483381) (lf 1695823) (lf 16711753897)) (node (node (lf 14295670933) (lf 3244349) (lf 14295670933) (lf 14295670933)) (lf 136901614297257) (lf 16443449557) (lf 140203773452495)) (node (node (lf 29139809902597) (lf 3228003) (lf 29139809902597) (lf 29139809902597)) (lf 69823216705567) (lf 14832853147) (lf 13872528070710259286072))) (node (node (node (lf 4899282953) (lf 70927023808625) (lf 4899282953) (lf 4899282953)) (lf 95119232770189) (lf 1477229061188665352) (lf 1153045214564942032)) (node (node (lf 43433863553039) (lf 3277077) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 131406606491851) (lf 16846250187)) (node (node (lf 729145) (lf 3211591) (lf 729145) (lf 729145)) (lf 12819341499) (lf 103367511432038939215052822) (lf 16175194289)) (node (node (lf 30239724216359) (lf 3408241) (lf 30239724216359) (lf 30239724216359)) (lf 105015911243935) (lf 139103322218715) (lf 68727732002875)))) (node (node (node (node (lf 4630618117) (lf 70926889361469) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 3473785) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115557171377) (lf 69825498701903)) (node (node (lf 9597722763) (lf 141304358969537) (lf 9597722763) (lf 9597722763)) (lf 131404458745999) (lf 12175328519692063694858) (lf 16443547813)) (node (node (lf 113810124955787) (lf 3326247) (lf 113810124955787) (lf 113810124955787)) (lf 12416639143) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 120958896783500) (lf 3359055) (lf 120958896783500) (lf 120958896783500)) (lf 11658900736126696767540) (lf 66526426865737) (lf 139104664461525))) (node (node (node (lf 4764852231) (lf 70927023726687) (lf 4764852231) (lf 4764852231)) (node (lf 25841543503883) (lf 3408255) (lf 25841543503883) (lf 25841543503883)) (lf 11953940565910847266820) (lf 123710025162911)) (node (node (lf 42332338626565) (lf 3162371) (lf 42332338626565) (lf 42332338626565)) (lf 97318390276241) (lf 12249124504285601153092) (lf 16711999689)) (node (node (lf 114910844559501) (lf 3440943) (lf 114910844559501) (lf 114910844559501)) (lf 8120639543) (lf 1794261) (lf 140203907735787)) (node (node (lf 999903581552427150) (lf 3244383) (lf 999903581552427150) (lf 999903581552427150)) (lf 16980091053) (lf 1794139) (lf 136905775440055))) (node (node (node (lf 40133315338247) (lf 140203773386943) (lf 40133315338247) (lf 40133315338247)) (node (lf 33538124898341) (lf 1687630) (lf 33538124898341) (lf 33538124898341)) (lf 12027736550504854511622) (lf 6510321753)) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (lf 1532085) (lf 52232104501263) (lf 1117019166727536808)) (node (node (lf 10256777044239291965446) (lf 3350935) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 136902151184553) (lf 16443416773) (lf 9372026984762366017710)) (node (node (lf 55528357404677) (lf 3391845) (lf 55528357404677) (lf 55528357404677)) (lf 69823216607263) (lf 16846119115) (lf 16712130777))) (node (node (node (lf 92918464454789) (lf 70927023743041) (lf 92918464454789) (lf 92918464454789)) (lf 792728653582860428) (lf 119310502125705) (lf 876645)) (node (node (lf 25840603750407) (lf 3211543) (lf 25840603750407) (lf 25840603750407)) (lf 12685058213) (lf 131405532684431) (lf 68727060930667)) (node (node (lf 1270064576834265098) (lf 3342663) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 12819325099) (lf 14564384919) (lf 16174948529)) (node (node (lf 56627600613383) (lf 3506545) (lf 56627600613383) (lf 56627600613383)) (lf 140200551833775) (lf 123709890928845) (lf 13946306040904549089338)))) (node (node (node (node (lf 10000343173) (lf 114852675792889672121417788) (lf 10000343173) (lf 10000343173)) (node (lf 1333096278779019272) (lf 3219847) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1153027620231151800) (lf 52232909873183)) (node (node (lf 10403045515) (lf 141304224751857) (lf 10403045515) (lf 10403045515)) (lf 8781505959783715651726) (lf 120410282221707) (lf 7986798631)) (node (node (lf 7600842263877932630150) (lf 3522857) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12819292311) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 52228882915343) (lf 3539279) (lf 52228882915343) (lf 52228882915343)) (lf 139101174472891) (lf 6510288969) (lf 1117027413064843444))) (node (node (node (lf 9597689991) (lf 69827243532351) (lf 9597689991) (lf 9597689991)) (node (lf 32438747488267) (lf 3539327) (lf 32438747488267) (lf 32438747488267)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 9731940491) (lf 3227907) (lf 9731940491) (lf 9731940491)) (lf 132503030833297) (lf 112713566560397) (lf 16175112393)) (node (node (lf 936845489248256140) (lf 3227955) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279119913) (lf 5973385285) (lf 132507192058063)) (node (node (lf 6510092319) (lf 3408225) (lf 6510092319) (lf 6510092319)) (lf 69823350956091) (lf 6376087627) (lf 1117028512710705334))) (node (node (node (lf 1140924421) (lf 9445881521099197104318) (lf 1140924421) (lf 1140924421)) (node (lf 33538124849165) (lf 2064508) (lf 33538124849165) (lf 33538124849165)) (lf 127008023109831) (lf 123710025179345)) (node (node (lf 1171471) (lf 3260687) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 12322920480632667160590) (lf 8255283307)) (node (node (lf 117659959222406) (lf 3473729) (lf 117659959222406) (lf 117659959222406)) (lf 1116998273120764072) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 95119098552453) (lf 3424615) (lf 95119098552453) (lf 95119098552453)) (lf 106115691405471) (lf 53332555817037) (lf 17249018041))) (node (node (node (lf 756683911430455428) (lf 70926889590849) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 14564270217) (lf 1925351)) (node (node (lf 81605370651179753903570950) (lf 3244315) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 16443154597) (lf 8781587041621250719886) (lf 59930564993069)) (node (node (lf 14698111115) (lf 3457353) (lf 14698111115) (lf 14698111115)) (lf 16845856939) (lf 14430036119) (lf 68727597867093)) (node (node (lf 10847144912192706764806) (lf 3277173) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 9371810785588751548590) (lf 15101305037) (lf 139105067163867))))) (node (node (node (node (node (lf 1106053) (lf 1135045110511911098) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 3228023) (lf 100617059360903) (lf 100617059360903)) (lf 4362575929) (lf 16980353229)) (node (node (lf 1138699) (lf 70926084087873) (lf 1138699) (lf 1138699)) (lf 11142328850567594852390) (lf 43435877294091) (lf 7852564517)) (node (node (lf 87420906365063) (lf 3260709) (lf 87420906365063) (lf 87420906365063)) (lf 7986421815) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 12684845197) (lf 3342667) (lf 12684845197) (lf 12684845197)) (lf 68723839311931) (lf 6510288983) (lf 68727329300533))) (node (node (node (lf 11074183301) (lf 1153060609606975676) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 3391869) (lf 101716168319113) (lf 101716168319113)) (lf 46734412161093) (lf 105784551419033653416149022)) (node (node (lf 13624500363) (lf 141304224555201) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 1053962173263995018) (lf 1892519)) (node (node (lf 97316511015053) (lf 3391789) (lf 97316511015053) (lf 97316511015053)) (lf 9076653869361651826838) (lf 8855446076609906966728) (lf 69826438324271)) (node (node (lf 122608365592731) (lf 3293523) (lf 122608365592731) (lf 122608365592731)) (lf 139101174472885) (lf 136903762043081) (lf 69827109511223))) (node (node (node (lf 11208351879) (lf 115457138711704186634616894) (lf 11208351879) (lf 11208351879)) (node (lf 102816082665643) (lf 1294366) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 140202699579551)) (node (node (lf 9731940485) (lf 3326211) (lf 9731940485) (lf 9731940485)) (lf 8855301943827497320616) (lf 990906280989769868) (lf 16712081609)) (node (node (lf 1243039680132456452) (lf 3424567) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 8120639529) (lf 5704818709) (lf 140203773485263)) (node (node (lf 29140078370853) (lf 3539297) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 14967087323) (lf 13872528070710259515448))) (node (node (node (lf 2751602697) (lf 70927023841393) (lf 2751602697) (lf 2751602697)) (lf 11068532865973856059404) (lf 1477229061188665412) (lf 141302345474257)) (node (node (lf 25839664226311) (lf 3490065) (lf 25839664226311) (lf 25839664226311)) (lf 3557072917) (lf 131405666967695) (lf 16846282987)) (node (node (lf 5972860937) (lf 3293509) (lf 5972860937) (lf 5972860937)) (lf 4228341803) (lf 6376054807) (lf 1657395039200723052)) (node (node (lf 1026919682362613892) (lf 3244399) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691307167) (lf 68725987057741) (lf 69827377979483)))) (node (node (node (node (lf 1089541) (lf 68727732084797) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 3408249) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691389105) (lf 69825498701915)) (node (node (lf 2885804043) (lf 141304359002337) (lf 2885804043) (lf 2885804043)) (lf 131404458762415) (lf 58829979639883) (lf 1876165)) (node (node (lf 113810124972175) (lf 3211559) (lf 113810124972175) (lf 113810124972175)) (lf 7986405415) (lf 132506252353743) (lf 59930162339885)) (node (node (lf 103364428988556) (lf 3457357) (lf 103364428988556) (lf 103364428988556)) (lf 68723839311917) (lf 53332287332425) (lf 139104933028053))) (node (node (node (lf 1105927) (lf 1153060609204125884) (lf 1105927) (lf 1105927)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128261) (lf 123710025195679)) (node (node (lf 42332338626571) (lf 141303419248833) (lf 42332338626571) (lf 42332338626571)) (lf 132504104607919) (lf 42336231399437) (lf 16712081639)) (node (node (lf 114910844559503) (lf 3522861) (lf 114910844559503) (lf 114910844559503)) (lf 66524816023607) (lf 745559) (lf 61029808201775)) (node (node (lf 999886538786652302) (lf 3391835) (lf 999886538786652302) (lf 999886538786652302)) (lf 12685058221) (lf 136904298930377) (lf 13798732086115580952630))) (node (node (node (lf 1122313) (lf 141304358887647) (lf 1122313) (lf 1122313)) (node (lf 1053944578930204810) (lf 1572928) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 56630687899719) (lf 1843297)) (node (node (lf 13758505101) (lf 3482023) (lf 13758505101) (lf 13758505101)) (lf 483383) (lf 52232104534087) (lf 1117024664420122824)) (node (node (lf 116560313360516) (lf 3309885) (lf 116560313360516) (lf 116560313360516)) (lf 106115288703145) (lf 14564368533) (lf 131407143362735)) (node (node (lf 55528894308389) (lf 3260771) (lf 55528894308389) (lf 55528894308389)) (lf 34638307647519) (lf 14967070923) (lf 13872528070710125068344))) (node (node (node (lf 92918464454791) (lf 70927023808609) (lf 92918464454791) (lf 92918464454791)) (lf 103915460059277) (lf 1477229061188648968) (lf 1153045214564909264)) (node (node (lf 25840603750411) (lf 3293461) (lf 25840603750411) (lf 25840603750411)) (lf 12416622757) (lf 122609439694991) (lf 16846250155)) (node (node (lf 10330573028832359645192) (lf 3227975) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 12685107371) (lf 14967054551) (lf 141303419363537)) (node (node (lf 25841275035655) (lf 3441009) (lf 25841275035655) (lf 25841275035655)) (lf 140200551866543) (lf 15101305051) (lf 69827243630683)))) (node (node (node (node (lf 4630683653) (lf 68727329235005) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019300) (lf 3539321) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 141300197728433) (lf 53332689936415)) (node (node (lf 10403029131) (lf 141304358904033) (lf 10403029131) (lf 10403029131)) (lf 7010555477762724118670) (lf 120410416455883) (lf 1892455)) (node (node (lf 96217938911367) (lf 3408169) (lf 96217938911367) (lf 96217938911367)) (lf 12416639127) (lf 114912724066449) (lf 62129856929871)) (node (node (lf 120958896734348) (lf 3408207) (lf 120958896734348) (lf 120958896734348)) (lf 11658900734477227950124) (lf 5973385289) (lf 139104664461493))) (node (node (node (lf 2617434119) (lf 70927023595583) (lf 2617434119) (lf 2617434119)) (node (lf 58827026571307) (lf 3441023) (lf 58827026571307) (lf 58827026571307)) (lf 11953940565911115702276) (lf 140202833862863)) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (lf 132503030833321) (lf 12249124496039062568972) (lf 16711999657)) (node (node (lf 114910844559497) (lf 3522863) (lf 114910844559497) (lf 114910844559497)) (lf 4362543157) (lf 1794263) (lf 132507192090831)) (node (node (lf 253969) (lf 3293535) (lf 253969) (lf 253969)) (lf 9298023808194401697964) (lf 6376104027) (lf 136905775308983))) (node (node (node (lf 2751537159) (lf 9445881521099734106334) (lf 2751537159) (lf 2751537159)) (node (lf 24741897609229) (lf 1835104) (lf 24741897609229) (lf 24741897609229)) (lf 118211393167559) (lf 12987084341976450695256)) (node (node (lf 112711552835717) (lf 3244301) (lf 112711552835717) (lf 112711552835717)) (lf 1532087) (lf 61029271330831) (lf 1117024664419893416)) (node (node (lf 100615985488007) (lf 3375425) (lf 100615985488007) (lf 100615985488007)) (lf 864792845495992488) (lf 14295802005) (lf 8855513644349823500462)) (node (node (lf 10773348927599102173188) (lf 3424613) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 96114251527134608856891422) (lf 14698504347) (lf 16712114393))) (node (node (node (lf 110510650499205) (lf 70927023611969) (lf 110510650499205) (lf 110510650499205)) (lf 846773498580123788) (lf 13490512009) (lf 194620672491620)) (node (node (lf 43433863536647) (lf 3277079) (lf 43433863536647) (lf 43433863536647)) (lf 12685058197) (lf 131406606491791) (lf 62129722712141)) (node (node (lf 10671579275) (lf 3375433) (lf 10671579275) (lf 10671579275)) (lf 12819325083) (lf 14967038151) (lf 1153054011731607728)) (node (node (lf 56628540203047) (lf 3539313) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 139103322218709) (lf 140204713140459)))) (node (node (node (node (lf 11074084997) (lf 114852565098911132447113276) (lf 11074084997) (lf 11074084997)) (node (lf 1333096278779002888) (lf 3244411) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1153027620231151792) (lf 69825364418639)) (node (node (lf 11476787339) (lf 141304224751841) (lf 11476787339) (lf 11476787339)) (lf 8781505959783715618958) (lf 129206375243915) (lf 6912794663)) (node (node (lf 7600842271574514024582) (lf 3244331) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 16577454263) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 86441664369572064459407374) (lf 3162451) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12685107373) (lf 8120967257) (lf 1135041811574325428))) (node (node (node (lf 10134560903) (lf 69826975096895) (lf 10134560903) (lf 10134560903)) (node (lf 58827831894059) (lf 3178881) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289221) (lf 122610245034143)) (node (node (lf 95117487743115) (lf 3260675) (lf 95117487743115) (lf 95117487743115)) (lf 106114751733905) (lf 121509793849485) (lf 16175112361)) (node (node (lf 936845489248256136) (lf 3277107) (lf 936845489248256136) (lf 936845489248256136)) (lf 8120639541) (lf 7852466261) (lf 132507192058031)) (node (node (lf 532497) (lf 3440993) (lf 532497) (lf 532497)) (lf 35738356211759) (lf 8255168603) (lf 1144050110474928310))) (node (node (node (lf 22541129293829) (lf 9445881518900173848766) (lf 22541129293829) (lf 22541129293829)) (node (lf 59927477723173) (lf 2080894) (lf 59927477723173) (lf 59927477723173)) (lf 1035945575462789254) (lf 141302345490649)) (node (node (lf 17043571204107) (lf 3375377) (lf 17043571204107) (lf 17043571204107)) (lf 3825639461) (lf 12322920488879339945998) (lf 8255266891)) (node (node (lf 466967) (lf 3522881) (lf 466967) (lf 466967)) (lf 1531963) (lf 6376071255) (lf 1974385)) (node (node (lf 125905692598437) (lf 3506535) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 68725987057755) (lf 16711884985))) (node (node (node (lf 900799099506311300) (lf 70926889525345) (lf 900799099506311300) (lf 900799099506311300)) (lf 34637770743847) (lf 7969930299079227113608) (lf 15705358564)) (node (node (lf 81605370723245044522893318) (lf 3522847) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 16443154581) (lf 8781650092566125297806) (lf 68727060930661)) (node (node (lf 102815008776331) (lf 3539273) (lf 102815008776331) (lf 102815008776331)) (lf 16845856923) (lf 16577650839) (lf 68727597867061)) (node (node (lf 10847144912193109417990) (lf 3309941) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 9371806279240076607646) (lf 16980386013) (lf 139105067163835))))) (node (node (node (node (node (lf 1138821) (lf 1144052309766652090) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 11806492703664705601592) (lf 9298167940976811344076)) (node (node (lf 1006739467) (lf 116061638510497148122693696) (lf 1006739467) (lf 1006739467)) (lf 11142328842320922066958) (lf 58829979623499) (lf 6778560549)) (node (node (lf 96216999387271) (lf 3309861) (lf 96216999387271) (lf 96216999387271)) (lf 4228309031) (lf 114912858316945) (lf 62129722466349)) (node (node (lf 14832328845) (lf 3375437) (lf 14832328845) (lf 14832328845)) (lf 68723570860077) (lf 66526426882121) (lf 13724918087123332661300))) (node (node (node (lf 13221666949) (lf 9445872513900345000124) (lf 13221666949) (lf 13221666949)) (node (lf 11342749833) (lf 3416479) (lf 11342749833) (lf 11342749833)) (lf 55530505183301) (lf 105785658228184424664186910)) (node (node (lf 7453250302387237781643) (lf 141303956250849) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 1053962173398212746) (lf 16040911015)) (node (node (lf 114908697059469) (lf 3440941) (lf 114908697059469) (lf 114908697059469)) (lf 1515577) (lf 8855378520966094717072) (lf 61030076637231)) (node (node (lf 122606218043535) (lf 3342675) (lf 122606218043535) (lf 122606218043535)) (lf 12953559213) (lf 123709622493385) (lf 66528440279127))) (node (node (node (lf 13355835527) (lf 115457138711704186097745982) (lf 13355835527) (lf 13355835527)) (node (lf 96218878664843) (lf 1376296) (lf 96218878664843) (lf 96218878664843)) (lf 47834058006599) (lf 140202699514015)) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (lf 8855234388183685070992) (lf 990904631520952460) (lf 16712081577)) (node (node (lf 12147925125) (lf 3391803) (lf 12147925125) (lf 12147925125)) (lf 106115288719529) (lf 14832836821) (lf 140203773485231)) (node (node (lf 24741763391493) (lf 3162467) (lf 24741763391493) (lf 24741763391493)) (lf 34638576082975) (lf 14832853195) (lf 113643749955258445950812216))) (node (node (node (lf 4899086345) (lf 70927023841377) (lf 4899086345) (lf 4899086345)) (lf 90673421238057828838834188) (lf 12101460469257547055112) (lf 1013431976714764496)) (node (node (lf 43431850270727) (lf 3522833) (lf 43431850270727) (lf 43431850270727)) (lf 7852171301) (lf 131405532717255) (lf 16040943819)) (node (node (lf 466953) (lf 3342661) (lf 466953) (lf 466953)) (lf 8254873643) (lf 7986667591) (lf 202318730371182)) (node (node (lf 1026919682631049348) (lf 3285391) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200686117039) (lf 68725718556749) (lf 69827377979451)))) (node (node (node (node (lf 2483101701) (lf 68727731888189) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 53332690001999)) (node (node (lf 5033287691) (lf 141304359002305) (lf 5033287691) (lf 5033287691)) (lf 131403519221903) (lf 58829979607051) (lf 1876133)) (node (node (lf 113811198713999) (lf 3260711) (lf 113811198713999) (lf 113811198713999)) (lf 93696104730989123407757334) (lf 123709085573265) (lf 68726792233005)) (node (node (lf 120956615032972) (lf 3490125) (lf 120956615032972) (lf 120956615032972)) (lf 68723570810925) (lf 66526963769429) (lf 139104933028021))) (node (node (node (lf 4764803079) (lf 2089087) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 3359103) (lf 1400875) (lf 1400875)) (lf 55530505150469) (lf 123710025162959)) (node (node (lf 42334217674763) (lf 9482770506747171700960) (lf 42334217674763) (lf 42334217674763)) (lf 132503030849681) (lf 51132458688525) (lf 16175128777)) (node (node (lf 97316510998665) (lf 3359023) (lf 97316510998665) (lf 97316510998665)) (lf 3825655849) (lf 185823505596500) (lf 69826438094895)) (node (node (lf 999903581552459926) (lf 3473755) (lf 999903581552459926) (lf 999903581552459926)) (lf 139100905971885) (lf 1117015867454570708) (lf 140204444672215))) (node (node (node (lf 1140924423) (lf 141304358887615) (lf 1140924423) (lf 1140924423)) (node (lf 1053944579064422538) (lf 1638472) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 56629748359175) (lf 6510338141)) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (lf 168229171806260) (lf 52232104534031) (lf 1117024664420122792)) (node (node (lf 1237015) (lf 3211583) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 16443482325) (lf 140203773255855)) (node (node (lf 55528088969221) (lf 3309923) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672815) (lf 16846151899) (lf 16712130805))) (node (node (node (lf 110510650499207) (lf 70927023808577) (lf 110510650499207) (lf 110510650499207)) (lf 6936768500368374268044) (lf 13490512069) (lf 1153045214430691536)) (node (node (lf 43432789794827) (lf 3326229) (lf 43432789794827) (lf 43432789794827)) (lf 12416622741) (lf 131405532717199) (lf 15772246187)) (node (node (lf 1269787) (lf 3260743) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 14564384967) (lf 132507191877809)) (node (node (lf 56628003282983) (lf 3457393) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 14832853197) (lf 67627146502203)))) (node (node (node (node (lf 4630814725) (lf 114852675792889672658419804) (lf 4630814725) (lf 4630814725)) (node (lf 1333088032240467976) (lf 3187075) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 869299194305118384) (lf 69825498701855)) (node (node (lf 11476770955) (lf 141304358904001) (lf 11476770955) (lf 11476770955)) (lf 8781505959783715651750) (lf 129206509478091) (lf 7986864231)) (node (node (lf 113810124955783) (lf 3424553) (lf 113810124955783) (lf 113810124955783)) (lf 16577405111) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 1302559) (lf 3457359) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 8120901717) (lf 139104664330421))) (node (node (node (lf 4765048839) (lf 69827243729007) (lf 4765048839) (lf 4765048839)) (node (lf 32438613270539) (lf 3473791) (lf 32438613270539) (lf 32438613270539)) (lf 117111747322053) (lf 123710025097375)) (node (node (lf 42334217674757) (lf 3195139) (lf 42334217674757) (lf 42334217674757)) (lf 106114751766673) (lf 12249124504285601153036) (lf 15503794345)) (node (node (lf 792713258540826760) (lf 3162419) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524816023605) (lf 14631485652) (lf 132507192090799)) (node (node (lf 532511) (lf 3318163) (lf 532511) (lf 532511)) (lf 1564735) (lf 6241869899) (lf 140204310323415))) (node (node (node (lf 4899020807) (lf 9445881521099734106302) (lf 4899020807) (lf 4899020807)) (node (lf 59926403964965) (lf 1966192) (lf 59926403964965) (lf 59926403964965)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 13758734477) (lf 3211535) (lf 13758734477) (lf 13758734477)) (lf 12483739828) (lf 12322920488879339946054) (lf 1117024664285675688)) (node (node (lf 118208171532423) (lf 3408193) (lf 118208171532423) (lf 118208171532423)) (lf 1116998273120780468) (lf 16443416725) (lf 9372026984762365821102)) (node (node (lf 10773348927599370608644) (lf 3539301) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 96114251522628260181950494) (lf 16846119067) (lf 16712114361))) (node (node (node (lf 110512261111941) (lf 70926889590897) (lf 110512261111941) (lf 110512261111941)) (lf 846771849111306380) (lf 13490495625) (lf 1892581)) (node (node (lf 43433863667727) (lf 3293463) (lf 43433863667727) (lf 43433863667727)) (lf 16443220149) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 12550660251) (lf 3408201) (lf 12550660251) (lf 12550660251)) (lf 16845889723) (lf 16577716439) (lf 2007157)) (node (node (lf 56628003266567) (lf 3178869) (lf 56628003266567) (lf 56628003266567)) (lf 140200551768223) (lf 15101305045) (lf 140204713140443)))) (node (node (node (node (lf 13221568645) (lf 114852675792886373586534460) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 3309947) (lf 92919941079177) (lf 92919941079177)) (lf 1153027620231119024) (lf 52232641437727)) (node (node (lf 13624270987) (lf 141304224751809) (lf 13624270987) (lf 13624270987)) (lf 97318524526761) (lf 129207314800843) (lf 13208400242012120989734)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (lf 12282290327) (lf 123709085524113) (lf 69826572574767)) (node (node (lf 87421577519247) (lf 3195219) (lf 87421577519247) (lf 87421577519247)) (lf 16980091067) (lf 8120901705) (lf 2023543))) (node (node (node (lf 11208302727) (lf 69826438225983) (lf 11208302727) (lf 11208302727)) (node (lf 58827026554891) (lf 3211649) (lf 58827026554891) (lf 58827026554891)) (lf 1026932878649892996) (lf 140202699612319)) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607913) (lf 990906280989769924) (lf 16711983305)) (node (node (lf 936845489248239752) (lf 3309875) (lf 936845489248239752) (lf 936845489248239752)) (lf 4362543145) (lf 6241820741) (lf 140203907735759)) (node (node (lf 794641) (lf 3473761) (lf 794641) (lf 794641)) (lf 69823350956087) (lf 8255135819) (lf 2039929))) (node (node (node (lf 40133315338245) (lf 9408965512754617893054) (lf 40133315338245) (lf 40133315338245)) (lf 11068316684945203691532) (lf 1646665) (lf 141302345490641)) (node (node (lf 25839664226315) (lf 3408145) (lf 25839664226315) (lf 25839664226315)) (lf 7852204085) (lf 12322920488879339913230) (lf 8255266859)) (node (node (lf 3825393673) (lf 3547567) (lf 3825393673) (lf 3825393673)) (lf 4228358203) (lf 5973401671) (lf 1657395039200723052)) (node (node (lf 99517413499013) (lf 3359083) (lf 99517413499013) (lf 99517413499013)) (lf 106115691372719) (lf 68725718605901) (lf 9445854497302812229816))) (node (node (node (lf 900812293645844612) (lf 70926889525313) (lf 900812293645844612) (lf 900812293645844612)) (lf 25841409253391) (lf 1663051) (lf 1876069)) (node (node (lf 87420906365067) (lf 3178789) (lf 87420906365067) (lf 87420906365067)) (lf 9002857885867424645268) (lf 8781650092566125265038) (lf 62129722662989)) (node (node (lf 981886983952621706) (lf 3244363) (lf 981886983952621706) (lf 981886983952621706)) (lf 9224227824150619963546) (lf 9076798002144061472918) (lf 66528306045013)) (node (node (lf 100617059377319) (lf 3342709) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 139103053717709) (lf 139105067032763))))) (node (node (node (node (node (lf 1138823) (lf 2072701) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 3309943) (lf 127005338427527) (lf 127005338427527)) (lf 106115691421873) (lf 1826911)) (node (node (lf 2885787659) (lf 116061638501487749844697152) (lf 2885787659) (lf 2885787659)) (lf 11142328850567594852366) (lf 50032947060747) (lf 13134604257418382180388)) (node (node (lf 113809185431687) (lf 3326245) (lf 113809185431687) (lf 113809185431687)) (lf 7986470967) (lf 123709085573321) (lf 68726792429645)) (node (node (lf 14832607387) (lf 3391821) (lf 14832607387) (lf 14832607387)) (lf 35738221977645) (lf 5973401673) (lf 13724936101521842143284))) (node (node (node (lf 13221798021) (lf 1153060609606779068) (lf 13221798021) (lf 13221798021)) (node (lf 11879653513) (lf 3441021) (lf 11879653513) (lf 11879653513)) (lf 42336097181701) (lf 123710025195727)) (node (node (lf 1155085) (lf 141303956250817) (lf 1155085) (lf 1155085)) (lf 132503030849705) (lf 1679437) (lf 16577781959)) (node (node (lf 97316511015049) (lf 3457325) (lf 97316511015049) (lf 97316511015049)) (lf 35737953558569) (lf 712789) (lf 69826438291535)) (node (node (lf 122608365592727) (lf 3359063) (lf 122608365592727) (lf 122608365592727)) (lf 139101174472877) (lf 136904298930389) (lf 69826975162455))) (node (node (node (lf 11208417415) (lf 115457138711701987074490430) (lf 11208417415) (lf 11208417415)) (node (lf 129204361732267) (lf 1409068) (lf 129204361732267) (lf 129204361732267)) (lf 56630151028807) (lf 9371954918371161194702)) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (lf 450613) (lf 990906280989720716) (lf 16174882985)) (node (node (lf 14295408773) (lf 3178813) (lf 14295408773) (lf 14295408773)) (lf 136902151184567) (lf 14564368581) (lf 131407411798191)) (node (node (lf 55528357437477) (lf 3195235) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 16846135515) (lf 13872496543863466033208))) (node (node (node (lf 40134926016521) (lf 70927023841345) (lf 40134926016521) (lf 40134926016521)) (lf 11068532865973856010252) (lf 1477220814650114056) (lf 1153045214564942040)) (node (node (lf 43432789811215) (lf 3178773) (lf 43432789811215) (lf 43432789811215)) (lf 93091568025198314593222676) (lf 113813078204559) (lf 16040943787)) (node (node (lf 729097) (lf 3162439) (lf 729097) (lf 729097)) (lf 94905178124558541550600218) (lf 5839052823) (lf 202318730371180)) (node (node (lf 1368103) (lf 3375473) (lf 1368103) (lf 1368103)) (lf 140200686117023) (lf 123709890977997) (lf 68727732002907)))) (node (node (node (node (lf 2483134469) (lf 70926889558109) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 3449251) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 5033517067) (lf 141304358969569) (lf 5033517067) (lf 5033517067)) (lf 131403384971431) (lf 12175328519691929477130) (lf 16443547845)) (node (node (lf 96217938911371) (lf 3309863) (lf 96217938911371) (lf 96217938911371)) (lf 12819308727) (lf 132505178595473) (lf 1957999)) (node (node (lf 120958896783508) (lf 3539277) (lf 120958896783508) (lf 120958896783508)) (lf 11658630518499585720364) (lf 6510288981) (lf 136905641074869))) (node (node (node (lf 2617368583) (lf 70927023792239) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 3383707) (lf 32438747504683) (lf 32438747504683)) (lf 55531042021381) (lf 140202833862871)) (node (node (lf 24740152582149) (lf 9482770506747171700928) (lf 24740152582149) (lf 24740152582149)) (lf 106114751766697) (lf 51132458639373) (lf 16175128745)) (node (node (lf 114908697043081) (lf 3408175) (lf 114908697043081) (lf 114908697043081)) (lf 66524279136297) (lf 1761493) (lf 110621361574202983892762670)) (node (node (lf 999903581552459918) (lf 3211615) (lf 999903581552459918) (lf 999903581552459918)) (lf 16980091061) (lf 1117012018962530504) (lf 140204444672183))) (node (node (node (lf 22541129293831) (lf 140204578824383) (lf 22541129293831) (lf 22541129293831)) (node (lf 1417261) (lf 1671244) (lf 1417261) (lf 1417261)) (lf 12027736550504451858438) (lf 6510338137)) (node (node (lf 11610988677) (lf 3358983) (lf 11610988677) (lf 11610988677)) (lf 1499317) (lf 61029271330887) (lf 1080990369708572840)) (node (node (lf 5838725143) (lf 3244351) (lf 5838725143) (lf 5838725143)) (lf 136901614280873) (lf 14832803989) (lf 9372026984762366017742)) (node (node (lf 55528894341157) (lf 3342691) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 14967070875) (lf 136905775554745))) (node (node (node (lf 110512261111943) (lf 70927023743073) (lf 110512261111943) (lf 110512261111943)) (lf 846773498580123812) (lf 14564270279) (lf 843877)) (node (node (lf 43433863536651) (lf 3162391) (lf 43433863536651) (lf 43433863536651)) (lf 16443187381) (lf 131406606491847) (lf 1126030764498567338)) (node (node (lf 50031738707979) (lf 3293511) (lf 50031738707979) (lf 50031738707979)) (lf 16845873339) (lf 16577667287) (lf 17248952497)) (node (node (lf 56628540153895) (lf 3482023) (lf 56628540153895) (lf 56628540153895)) (lf 105015642808479) (lf 16980353243) (lf 13946297033705294348346)))) (node (node (node (node (lf 9463472261) (lf 114852675792889672658419772) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 3195259) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 13624254603) (lf 141304358772929) (lf 13624254603) (lf 13624254603)) (lf 8781442908838841073806) (lf 113813212455051) (lf 7986798663)) (node (node (lf 113811198828687) (lf 3457321) (lf 113811198828687) (lf 113811198828687)) (lf 12819292327) (lf 123709085556881) (lf 62129856897103)) (node (node (lf 6375858207) (lf 3490127) (lf 6375858207) (lf 6375858207)) (lf 12953559227) (lf 66526963769417) (lf 1135043461982748852))) (node (node (node (lf 79187223900077411688054791) (lf 69827243728991) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 58826892337163) (lf 3506559) (lf 58826892337163) (lf 58826892337163)) (lf 112713432342661) (lf 140202833862815)) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 132504104607917) (lf 12249124504285601103884) (lf 16712081637)) (node (node (lf 936828446616682632) (lf 3195187) (lf 936828446616682632) (lf 936828446616682632)) (lf 3825639465) (lf 1744981) (lf 140203907735783)) (node (node (lf 794655) (lf 3375457) (lf 794655) (lf 794655)) (lf 35738356244527) (lf 8255152219) (lf 140204310192311))) (node (node (node (lf 40134925950983) (lf 9445881521099733975230) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538124898317) (lf 2031736) (lf 33538124898317) (lf 33538124898317)) (lf 113812943986823) (lf 123710025212113)) (node (node (lf 7527046280383705464964) (lf 3244303) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1482805) (lf 12322848423038629232654) (lf 1925227)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740264) (lf 9003002018649834291348) (lf 9372026984762097385646)) (node (node (lf 99517413531813) (lf 3359079) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 1810525) (lf 136905641107641))) (node (node (node (lf 110512261177481) (lf 70926889590881) (lf 110512261177481) (lf 110512261177481)) (lf 846773498580074636) (lf 14564335817) (lf 1925349)) (node (node (lf 81604190059559036492267526) (lf 3522841) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 12148056213) (lf 8191291231262545068174) (lf 68726792478765)) (node (node (lf 14698143899) (lf 3424585) (lf 14698143899) (lf 14698143899)) (lf 12550758555) (lf 14967038103) (lf 68727597867109)) (node (node (lf 10846928735012546469894) (lf 3195253) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 7084410014100092207262) (lf 139103322218701) (lf 140204713140411)))) (node (node (node (node (lf 10000375941) (lf 139105067245757) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 3342715) (lf 11342766245) (lf 11342766245)) (lf 1153027620096901296) (lf 69825364418591)) (node (node (lf 11476885643) (lf 141304224686305) (lf 11476885643) (lf 11476885643)) (lf 106114751783085) (lf 120410416439435) (lf 1958119)) (node (node (lf 1140973581) (lf 3326251) (lf 1140973581) (lf 1140973581)) (lf 16577388711) (lf 132505178546321) (lf 62129856700463)) (node (node (lf 105014032031887) (lf 3227987) (lf 105014032031887) (lf 105014032031887)) (lf 106115557138605) (lf 123709622509769) (lf 69827109511271))) (node (node (node (lf 13355786375) (lf 115457138711704186634747998) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380184383498) (lf 3277185) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1026937276696404100) (lf 140202699579599)) (node (node (lf 11610988683) (lf 3293443) (lf 11610988683) (lf 11610988683)) (lf 132503030800529) (lf 8117504253868195217548) (lf 16711983273)) (node (node (lf 1220629) (lf 3326259) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 7852499029) (lf 140203907735727)) (node (node (lf 794689) (lf 3490145) (lf 794689) (lf 794689)) (lf 35738356146207) (lf 8255135771) (lf 66528440393785))) (node (node (node (lf 2751537157) (lf 2105473) (lf 2751537157) (lf 2751537157)) (lf 11068532865973856059428) (lf 48933166964805) (lf 123709890961617)) (node (node (lf 43431850270731) (lf 3440913) (lf 43431850270731) (lf 43431850270731)) (lf 4094074917) (lf 100949364644899552838074382) (lf 7181262891)) (node (node (lf 5972877321) (lf 3178821) (lf 5972877321) (lf 5972877321)) (lf 4094124075) (lf 7986683991) (lf 1657395039200723052)) (node (node (lf 125906229502117) (lf 3391851) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 53332555767885) (lf 2056315))) (node (node (node (lf 900812294115631238) (lf 70926621089889) (lf 900812294115631238) (lf 900812294115631238)) (lf 34637770743823) (lf 50033081294923) (lf 7852630117)) (node (node (lf 96216999387275) (lf 3195173) (lf 96216999387275) (lf 96216999387275)) (lf 1499191) (lf 114912858317001) (lf 62129722662957)) (node (node (lf 10403094669) (lf 3260747) (lf 10403094669) (lf 10403094669)) (lf 1548349) (lf 1777753) (lf 66528306044981)) (node (node (lf 96218610196615) (lf 3162487) (lf 96218610196615) (lf 96218610196615)) (lf 4362592317) (lf 14832804045) (lf 140204578791643))))))
set_option maxRecDepth 524288 in
private def p688615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac29a8a5114b62dcc32b851b149a01943c78a590d56295c2ce8b690e7629145c0c82f07460e6416a8a7316c920be20f841b07b229ca39dca5b00ca295c2ce8b6914b208343c88a4701661cea3c8c3a7083e106c41583df0f2a0d5a39dc34314b601942ce8b6914b214dc5bf88db11be2df446888c908fe264448a8977141a086c10c8469038e070c0f384470e76136c390882f0ce61f1c4e58787117a27e239dc0d901d229241f1829b0526106c39a873b06d6201433d879110412dfe09080e914920ea41f1841a96fb236c46f88d11192264448a8977043611a423581c7088e11242228aa30a5a120c06f89a109b622f43908b7b939619ca5b4c2ab056e292452380e90e5a02cc09088db11be2344464899112ee137426d8b6908d51aae3c586ab069a0d1c16a839910551e3e032853714b6290c4308a570f1e29145ba8b79956e2c1c5bbc3df068e10725bac2ab056e292452380e90e5a02cc386812111b6237446888c71322248c4c384dd09b61124222847f09062a8c29684b71342204445e82671176071400049c9939219ca3c7c2bd06a2107435583df07b21e3c16a4b73948618ac31885350bea19b25b8c63514a12dbe3b8841c96db111426e4b6b87b205d40d64b69889211145b3c47f09062a8a355c7dd0d561dc43dd8b6587be10725b1c39907b21062475c139027a03f457348c1918223aa5b0c451000225a450c88b4960313fc5804b5f8f1a0eb44154739888a11a2281c5030e7124fe49f852d118a26925aec93b05992d6e16a8aa916b31e344154a63898e130c00e8a62955b216c52d4a7794ee0b321beca55155a29320bdc17b06f92c9607e8b2491f7233447d48c3800223144614b57889211a23a4c74914b52d5645b896896a70fbc16a4b51859a19cc49d8b4f93ca272a5a6c43308d5232e465897894ef000453b893a85330a645244b4b864205625a4c17303192d1e38f8764967f0a9459f485590aa296a4e6c505168522fe45f89b513992d16464897708d510f6345843c932b27bc4ca4b43821604da5a0c8eb136a27ea59fc10902692cf65078976955b1b1c3618a45067e295a1dfc3b5077e0f045568a4283fb0a7414d829903fa090c16a4b2f80022cbc4af4b3b8f5a296a59cc611108d2ab652d864315592cde16688c5127d2cd61588ae7044a09241384b33936e2cc65178990965f28544584acb95961d8a596c71b0ec9091e1238a48965728544e24b2989ee2942593c1e705112c96081800895cf01ac5734b2385121d8c590c92d145e279a58fc2a90582292452a8b1d8e3a1d7a3d9ca9f068e1eca58dcb0b0f6e2c4258ccadf148d2b0e3558ac2952f29543b98a49152e291258bc06304352c5628d8a4c962715fc2ce866b0a3a2932560c2e906d22b02588c62f10ae0dbc56c479b8f360bd43ee4b0f91a2236a586ca4503fa2922578c46b15e122e645c800096170f6c1f082d4961329140eb82768e731d043b947338e661ce433d4b07872e0e8416a4393928e0e4a1f5c73f07d60a52582c6bb0d5e19ea581c991145e25ca580c49309852bfe2cc859b15f72bec5264aeb8e6e2baa57eca47148a076413b4afb8d86295a28fc51f14991b263648a4495f324d41664af794ee000239ec63f0e7a13d2356c6b90d59266e29688e7142a266a54bc73b0e6a2a5a57ac73b0e6a19ea579ca19135d2bc63618a4c8c8f20b43234aef8af615d40d648e193de23824adc8cd12b5245e4f7891695db22cc4cd852c95d71cc433d4ae9945e24b2573c07100112b9650289388c0b14bc299860495c727bc4f64ae194a21cf452a4adf87560e6c16a4add835a06bc0818158937f27044df4adb93da27bc4ac45f994a617e45274ad98c5e215c42d86e310052b5e4f982191233233448c47b38f661e6a56ac819108a2b4e5108a2d945e28b2568c9e914472894511407380e62932567c767159b194c565c9ed13de26f2564c7df158f215c52d4ac58c0e18440d7810b14a11e6e3ee854d0d121e6a561c6b70cf52b0618782d4957f0ed41e18a43021206c255ec7dd0d3e1a2433d4abb862a0c3c42b435385a20b4c1a94ab98bea14d255bc41b083e0f641ef834d05a92ad655a866b0cd217a454f4ab58c5618c454f8ab10cd92ace319874d021a143427e43f184da291a1f5c3eb07e12ac62f985e90a692abe3178aad8f5a215a555ca1511f92aa61d7839d05a92a9e54f86590fea215a54fc5a1153d214e429885b0fee0fc61f882d4954b05e40c64aa3884e108c53cc00114f214b2550c6690cda15ac3148a9f8b4e14d254ec10501fe002254dc6c714892a6634f84c3098e1b94345867a952b2a545224a978d7619ea358c6bd0d6219ea54ac6c514ad2a4e0e98a918eee1f2a493c9ef124d2a3e40e87cb1446289450543e587ca2922546ca25130d2a2e3b98a549513295439f87728d5b1ab433d4a87845a098a542c9cd0ce52a0e1178286950328544fa46c98d92293253fc5e70a6919fe33f868304cd29f64828a7b8002230445f4a79934229de4f288ba94eb214c52d4a73868a0d2c16a4a718e6a2922537c34f06920b52536c8810f9529ae2cf85a50a6929a605d824504e1299e2aa82fb0f31080652282011491299627f843709ea298e24b800894c302742524a5f89ea13f404e84a294bb1c143b343038f961f0418187aa805b11ac231802d08a1) (q (ReplayFast.packedGroup 6 0x36401c8009003a005c00c85570afe2a7c52b839b031a064c0cf819d03420dfc56f83ab07620e9452c8a4b10f20d04363852100e20424085866906b22924528889314b60f04396840512a6255c46888c9125a283414487c903ce1e7419146c7837629021cdc07b0072002400c8531002e06340c9839b02f901ee298852f000a02fc363807b0a421b140c68b250202152c3368665112619223cbc77710391b1e05f80990d8a01ee003800500f61b1c03c407b800e001403d46c58a420ae409c426b917a2dea040c54904d62294336851b0a421b1403fc081000601fa135c26b0aaa064c3448796917f054429688f1117728644ce48b78ce622fc00046c38c0e1992135c549002e0324361826b0e6d221e2ce846a8d87005c0648549110e020434486c30f2e1cda459c2f903c5221e11282b30d121b14137879785ea0ec43cb4885918a244242dc2cd02a224dc50c88f090b3211442387e10fc6215e3d0879f0d5520ce22287349063090c149481188d21ece4658a108f5b136c39dc121161e264239bca41037606cc5258a4311560adc417866d0a36020231ac6350cc91cd623f84810d5714b43398b4f1341195631b885889971c7c3b0427b8faa1a24368427784ee291a12ec69b08d109565218a4f0c9629545208a4b04aa132c3558a490e6a2a7c2d585a10c562934334850b14a22de45258a550eda097452d83e710b2216c2ea87af0ca9097603280e914aa292c15b8a470166048446f88c912ee237446389871246236c468892d057a29143de857f0e5a1e443dc825d064a0cdc1668935127622cc45e8a3b1176221c13d820f08d60a24211883316e909ee386826704c20dfc4088231083212dc1da8427051207ac000425d81d2292c52a82bd148a0adc52380b30242236c468892d0e5a1ee43c888df1192245446e88c712461ef43d982cd038608444078a59110e1cdc51f873b117a0dfc3d6827b04b9203e386838d04cd1ee60f483cd05111ece39680e914aa292c15b8a470166048446f88c9122a2374463898711b6234449682bd148a24d449d88b3117a28ec443870d0f5a20cc5ba84230bca12da3d6c9cb11760a1c1448231046607ac0f680010ce6074410d4791845e0f1c143473b88321f5c415473787be0f642038b5905a91cd652a8a4314961aac524857f14ae1cdc5358a4d00ca1cd415e8a4506861cec31a863714a21e4452d473b94aa292c39d82b7148e02cc15e8a450c9619a4285876d14a203a409088df119224544bb8a0d043611ac0e1868508461e4452d83e70f591e4615e8a45056e291c05980e90242237c464897708d211145b486170f211eb652d888510b628f43ce88b70f8e27dc3c3473b856e291c05982bd148a21843868a5b0c6e0f9c334850b0eda294442d80e90f3a048446e88df118e23244c3891512ee283410c846b08d21f1c0f58445101e2e1239aca571486292c52a87350cd21cec2858a510f5a201c4308a5b07ce107420d82e906ae0b4c18a8abb10b61cc440147ad94ae29141a180651496290c52c87b3148e02cc5bf88df119225dc23484450f5a296c1f383a908351ece1d3841b083e20ac1ef82ef06ad1eb639680e900ca02cc5bf88db11a226443c8861708fe136a3c8c8df119225dc2358423122a08640f588db11a224b439680e916fa2a8c419877184620a1a39ac06514ae181c31886350c6e14d45288a5b0a6e03a4430872d14b22e0452287910686291c0598b7f11b62df4468847f1322136a355c3e30556106c3558a570e6e1dc431886370cb214d452d854910c229641cc877310421cd4402477194ae0aac1f1841b083a0ba439d8357062a0ea452c886114b61cfc42d47378a6214cc31585af0a3619a2355c41b083a0ba454f8b770b4218ac16a836d0ca9132e26582548cab06b40d7804102b1133e1ca839f05a9132e2a286551486292c52a84cb14ae17ec52c886114b60f9c26785350b8e172442c8857035a1cdc19087b8899f0f9c32a85330ae215bc5b58ad8899717ac54f42559486292c527864b14aa1aac33586670a36142c2eb8a4d14a201943b887b305560af415b876d1492291452380e90166048446d88dd11be234446388c9125a261c48a897704aa295c2658a5b106620c430b861b050e0a24118823303d607b455184b70e1a1c2c4438673165628ea265c3e70f5909562ce834308d2086c23584470996133c34284b50e1a1be412a8673050e271441988b3147622123d9ca430d56199c5bc8b7314ad1e3e0a88787150223ba3b8ca551486292c355866b0cce2e1c52b878f07be1dc45838ab68f1f295452586ab0cce2e0c52186ab0cd6199c5278b8714ae2dbc52d851b149a01942858a510bae201c3c787b3160e2adc15582bd056e29245228a4701d22dd4059870d0846048425b8a8d11b91ece29982cf0f651e3e521866b0cce2e1c52b8b6f0a3629342858a510f1e17ac29a4b6f8f5a1db455b8b77083a0d3416a836f06da215c5578b888f5b216c42c87af0f5a2dbc1a682d506f62e260d681af00822d2a5c3c77116e52e165b384b496e71cec5b9841b07ce296c4308b838bf629625b9c7bd16e60f7c1ec83e705aa296c1d1886114b12dce20e82e906ae0c4c0c381ac8e771ef44178b8114b2218452d83e7083a29cc1a2836d06de216442b873715de1ee2355ca4f1486181c31886350c6e) (ReplayFast.packedGroup 6 0x2acc5284a65949e29445328a4c887310e45274435949e10d4526443b8876293a21bca4f086e2932236c46d149922b640387bd0c9620b43ad88ac8fbb1f7452b4415882a292a20ec41d149509be1378a4684eb09d4523482b90562962413c82714b109ce1398a46883f107c52544198832292a20bc417149501f622e820d00f91496264875b08ba129c08e85248a47192c26484a70eb6117429146d388ba1ef43ad820d0da51b5610687bd08ba1d6c36a427184e2291a037ca4d00de291203bca4d148201dc522412f825e2902094c1291481088e1118a4480e701cc5204075949a01d4522412d825a2902038ca4500e22902035ca4100d62912099c133148101e6106811d00f101fe106811d08ba01fa162c2790eb60474106824f05890b0e10683fd04f2093c3ad82c283c708340f146d18f7a117410686d08d9b08343de875b0d9912e625c8a4e89431284528449b8936293a251c4a70945129626484a489331264527449f893e294224bca4f092e294206bc24f094e047406b411984f2132408e8118826b04d452041af835e290a0d8c1b1148504de09b8a40827704ec52044fb89f62942220c4a7088110fe22e843e8b4729342d18a568b43294c2d08a5682ab0554521415782ae290a1d2ca4b074a291a1d5c3ab148d0ec652383b114b10e9e52c8a4b074e291a067c0cf148d03365278a41019a291a158ca47148a0ac4520429d9492291c14e8a44856f291c52582b714a90ad65258a41056a291a14fca4714960a7c52440d3948e034c52740c59482031452342a1948e29041508a488c93132441681950c91046e13c84c9032a046a09cc139148104f609e8a40956f295c5218ab7149503460688a4e8a0b293c520850514a114065278a530a02294205eca4f017a2902063ca4f018e2902289ca4d1482144c5274517949e294c28b8a408a2b293c52a851514a5146652a8a410a32293a54fca57153e294a25dc4bb149d17ce52985f314b118063008a588bf729642fd8a52956329645588a528cbf197c52945e7949e179c52945ff8bfe293a2feca4f0bfa29622f8ca4f0be2294a331c66314a517de5278a530bee29622f7c5ef14b117b62f68a4e8c7f296c31f8a508c5b29443168a528c5f296c3178a528c87296c3218a428c53296c3148a528caf195c52946598cb2294a323c64b0992191a31dca430c762942320ca430c822942322ca5114b61914521463d94b618f4521463794a6296c31b8a42956b294c5b88a428c63290c3188a528c57290c3158a528cdb19b452946658cca294a335c66b14a529a65248a4114d2291a1d9c3fd100e093c1d948af900e1ef41fe882d0eb622ba454ca4314ae296455a8a528557292452582ab14a90a8e1518a4a8553292c52082a91491224652b8a5b1122292a3a5ca4b14ae22a452942bd9496295415e8a448583295452082c114951d1e3a3874b0cf5032652080c9148d2dee4dd8b79941e28325bac7030e0a180e52c8603149d0a8e52282a314912dce335866d0c5a2ac25b7c5ab00ca29325b4c0e90f212d662e688048e771cec26e429b85260a6c3738b5896cb0d341a382d496b31a7c3a7426d876a0f7c1f182d514920bdc143822d04d922ee3d0879f089e14b445d8968965b21a459649338ef21ddc42b48cd83da07ac45b46c1919a24ca35ac6c10d6913de24a84f696a7114c27b4b4f93e2238e4e088e2966b206440e8b2b8fca1f8c587c7790ef624fa53fc5f114fd2c0e33b86790d992bce28886690cd6179c53541a98aee011c0d44adf827a031c592813a927f24fc1664abb800e06cc521810f0aef06a40d7857702b120c612183d70529209604d80088d6b1ad433d451b84c6099c11782330386071c5a843558352290a17ec1d705f906b61aa851b062606b220dc83114910e564128a73072a0f6c20d4911883e244420e48f7919a23da555c347099d27fe50a89fe934326842964a8185d6078a0d5c1ab148529f60d68a42947f22ac335485990c2216203dc5f500f528f607e81388f2f1c1c3cb4a3b884211aa4e5cae701762cd45824991931627bc51449778fc21f8c3554935925a24d212ac87904a924ee1e08844926b133c417492d868a2d92488c3df099d23c6296862515e62672477c44708d1239638388d1884a12da462c4dd160611a245ec447088a20cc39a8993151a12d2458ca8d12e920ce26d883309b9131e06684c6834f2aac4ff41a5834a069c14d4825883e10741cf8b0a8e6f209452c443d898e293a1acc29b149108963f18aa282ff22c40004081800a001c03e407b80f6067452082250102231421e873702fe155c1ac88bd0366290a45ec2b303060674520882f11791cde03d819d14821cdc1d288bc8e6f089400b807b033a063c2a58736918f292428dc3e916a510f628d843c8d8f106c525451b918a14c4535851b0cd910f611280d5002e10f2357c8cd11c90fbe1f78a48844b2314112851b00f6067403f82b30d8e292c1d2841b0d5e06441b98a728ee70ec441546c780f6067436346af874a107a112c8c7118a1dcc11282b30d761abc33d86e704e11dce1598772919301d40378008918b01ec0ce88c514810a5e14b8a488dcb13dc27e86e50945231e03d819d14820d6433688c5915622f60dd8a4a8d8b29f40ea439b88fa136a1acc53114d601fa0cec0c90d8901ee03d80810a62))) (q (q (ReplayFast.packedGroup 6 0x1ffe3ff8a5a8ff31fe452c47fb8ff6296240fc84f14b51fce52c87f314b51ed63da8a5a8f631ec452b417582ea290a0bbc17714851f363e68a568f9f1f3c52b47938f2629623c4ca570f1229623dbc81f14b10a4e1498a488f5f1edc52d479594ae1ebc52d415382a6290a1d7c3af14b11e3652b878d14b10e863ca8a58832b0e84525417d832a05f2278c4f114a113be2778a5088ab293422a8a5088b311645284afb9676295a3faca5b0fea29623a6ca5114921d3452d485190a2296a3fbca5b0fee29621f9ca5b07e6290a3ebc7d714ad0d2652b834914890d3e52b834f14890d3652b834d14950d1e52b834714952a6654c8a4e8fa31f4452b47d38fa6295a35eca570d7a2932114c22914891ace52b86b314891f6e3ed8a568fab1f5452b46b794aa1adc52b46b994aa1ae452643ad94b20eb4523439f948e0e7c52543a394b20e8c5254aa9955229621d4ca590752292a208c41114950e761ce8a58872f0e5c525447588ea2932239c47314992b8657d8a5483c3078452341db948e076c52241df83be291a10fc21f148907760ee8a4688f711ec52646bf948a1afc52b46c98d92295a115c22b1489075e52281d7148d076652381d914890d2e522834b14950d165258345148929ce5228a73149529be52b8a6f14890d4652b8a4506a2292a35dca550d76291254aca9514a92a6e5268a9b14a913062608a4e898b1314527406d949a01b4520417382e6290a146c28d1491139e2738a508343068452144f389e6294207fca4901fe2902082ca49020a2902083ca51020e2902080ca5102022902271c4e314a103f652080fd1485043e524810f1485044e52481131485040e520810314850456528811514850446521811114a104265218a49021229022fac5f514a51e2e52b878b14b118ce5298a5b0c662942229ca5108a6293224ec49d14a112565288495149d13962728a5089d313a452844eb89d62942276c4ed14a1115e526845714a104365288a49021a2902550cae114b51d065288a550e82292208bca511492045c521410b94a229040858a428e7f296c524873f14a904ae0958a4085170a2c5244227844e2912093c12714810a965248a45054a290215cca4714820ae452a42af948e292c1578a448ed31da452a42a7949229541538a44857f295452282bf14810ab65248a55055a290215dca4b14820aec52242b3948e29541598a448827104c52545eb8bd6294a249ca4f0926294231cca5b0c722942313ca510c4e294a261c4c3149d12f625e8a4e897f12fc5274a9d94b6295c5508a528ccf199c52946698cd2294a23bc4771499167e529859f149929ae5268a6b14a511e623c8a4c88e311c452645a994ae16a452645a794a6169c52b446f88de29322d2ca530b4a29322d5ca4d14a616ac52b45ad8c961ef42d640d5949e035452340cb949e032c5204125824a2902134c269148d02fe05f8a468177291c05d8a40826304c452040c381862902091c123148102e605c8a408183030452745e994b217a4529476d8eda2952284ca4d14821424528450794a629442838a4c89c3138452844ff949e293427f8a508a23293c5298511149914765298a4d0a3a2902533ca53162a2952285ca5514a6142c528452194aa294c2908a408a1b294c528850d1481147e52a851f1481143e52a8a410a1e294232dc65b14a510262048a4a8cbb1974529476b8ed62952330c66114a51f663ec8a569097212c52d488f94ae294c4478a5a9137295c52c889b14a5222e52d8a5311162962453ca5714aa229c52548a594aa295c4528a529133295452b889914b1222652d8a571112296244eca5714b22274525488d9496296c4468a589143295452c88a11495225652a8a5b112a292a449ca5514b6224c529489f94aa294c44f8a589147292c52c88a314a522ae5258a531156295244bca4b14a6225c52d476f8ede2952365c7bd14cd16be3de845d0b5d093e22e87bd0eb61b2a0f2c24f03c91eee5248a9d14811d3e264875b105a1d3a3a9c82d0f751b3e22e875b041a1b3a22dc45d08b509e613c875b09921d4a3abc279099220b43ad87568ea309e43ad882d0ea11e663de879889f313e45284295852a2922358ca570d62293252fc4a714be2942401c807100529862648a608eb309e4264882d0eb11d5613c84c9105a1d6c3aa4805905a201242ec85d14b52abe52b8a5b155e294a429ca5914b6214c5244aa794ae296452d8aa714a5092e127824a848f091c52342498492291a122ca47048a2922126c279049920a64148a589047208c52c482190422962110c22114890a3e1478a48843b087452241ff949207fc5224209841a0822103c2071491082e13c820a840b08145244203840629221fdc279032a20b41fd43578f7a08341ab42439492090c523439994b20e6452547fd8ffa29621f0ca4b07c2296a0d1c1a31485102e2058a4a880f101c52543db94960f6c52d4291852229221ebca4907ae292a1eeca4b07ba2922426c84d14b5067e0cf8a42881f103c525440d881a292a1fcc27907fa20b41fc43f784f20ff40ca83f687eb296c52183f514910fbe1f78a4287db296c1f68a4287d3290c1f48a4887cf292c52183e714b50f9652583e514b50f8e5258a4307c629221efca4b07be290a1ecca4b07b2290a27ac4f514a113f627e8a509567294c52d8a411492) (ReplayFast.packedGroup 6 0x27944b04c17831a064c25f8397092e05f2597cb2f086130561cb817c97b318ac5ec4c138fbe2062606c13b181a04f2608c06d00e62c4400480bb0271303e4758bff181b03145884c0b818a0022604c0bb020204e24d1c9a30a59301e31984fc980b0c3c1ab82d107f5300e26d84ab08d5300605d80c5020e002245bc4b50906120445b4bff827604e405d8ae697fb15ac2e5853497f70e943634bf9956a045427e4bf782ea29ca418ca73040220c25fac4b5096e12042418425084e22da1fec91107fa2ada5f9c68504352fc61d2841e97df2fb43de83fd07ae1b1a5f6c41f083a0f742674beb87ba2c1a495c95d12552fa65e683d707ba1ef4583841e97cf071c4914be5897e06345f1c025087d2f860f6821897bf00e408d49239246099a5b7cb6f050d2f765ed8a9f0bd618ac3344bdb8cda19ac2fa85eb17b318c429a4bd797a62a7c5eac5eb0c4e19a25e9c66d0cd617d42f5862d0a692f465e683e116162c1c5e7c34d083d2f3620e86c7068e2c1a009c5430026050a5e5c385045e098a407c1c3101d24f649e82cc9793107c5758b06978f05dc53e4bc596161e5458384188b87170c2e7818e930f14cc2b5837594ea2ab41ba880292f306440c7801f029522f645e84dc8b5326e44de8a2513de261c4bc8469088e11142d449238436248c512891297870cb410c4af9942a2be20bfca1502fd2f061f38aac96df0a241198b6e977f189c29a4bbb87b22eea572c39112930b345728948977b0ea420f4b1b883e2bac58d83a305a92eee1ef82d4977305dc5d94bb7838e086a5dac7d7153e17a43fe8736976706440c7801f0da924565078914976319e43684baf86d609320f1c68d03c52eb62e584f897530f5c5d44bab89fa13e42e584a297530f7416a4ba787ca0d625d2c29706b20dc41254ba38daa20aa5d0c6eb06f209325cfc5d502f92e665cc8008819f02fc067800884d3090c1348a7304552e6605f8b9895fb033c57e4b9d8aa210fa5cdca7307ba105a5ccc24504e52e5e0698afc841b1a441064b958aa610f25c9c03b06452e462808b8f8e021d8a5c6c6a504112e2e3f986b097131dd43e54b878e3a1d925c2caa109f92e0e3f188189703191427d4b7f80d2086c3b28915141e27aa5bec59b0b321b225bbc9bd13db27bc4f6876496e728944914b7186821b225b7c2311199226644c8a8a96d715fc3364b65884212da5b1c0d100112d7e21084bc96b71b0451c4b598326024c0c74b538f3a1dd43e346bb95161aec2534b498bee2a645454a5983ae29625a1c6010bde14d2582c3b507820f0c0848358955714cc2b58a5e950302e4061800894b3091c137493b8e5a24ea52bc173035d295606287ba94a7091405d83f094a309dc53480c515ce00240ff822a8ea71d4c3ee46b98d722bd2526c86d14971e7c4234a49888a13522d4c4b7084616a2523c6e113d228944ef498b93de262a506ca0d141e28ca522c0a70269290e411882b0b8e201249bca19126e0b322d4c4b7096a109439a45a38b4616a429a46d585f615540a546d38daa19d436948b38d8e107c1eb8a728e8f29443a38a48905b294452c8b7314a51d6e52b8b6f14a513264168b58853713243ad8a49105a0a6a3deca5716ca292a136ca43148e09b452546ad94aa1ab452646b5949a1ad4522420d841a22ca22ec20d15010ff65258a471556295a13dc20d08ba09ea03dca55148e01ec52941ad94920ff43de81ad14852bd652a8af514912bae52b8a4316ee292a51fca55149628fc52948c9949a23245224a5b9496291452c8b8114851b0e3618a529483292c5b58a42833b294c5238a41033a2952399ca5116a62932253ca510e66295212aca55160a291208ec11d094e095452946e594a2129c3724a4f94b62bac52a45778aee290a0d4c1a91485231e4638a4285fb291417e8a4682f705ec52148319492292c4188a468837106c52344cf9496133c52349cb9482291452a89cb148d1dce52c8773148d0e565258a5b148a0e545234935948e292c52189351489131e5278a41098e291a32aca4314a6195452d41a5948606945244a3d948628f45204911948e292c4888a42925b292c521892d148920be5258a43105e291255dcabb14912c6e5258a5916c6290a56fca43149e2b7c520463594a6290c31a8a5089ef293c27b8a5094ff293c53f8a5296071d6c3de820d16050206106845d01012bce5278a5315e62932584cb09148d201e52d880714962c6c52941fd948e29240fe8a44967f295c52c8b5f148d2b0e52a8ac314ad298e5288a63149d2b9e5208ae714892c065268a511602293a59dcb49148523ae5208a4511d6290a592ca5716b629621dfc3bf14ad140e52a8a4914a2140c5274b1f9482290c5a18a50962b29145248a41167e290a4e6ca4f14a229044e68a429627292c58f8a40962329045928a4295732ae4529473d94aa296c39e8a5095e329545788a569617292c5858a5a960f2c1c5254ad994b6201c56c8a5295ff201c5298b1114b52bbe5778a4295bb29045898a529513296c5448a48958b2bfc52a479b900e1e6c52b4abf94822b745214abd957a295a1a9c20d07fa0d4a538ca49157e2902325ca41158a290a1f5ca5514920fac52d46058c96129c40386048e931d24528474394a21d0c52d474594921d1452d484f94e22952398ca5b0e622952400c80114b5)) (q (ReplayFast.packedGroup 6 0x298a527c519149e130c21e8139013a277409e4c7588a225bc503449b8a32126c3564c67803a006c2608c6704e1126e036807308ea002424d84c098cf1bb46334c73966e28243d54c6d83d231b25d7c271175e09da5c0c10b1701293e2fc81bf149d31c61c5860298df08cc12f4c6d83da1eaa07fc13d027203fc5734c6b95161cc43564c69838a086a527c519112a2a2c5278a9981962a62527c519112a2a2c527868b0e622a8406584c10b8a298409c4c678b8a1292632c70318c721d43b14c61912e30aa324c52f0a62151c324866498bf0e9c4154c5d9186260c2474bed97da22cc1a284ce988f19a4336862f0a8e16ba61bc065110d305633686690b962a7a5c9c03d1725277601c89dc97370a4c14c86a50e9d2d36025806d0b3211aa532c4530e6615ac23d4a2f8e321c545424a258fee209a50cc0c7017a00223a4c7610a3624ac4f947438e921d0c33d49318512086448a893089d71bfc0e384ea942f041c080800893c729ec4618a850fd614b2264c82110560dbc264472f8e5e27144f14a158a8210ca2fec5fd1391283e38a8762940b0e9413b4a03832630540c649f78e962a7c4ea49ef8c4e124c59449d58cda275433549e595da112c4a149e1827204f427689df820e040426089dd803a00224edc139027a041c080899d80e60022366c139027a040457346bf8c5a13a431385350a8e12f2350c47b0d3e1a2c366455790ea1bec3bb84eb8ebe26744f544e78e962a7c335402189d6155c27384f508a629fc26184bd0122008400444e78aae124c2738a6b14ca11ea2abc0450082155a275c62d09d6189c53f8535086a12f22abc4f509261254535847b0d1610d433d86a10a6912e642f876688ab1afc22b845508a629fc4ed80970926125425c800914d614d433d801f0d12155a4edca7f09f612f43138c468d7f13f427c8627097230da359c6bf0d6619ea4ecc58913af1e843e449d58c5a29fa4e9ca7f0a6a10ec21e49cf939e13f427d845708a6125c0048a7f13a310dc21e49cf8c5a189c53f8535139310d421e468d8a8e10f20f2c68d03c91a86350857c938f125435a49b588661eac4ff895e873f0e7c58442078532090c0fe8a73073e1052102c497098613ec27c857318a1077610382050012077416a4807912e201a1bac67906e9047643a811c92a30a8c5cd48ed92a223b2483c951120d247e4a8891e934726d44d149b3936a26ca4c0c9b5130125be4da896e92c726d44b148f5936a23d24bfc9e512fd25b64f2896c9207279448148d993ca2362486c9e51219271650289c8919f281446742cd940a0b3245cca05117127065028a0292d728144b54901940a24024a2ca19128922d650c88b48003286400049ad9432285a4b3ca1913ed23fe50c88fe928728544a1495d942a259a484ca1512110b9e4ae82e68ad327042b4498d938226324cbc9c1132d26ae4f789aa934f283c4d3499d941e2672186ca0f06191b8651286e08d0f289434345c1944a17021b3ca2506cd26a651789a8934b28bc4d24939945e24e201bca2f006d1b864ef86e09357278437049a993ba1b8234ec9db0d39269e4ec869c934b275c34e468793a21a1a4cfc9d50d0d26764e986868ce7273c3394945938e19ca4a1c9c50ce517064d585c0928326b42e04569935215a249cc9a70ad114b64d2852c919f267c29648b5933a14b21b3c94506cd0c364a1830c85cf250417342cd92720b3201bc8cf006d000645a80008e571cac5a6426d87b209b2403c2cf100d0dd6299837498b722244134ad98a662b6257fc53315fd2da63968b6897232e442854aa791122a9a08ec85f023930466088c0c90630a7441849878ade261a58dc89d16352ed644d8bb4948b02cc522464b8c2a192a52cc29d14b12dae2cb8b6a97370b4c5cd4a71878229c262cc6110d852b762cd8adc98af0cfc5364bd58a0e2f52616c88d18592fae1518bea91670a8c4594c0f8562303a5ffc2b117fd2fbe14f8bee97db0a7c5f64be985522fa262ac74b17d12f464488bd0872b0abc1ca48a9913622a249ac2af12692a7606589cc952f223c54e42a7854e2a5a529c2a114a52cee05c8b3a955f223c5574a69854229a25a5c57b1695314e1f182989783181c3088bc096c7044c00440c181822d8a628c5ff0bda14d2627cb0f0f9531361f1811706b1312e08880089893125c27c47b583d208621bac62f0f6a0dd2623c4350a6931163fb873697ab2f4c5ea8a6a9887152c29a4c418386086a616cc2d07460e645858a73083930ae6158c2c987f0c3c0c8819306e60bb416a4beb97d622cc1a28b06987b0e8c1cc82d49877215c3e44c398afe165c3354c3794d611ea60bcc17031d30d63368669186718a45354c318afe166c3364c2f80be07144914c2d883e1b1c1a58b0a916312dc458846a98572c1c1a283e1083930a62a5814a96cf12d45b384b6984f108c2354c178cd2173c0be4b3590c22cd25f2c5f917c92d363928673138a28544af8b4c97cb00e45f2811b0012006400e818d097e174c60b4be5813a026425f8be50aa60632612c6690cda15ac2d78c238a621922610c3310f91307e1f2829510aa0d6404d837904950dae1b5824a983b0dfc0c84b5b84661f84391884516b60a1a5aac673089e2d544e34c1b889e07e44b789b5121d30660f681e916a12fae20f8beb08390a561f2829492c3) (ReplayFast.packedGroup 6 0x2c4268fc381127905ee0bd82d49a37110c26e4c85904232144154d1982e606aa686c1bd017a06fc160499d80da2672102c1010409273602589cc99bb18ec08a815503610d9e1e3822f070a0d9a49fc7e50fc624fa5afc3c719191cae10d821903d6333225ec0cb03761caa04bcd170bee34543368c470a62152425e8821012e1ba4252472b99ba343428a8cf70e56345a579c78b10552756222858708d11da657d8aac8e572bcc05e82bd05820aac15b8cdd0ed2343428a8cf7014e275439585f706ea29fa395c06701d2048446f8b3d122a34545af85370b3a0d0c235821b038e0054395437586ea18bc368866b0cee261a4eac63313aa34643344af399ba343428a8cf70b9b1734579862f14fd337606581bb19ba346c05e8d0d0a2a33dc05382bd0556019c39680e90bf22d7a68ec79f0f4607ea68dcd0d0a2a33dc6774d1994fe12ec316856d09e9345e54b8a7f0c5e16843354d158cd219b431785ae98671ddc40b45cd95e630cc33642f58bee19a43368a6b0b9a172c41082f50d1e12f2689cccd04352d7e09086690cda237c303857f167a1eb4235847d16bd33766868cf70a2a3372688c1c30672086a687c0e301ba2bda686c1bd0195342e4158b79171134263fa88269a0b1e341d48bbb1a0a10643fd87bc9a0f190c5564d0597722ecc0ba88048f6b0cbc3da4d038f1a20aa680c6430a6933fe31e817719e32f1c02081ae8e131ddc3848cf099fb18f45e34cfb921a07ea67cc58513ad16463bc85910f9533de3b780bc946f11143d084dd108e265c51b46a38d4624f267ac85919e71ca45424cf1838e1a1a37bc2330dee098a673c72319cd33ae50688429967071c13346a3846229ea22ac8ff121508e60008239126d10e63518208817b02f40d98cb30a2a10e467888930c6e17e43344439817a06cc05e8cb30a2a33ac0dd8cef08aa337c2fc8c5517d619a42b585af196614545458bb115ea14c421c84bd087a025c2524cf1817a06ec6784cb199621b1a678ccb30a2a33ac5458455017a33bc6788759036624b64968b07105d33c66758cb30a2a02f40d98bdc99df06cc2fc8ced956a19a2675ccb3017a06ec4554ce992b61012673c2330dee1f843704ce5876a2dba671c7e1103133863ac8a8a99bf22ac28a8a3f0cda18c453f4b4997b219924e7cb4903f1115666f81bb017900860108455139d2efe3168bbe99bf32cc28a80bd115633760d9862b95e618c43158a7f14d619b266dc0af14ed01e6002800700f133663f1883e99af215c3e143678fca0d9a66ac3d1108d334e59b8ca68ddf2ba43774cd1843608640e388cc999f1f8c42246ef945a0a1c422822d0fbe1bba666c1c5038629da665c7770e122072399c6410e65332646381fc998f111c2248a85038e086c10a830103f53316554882a998707041bf827687e70fb41f982d489371f2424d846899832d240fd4cbf920e259265ec88503f532ee4b1890e99732c341ac4cb78ef632da63ec445089231f265bc3390f9532d6119826a996706f405e4bb18cee2ec231dc63b0c8214d2658c1a3031d32be20a8cad873e2eea655c77b16a31f943f08b5099531d046264ca78bc2176c2964ca59142296a651c681142932862198c9f92c2268264ec1ff02260d6264dc60f0c1624fa51dcb3d1475319e000817f12d2257c228866f0f3e28543e04b498002242a527ca910f962a144b18a14947b11143554519892e13ea24dc5650f5502f628c849b017a270236cc8450db2211a4e0cadf00da01cc50c8b11027102f624d8519138202f445286bf8d7e29fc2d086310cd51afe33686690c562a7a05ec9c118ce146424d8adf169222ac35f810907c604e420e86c7017a28641748ae7007a0d5c1ac829305a6213c12546bf8a32126c4e08adf147a02f45738b491156293c54586bf0eb31a7c36886770eb128f64e0851909362b7c51e81391933277464bc5f908792d2628c849b18ce2d2408480cb027123ce0a881fb121a23ca633c51909362b7c0668a3d02722c4408589dd18ce10f25a4ca4f078214641a0886d0b3a27040658b49192e0e2c2024c9792ae2de44a98ae9149e0f0428c849b068221b409c8b4911d60364588810b1522002c3968b6e9383270424d81bf192b229c649caeb160e2ada4e0c49b0a3206fc56f89c102120f8c09c80bd019a286401e803b06b20a4c1aa884f17070ddc12549c18a32126c527886b01962702599c3d91485270656f859911d604e404080d902162774308872d098210f423e85d709b62ccc32948f98bb62e0a0b8c171138223e2648c7271499323e179814a991b1f9442246d990ae1b7436c49e1827a04e4281c0730f750bd64108827097a154417a87988937032c2818519093604f2281c519036e27842818c8b914a320a281c9e1036e293c28c81b51156140c2fc8c2497cb189c54f49e1819614640da81b711562a2c34f8a4f0d7e1d6433b813d17ca04e235fc9d513c2031c50c8a17027600fc645862d14fe1afa645c66909762ca25a4c89f169132263e589330f91320e6418a8a990f1e1c219896313f532161b788048db31b641314c83909e2b0a51dca3b08793206345843e8237000c002811a98ff009421e4899914e129e2538a8a8d6f2264253c6b7094d31f657b85e10bb6268263dc1c504cd23b64768a0898f318dc3344a4f8196293a63bc4fd007e)))) (q (q (ReplayFast.packedGroup 6 0x9bc13b8823012a2e820d2c823104e0be434881a493af275c2964d438ef61f2a610c7a318411bd63f086f51a85351638386730fc2350e24087211355209609e81390072006c4124d41827604e40368a809a7f276c540806d020e04ea69ec72310b134ee1bf8b07074a0bfc3868cab8f2e2064655881c9a6f1c3c3968d369a73178c1d44d378a1e2a2a635c51f18d534d6212846a8e0f1c1c37a86729a6701545ab45818b0211a244cc2c11131346607a8b6e9a2b0f2449e48998a1e22621b2c70d06ca0e145ae8af7090602b425a43658e1a0d92686c72d16be2d7457b80ef0906136a4a7c70d1a190f4e1e982cd129d3436351825f04c20e140568a769a0f0b7416c881c96430a2459087649a03179453c49398b0a11143d08938931b26344f84cc787860f040844c858a422294336436584ce097c40c80ad06ca29da31ec63d07e606ba605c0bb18152e8e08581ae8d4708bc3514a2591122c945548a24970703241d88190962f20644938a288e7b29d4374873c959f175c5ba8ace94b316cc29e852c90b7145c44585cd1063345454b48058e0a1d8a3fec7bb0ffa0ab4427836b05251ff63dd82ad06b11a9638e871b022d007e1d4801e82f70424586835905261b9c125809f012a06bc0bd81388ceb0f8c154841c8aab27544d1828f921e331a023c5551055007e33a83e3114610641478047054617ec00f831305fb0d5c177882a803f19d42fd83e3008e0a8c154828f114610643fe8193014e1a940b98063064a007c40280090056044c0d8863717b22ad44348b2d0a6e27cc4f586af12322de409082fd0432037c0e181c51061201633a85fb07c6011c15182a9051e228c20c87fd0326029c352817700c60c9400f800b01a2201431b8bd9156a21a4596853713e627ac357891916f2048417e8219005e037c0e18831838e29ec48789fb1a3a1e1c3e148058362199c33481170a4a29aa3fec6a502ee05d42fd82ed06ae0c541898ba3028e2f6429a81b1051a341c41388050cee1b2c41546a58bf62ecc4154675808e06f4154457b81b204822bac7751055153608b81b089c32ad40d7445d956a199a147c89d008e0aa4147845d0f7a1f543fd87f70ffa06f42fd8c8486130c24019885a88bb0f8c21cc89d08310a3e1f18047113a0aa40de84190bf61f5439b42698aea15ec0d842218c7a3402101c7891045078645c88d6834b15343cc4185809a016453d404787c634341f18109082a1b1c446804714e606140d28354830b0d14539810907c606140d2c37704420a4a0c2c109035e15dc0d481a5007605ec09d404787c61b1c44e84150212007c0c2804706b21b9c04f83550626078412580070aed078618982d106ad05ee14d84e0808f06141f1801f082a042418880470871027e04f8b82808f0c440038047007a0d5409a837704960b54375817a830b0f8c363888d082a04241498c5306221a941048047007a0d540d88135027613845cd86e302ea0b540bdc2ef02f5007e1f183a7053e346400f81850526314c3528cc9037a10543638311111a08240018047007a06c409d84e1173619dc22e826e830b0a7c1d383e31a1a061433a83a707c60a7c00f8d19082a078422e8201819209da0f0c0c5026a077e00d8276830b0f8c1d3829f048e346433d818506b20804122824303be078416a820300110616123867b048a090c00f8d19053e0e9c1f1870f04d20b540c28277038207840048153051e2fec42f876513e6246420a82fd864a2c5a147c1390d8e06c4446874f09c109a633d83a703be080613b8185874e1b1c45181bd019105ee0c28828803f346414f83a707c6007c1218a730829007e00f829f074e0f8c1498c53161a08040ff800904d219ec3718a5902f509a60ed826e803f0a7c1d381d904de0f8c0ec8d33002e09a45868831003e0e9c1218247051e0b5433d879305f909a614f8269052534ce14f83a704ed20c6100829f04561a7c4184d1982120a7c1d383e31a1b06f4664c8a30d8d105e3de889d082d0bf66648a7305f9323e033846a984b182c30789a296c7043c5b14c158222346248bc91714212dee3298b7b152116b62d6893c97cb1ed439545ad92c610c228ac5450b5912f61198672865f2c1c20a430d865e07a43d1830c817b343428a80bd114a34cc25e4649867a086a25ec4bd182a130a2e5c66917ca19b217dc2fb0fb902f66868515097a172c6478d33017a311c21e40bd817a323c2e58d0d0a2a34cc25e843d0a8f19a43368c250a8e2f6205ec0bd0c92343428a8c8f1a660b043348cf7836a2ad2647c0bd0c920ab4686889f11260b0415c838b10be0afc19f83c1080a145425e8d33087a10844ab8b3d0b9601a444345cb9a1a145425e8cf71a6619a43368a6b0b4a172c2e784bf0322063421b8c8e8c9306ec3244cef97b619a42d28bd899bf05dc53546978d2e1f2247ac8f503a9312e5948bfd822a312a47ac8f5120919266868515115634cc32481b318f11a3631986688c9334cc68688ab0a2a12f4677868d098610f433686690c922ff2346cd331a1a22ac28a84bd19be19a43468bd89a6734342fc4cef9a1a22ac28a8cee9a0f0fd46834d3187ce341a697c219043607b40e38a849a5b0dfc4154d2b877607a41444a618fea2982694c3f31559349e0ba87bc9a4b2684026805915ed348e07981eb0511348609b843d086e) (q (ReplayFast.packedGroup 6 0x19a41548751112d125e0db870f04d229940df803f007600e40258505092e13a406589df0985125e05e84f703620f9c3a883e284d31b740df8a190a0a298c36e84c1092e125457384e909da286401080bd09ca141409c82a90ea206dc1f38c510c062e8c134817510062b1c36988908dbb286428285f914c5130636e85051432130c025870f098229944efc0210b3202f42eb850513bd299605e887f10f621bc4418cc10f121d0a4efc76513d627c459e89bf08d2194c22186bd8c0e2ca2260c5050042286426185f114321af464084c08dbb141450c89de8d7b0074260468b807200fc5944515817a21f444087891ba9139606584930a66141462884c289770d0c56b875e88db1b743f8412790322b4c41f40c783d6233446187e70a5900862368505018e049c01084bb036e042a25dc505024e11d60658136824f049c23a40c78a0a12ec0638a19142e01b409d44bb8a0a276a23ac46d0a0a26742398c4888df114c23d446d8a0a11b450b84ed018e10dc260446d8a0a11bc34586bd08da11d425d84c1092e267409b44bb8a0a286425d806d14ca11ec28a8a7e88eb141454c446f81961a7c33d84950a0a130421b84751ab511b6282847308ae11b42378a1909c91e9e46787a713892836506884689cb1304272847a9bd707b40f487a89bd32034422458b994e14b42c5865281e303c40f58b20888311ec35e84409bcf029c06c81369bcb1e345858de38752106236fc6df0462123a6adc5051ab5378623e84931bbf03d426d4c7383d207b46394ddd8f0e268c4fd4ddb8e0a132a6ecc5d908fe12d26ebc4810e4a136a0bcc179017206426eaccc1037e330444481bb1a2f145c68b4dd3867a1aca660c3a91981374638f84450c1a13726e7c3c5127937363ef882099832224301882a810f097c13380870d4633026e5c7f3104134a631b8d28839f0b6c0e74dc9857a10726e3c501097d371634f87509b87138c0d84dc19b52063a0fec1b70d71076e0eb81db175207f214ac85507ca0a541ac809b0dd6092a3a3c26104c60b7c0e941fd8e8e07f26dfc6731b7b1e8c59b491f8482247c3394dbb81b20a4a6dcc1b711552a1e15183dd161a1054149837f150d36de13381c10455039e0738b4f165936d60be818a9b6721d43b3455d800229ec4b48a85089e1ddc3d0855d0f811a86058805b024118b6283862d08a61a845818a5e9b6311ec34584408d7322ac35c4daf874a0a7c20a4dad90be22ac6d5c71b0ec5366605380b31b3136a62f58ab89a9312cc25a853d0861267e3f088408e1710940e3870b133e12dc13387750bae204c69646b994ce1ae46a44da78a8210c26a4c2ab15151c8e213842316de268c39146b78a161ada0e5c3370396086a679ca7b11862a144b88d4899af0dfc1d4870d0a351c8e3918cf2839f073c1728cd69b4b164c2354c278b26309a6d1c0230455069615b83a715161b9c37181a49b43175c2fc87010969367e3d0861f108d36763d183010f91366e4518bd49b330e940c841f39b0e2a140f98699127a1dec3e14c5f8bee228c62f4d978d321f226cac5010cd1364e12e8469128a25a42284d91814e02cc1d881929b1f0ea44134d7f81aa009a611c52f18452d3e5a78120946b1d8c4c684b68d8719945df85370b4a1b0c42c47999afe28d2365c6910d950be617c87989b1b174c0be49ed908a27b451a4d8b8892111c6604d89911e345a367c6770cf21b3a56dcadb0ec5361e198833b127936165148d7f95c61d7264fc4491189318e59a8a2915c6318a5f7c779193e28525cec61d088a23124a8c74b17dd1e4e48581f887370e6c377468f83b208aa106c795158e2ab43718abc804f17dc45183a7041a009a2e6c5110b99131637887110ebd10fe48a8b79043234743e1441788ce11a429c8432873f35fc55740a39286233447e8d82804f105c051802686f30abc1cf40a38bee228c62f882706f20b5417c83a10f2609dc14f8ba1000a028c26184c5087e1442106cc5f104e009c5d080050146130c26285110d1e2e72013c8a30bee209c62f827304ea0abc1068005004e131421e85d10dd2361220bc29f04e6091c12282cf17520a7c16985f71146105c13b8c5f12a21a441068799004e14c4262843d1b0b129428043ad83ae0eb413b4ce38de2338a6c1c219042a0b6c0ea4d8193da25626bfc6e30d612d8634d803516c10c0e4d089a312c22bdc5038433089a1a041814d7d8e36188426e4cb38dfe32ca6bdc6370ccd28f62238a3c9af3031c28989d09aef012c234899c962f1f941c28b1717952eae0038457175535d62f1870d096d35ce54081388223044452b45638c4e17ac33244f18f42158c42342b385662bf2277c4ef09e235ca68fc3871a3d35ce0d58319035d2c7e001807315022c7a6b8c9a112c210c26b7c2bf11d535b66b686650bd614d26b6c5f50cc935ae2f5817703192eb65d684fc9ad32de44ab4d678b9205f26b2c9671401358e06482729ac323bc24d4b5780ae2d5a6afc4d509b600c42274d5d8f0e347448489f49ab7285c09b4d59814e04da6abc93d199a29ec05a82669aab0e2449e4d53815629ea1b8c6c7083e0c3c1b84b5396f22d4a6a8c895057a30aa6a7c79515f62d0c5124d4d838e1c2c1304d15879e34521b8c37107f5352e213846a834b06941374d4988a210942334d47848e0a6204ac2eb05de) (ReplayFast.packedGroup 6 0x268a3abc2b90a3e30423aacafb1a511c8e33381af02ee2a7a33cc7570cf21d5222fc4250e450c0e22f830282f705ec16a470b931e1c2a2aec8610ab929fe1a28a8694cb335c1d24a639a760ea252ec8611955276e43b8b7a8a8f151c4ed4a378c3628da04bc0970b99295644e8d048c7f218c31f4a4990c232220f1c00503c5069645081a4941f36842fd49ef9b5a225a4f2c68117dd27764408a5c85eb144417a49db988e2a5a25cc4b91155081e157820693a715b455549cd816635624e0c86319c5131643184c493031c7469b49398c3624e2186c3cd0619216e2fb885a91f3219447c46138c262f02403c533100d23464478d169113142469f48538a122c7a35fc5170d7d1ffe44b8c788ff714bc66e47d1855632a2315c5110c551ec628089ee89cb140427240ff854a03fa3ccc50913b51e2628989c08d232b0461f411d90ee047217cc69105f10bc61bd8b9e84931e7459c41e385e209240f142f185e209261248ac28ed3231c178c2f104e5162e3088415076a2eec1f1884505ae2d7c10a87e30fc207a449e8b371302162c2478a48842b1b0448c8215050607043a9c22d07e11d0e3b387650e021c7c01042f185e209c237ec88f0c6e19aa379cb1106a91bbe1e08d8108091b3e52a813a8d4f1bcc50744a78572143c253467b8572148409e463f8e362e3a31cc3f9035d189e1f982d506da06ba2becb770ca5078e0f182708aa31f443ff8ac68a0b1bbc4f344c18dfa234222cc5cb105a17a454f443b913a10ec2608c3d08b206dc599445988762274411843b08b213060db83de88b31fec3de86e90ff222740db867902162adc15d86cf0a121ccc2d1875288771e340db8bba87ef1c743cc8cd4840b2d0c10242038fee2b1a080c1011112080c3c687890f161d0c6a78aad16160fcc3e98743155a29d442987f30fea1fdc1fb867b0a6a0c6422c42038876080a22dc5d71055080e080845b0982080c44487f70a0a06fc28cc419036e0f9a282c1bf0f79080e4448a7504061d0a260c88915f61e5429a8b4315521fd439b445b91121804415843b837e0ea21cec39d188908165548736820306dc322403997e610c2010c0cb004202f408080390a0a0814001843b021627342cc81bf027204dc15a801d08b613b43b389eb167a11a422184fd0c0e2b3c21e445b817a21ec22d445988b215f224ac78d1ba9116e05e885f10de21fc22d8dd50b2e1e3429a8b0b0c7e1da222dc6390a66124c3fa84f514ea1a9c22d443b836e0402113c43d0aa220aa102c0390a0a08146ad843b0a0a285c09c81010072002401f84f9175a11f424a84c1036e190431d8c510a6e189c0c9818d034606fc11344e9884210f2113c37f017a040443780210b32012c11382b505522c1c1d484110e3a1d945c9870313d227ac2748b731446339c59e87b111f235dc5a6867b0cfa279428c46278a0a2e5228cc95f0866071400882668983191431f8c5114fe14d221dca170072141428c84c0820300e428280cb020218cc28c843b13b913063138008887714142fc81010c6619a444b843b003206d454e443b820214142fc86330a32032c21d84c114ca130a260c5050bf204043198665019600e40858d6b09fa15b429a443b81961414297853113a5040608084c119ee032c01c85050a3210ec4eeca170012356c313c03f09f910ee21d8519098217e406582270a0a02f4313810d13ba04f416183b1087a00940c949dd8bf2277400c8a651b8d189e28c85f9019600e4282813709f60064532443b8a0a17e40658039021631dc54e41018bf2032c01c8505017a04040858ab5153a189c09c851909fa19a4332803f153e002445780190826064a080c5f90196141426185050bf210ec50b8101019631fc532443b8bf2032c01c8505026e10ec28c84fb09fa299401f8019001110ee28280cb026e00e42fc8bbf14c610ec53fcb9514cb064c0c6836d1b1910ee27c8dc7007e10ec0044a638a0a032c01c8204844f089c28280cb0a290c5e18b831f155928561278bae93ef2e841f8424f8cee19e412749df821a0a9409d46cd911617dc3344227819614141138137036a042a113c505044e1b3236ec59d1911189e249862709f51a366e688448a3300e428281010a3117c62d985e78b7620622cbc78b1ba900e634f80388a2b0aec36644ed817a2dd421e44e9817a1d944f58b79068627644f989190b3a2cf42358bf30f96086c00a8a1512be15045768d110f6a11a44f484bb03d6364c63386a3091a1fac37044c18bf2032c28288a3075213045e981930a962efa272c9f70e96189c2f38668898317dc4518668892f065c22885610aca211a0cbc03500620a2201cc039153a032c0cb41b985120a1c0f68cb4832f13a401084c10b2e02f40dc84e5092e00e43878505027a356c09b82b505520aec00580d909da1d9426189f313e2175c36089bf0ca618540cb87430cfa2dba274c1b909ca14140db89f6837306e4260c0390a0a032c2fc813709da130a24bc0bd14ca125c43884c10e85125e42f8505017a27dc43a88690bee1a3201cc039092d130605e88710a29125e24b8ab50db909a60fd88850ce500e62828497007213a45df85f10196130a01cc2690a0a00e424b803f09ee130236ec50504d200fc01c84f7092e00ec05e81b1019617e409c828b0cd21d4442644c1817a06d406585f90272))) (q (q (ReplayFast.packedGroup 6 0x1c0c52482ff185e282c5098b730d8229943378b6e8b87173c20f85c305da25e2317c913125e344410d879107ef071c60c4189950200ac06580a7068603d42ce806907ee36e41608a8b0e1e1a7c3ac86d10cfa1a240c48913125e25d44c98d1117c21ed410d846b038a0f2e2118b6f150e373a0c4c0f500d2029c1fb8db915161c3c5ce8b73151a062449881ed03d22994363881f10a2208c33487030bae2d9a0c4c069014e03d41da83cb0d8e06245328669088e181c4624573868627a44f98b7312321b045f087b5043629940e28ce50d8d0fde03480f50e3e1c142738b9d099627a44f389eb151a2cc459e8b6708d6175c25486690c0e136a113c043088201141a180f5027a0b0438f83f70b3a01a45ce84e70aba089c4f989eb12321b0459e8b791a221ed4634821b04322d5c23586a3038e0a1c1e28c73166e1f243e389fd10ea15043c342278e3e132c632870516ea0ea4113885a8abb0c8c59644e790be225c1918b4687ef010c2208045027a0b0438f80f509ce217c45188970e06050431083d116262d6c4f989e713d60fdc07889190d822cc45bc879f0f220a1c26e83390462157402f8d1089cf117c334866d14d616942e78191031a06540a5445f9b5217d42fc859f0cd615cc6d844418186046c09b40458e96010c02282c102e216ac336866b1b5217d42fc8573088105c6178874b064605c45a384cb08221ef44318b75176a19b2178ca971b5217ac31784e682e305c41918b470996218c5ba882710561b54178432387a201a438f80f513e627ac48c86c1167a1e443dc8d2305120a1c07082310e560cdc60c86a3085209560b4846a82e30f44310871f01ea0dfc1d48407160e1c0c43182ff09960fdc59089f313ce1e7434c81e711f61b045988a2d0e920c8c3c8861d09b62114044814d1bd616f40b8819a808b04ec09e8a81008a00ac06580a717a20f44396874b008603d40f283250fb619b42eb85fb1b5217d43818559088209460348b671262263c0f681e912562464360851b0436094414341e58196029c5e883d10e5a18843a580f5083e2ef41bf8b0703121c0c17f866d0afe16ac54f80690b622e7446284470e922994490892515d22cf422f8af080870aec09d813d02360324540804304aa0d443a581e484ab0aec09e8a810056032c0648c6107a21cb431080f504aa2a6c43487050ec60fdc4f989e70f421e7c3d186c116620a2460d8d7c84ab0aec09e8a810056032c064813b0236318439680f50e1236e412a47098b3a0f44396862101ea21a4382876307ee2c844f989e713d61e7c3d181f90d822cc45168b7912161e4407084db108a26b44a2893708fe2e5419d8a9084ab167415d813b027a2a04021802b019603240538c610c42095436b81e5064a0d14539834b160e1b1c1b987090cd2308c4bc47098bae17ec6d487030ab22d9c4c2898916622de426d847f1491079615d841f045606540f246df996e01a459b846b084614b230ec61d16d91b6e38c869b1641137e07a83d10e36188443a80f116421d0c0f681e913e6279c3608b31145a0a1c26e84db16be367c42286db011e08fc48d896b059a22e44e2844f039210a42ab442f884a1c2219cc8750e021c743af89f30d8227a414382890f7203840f58c190d4610b438441418e3621d4381875f13d227cc4f389eb166228b45bc86c10c420f4407a8d2319aa2d7c6cf884516b60a1c3dc879f0fc62cac118814109be22ec5aa855d085e1c220a0c231199a1b7c62e897d059a233c1c6833902820b9a275c0f50c421c7443483d101e21d9459089f313ce07b43608b31145a0a1c070879109b6367c42282310b7a13aa2c6c58d0bbe194a275c7ef143622e44e288cf0efa10bc2754c7f81d63334109827d04c11ba634f827889eb1ba427a40e184661c5414340db81c2036c53d4439875210e263cc22d1b752ac63178ab098ef19ac33385250bed319e3808db291ab0f1c49e4717855e0ed45dd8409050e075c3a940fb8002230c53d88d50ce628bc38b80fa989309141494c4780ba00542354c4594f61a8c48287a303a61a0c3e04bc1802a2f0261fc53d17df1de440e45e78bb6179c3294bc1815e099a3d7c7af1a612eb6071805102412e7e69e8cf4942b076450a4771811a1dc25cac6db0fdd2e4e4b4849696f7101c5bbcd0317752d663cf8450969b03a40904acb9596194a521c67714852cce3a5841c81a7070413b402381a6008c1f84b2788fa12fa58fca8d144612dc40a877708612bbe60c821895af045c3a08c528e1b11fc2418a788e071c3438180bc95a70b1400f45f3915637221d0c00502310bde1da840f17760f8c17b871d164e08aa023cbd90be6228c1d483a102ea011c0c743a187522f642f988a310562b4c1d08bba95a7228c5ec85f30c6e0ea441585490cda2b5c29b8ab50c0e378c36383250f7a29cc098806315a6237446d88df11c61abc5b98b31122a27c459680bd05560adc53380e90e5a2f84385883295af011c0c94ad395a60aac15e80e900c60482569cbd90a6e18dc30388a3003e1c6c0748121009a019402c80630c5624d438284cb13e6279c3608b31145a1e4426e8dd709b611fc24188c3143e14b43f78565109220fc1da886906a2378a178c18f16b20bc2555c22f076e0a1a54ec6f9090212d254ccaef158d00de2248057006d2a1e419861d0c32) (ReplayFast.packedGroup 6 0x21e3cf87a30bbe17642f1864d15da268c4fa80870f0e215c0e182e118dd021e1a18671038e1dfc6978213127a014c02f808703130f1c0b8c361108905b615d888882b70c7c354820a818b0ad406241578eea1f720a0c3dd05260c4420e40c58f32142460480c5133a285c09d413388ae056208dcb07112210643de834d02ea06440c585770a9e000c0a5409d963621ec2f186530c222f4201cc7050e3e02744d089a312c200e42408d2e807312d425880b50071027623f8dd909b612c404280b501e62fcc597409b93e226fc4f38a2d1662032c3c485130136175c62886530afe166c04e8b11026e2674036817301c20ed41f384070816103c59c818b0f3a1b543ee40e1962215dc0ab86f2813b144c0398437026e11ec06c8d1a8137144c06589e7166227cc47b8099026e036458884db086e2c9a04cc7890196012c4ce8073167605cc09f86d5032210442038195160e104c379814b029a0c842a587dd0686166c0b54045932e27c2021c0cb0a2604f200ec1b701ea010c025801d017a36e4160852115161c3c022806b18c201c45738077152a08a44e58a810c42107c5de8139032a1c0c43080990136175c334818d1846052a04dc59d118a111c2248a631452262c4ca88cb18062fd2022c01d0a4236e41608a8b0e1e02f4021804b01ea0114570899d00e6350463586ad08f20d0c05c809901360f4436b866d044e175c2fd85f510c224c40f6862f1446298c20f818b05da052a022c01d0a4236e41608a8b0e1e02f402180f501022f7c0ce8139014e2a040c481e500560bc45e68ac3064a1f6c3ea83d115821b8c33688230bae36a4381855904a10076021809d008a0ad4099812d01c20204273811b0bf2173c191855d099605c400e84ec81c3010c02282b5013a038438f804b01ea0bd44f989190d82170a022c09d01c21c7c021804b008a267428e80731a82020c05c80990136089c0a08191031617d40a582d1059e0bb4197841f07f6225a0a0c3a90e0605041a1887509761d7c0f589f3118624646344141960e0ea428e874b179a16ac30e834706361e6a04ec0e10e3e010c02580f5057601ac630807115ce01dc540862107a219e404e808305760e941b984410722217c451859d17fe231428b84490e02230c3ae8427168a27aa070c71f008603d421680e100d631840388ae700ee2a0431083d102820e941b9844110be228c2ce839117fe145c331870103221d740b689f313ce27ac47d8b3116f2066c26f8dd702b629221c8c099013606440c583f10bea05f60eb814a8283010c0708077085a318433c83d10c4201ac5408ae70e3e03d404ec39b027202740a0870502fa0d443a58bbd10c61d8c28286b2828317e426140e1885a010c022899d0a3a350405c80990136089c07085f90b9a18740c88141075103862168043008a267405c851d1a82026c11380830e3e012c07a8ddb13d227cc5b989190d820f14070839117a1089e1d28272808b010c04084eb0a2e04bc1e583a5044e01145f886c70d220c3c2f5835705a20bb46da4227874a089a1e5c7050796132c1918bd089d7010c0408bdf0272032408d80ca885b1c7c02182bb056a04cc096842d133227cc17a808109ce046c26585f90e06173c33684c309d618846f08a9e85eb010c09982b50576376c2fc85cd0c3a050445182f4885b010c0968133056a0aec38f804b01ea24ac48c86c1078a18644ce80830c520384178839186862f92070c70501ea1c7c1e283d10f72348c0708289050e33340f686730396132c57c86a31aae27a44a380b5085a0e445468687102612da314c3c50bf217343dc872b068618763a585ab0cd9173644b85cc8c331c7c02580f50102139c08d85f90cd219b4303857f118a111c2e783d10646038426586ff0ce5173e3368669106218a42a58a0282371c141e584cb06460bc2021c0f50086148428b851d0e3e046c15d82b500d21c1426589f313ce27ac48c86c116622cf430e84df0b86309c29645c3878a15cc2e1832d166d0f161e28a828b87086c10c81c7038a07a45b783c5166d15ce19b8c4089bf11fc30c84da87971c1426589eb167a279c59889f30d822464034871f01ea0d0c2ce8d110f6a2f846348d35079611aa08dc0430a421c7c28e851701ea046c382839b00d2139c26589f313d60c8c48c86c1167a2f441a1859d18d234d42b98b6f015a0f145f2439b8a421c7c28e851701ea318431083d10cf205f41a8874b177a218c5c789e70d662cc41cd417d8c421c7c07a859d0e12015464f411b8086148438f851d0a2e03d41d280c9026a046c0be8c610c420f44220886906e6228c331870103221d740b689f313ce27ac47d8b3116f2066c6eb84db02b611fc36e4373874a2fc43638a7306961a441b985f508bf052c0c5444186a21d2c20f417d81920e940be82278e962f441b8827282fb03241d2804517e21b1c348830f0bd60d5c16882ed031602640be40458a42228c26f88968087010c15a80c90279010e2208043008a089c05380cb0312117c16085c288bf03d438284cb13d22dcc22f88a3112e2f2c40783d10671117e38284cb13d62de44f38b31068603d422f86690cda30c43038a6b1bae16c43148a4909d5170e0218441008a089c0c480cb014e0d0c07a8db9151631ac22f870f0d5a0f44334866d18621b5c6118a6b0b62170c1bf83a9160e)) (q (ReplayFast.packedGroup 6 0x224420c43378b561d2c2fc85110cd9038e0de80e30ec903ee3a5862a81c71c7c38e8633112e1d9c38085f91b29036e517871501b6037407180fa86670eec193840485bb30f43ca83e1158d0b6e15d841c85b318846ef409d86660b6c16e82d905ae0c9419d833709be2eec2738a95085a178c380887b103a28ac4df86530c0e06f415d8bd1013a1054325810b0222060c573813489cf2eec3a5841d126a17cc15182bb0e0602cc133892916e6249c47189e91452139c4318b1c89cf02cc5dd874b0c6e139c2eb86670e461d6c2bd44e78e06206c3ef8bc5158d137e19b833b05ae0c940db874b09be2ea4151841c89bf0cdc19d8a95064a0cec0db874b066e06cc15d841d05ae2c2c26f870110c61c746c28d0689bf175c2f181b30e962fac00e850d0b95123e2128686891b11142ad8468890b0b0423ccab715d630f221dc0611a9505be294878713ea250c0bf8af90fd612340b785c0885b06fc01c440f8a62191c0d743fb81922e0c09a83f782e626721eac71b10090f2e28f82ad1a810f160588d5287370ccc1948b3685930b2433887130de21fa43c2876315a2205a1c9c71f050d0e4649b894d07a90dce1c18389166d0d9e54684b509620d9c5468a2309621a0440a4367816210c21b0c3831aa90ce614e8afd17310c8e57c8392863f1c0438a86a70fce121452342fb8c0e185462542f1816a31ea124c08d0b7229e20a3c00701fa15da01cc2490072166c3ec4039837a166c124834d036e2eec5e687bd02ea0d1c58385990afe00e44bc818f0322051c2a98a81025a04c4379804908f500e617d8ac50b362fa42cc80870e3e09241a681b717762f3415a87bd02ea0d1c1a883250b1e160c2eb8b7505e221ec3b189e913e6279c546891916620c6c6288abf02ce181c01c431b95f6190c56388010d610bc63fb8b4305e2190c56342fb958a166c5f48599010e1c7c124834d036e2eec5e682b50f7a05d41a38b0706a20c942c7858310de192c17d89790bae2dd43b189e913e6279c04d8a8d12322cc40b3803885f714bc2988647157d0bc63e78afb040909262cd82f1112209241d2851885eb0f9c20c42498b360bc44488ac5049221ec5be85990b1e160c381876713d227cc4f38a8d12322cc40db8167037a05a4328864f010e2fa401c871f01350bc62cc82f5037a0bc40db8ac50e36092443d876513e624641548b7d07c6042414d81e702ce05a410c42f18c222b1438d824910f616645be858f0b0606dc3a189e913e6279c04d8a8d12322cc42f1816702d200e410d82b50192070450242498b32166c3588ac50afe2274178886f05f61c6c0de8be9003a10e41da8bbb0eca1e344f387dd145a092217dc59905eb06f404342f1913a1fcc1788de50fb90bc63ca8afb0f9a0812173c89107ce05e2165c3e31b5d09461f38891083908a64158a55104d089e6ec8d71096d07de2b9821b07ee08620e4c0df16ce17745514199856e2fea02ecbdb19de167c6d440518e4e16d442b84471346233c50e897d091e12b4254805108ce25ec4b988cb0d5e246451689a5142201745a681990337039409041999346243c436870d03ee0cfc350821b0f8613340e48ddd165620fa02ec86d0b6a0b2c1de832b10821f0c4048b9480a3014402e870c820300140a54087810e058c0db8100831b02d40568a7a82f310641068b06820305e444482c1010e058c085818d0752040421d8de30f7a05d40d7863b0c022bca0c6c853021605e444482c1010e058c01080c50e0a05b4284887b0bc606640368457026e029c3b389e903362a342bf818c833727a44f88a8d137e12d4329847d0d79066601085e3058221ec085870505522a04004813702e6012c105871d03321d8c4f889bf0336194a105c3e703cb1914088419982e6020c5408021058221ec085870505521c743b189f313ce246451681990337181c3258c1507be101c0ac8605032106662bf8b5f02d206641da840708162eec423818b0f3a0bea0ccc57705fe1caa0bcc8890582021c0b18021018a1c14154885f1122103c209889d0e3a178c3b189e913e22a344df81b70216214c0bc86530afe0634540800902e604440c8818b0a9e18ea0c6c509004201b422b813708f6029c5b2417990a6042c28480210c0e05e432541638e962f52043c021018a22241608705055205b41a1808717aa366c42f88970e3a2c4c4f489f313ce27ac5b989190d8228b45bc818d07a206640cd80d90f220a2414387b9067207ac1188ccd1a2232dc3bd838d02c60b9a0cdc3d10e3a2f5442f80210e0a142409b819b014e2a042b1880f179600ac2bf83390f921e8c63f419987a21c74025899d043608643da8c690106071c0f58ccd16de2d7c0cc8366833729ac2848021026e18b45408da908ae1b0c23d81c70842155a0c6c88917aa103c284802102162ad4429817909c1021e2848021036e042c429808707ce19145d18179822205dc00484570dc9021e062816d11120aa41608021036e042c43f859b06861c143b389eb16f21f243e589f1137e279c51689f30d8224644f48a23151a2dcc284871d13b21e7c043865314c6063429b87790a8212dc25880a708fa04dc399899d168605e429a418d906e20ec30587a3151a008461289a112fe0634338877f0d0224f425b84b10f220214248418d91b2215c0dc82330dc20a0c3b881eb01f1) (ReplayFast.packedGroup 6 0x122e0da8026882f009c1e98417037e0b7220bc02709160f4c065802100d20cf405e84170e3e2d1c4f989e713d624644ad8a2d167a154c10c89d5037e145c46885f9078210141bf8373032228240bb8deb153e31644234417804e122c1e980cb004201a419e80bd021206fc28b88d102721c6c150876516fe0e2c0e281c3038e27cc4f5891912b62cf410c840507720ef45ae890d12c2105c223844903f5122e05e885f10fa21c44418bdd0c06125431b8d4f07e62a9c33343d38376009a16ec89b0d7d08ee5798bd8810b022426d808b010a098a044c089011e098a0a8c88f1af5025e2808634804f0544013823b05ba00841e985f71146145c33685470cd215ac2d78c23012e10f21e9c1b704750b760d9823b804e054405e82dd047621fc43485f70a2e1ffa11dc151017a007c16e80210e3e009c1a1859d00d22dfc5a389f313d6246459e8b7908d61f2c5f9801504750b760a880bd003e06f445182dd07ce35fc162839987521b1a16ec0bd004e0d0c2ce815100d221a438e8b7f0eca27cc4f58919167a2de461b8c470f962fcc11dc2e504071504643402784760e64010801d02a2227401383e70b2e3754110820308321edc16e4203913a1ef43e78202804f0e640a8889d0d7e00e4013823b017a008438f806910de1d944f989eb11ee246459e8603075215cc4ea8b7707a5009e1cc8151113a0e9c06682b5004e10ce0db8ab6873302f411d8151113a0e6416281b308f10e660a8889d074e06f42fb8c5f167e1e2c0d98bbb17b2199c3eb84188477054444e823b17d10dae20e83990f7908ee0a880bd02af06cc00f415180d202f40ab84cf10ea16741a1815100421d0c38f89e913e627ac5bf8919167a2de42a98be108d6275465b87cb002a27946518a4f0fce122c4af86f10dc208ec57c41518366133c1a1859d017a21d40ab806901c605444f989eb0d5e246459e8b7917c231a42738c3708d22a443e48591086615944af895d02fe02a4228415186d6133c1a1859d017a21d40ab80690bf203541d280e3032627cc4f5813f11ee246459e8b7902d6154c273821b08d232dc548856702a2311c47a44cf82ae0dac3a584cf0042007435f44cf86d602f40ab84cf058a06cc3a58c92899f06cc267444d889a11a2267c36b051f1d2c2fc80d5074a06440bb8175153e1ef433381a30831055e1b58069017a0a3c43a859d0686055c01084df0e0636cc4f989eb12322cf45bc8c69043211ac12e8b5715221f242c884cf0865137e1548517019a04f409c808119310a3e1b5874b17d2055e0d981570686167405e887500d20a3c3818db313e627ac48c8b3d16f20864634846b08d22a443e4859104ba10cc01a84cf86160b264af890903f50a3e0ab836b053e02f41a1859d07c601a42fc80d5074a36bc5fd819305da225c09f835705fe0c4c1478b2d13e627ac47b8919167a05ac10c8b5713aa23bc479428f956a15320abc36b017a055c43186370e960f8c2fc8c550cce1c8c54f828d022633f45a58aac82af055c05e836b12a21c0c3a586bf09ca0f8c034876713d227cc4f58b7314461abc47b8919167a15cc235846916ae27542fc83d306fe2c1c5e082ff015229ec4fd828f127a0b243f4853d103102a605480df02410f4e20c83250f7a08641ad81750612063c09f816a82af02f41b5874b0afe055c43186370bf2199a0abc5930b0e15fc05e836b12a21c0c3a584e507c601a43b389e913e6279c5118919145a15cc2fc8c550cce181c31b871b07a60dfc583841105fe24fc41f88170f3a055a1e9c36b09ca02f42bf874b0d7e17e433386370e36181c03487030ece27cc48c81690436071410c89e7145a1abc2c9858708321ef41ad81750322029c06081210056037c4618ccd0a5a0c1418587e310910dae0db80bd10f600e403481bd00420dac3a1871f13d627c459e8b79137e11ac4ea83d306862dfc3e5801513ca176c304865287a702f4034836b037a21ec3a189f31232154c010803913d62cf4234844713aa2d5c23586c10e3e032c26783e711222f4415a85730aaa2c1c08d84df0a3203645888bf30f7a002c1ad83d316dd15560de8bd1056a1c0c44889f1137e27a45118b73017a21ec01c83470f2a14641bf85e70a360044351825f038e15542f08ca08aab27c44df89e91446194c40c86071591133e05e806906d606f443d874313e624642a9802113d62cf44ea89f1137e279c516871f007218442678b5f0ca615cc669455383d22f0a267c0bd10f60dac0de874313e226fc01c80210c22194c2eb89e7145a2cc44f986c10e3e032c03482b5074a06440c981750f7a10542c580ef04d90dae0de80cb004202f443d803900d20aa408481350102154c1a18141115a0dac381876713e627ac48c8b3d16f20864634846b11de275454885910f920c2c4da436b87c636bc1b5835705d6133a1b5c3e306260c440d8884b174d050608483e305522fec3638675160e0c440a083590dce0daa2a9c3e310f600e40348bd10c22150c3818acf0ece27cc4f589f112322cf44df84690ca6176c2f085550dae2e6c04f836b0321150e1f18daf0f7a0d1c20dc1750352106a252c0d5032205dc25284c28a13154c5f14505855204e409e801b0f7513fe5488432899f0a7c267827689db13fc2614209807a0822275c0130a86266a273c1eb00a6086226fc3250686))))) (q (q (q (ReplayFast.packedGroup 6 0x157438e80e900461674434876513e627ac35786c1167a2de4054812116d211a4057844914f620ac6c38b88804706ec0de85f90012228c2ae83a90af602f2004c1bd0bf206ec0328309004e02f400483e7112e18dc2ab8beb126a15743338195160e1c0c074871f0afe201c011887518ca16bc4f489f313ce27ac29b8a230d5e2cc459e8b79091a02a40908c3713aa11a426d80af060616f42da8818804717e431b866702a62a7c67f80c0801306f40dd8065061202f443180230e3a00241d28b070e060bfc3b189e913e627ac5b986af0d822cf45bc824f0b3a30dc2348bc101a202a45b4844914f6361c6a1893c81a306545dd85f909d203440c18bfd09c1093e05e886300461c740dd8009074a1c0c3b189e7145a2cc44f986af160e0bfc0ca8bbb037a17e4032874b09ca03a40548121014e02bc0a9860717b2137429b8447089229ec57b8a07088a26843d48cd882a7199c3918a9f0b4e35ac5e3814b00820e82004c0bd00461c7443181bd03760194184828f0b3a093c3b2870313d227cc4f58b7314461abc3608b3d16f230dc2348bc1187e00240548b69089229ec0bf8d8712be13fa004c0bd004606ec0de828f049e1c0c431871d0eca27a45b9830913d62cf461b8bc100ca16742348b7913ce28b44f986c10d5e17e40138ab50ab60f4c088800905aa140406880c117fa054c0d84501817a06f42fc886300460a3c38e876513d62cf461b84e98a0213a2004c2d70012029c5d6812104ce098c06e8c44801306440c9817700110a3e05e80230e3a218c0de85f90376019401383510e960a3c27284190e0603a43b189f30d5e0484053819102ee068c27bca9f0ccd008e05e8863037a06ec0328309004e0f8c1518beb18aa008c2ce83a5072e2c1c3818b0d097227a44f989eb16e6288c3578b3d186e11a45e08c3f088613dc05489d508922bdc0bf89a112be1f8c651881689ef045c55a8501022213dc12582928b071e54553457b913620ac413878b176617545ec8a9f18ed159e144840503ce0c9411540098292051429a87fb0011088e5dd8b11082a088c09a454785760d4465743098a8e0c2401382bb00420dfc05e80cb02fa23ac28b85670c06067e0c8817302ea2b9c5398135033e10522b3c37f0a9a1c7c01c82bb105e217c1c287030ec6279c4f589f1145a2de44df8567115a0f9c20a832514e60d143e587c902ea204c0a3865315ce18243068135161e0364183830b1641159e01c837f06a22f4420a8611076a37a4329454d87c6125458a8a73068a2b9c0ba81468613151c010837f004e02f40df8517181e0e2c1c3838118e20b7429e80cb0322064c44083410e362cb407f8173027e16744f989eb07822b9c47b86c116f211d467c87c901b22c443d18b210726002c18486a300aa05aa0bec0cb0562153409a807115ce05cc0c8818b0bfe05f413b454d85622e5c588454783760dfc01380bd0a8e06f42ab88690a99155e2fc83e7112e18dc2b384188a9b0dfc0dd8547004602f40de824f0bf2167403280270e3a1d944f989eb0d5e1b0459e84690aae228c2ae80e90a9a02a4477844902420f340578257139e0a122aec50119d9155e05e854703761674032837f00461c743b289eb167a11a44f981bd049e15742ab456787a629ca2aec38d070a1abc074854d0152112409083cd19b5155e1bf81bb0a8e008c05e81bd0b3a019438e876513d62cf42348443186e108455a85010aae03440608bfd17f213dc6e24557837a155a2adc501156a110c21080bd0e3a01941da81970aae029c06880c102422ff45fc80dd165213dc3a8847d0d26339c24b8969000210a44a245578a02325a1e9c3d902ea29040c881af00820302127c5f9004e02f415780d5032205cc0ba8a73082a2eec0eb824f049a0fc2011c59d017a0194013801f11660a8c24a832514e60d2c0ba855500461c0c0de89ef0bf227cc0c8818f11ee030409f83d3029a05aa011c0d5048606440c580230bfe052a2aac3e3003e045c27081af115a19122a3c1bb00ca0dfc01380bd06a212542a381bd0e960a3c2fc8419076a0f7c1ec854d13e6132c3818b248a9b03a435786c10242095c1c94547837a1392252c89105e912561f182a30829122e0bb8190882f1c6c1b9893f0a5a185c4f643d3918e044c1aa42c98e2a1c64339420391020f0c2528b2c804f122c1648027082e0cfc05e888107a6151c1018509092a145c29e4203817a0f4c0108027082e22042a38b4713d62de459e871f05920cfc034859d16fe1f2c23582df0d060054101454787a600841648027082e0cfc05e888100d206fc2ce85170a7a2cb438d89f313d62dfc48c8b3d16f208644778b5708d61f2c6ce81fb002a32ec651453d8c6e1b3228cc4690f961f2422282e518e5142638e86ee89bf222c6bd4305860a0c1c10c89170f91129667489f28593122c25283d30042009c20b833f017a2204164874313e627ac48c895b167a2de420283b7078201a42ce89d504321f2465b8c72899f207440c85bd161d0b261e98109092a145c2528021004e105c19f80bd1102032c23a813900960a843818db313e627ac48c895b167a2de410c8c69080a0c142ce8b5708d623bc3e582c91945129601381b507a6009c1c580cd06fe008424a85170bf2064c0c88173094a19dc284843c892b06fc013448d891a17c44784417882e) (q (ReplayFast.packedGroup 6 0x11ec089844302f9044e1f182a303fe044c14d41ad80120084288843c821f02f403a80a5004e0024010851100ba217c04b85cd0e36228c381876313e61b042fc866514d605dc08780e9035a03040378cf1031f102420682f7031d06b60bb8d6b032206542048c29034706bc00183a0821f002401085f90a22199453581770b3e02941f182a3178e06bc089810f16c603040ac88c91ad62c341a28da2814b008400485110bf206ec03b80cb1a4101d601085f90012144406a8075055e0e940c8817702ea29ac53986650346105203ac0210012144460780d5012e01742fc8099017a0c6c3328a6b02ee35ac03a819107560ec461488af0006001408c863c80eb002401085f90a22017406a831b0cca29ac0bb81ad00ea23245b182450932029218dc0090042144404c80bd037318dc5ec88af0bf906b614e80d5004217e400485110132199453581771ad606441d58b19035a30a4586868e812f00842fc80090a22025c55a8a6b092606e40608457022a2ca20dcc009004217e404b809b960229aa010c099001202f443f831b092a06f40db87890042144c2168343037e0aa4065871f0eca026c4f989eb0c0e1844306860912321b045bc83e709ce1f2c3e487750f3a0fdc06c8b11001610dc0dc8603111a372c25f8a61158d06e63e487cb196e2a443bc89a11346281c0dc83070d461eac0f6828487ef06fc0db81bd0042125405e809910fe00243c482a90e3e1d9404d861107ce181c289847507ee06ba24ac1b7037a06fc013c2bb004d10a64468d8e881f002427643dd87722cda18dc1b7037a06fc18d433785c20c8a18dc2b5004d011638f80e9008905f638f80e909b903ee0d9811481a30eac58440a18012271a04cc00901420f7405080990b2e06f401080fb02fa00741d48603066d026605e887b02fa06f4010871f014203ec4488009003a1e241f382bb056a1c0c3b189f3013623dc303809918a217b457d8d31158e1b8c18d8802813303ec05081bd004205f400e83e700121e2406585131122034404c8b0708222c443ca820d086e2b1c2d185d1097d0cde11080d081f706ec0df80a111a101165a3804509b102860be840f066e008400e83370042103c05085d702fa02f438e80fb10de00e4308857c881f02840df85f8866f02840de85f88143002419b8513014218740da8009014216ac19b851302fa02f407d87890cca2f6421a86c90586131a050c1b7037e0cdc0108611017a21bc0be871d0012009c15d82b50196026c3b18703014222745bd40a1801235e458885130042130c09b899d00da028424c81af01c2191a04cc02705760024289809908e90cde0dd81b3037a03ea16ec1b3012d05f616e800902fa0cda1eec5111b110f4e59884d682fb06d40be43b392360902021c2a90012144c6a0850300850c0e15188b3083a0f7461e42dd836e05f2169c38d070a24f20bec00902fa16ac07d81bb05ba00243c482a1021214442fc80cb08ea2d244ce8173167606440a483b3118e0b4c0a340fb801203ea0bec1bf037a0aa401340d191220bd41e987bc804f1e24004c17d00120344010801d02fa009c06882bb0606145c07f8a1900d60c26082813a860706dc0044251864a0ed46d7424f8a6614c42d78562840f032c28b80fe82fb06d400440d183660022066c66f139d004647189f1168d0026127802700120aec00880cb0c060ea40cf4011849e009c00482bb040e00e40108309017a21ec128840f019a1d0c27f89e913d627c45b98a23167a2de44df817d0e06179c068813500962b9c23589d508d223bc0418c3f0606268c21480110dee2a12068c87b0e8627a451189f1137e1c0c2f389eb167a34cc5bc89e7166227cc3608b730e3e03645888dd10016125448388c301a208c416383311526097a24acca717de14b2068c885118608c4044828509b2111c0fc40cd817a009c0048021049e0aec1038251081e21ec01c830907c6042406889e913d627c45b98a23167a2de44df80cb0a9a033458a8b070e06012c5738a7f0bce11ac4ea8469010630fc0088302881f22b449642518012093c01382bb06a209440048021017a009c12784950e3e13fc15d820710f600e418486110a021c0c3b189e913ce27c45b98b31137e24b404286530bae14f409a807100d62b9c0b98b3b03220bcc204814b01c2103a29ec0d9162213740058c7c8a03009c004824f02fb0e940be4495817a05ee1a886751122125408483e30576150c1cb819502f513fe00480ca849f00241848027017a093c0df851705ba081c29e8881054a0f0438e876513e6256c274c3410809093e00480210612009c05e887d049e06fc28b8207181e0a94381874313d227cc4f58b7312b62cf45bc83bb0b3a0d04699848d080a2a441e083b716ba2cdc4818a0909d201846b044e983a61a8c12f44e58e062aac6f38bca819b0334152810902fa04d458c8ae7161a0fbc624448d8ef60cd453643bb86560eec202424f817a21f400480210612009c127871f037e145c6c48c0f07821c0c3b189f312b610140b48165019617e405e871f0e061d8c51d89ea851f1ea43f28840849f009c00482a5037e081e28b8adf11d601ac50c41538eca1d9c38e88970e0624d2068c7650ece1c3c3818206815f0a8c1f183511665008e37d8c328013009c05e81bb00ca06f42fc8009003e0ea44518557126a) (ReplayFast.packedGroup 6 0xc7e33585e914d5002618f80088bff28d4004409d813a00221e2c3c5001106360c680088bfb35d4004448f891e00221b3c367001117e636f80088b1b1634004442f885e00221eac3d50011089e1138008887710ec00442f185e200220e4c1c9001117de69a80088983130400445f38c7e00222f8cb1f001117b638680088bcb2a1c00445e3953a00222f0cc670011177e5c780088bbb353400445db8d4200222ecccf3001117466eb80088b9f352400445cd8e1600222e5cd990011170e31680088b832eac00445bf93a600222dec6f5001116d66ab80088b53351400445a7939a00222cdcd910011166647280088b2f298c004458f94ba00222c5cd0d0011160e383800886cb0d94004457d929e00222bdcd39001115764ee80088ab716a40044557901e002229ecb670011149645b80088a4722f4004451797ea0022289c8b10011128e25180088a23291400445038a4a0022280c523001113fe302800881af035c004411d823a0022278c6e5001113b639a8008898f20cc00444c58f2e0022255c4ab001102ce0598008895312a400444ad895a0022257c4af0011130e2f280088847108c004447f88fe002225fc5dd001112de2ec8008815b02b40044487890e0022241c483001102ae0558008884b1094004448989120022240c481001102d605a8008816302c40044427884e0022215c42b001112d62f1800889671be400444b18e0a002224cc4b1001112562598008892712dc004448b94be002223dc4b5001111d6551800888bb1c04004443f8c2e16fc422443d945a13c449c4437801211fc30b87ac87ef054c19583f6886b00242ee85e5101a14b46de884080a300242ee85e50a5a1c0c1c5895512b22dcc54688e104ce048405480e50392230c25981d1090201421fbc00916ce054c4c783bd19d1008600485e50bba1c84393870d043e268c2598a851312262c3bb8b79145200821aec4450c361cea112c7270e4224e410f415380122cd44c88b6680a3014439a40d5837a054c0dd80d510be089443a88690bf60ea40c88bf705e90896004815301aa217c0dd835117ba14940bc886306b9054e0dd82bc81ab06f40dd80d5057a054c1a8874b125a24d4112835d8752044a112c0090e962f7429281790e3a2ad438280b300ca08945c8837f13d227cc4f38419151a1abc51683b5175a048406c80dd0662175c6d48a0f096e156421384230492333c5514179956a1d2c5ee83e705ea05e45838195153e1e54694817709c618f2112c0090e962f742928ab50e0a02cc032871d172227a44f98b73151a288c3578263175a048411880d90662175c6d484b71032156411243318e96199c3918a9f080e122a0a9c00901aa06ec15e80650b3a054c05987050ece27a44f989eb16e61abc59e8b79175a0484235846908760374212817f14f6230c47e8747045e08cc6c386970ce5054e00481bb0b3a0af406a8065055e24d41d28c6111461c740a989e913e6279c4f58a230d5e1b045168b3d16f211ac234843b07ee0cc41ae8325195d0d763e487cb0f3e1e8c3bd840f06ba0d7c0cb8283050e03744e7440f92920e3a198c0090e021c7449a82af103a20644e0877b0fca1f8c5248325066210545ae8d0f0e2d0fde00480d503760af4630871d00ca175c2ee84af03222eb4090817501d203745398001154610544b4844b076a125a15ec2bd115624b21d0c0e907250c6e1728266861303a400488db1662237454686730902375c25984b509b2158452c42f7875e2aa41f9858285bb17ec334429d80121c0c5b98a8d04c62d9c11885dd1a0109c6143828904721e4a10fc009084a108c3554207880a35a452441b980122cd42f2893f10821efc40b40d581aa06ec0de80af801206e400f870500ca0f8c15180b3015e167443a876717d631844f489f313d62dcc54686af167a2de40908c3708d203640188a7f065e0c945398cf902ea07242aa41b9837a22ac5f541ad956a045c0d741138012226c08785fb17ba05dc2928a9f08b9043e2fd819081f7022412040e78cc6064a06ac1bb0197032c1218a730595032e14e827103b2087c5b18769052503062eb8192817b202c420409b801212043f089a8813300242ce842515221ecc443409789ce276453c406f933a0c22021c79f1b7d009e38884c50fc2291a010c7c3106a205a004c0090042144404c80bd004e010c05380cb01aa0304015809700de0d0c03185cd10d21c6c59680e713e6279c4f5805d0d5e24645168b79114604840548c690432276407488c314f6243c21f8d1d0ef214b430b8cd8812f002401080430182115c06580fb0f6229ac2fc82dc80df010c0dd80ca808700842fc80090a2201bc04d80970226010c00e810e822706cc010800900de17e4288810f93922f6204dc1b500de00840048511013202f40dc805c812f01bc01085f9001214444e48bbe80df01bc04d8097014206cc02140a591ee05aa04dc1b5012f00842fc80090a22199453585a502ee35ac0c882f313a2052a037c0210bf2002428886650012008404d4027804e01bc0d980ca80df025c010802700de02840d98206814306cc00e4097836a009a03acd0914d501be05080210bf2103a002c00502962a92013c0210bf2002428880bd00ba217c04b8075014a009c2e688a30e361c0c3b189e71662043c303865b17b210d40d680c100de))) (q (q (ReplayFast.packedGroup 6 0x38c0748b4e800700140de874b0b56315400183e5008b06cc31b815105ce36a41a687bd0eaa05d414681ae8007009403181bd000a25440b1874b08ba1c6c1ea89e913e6279c5b98a8d0d5e28b40278121015206cc06c805d00060bc46598263118622e44b2891b0b9e1204266824106c63232001c3e312a21d2c1bf8419068e1ef40ba8abb035e15dc32b800301ae3072012c6c9000b01d400281b3023900160d9804d0166029c0028045076601d40dd82af074a24d402c88ad0c52141c55a8111082a232453981750b9606bc0c586611b522ff4012846e80b306f402c40c18b9229aa026c075009a12d40028ab50bae141c3328a6b0b3e16945ea80450766117406088af01961d8c4f489f316e61abc36080cd01b204cc080c49d0d6903360bb8ab50242012c0c784e1178e04540ac82cf068a0c744bc837f074a104c6db40c180ea013425a80050bae141c0dd87fe809b001402280750766117406081bb01961d8c4f489f313d606f454686af0d822de423d847d0266036408b8bfd0242002c026816502ce03340c28489090e0462066c7c90f961e8c3cf877b11aa09c2065c70f0d4a1c7415183e317d631346298555161a0ddc539832e818300140dd81bd0123225c5ea4059912e0e52002c1b3037601141d98075000a1c6c2ef89f30d8201642eb8091014e02cc08f85cb055e0e940ba80c114e609b420a4091837601d402c84c3097e175c1d980050e36177c4f58b7913e61abc4f48a8d16e6279c022845d0122046409080d901d207cc15183e314fe2c1c1978a7302ea15dc55d81910006035a048c67116621c6c22e86d70902026c24a822d01220a8c1f18b9b01b22d8c26d800b0c3635c2048c0e90ba208f4090861b1a4901661d98075000a1c6c2ef89e90376011402c8963019a024405983c5074a00ac080833881231c6c2ef89eb16f227cc35789e9151a2dcc22e85ff08f611fc24181190242036407480e505460f8c0f98a7b14fe10ac19789a3064a276202cc3b300ea001438d85df13d2288c54689e7037601144a58059047e029c05980cb037602cc1d280b10156029c02281010056024211fc075076606ec002871b0bbe279c4f48a8d1446252c02c891d13d62de44f986af16e6011422e85ff08f611fc24181190242036407480e505460f8c0f98a7f065e0c945398a4906b6135c120801504c107ce1f182a3059629cc1a2841a823305940b38a48820302cc15780a7037a18a420a8a73068a0d2c0ba85cb0aee062c2fa8101023103365118075076611743f0848106ce2052048c1bb074a011415783b3123a01d4002871b0bbe27ac5bc89f30d8203a4314841514e60d6c11f83a1050a0f3406681f280b31c6c22e87e10902270404d881508f60d7c3bd80b3071d00160dd804500ea0f9c02c85d7096a225c31b8beb0cce29ac2d2859f19fe05dc67e81af02b2046404882cf000901660dd804500ea0ecc22e876713d227cc4f58b73151a1abc5bc81bd112e2fac1ca80e9016611ec2f18121179611fc2418059009a05940b3818511861f2c50e89650ef21fc42f843678ef20d9a245c47f093102f61ff80bc887f1c4c24084d880f311fc30b87e3087e2502022c075076611743b389f313d623dc48c8b790686018c10d821900f232dc54887cb0ef2066c0d98044833702ac05880b303aa23f4482817f118200cc02dc14302d5011603a83b300f206f422e876713d62de41a187cb0ef22a44031804513e6246435789e9151a04840dd80d917aa225c4ec813308fa11ec24a84bf00b635c2099cab50a0e1ccc6b68cdf026501e60d98045085a141c2bf83b3156a2f6c6b6856308a6170c03c84f1022e06ec58188971b8a122a022c3b300ea11743b389f3123206ec1a18063043607040cd80a70166011414f8a0489db17b40f884ec808b066c05980b101560ecc03a845d0ece27cc48c834300c6086c4f58b7909ce2f841e288c3120a25c40228cb715220752022c3b30b2a16242f6844f0089066e0dd8075076606f422e876713e61abc03181b3068627ac5bc891913d22a34027812101b203a406f83e30336175c25f84c309de276431b8897035e337c33344ef87c60d0c10c81e7043614b44618c69002a073414f849517f60d6414984ed112e091c349874e8337018c1d9807508ba1d9c4f986af0242037c0278919068608644f58b7913d22a34249847b00b62fcc24084d71186365c339404f809e066a02dc05b002a086a26bc5390906230c2f689650abe10c43bb87c2826713ec0d58b2909de04ca1d9c1bb037a22ac31540898e062dcc04482670aae0bc434285ac859b135c41e84d881131c0c5b98a8d0aae098c24a82cd011212041d9404180822d2a317c5fb113e299c677462d867e0e0468945db86c6098a23bc58d096e268a0fec3870d4501d60dd807482fb141c55a81ad19be199203ac3a903fa11dc0de81b31b3617ec451862d02fa18dc03a866682fb03a4031834310d22e1c4f989e713d61abc48c8b3116f2176c0908be109ce276405585cb000205dc4b48a6b089e199c303817c8c5b2284315ca670366017223bc1bd036617ec451805d126a02cc02384768c530abc6564619918608c43a341fd837a06cc00f81fc8c2b0ea40db88a105560f8c36341a5834a1ab20fec89f03fa181615583e3073111de23b86668c07228c2838ab519da) (ReplayFast.packedGroup 6 0xe2c49181c3038a2f9c04f81b3023a245459e8b79031e08640cd859109da0144090819500fe236c22480330c2e2cc4233822509b101460c2809f167a066c01480bf071602cc0c789150006019c19f8703124606cc08e80e501be0fdc02880e280ff000c090819511b611241e94029836602fc38181850166000c033800511560aac1f1859d068601fc20e86c706fe2c1c4918311062607040f98b3d022e323c0d88a7d08422d8c0c08183005107ce059892511be098c63c8120822f06cc5ec85370c0e001445582ab07c61b1c58382ff030a0d0c00180bf01661c0c1bf8c2f00ce047404c859d013e245459e821908d227546998d8b09da054c06f80210f59027e0d980bf000a06ec3a0850b156a045c27d82ab07c62b5c27086ed013d072610d85190431068e44986370a162a845ed86691b5215bc2b6873d130d066e00180670b0a1ce20cac0030242236c4708b3112b210141dc82cd16ba111c67d418f800621b419f8b790b2233e4033891504321e8c1de81ef0f8610143bb895312b225dc51688e1108621042698120817f06ec0c281b3000a000c45582b71222063c1d28bfb17760f64175827704de02fc5d8824c831f00140d988ab07c606620c2c1bb0366001415e4171843e11aa0b3c2ab07ca1cfc20e86c7160e06541d2831506220fac42a86eb183d055e3a0850b151504666dc8bea80b72d7459b826b0b06120423d4005837606f402d800501660ec408c888d03660bd41f38157014e000c2fd810f0c6e166c3ff84df02ee0bb4281854b06ae14d41898dc30f5d04660ab83430232000c2ce805b000a02cc1d88869170e06f44f588a30bf6342a0b1c5750f95055e02d80a7000606cc06a4119800a055a02dc1bb00b5038e19f862d199a0ee420240db87fe0b7c0b88322815f0cac3d187c319f21f2442388410a7616ec46789b10c450236201835f066e29b202dc1bd00b600141d481b3003e000c45185fb008e0b743338503011a0f9c10586c715a610a44158ba10a9216bc17c87fb019e09d2046c05b068600140d9801f000616740328869170e27cc4f586af12322cf45bc8121043210ec2348cf901ba2d8202dc1bd000a0ea40d988a30bf624d402d808d05ea2ecc1ce8a7280b712c400281b3003e000c2ce806510d21c743b389e913e6279c4f58b73151a1abc5168b3d02422eb461b843b08d20374212842314f6230c06b89050e8e08cc13f8a4b15090116451882e800b06ec0d9845d10ea000c032859d000a029c06a83430ece02644f989eb11ee24645bc8219043632dc2c8819a800b000c2ce8065036600141f3845d10ea1d9c0de89e913e627ac44b8637151a1abc47b8b3d16f2048461b843b08d2036421181af036205340228d0f11d202341a18cb700b502360ba800301aa29cc0c182f4808b00c444b80030b3a2fac1a187c90f3a159455681c90e99001622e88750006011404688af115a01942ce80050366035405380af0e3a12e44f489f313ce27ac54686af145a2cf45bc8bad024230dc21d846901ba10942118d0f14f6230c06b8b5f10b2361c1e687cb0ef62d7206bc5610492296423d40af800602bc16540cd897e124424a408d8376001400181b301aa029c2ce806508ba21d45f589350e3a1d8c4f489f313d62dcc3578b3d16f22f2c0908bad087611a407480dd14f6230c6c3897119f22d643e4400586860012022c45d10ea000c19281b3011a22bc456840d00ca16740028a7301aa05d405384b913d227cc4f58a8d0d5e2cf45bc8121186e11a467c80d900620112065c42503a902360dd8325000a06f404640058006019443a80990b3a11743b389e913e6279c4f58a8d0d5e23dc48c8b3d16f2086410d8c37087611a467c8591196e367401a825d033624fc090800501b61c44134408d8366000c032832508ba21d44968beb14e60354205871d02ea029c3b189e913e627ac54686af167a2de45d68121186e33e406c804583921382002c00300ca11a421d845d0432086c01a819b024207246c98b61011602344d44003800a000c5704041835e010453e4011875217bc5dc882a8007000c00881bb075100460028011000606f402240918bf6209a022cb8b0bf6316a001c0110006217c002887d10f616ac0228bd10d920b141d281b307ce05442528da9069a0e7c3aa4045800a000c43d85ab10fa004442f83e5008a3152008c00310be0014431886f10e216ac0d986c908f22b4c1d38090800706f400180b300220ec400285ab012317ec44d81b3004b08ec3334011837a06ec0028011111e0094001809103660f9c066805c804b06f40128011000602cc00285ab111e25440d983f50c6e199c6d48afb155e2b64556880106a62af2008c00500222b82031c8a5019500460dd81bd000a000c05380b3002206cc38e806308ba1d8c4f38a2d166227cc36080b10b561d2c5ea8bdb01d21ee406683b517760e4c1448d2305ae08e40f683c50b16280449e861b051d03363a580b3074a029c20c834d0f7a05d42e5818b0bea195c0d1814a80c70e941a882af195d004600180b3000a0a7c0de8c548007001457081bb037a06cc001801f000a180c07486c900c600440904007800e035a001c00500062b82065ca6717b901d64528bdc800706ec00140598b1625c453d861b089e120c26c404d8716099a001c005004a018c0de81630006)) (q (ReplayFast.packedGroup 6 0x1142074c0030192151a072c0030e3a00e415a87990c222b2a071c00301920ad448886c717760bac13b40df836e0376001837f056a032406e85211ac6209450240dd80060dfc04f80cb01920ad438e801d0156035c1a180d381a62dfa00ec0030e3a032415a801d07a214343b2813d027227cc06c8a170d820a1c00d87528197000c06482b50196007449a8c0f0cc6067a06acaf911fa035206bc003056a1d2c1fe40d580d216741a18099087607545bf40cb800614345ff8c010a29027e001837f056a032404f810907c60b2c2a681390a8604d45fd80a5115a0f2c3b5808104e628141ac824303ba0c4410440a580060ad40648109026a012c09c82cb064a0f8c5fd8543015602cc0ce865d0cc616742f981b1032627cc0a6813f0149027e0db809e817f26f4571845d1b55027e04f89508163000c06482b5083e1b1c5d483d70d220bb4175818b14a6359a04fc00301920ad404f85210a0a281204fc003056a03240598621013e02a4034859d0686026438d85f313ce27ac5168b790162164442c40b38006043428681388153000c28e89e0813f000c064837f056a2fb407f8db9013e1b2422085010151027e0018bed1b72117415a88ad00fe027c310871b0b3a1d744f389eb145a2de40588845108e1f843f187e50f461b7419d840e81630ed41e483cf1b5e103c1928d428157000c28e8c108153000c1a882b5021a076c52840a39b721b1a04fc00300ee1474367813c80ff000c086850d17fd0136381804c80cf2f2c37b81f680cb130c25f852c800706ec001405188463692023c26308f6178c07d401184661d1a001c1bd000500161d4889d0451000e002800300a202cc0d9889d0bf6011c00884f6800f28941f083470871000e0de8003000a001c4488bd103660f9c31b8bdd0eda2ab457d80411b5205dc54f8150800706f400280071122000c5e881b317ba140c04f841102f1001e0de8005000e229c02887030166000c032806700fe06cc5ee850b01d21cb4090835d086e237446d88df0d5e2dcc5748b3d0b9a155c5e587b9127a2cdc4d183090846164c223846480ff0aac62a406783660af2003c0510e0602cc0018065000a218c0de874b000e1d9c4f981b30d5e2f74090850301b2019c5dd83e3069a0b145e44067956a1d2c2708067030e1c8a003c0510166000c0328863037a00143a5870317d606cc38e80d517ba24b43b1850313e62ad4357812101b201fc2eb87230cce2eec1ef8407153e16840bb8dc103560514003815880ff0374059800310c61c0c38e876313e61abc5d689e7145a27a45468b730bfe166423d8427117205fc4be88fd0e8e08cc13f84910fc616e44224051837a000c03280050e9601440d9895107fa0adc1d28bdd0a06027c38e80a308ba01fc4318761064a027419689f313ce27ac20c86c1145a2cf41da80a9016205a408f8469050e1b6c0cb8239172502a6001871d08ba1d844f58b3d13ce28b44f986af13d22a34431806502422eb40b480dd08d610ec23484231a1e230c06b8b5f16b9028e0d98003000a1d2c1fe82b717ba140c55a83a5022617ec0678b7b022a1c8a04fcab50e962f741f382f500ce0d343de811509c629045a58d2880ff00143a581b307fa0adc22e800317ba140c1d2805112a2019438e88630ec22dfc4f489f313ce27ac51189190d8228b459e855317c2139c10c807f015602c41e28001120a25a404f83b51776125c16b80cb08cd027e05580b115ee000c002874b17ba140c55a80650832019c1a387bd022a0d6c0ba8a4102b22d742e5855905be175c4e085d880ff000c02880050e9606cc1fe82b712a2117438e876113d62cf44f989190d5e27a45468bdd0a062ad41d280650242036406e827d00ce2eec16b807f0bae199c2bf846b087617dc2548027014501fe00184c10926109c36240678e96106469384e080a30abc002874b06a22fc2002c1bd000900a6305816e800b06ec02880050052224c0d98637030a02fc059800300ce0f9c2ce834300fe17ec16e83a90a161b1c074876d02422ab44158b5311bd01fe0c28343000616740288029017e02cc03381b3000a1c0c08e81a301d2048446e88df16e6245459e8b7917960722028c005005206ec4498166805306ec014404f8e060e2c4918be7080a070c4aa895716e6245437b8bcb15dd00a60148185017e02cc001806703660014455834300a2013c2fd80470cd2142c074872d0242237446d88df16e62ba448a87b916d22f840fb84b30a35013e0288185068600a405f80b30006019c3818c2f009e03a4396812106ba237446f829d122a139a027c1b3023a02fc3818005115600a40598ab50a16013c33485d7162d01460c28343036600144558029017e02cc001806700a2011c16e850b01d21cb409088db11be2ba448a87b916d2086c2b98bb717c22cdc12d830880a3000c2ce8029030a02fc059806703661c0c08e8385009e03a4396812106ba10dc46d88df15d22cf45bc87b90bf1013e0c283430366001445580bf0166000c0338ab50a1633b451f824f0bae36a42b68571182a13c406c812111ba237c546891508f600ce3da872b091207da014c1bb000a00a444f81b30c0900a60c280bf0166000c03381b30e06047404f8029067e0e2c491803312ae237c202804f01520ef41dc8ccc8067061405f800300ce00a419f80b30e06) (ReplayFast.packedGroup 6 0x2f841b98417017a164c2fb4059803a048c38e81810bbe27cc4ad83c100f20cf4202837f019603240ce8059026e01b4039824102e6038202cc38907821c742ef89f30d82348c4f38a2d1662117406c81db164634ac00581ed06e601641b04079803a048c1e0871d0302177c57189e7145a01e44f9895b019627ac59e86c1019206f40eb81cb009601ac0bc8071010605cc070837f080a05a44ea846b1a6611d203cc4bf00f103860c581910a9e052c6d482d1059e0fe407041d7837a039406c81db07260764116856706fe0fc20e5c19d00ee037a0c0c0c902461c7400e83c1015e067c0c0833d0196042c09b804b039614243b2808113e6279c4f589190d8228b459e8be10aa60dcc4b88497047e119c2c384250179072e0858133048212843584181837a082c0bc80de824702bc0dd81230336322a091c1bb003a1174065810900de032404f80e50e36012c091833d0be62dfc4f489f313ce27ac511891912b62cf410c89d503ce0a2420283b5077a0ee40c08293045a091c04d874f0d260a343f181d70bee072c143428d9032205c03282e5166d0a2600e833d0e36330c5bf41ef84ba07bc143c593127d075e10f8da512ed048e084817901ae231c0eb83ab0245000e0018b14850b000c272427f800615320bdc00302f5031600180c484fb000c242416d800605b2070c00301c1051e00181468283000c0a040878006021a139c00307f509c600182da84df000c4ef426d8006129a135c0030e8509a6001867a84b7000c28a4251800635ba126c0031ae509260018d408487000c44442418006267211fc0031aed08ee00189808473000c5c14229800619d2112c0031909088e00187fc843b000c66342178006226207fc00301fd08560018b808417000c604420980062fa2100c003181907ce0018bfe83bb000c607406d800601b2083c003020d041600181048217000c08541038006040a0edc00316210726001864a8187000c06140c9800603220dec003056106ee00182a08373000c15d406b800601aa03bc00300ed04b6001812c8367000c54041ab80062afa0cfc0030a190676001851c8337000c29041958006147a0c7c0030a1d04a60018128825f000c097418780062aca0c2c00311d506060018b0482f3000c573415d80060a920a2c003057d04de00181368273000c09c413d80060ad209dc0030f7504d600182ac8263000c0ce412b80060ae2092c0030581048e0018a528243000c154410d80060432084c0030211047e0018a70823b000c59d411780062b7205bc003016d03e600180f881fb000c07e4115800604aa089c003024903ee001813081ef000c09140b9800602e2074c00301ed01ce001807280e3000c03840e5800604d2071c0030275037e001813c81af000c573824505420a4c10e8a6881ab0d3c463406180c2015453d40bd941219cc3d4899e815f02bc0df801c815f000c065801d0192035c1e080af0a420ae43ab819d0cf6303c06c8b110216012c19f859d0016006c3968099126228dc0f481eb017a0dfc202895312ae2cc4516891516f2086c65b859103aa162c47e861715d902f60018200815f007406b83c108ba1c743af89f312b613a4001801d0196035c22e88af01ba1c743af89eb16f22cf44f38a2d07820e241c180bd0a1a02bc06a8c0e81bb000c28e805c81af000c06480cb003a0a8408480a9013e067438d845d0eba27a44f389eb144628b45bc80df087a02f406e871b08ba035a05ec71b08ba1d744f3843d13d62de451683890806164420b87a3017a1f0a06fc45d003a0ffc1de83b9080233e42ce8b35091a2cdc03240dd86560cd40dc407b800604241508521181a04e403d8c0b17b200ec53840d795b61012065c1b50039027e00180c9054202ca037c003054201ba00ec003056a027c00e84b500720e9406480d70196034c453845d01ba1c7407280e90eca01a44f489f313d627c45118b3d137e270447c881908d211ac32985611072087c0f6821481bb000c15a81090a85035e00180c9074a007401c84b5056a032c06988ad01f61d5c6b18a05068601a411681c1104a026428786110ca6270c4de89b7137624644ca88cb0b7a28b45bc8217087634cc4778cb71842162c13440d3874a038a065c1b7003902c604e8d42814b24e44ea815d13b1007600182b5074a032400e80a50156035c07180cb11560d0c38e80d2803b000c1d282b5003a22ac6b183710161007600180c9074a0ad422e801d12a201bc059859d0c421c6c3ae89e713d628b45bc80dd098612fc06f843d108a21644d187e51b0e2a4206fc003074a007415a80c90166188406e84bf0e362544037845d0eba27ac5bc859d076a0f241e78daf064a276462740dd80060ad406480b30e362544037845d0eba27ac5bc89e7145a27a4511809f098a20744e088190ef21f8c42c82510db902ee2e981aa80df000c28e80a9017601bc605409f80060ad41bf809f01ba12d401c80c901be06dc6b18a050eae038c11681c1104a229c28786110e5a194c4e189bd136e26ec48c85bd145a2de45af80fb068601a410b8cb713b6306207dc003056a032450282b306f2088a06fc0030192037401c84b5013e0dfc38e845d01be038c45680e501d21d9403489f313d627c448c8b3d137e10ec234846b0bee194c2b084230c22182c61289a1120a25b46c181ed03d6)))) (q (q (ReplayFast.packedGroup 6 0x26e44de89b7151a288c4ca8a2d02222a6c08c81e7152a007438184b510321f8440e88f900121cb43088ccb0ef607243bc80b5147a21640bd84dc83cf046400481b901da184425a80390ca626f44ca8111036e2a6c4db8a2d13722a3400e870306fe0e3441788a7039209640f38777091d079e004872d003a1c0c30884b50ca626dc4dc8a8d137a2654516838d0392095c04d8b5f13762de4021883f10161f020e4c0090e5a184425a801d0e0617f42cc842708462164291817b879a03cc2c54119801206e40768611096a00e432989bd022206dc54d88cb1372288c54689bb136e00740848beb114e0464053851104fe012c477859682332de4004801d0e0634cc052853c8223002407680bf8c2212d401c80bf0ca503b607682bd01da06e4088802306a21d2c5e441118372072c07880c303b503e60e98cbf0861008e2ce8009003a1c0c38d875d13d2279c4f58b73151a288c59e8b791a66029421d8c21016203ac59a84c300ca24fc48388c3166e008c056823503a60992075c703070a03aa078c19d00ee038a076c1b900120074381862101e2028408c8c5501521c6c2ce875d13d2279c4f58a2316622cf45bc8d33014a10ec6108b35098601942f688c301da136a078c1b900120074381837f070a0e3422080a102321c6c054859d0eba27a44f389eb151a2cf45bc8d33014a3084075c2d3166e0634032853c815306740548249018604ea057c8b911ae03e2019c7e11491002600481bf0065019e1c58703080a25545b982f112ae245402780ad19a1015e02580570b4e098c249823108e900ce033818f001212d4057801d0e0606dc01c8087024a085c08580690272041c12680a7018600f401f85130fa2108c58b803308f6263c546892b0aae03aa019c34308fa0bec32989c3123200ca075c91313721ed464d865280cf00240df80af003a002425a87030072021c3b3806913d227cc4f589f11446246459e89bf0ae611ac32984230c1e30940338553127e0b4c40c4067801212d401c80af003a1c0c043876713e226fc329806913d62cf42358423184a27ec30385f713e624642b989e91446019c1f18121022207240a08175115a1ef43c2841506fe2072033c1b7001302bc00e8067001203ac0a7802707160f0419f840512aa254c4ab8a23145a2de4078859119f210bc0bd84bf116a268c4d78623173d03c60cf80f100b9047e22984711ad9009e0a78ab50216067c0438125049e041c1268081007e13c2004c01d00120e2c057833d0a1202bc004833d003a0e2c0338ab50216067c38180270ece01a44f989eb12b62cf420283b5023e04440d6817709e2110c2bc84690afe35b2013cab50216067c02e8243115e16ac2b18d6d08a613f4278828b02210026057801d00ce067c3818087004e1d9c034871d13d227cc4f58919167a2de42b9855303c60d0c25d859d085e33e463484e71b2611ac3518ce70012122423a41e38e962f720bdcb7919f2164448a801d0e06206440e8b350fc21f8c4bb893303d21ed461d872908c2269a0a7c19f114a2f5a086c5eb153d03c63b7824281d7067c09a810d0e82041c05980b9036600f401f8297174a1bb427c4067836a019a047c26308f6023c48f4067833e02bc00e8703010e01a407881251156085c545815704760d0c1e8809901d62dcc51180a306fe053c2eb84c30cd2181c2798859027228e4053891900cd053e58382ff06fe167400e87031032207459a85970fc21f8c499861f029e112c0f685690d39028e45581250146301420f40eb87a216741a18069122624bc4ba8a0b043210ec23489d916de03ac5b040f1815e021c034801d0e061d9c4f489f313ce2dcc5468a2312321b045168573004e0f4438e855301e205ec17886a30afa098c14181c7015a233467384ad138105ee38e83d1003a1c0c1c282d3166e038440680650c3e2112070c18d08f617fc3b8842714f5009e057801d0e061d9c4f58b79167a27cc48c89e900d2067c09080b318aa041c05c81b3068631a42ce842f13b208fc01582191b262d8411b8489004d03360e98901123502be05781bf01c102be07080af003a1c0c0cf817b156a048c1e08181025a051458e871d13d227cc5b98a8d0d82256c0668404825b04b4035817900e205cc0888c1506320fe40ac82d106d214bc22f40cd813a042c3818137050a029c0d9804d0dee098c015823106520e6c3518983002a03342ff41818216041c035824c820f037c0718107036505ee0da80e08247067c0ae80b304de01ac0d940e1815e0074381816d037201640cf818f096a00e403c810b125a22b40bd871d0ec627a44f989f1151a288c36089bf0bce206432986070c1e20e405e812f00d605e40b98111182a0f7c204815909fe0642065c1b919720cba057c01d071601640cf8039096a063c0dc808706fe1c0c057810b125a22b41a8817b082a1c741da83df0ec627a44f989f1151a1b044df86530c0e183c30580bd025e01ac0bc8173182a307427f8158817b039428881b3092611ec015877108e902be00e838b00f301640db819e80b306e412d80b9036605e408380e2803b00740df805880e7032409c4059815e048c02c819b0256229413680c9026201d41348bdf03c62a5202cc01d02460f04057871d0302177c4f989e713d624644ad8a2d167a01e419e840507120164034855313aa) (q (ReplayFast.packedGroup 6 0xcc1c5802102be00241e0872d04ce166424984270846074c47e890315da05fc4fc80f3146e1e1205fc01d006600841e0838b0e0625544f48405163a0d0454a4063966a163c30d8c90802b0074019802107820e2c381801501da288c40c881d0fca02fc03180f1867a1012031c01d0e0600cc1c5802101da2dcc0af82f107820024396895312b22ba45718d23163a16d43bd87831a32018a05fc01d0e0600cc1c5801501da288c40e802116e6057c1788a8d033a0f04004872d064e0ccc0f4895312ae2ba448a8d230f720a0c0bf80d912be02fc0538253026e012c10840bf892619fc6d34015833a0074019802107820024396838b0e0601dc05f80ed16e62a345118819103a1f843f28015014e02d409b81cb01b20514591876313e6279c360895b16620e4c2028253013a15f459b819703ea19cc26e87810c3624fa00ac31b002903b600e803300420f041c5870312aa27a42028b1d06f902fe03b819d003a00cc01083c100121cb41c58703058e02fc5b98a8d1446207400a80a7039604dc0a280d90ec62c8c4f9830119d1005613384930d06150400a80f8817f0074019802107161c0c4aa89e90776022658e8a94806313b410c4021806606fc010402382120a641498355063a2e32010c089033600cc01081b500e90086011803100d200cc19e8089026a066c00e800907161c0c2ce80bf021204e412680a70056248c61781c3012e0fdc25f80650042230c0758405040e254c11b809a81d70ef41ee409793aa1ecc4ec4089804600c400e870300661d9c4f58b3d13e6256c48c89e91446002438d838b067a01a45bf8405043227542b981c7077a0ee414681ef16a1008e011819b0111008e004871b003a00cc2ef89e916e600c405f8109012e008c2eb808901aa04bc035817900e205cc08e81910daa0bcc46380cc81ab04240ae838b0e06000c28881b3009a098c0ff81c1045a08ac06a8292812f002401880bf02121c6c00e80330bbe27ac59e89f312b627a4511838b0e06206440e87e50eea008c0448097014e000c035817902e603341da88c7080a0b5c1948169127a34cc0c640cd8aee0d540d783490642197432c87dc817f06d401940978e060e2c2ef89e9144620745468b73098217fc0268047084e0b94066408982ba03fc05c81b302f204140714031806606fc0188135015100c605f85ab012e0074019838b0e06002438d85df13d22dcc17889e7166227cc4ad819d067a10140da83bd077203ac2eb84c318b2022404284ad09aa136c01880e983c203a2075c033003a0e2c004871b012e177c4f9895b067a10141dc83bd043a279c598891913d2288c5b9819d0e06206441c808501d6029c09b804b0c9208642b981c7199a07c45a840eb8e06177c4f48a23103a17fc2a08088817f0024019801d012e06741c5833f115e080c02e4097806605745b88097153502960ae810901e1025e004871b003a00cc2ef89f312b60e2c202821d01e100ce01980bf036e049404b80a51929025e01980bf024a025a052c0090066184425a80390ca626ec5bc89bd119626e45118a8d136e03b400e8703014a308465b8d3301d62cd205fc009017e00ca04bc1b7006f065406f403381da0024019819b024a22ac01b809719c2028403a40978066066c455805d02c200de01988ab0336002435c808b006e175c334866d0ad616bc611854b023a0502045c125190500de076801d00661ae40348009006e04940cd87030686167404c8a8f0ef2025c40c8a291442289c4658b791a66022c0528c2102a6042405381388117007407680330d7216740048703006e01a41a18099151e1de404b88191452232c21d8d33132a1dec455812503361884545870f024e2b543d1879f0792345459b8b5d0b5217940458af6812f1f843f18a49147a204201bc033115604940cd80ed00120074381837f0d8e107c62a80a9076a0f8c5d483d7064a1674034862105da0264545870f052204e405380b9036600ac01b85d7182d00de289842310b228c45198a8d167a23bc28b403381da002400e87030e36177c4f489f313d62dcc51189190d822cf4088803705e2057c019806913aa154c2b98097103201944618b37078e348a04bc06913aa1c0c3f2893f0b6a164c5ab4033803a1c0c07680090e36177c4f48b73022200dc0af82f113d62de44f98919033a00cc2eb84c3097e18741a18096806705ec0ce8037022200cc0f1415f815a08c4131403380121c6c076801d0bbe27ac5bc834313b227cc48c89e914461c0c40c89c1166a1f8c3f2803303ee057c186417b822205860508008806f0444004871b01da00742ef89eb167a27cc48c89e9151a279c1c6817b00d227542a980eb03d62d5c07984e702c200da0bdc00902220074050838d070a1c6c07685df13d62de44f38a2d13e624644f48a23151a2dcc0ce81e3068627640bd843500ca0f3459b417b81da0d0c273801d071a0e14004817b04b202d410981e906c905ee076834309ce002400e870308f6124c2f1847f149207dc02f84d681bf092407e81db0482030c06f41118242044408c8c5501da01a4004871b003a177c4f58b3d13aa2de4381859d1842318c47784bb1a6632f40324119824202a2088c12100121c6c00e85df13d62de459e89e9151a279c1c680a918aa167469980a5184203aa076c00901da12d430880390ca6) (ReplayFast.packedGroup 6 0x11a4202843b13b21f2461083870702347c0fe80570066018424486e0805b042c099810114d5004600a807109620084085871d001206e40b68a5b0b3a228c3b189e913e6279c4f589f116e62a343608a2d167a2de44df843b00f60044326860f0c1602f4025817908d611a4041819708e9004600a88470ca616343cf87a1096e268c4d0890512da00b4212821f095e004203dc0090752308401081b914b6228c00a83b5078e10541928a73068a27643e587c902ea20ec2bb86530b1a00ac25b89a115ee0134170815e80e300840858071037e067c0f94071837a00840858009074e0324072817900e205cc11c818b0c020eb40a54079828a063c35d4057880a1f241c3805680671e8c59b8b3d00ae1fac0194021836a00540508078802b0024010815d002a06fc03d408f918e042458682d502ea06a203dc1b7194900860048021003e06fc00a404d966e275a010c1b70029007623f8b94802b0024010804d00120054091871b07aa279c516807b1136007408485fb00fe0224303872307d20fbc5924089801217ec44d868c80ff17ec084889b0f1a1e2c4638bd90e45007600481b5003901ee0268009003a048c1ea89f312b60054274804d0012007409183d513d62de459e89e7145a2cc44f48a8d0e3612c400a815d015210f40218617068216745368c210f9234cc68f879f031a145c29f89a280870e041c38009108e21143d18d1f008612043f584d513461124211818d0929010e3d18b37143e010c3f784250b6e122a026c0090762013202bc79f127a010c4b78425005901360ae80c915fa0ce409d806b01c9011e50687c880672cf45bc84630846275a00ec15d114600741818ac11165005600480150043066c44f82a6802b0ed4004815d003a0f0c01980210772087400a83d513d2279c4f58b73151a2cc459e8057008e175c44d80330e3612c405287230c0e2f6431880850f1601341168263016a12b426a84db089203a2026c15d05320a4c5cd86e3161a0812023c89b11522cc40ae80330e3612c405285fb0e46181c5ec80850a6e1e2c023851100d605e40b980cc808f1c6c258804d008e178c260852b088a161c48d891d011e1e9c030825d1349015e004815d076a0074200800902ba0ed400e83c3014a005401983d513d62de459e89e7166227a45468b730e3612c401083b9043a33e402b8263009a08b42eb829905262e6c3718b0d03fe2aa40d981931052000c00c86d480c703ac296405782ba02b405a85110096167423587c91a6612ac41d80e909b50136023849308f6246c211847f119d00ce0ae80b3033e06b4137809302f10086004815d076a0ffc00ec8a3083a33241a28c3c802b0ed40ae8015074e332200ac3b502ba08741e1807b00fe035c00180cf03fe0a6a004c033037e013400a84bf09860074019802107820024396838b0e06018c02b895512a625645b98ae916622b8c178815f1a462c7457b819b1342186c222843d09ba03d403a4063809a005425f84c30bae0074019802107820024396838b0e0603b45b982f102be015c4a9895915d228b45718d23163a2bdc4d0861b108e1e842d5822480af013400e803300420f041c580f0809b005425f84c3003a00cc01083c100121cb41c5870300ae018c4aa895312ae25645b98a23166228b45bc8ae3163a066c54a843d0112026c3bd88170fc2073c02680a7095a0b64128409b80ca28b425f84c3006600841e080090e5a00741c58703127e2cdc40b8841045e026c49940898bae00cc01083c100121cb419587a31082211c4048c590afe1f12031c00900ae005400e803300420f04396838b0e06101407f8063152a1d8c4f489eb167a0224257816504a902265b9809d0e062f2c59b806502ca2752031c033003a0e2c01083c109d1015e0ce8015097e130c00e803300420f04004872d07161c0c0768b7300ae254c4ac8b31145a2b8c58e8145152a072c06f80a70366188416c8d9f04ce00ac36c81d10bd9015e02b80ed16e601dc0ce8015003a00cc01083c100121cb41c58703080a2a6c04e876313e6279c3608a2d050a2cdc032861b108e1e843644057833a0024010872d003a1c0c02b895312b228b45718b1d028a2a5406f87a30c42335202bc01d006600841c583bb0d91005600e803300420f04004872d07161c0c031801500ae2dcc51182f102be206440e87e10fca02244a9895715d2245469185b5199a02743c188cd0425022600e80330716008403183c101e1015e031801d006600841e0838b12aa03c200ac0630012005400e803300420f04396838b0e060b1c193833303d214244aa895312ae066c5b98a8d14462ba448a82f102be206440e8d230f721f843f18af714f603644fc8d2f0426015c0e38527087a1e12031c009006600841e0801d07161c0c05f8a23020a03e44a98959145a2b8c031808881f3007400a80bf16e62a3438180330716288c40e88190fc603e405a81050fca00840af800907821cb4202809d16ba2bdc0798111152a05a43b189eb167a34ca088c009006600841e0872d003a0e2c3818a37166903e600e803307161c0c13382e501f1041600e870300660e2c05f8a2310321f8c40e8a8d16e6002400a802107821cb416380f9014e03fc4a98959145a2b8c58e819b152a094466587790c42216207fc01d006600841e0838b0652101207cc01d0e06))) (q (q (ReplayFast.packedGroup 6 0x9600e8009004a00241d3801d113a04f42194025874e04f444e819f083e20b45da87bc803b00740df8024803b0044012833f001217ec019801d0336227c31782dd17b62dac04480690c0e2f6455a80970a6e152c2a4802907821cb4023879f10560dfc202895312ae2ba45168915167a348c49d8bb70876278c0778b6e8053042409a813901c60934061803d00520fbc6624029823a088c415401d806600240088025067e0074026871d0eca27cc4f58919167a2de467c802900221c743b289eb16f22cf44f38a2d13e61b04012833f0a120f0400480690b3a010c6108b7f08d2023406d84d1072500a62fd810b156a067c332857f0051013600e804d0022009459689eb16f22cf44f989190e360cfc00480690b3a2dfc23585f704322d5c62b87c905ca108c6ae404d8066042400e8011004a00242fd833f013e2ad40cf855d0cca27cc4f5857f12322cf45bc8cf90053067c034824f087611a410c844316c2020c278401d806600242fd802500220674038801d0586032411c817702e629ac1208665034204da00ec011004a00242fd803300522cb44f58b7913ce28b459889f312b627a4546871b00de12c40ce833f13b20254202837f070e0e0400e861718b215fc5358c2118ae01340bb853f0a82043c0538492803b00941c083870012007204ac011004a00242fd803300522cb44f58b79067e27644f38b3113e624644f48b730e3601bc2588109033a33bc1da809b013a2d2462c8537012a070c2b982670096029c09b4095804a03ac4b88094813b29ac32d8177035d026e1ff8024812b14b423f80950cde357a04ac9fd0022009419f80090a5a1e1c23f87c30f3e357a014c10900e2067455a817d026619941458a6b0052127c120408981920ec4095877303261b2c13b4035846e121c370401d9922211c42287a3003900ce0da80248053067409b8029036500b60dd8109156a067c10580b30402033c01f803b0d1602ec278402996061702012c01100120d0c0198089007200a409288a1036e18541d48bbd006e1b1c03483b517760b5c1778025005a20ac2eb85ef168600d4308872d0ca6011c4dc89c3137a26ec3cf891911962de42738bb7087611ac3e5842302de377201ac0370216063c083824d010200fc32084f0805b00440148125011206dc01b80690012185401c87b5122e3082012c029024a00244508bbd011206dc1d486c717760bbc18783b5002200e41a185590c1e1e8410287df004900a60448039006600441a1800909621d9c4f489f313d6246459e8b7913b21f2c61087c90f3e00b40348469087617dc2b9821908d600d4014402d8066022401c8011068612c43b389eb16f21f244ec89f1137e279c59889f312320024043871b036e184400f858d005a194c27384b71176135424085ed00be34ba044c0110012228c0448125075217ec5de8cc9061e0bf2049c4c90cd1022600488a3006600441a184b10112007c38e875f13d62de41d485fb01ba16740b14089806612c4008800911460d0c1d485fb011216743b38d0b13d502266cd806b81420462019c009027a0e9c01988a100d606dc48886c707c602545dd406b801200cc45083a7027a00440cd8cc9083e0694545830f0d3e0d5c368827b05a2290a019c01106860024019803900d6007c38e876513d227cc4f58919167a2de427389d90f9630843e4879f011201a421d85f716fe11ac17280298846377425b8028811300441a18009006600e4035801f0e3a1d944f58b790f9227cc48c84e713e226fc4f38b31027a0314308858d0ca6175c25b82731176036426e406b801206dc019c0c9074e04f44518cc90bf61a445de402599d61f22010c19b115100460048011028a008465281bf004900b623b8652804b00440a28021002b066c0c281b300d6040c071401180420024019802d037e00240198021013600240108033005a0054008802507aa27cc4ad83c101260dfc20285fb13ce28b444d871d0112181c3338a9f10421fe46e9409b8bf6226c3c58bd90fa6199a049c0090bf60084019889b00f720ac022c5fb11361e2c5d98bd902ee13da012c0090066226c01080c9076217ec0878177153e0092019c045037e00242fd8015008a0f04010871d00660044258876313ce28b459889f312b60d04202837f00860674038807b0c0e316453585a502ee043c4bc80f705a20b3c31c407b87020e1c1e08009149a24ec42387a30f42007668f8b3712de287c00e8d5e80871c74258876313e6256c1e08341080a0e041c389eb16f22cf44f38a2d16621b044f48a8d0b3a10f45368c211a66010c68f8b3701c2185c29f89d680e3067406f4045802a1c74019801109621d8c4f889bf13ce28b44f986c1004200240dc83a9008a1844216858d0ca6175c25b8071076a2eec59c82d70f461e7c3d089a3121e24f41178791050603cc0fc407183721054539834b068a05d44bc852f00af14c432381aa8067004400a871d0042002401983c1037e03241d8810f165a05cc4f981790d82256c0eb4033837a00440108009074e0774022850100ee03240728afd03b500460048021002200ac0df802d83720d4458d402b833e22a2008c011037e01c40088341002a0f04258802102161c740048ab5033e06042fd812d0cca04dc2bf81b3017200ac016824f0aba13c44f489f313d6110c4ad8b3d16f2) (ReplayFast.packedGroup 6 0x21e422e85df13d227cc5b9891912b6013406e80590716057c20283bb076e01a43954059800203740268057800a21e42ef89eb16f22cf44f98919067e16740348b7f087617dc2468be10f6a07540d3849a809b001431b83f5021206bc3698032805b000443c85df13d62de459e845d067e00b42ce806916fe10ec5ab85f70f92123425d88ef03aa0c2c22a81fa8067001431b819d0cd60304334401580220054008800110f21174019838b007203742ae89e913e627ac5b9895b167a2de40af83bb09d200f4023c3b7008b167421d8d33091a29da01ec19f030100e600280010716117431b887907ea042405281af0bbe27a44f989eb16e6256c5bc8173068216740bc8405091a1f2428883070bb60e42019c00508ba004431b800110f20774055819f0eba27a44f989e713d6288c4ad8b31167a2de401983410b3a00a4202848d1a661f2421d83bb076a0edc3ce8b5d166e2b1c57b87df01de120c40c84db09b21584032402988ba21e43ae89eb16f2032459e89f312b61b044f48a8d0b3a29b469987c90876204c01483ff03ae05e404188b911a602da019c0050c6e21e41fa8109035e0d042ce87c90f3a2ab4563874506f61754401402b800a066c54440298a2e1e9429e4011836a00060028001002200a4019802b014222a431b811501f617ec198402b800a225c01583e107b630f43de841e802300140008897002218dc1f3802517a2045407d83310236197c1a3820c802300e40cf80110142048201cc0050002225c54b8011024202840868bd2802300145e88001800a225c00080110c6e0f9c01a83a90bf61b1c26f811501f606bc0d8819302ee15c46214035800a18dc44b82dc803b00141f281210d8d004600880a1003900be00281b9185900760028001112e0f940908398800300140088897003a18dc1f38117004a066c0ce887508ba1d744f489f313d6246459e8b79087634cc0588027005e0d0c03485910f922a444ea88ef0aa62dfc3ce87ab158e280447f87df116a2514000803503a900be00283e70c6e225c0dc827114e60d14417836d06de2a640d54027800a0f9c090822902121b1c0d882e90626189a012c00507ce18dc44b87ff0cd6151401285350ae215bc5208ad8804b00142e485c700430104563401d800a004444b801d024a066c54580a10e7d00760028011112e21d422e801d033a16743ae89eb167a2de469980a117d60f94090834300d21b1c4778b0705fe12ec24d81fb110a282200ec0110142001400e859d0022117443a875d13d62cf421d8b7913ce2cc44f48b73112e0f9409086c7083a0dfc19287c90f3a2bfc6d48beb074a2c1c334806905fe181c23480851b1612ea00ec06b0023001444b8633033e19a42fd8005033e225c31986690cd601642a28117010e16bc2ac856d030e00440928aa1151500460028069068621d422e8765097627ac0f581ed03d22cf45bc849b18ea11a2002c011000a217c439886b10ca21bc0db827c8023001400e801110e2219c0da80208023009c00e80250022001442f83a90bf6028403d4027803a0094008800510be218c0cd80a117b90096002885f0066218c0cd808a803b0044002885f10d221b443081250336007405083a90bf60b743638cb117b205245dd401d800a21a443688610336217c0928a8b109e2bd434485fb012500460028011003a0094438814e803b0074008800510be21a44368861005e009c1d480a2805f04940ab401d8022001400e802510e2219c0a286b6804b0044002821710c600a200ec00510be21a403c4011800a21cc002886b10de085a004c4450b01001600281bf007a0094017861b0c2e0044002800900720074010871b115206743b289eb167a279c51689f312b6246419e806900a2011410c88b50fbe2804420830b0d321ea201ec03d004a00bc30d8617002200140048039003a008438d88a9033a1d944f58b3d067a2dfc03480510386018a017c011000a002401c801d0042009438d876513ce28b44f9895b005e21143ef804591360cf4202837f0bf6011439b402f802200140048039003a0084012871b115206741e083bd077200f43b289eb167a279c59889f312320cf45bf806900a208640e281c7038627542768b5d09b61354486802f088e07ea01ec0050782002401c801d113617ec03f8772807306d4002c025003a002444e803d04fa001401c861100860f544f883a9137e194c2eb804d0872011c1a687bd0a5e05d44bc404d800a00e401286110012007444e803d04fa010c1ea89f1137e194c2eb89e7145a1c6c1d483b5177621143c687df0e6d011e0028039004a1844004801d113a00f413e804307aa27c44df86530bae0ea421c8347069a1ef40ba805712f1010e09e83fc800b002400e803d0bf6001201ec1b7004a007400480a100672274090802b17520e8c5e7402b913a0dac6644025805606fc012402b804a007400481b50055009600e80110012085c44e808700d20094258876713d227cc4f389eb13e22dcc47b89190d8228b459e89bf0ae600a401c843b0bee11ac23483a90412108c38e81b70aa600cc1928419076a2dbc0cb80af0d4602b4130820f050500ce008801d0012227401c82090aa606dc38e857309622f8427380330c1e182c27588bf02d500ce00e8009113a082401c80110ca612bc28d818915c900a644e819f08b1)) (q (ReplayFast.packedGroup 6 0x6bc0d88da902ea05545a58ad880030014001888f00220374014806908ba000443e876313d62cf402889d513e6256c48c89e914462a3419e8b7f09ce2f842a9801502a2175c6d4802d001e17b424c842500720dcc1b0852d0ce629ec11e87e70dc100e620288190fbe0efa00ac005005201a44f58b3d00a227544f38b310022000c2bf8a9f002a17dc2d880ef11e2131a019c005033e223c5eb402d8ec2263429e402980062a5400280110006223c014819f17b900a600280110006223c5ee8029005717ec26f8a9f0fea0bdc0484029800a000c447801101ba2f7401484b1000218dc43e838b0ec627a44f989eb16e6288c4ad8b3d0056057c35986d7005a0ed4202816902ca11ac21d8d3308d2109446184470ce500b60028637005a05442eb8da910321f7c557402d800a223c2a88a9e805700141fa802b01a900a600280110c6e000c44781bd00520324016834914de2c641f68175035e051c02081db158e07644fb402d800a032401481bd03ba18dc44786b301a20fcc01580e50206076c0ec827704562c640ad83170dc62b1a015c1790252295a014c005037a0fd408486b3000a1d146a3401593aa15fc54f8d3308d616c423a4003800a00a444580110c6e019400280110c6e00540158001067e00a4445800311021d944f989eb11ee246459e8b79005a0b0c2fd82dd0762032426f819f032615fc699813f00d22dfc62b85f702d601442a989d505ca1e3a016c00500060054015800111021d944f58b79167a27cc48c833f005206ec2ce80690962315c2fb87c909760144688825d0f0e0c2c6b2849a80570014014888b002a000c000814502ba06f444084b10ec227a44f989eb16e6256c59e8b79002218dc2fd82dd09be067c2bf8341087634cc53687c90eea1e74696815f077610144618af7076a0edc5ae8ac7155a0b943bf87f304f2097c34984bc8053001400a8003000221e4008863700560cfc0148893033604ac09a81a317b619a461c87030716175c6d48a8f00d215642b8856f0eee1de403183b5080a013c033895312b202b405a8481046626ac57480c7050500a6015800110f2005401c8005000221e4001802b0bbe27cc4ad89e916e6117419f80110c6e00541fa8109037606c41c5814d005100ae0008879002a000c0a2815d037a11741c5875f13d227cc4f58b7312b62cf45bc815f000a21e41dd83410b3a10ec202848d076e2cdc5ae893d14122bdc030844d093500560028015111600140198ab1005500560028001007a0cfc43c819d0006004402e889308ba177c4f489f313ce2a3448c86c112b62cc400982c301920114202801501b20a0409b804b09750056002819d002201744498003000200f400982c3019221e42ef89f312b60cfc4f48a8d12321b044f38b31008a10141da8047076e0eec4f58b791446117431b802d0afe29ac00a87cb0f9216c421f8565161d011e002810b03ca090409b4045800a004c273819d00ba224c22e800106fe0e0c1c48045008e04dc025824117c2154c10d808302e60d840c88a7b0bae003c0e6805a808f001400080d903b634ac005836112c625bc4d98a7b0906136426d8561089e18942d9866f0a5210c424c4045800a0dfc0ce805d0c6e042c0998137048207940b98c15093e21340c88ab90af2301a009c0050c6e0fd40848013035e05cc120403d8006051422e800110f22b6c00280110c6e00041a08003037a0e2c0a2845d00ee057443c819d077610141da83b70026036408585df13d2279c4f58a2316622de435a86d7002a00b66b686650ab2175c2678819103a136c2dd8b0e802b15fc53580b10f921f2c2d88b370eee2c3c3d28672802700140ce805d0c6e04dc0d8809d036605546b64003800a0004009885f1116224c00a8003005a00e619f845d0eba27cc4ad891913d22dcc02b80690716057c2a9872b076e1012016c0050026224c0008003067e005442f888b08ba1d744f9895b13d22dcc008863707ea04240d8814d005a0e2c014c2f1080a001422e875d13d62de419f8591167a27cc47b859d00d2123425d816b04ba0c140a188ed0935000e00280150022004c449888b10be0004001803d08ba1d744f58b79167a27cc4ad89e916e60d04014838b02be0eec023840480530d0422e875d13d62de459e89f312b607740648029077610141db8045010605e402680e48007001400988931116004431b83f5021200e40d780c902e605e40014015802201c2009c005002a004431b801300cb066c16e4013800a005400886370002004c2fd82dd09be067c2bf88810eca27ac5bc834114da1f24002877500ca0fcc1d7882a80cb00143ce8aad158e1fcc374404d81fa076c0898a148067067418f802a802700140008881002218dc00a83f5021206bc0d88033029a0d042ce804d0bf605cc0ba84df0ae214d429b805900d22dfc3b289f313d623dc59e8b7902d611ac2fb8c5705c6004c5a0878680b3001408483f502f2000c0d980c903fe327414987450495013600285330a6217a42d784de805700140ce8c34802b00140008879002218dc00a833f009a066c3358669005603746d480690ae215bc04c80590716018c1da8405009e254c05380b515d204e406c8b6e80c7001431b8a7d02ea2b6202cc0050c6e066c3348da9005604c4064820106ea03f40ed873100362eba026c001067e) (ReplayFast.packedGroup 6 0x28013001600741f380030c8a042c0d88001024a063c5c2813901c60124239801700f9000600080050016001c1a180130006191400e83e7021606c40a6842d10fe00242588767010e27cc4f5806911ee246459e8b7902d600a42b9821900a211a43e4814306161a6c2b288e713fe1eaa004c0050002004c0018645003a0f9c08581b10016031409e80c901a60e94072888d082a00ec03e83130032056427f8192800f000400280130006191400e83e7021606bc44882170086009c2588175000e1ef46f1841910f609ac1bf8b0713d21e545118c13158d000e0008005002600741f3842d0006002444a8125083a1b1c2bd83a9160e0e5c43b8313062a33f400686530c0e184c56387311005003600280010006007400983e70012225409286c7075221dc0cc87030af60dfc005803700d2059c1a1842d1372270c2ad8a23123202b405a881917ca1fa46684009800a0004005800306860074216887f001a12c43b389eb16f21f2c3ba8009111a0ea422d80050002002c0068003068621fc258876713e6246400e80130012007c273888d085a27ac5bc87c90f3a1f2c01489f1137e27a45468b7307ce194c30386090c1a184c56387f304f21a4c00788c3046202b42ee8524801f14b42a0877d09321204339400980020024001887f085a002c1a1800d09621d9c4f58b790f9627cc48c802913e226fc4f48a8d096a2a443bc86530c12183429689a1044e2584056843111861264029803080130004002800310fe10b40058343001a12c43b389eb16f21f2c3e489f3123200a459e89e916e601a400488ef1a6601445db82190ae60c2c3d58a01140e259c49b8787070a003a006c001000a000c43f800b06860074009842d01a6223425a845d002a1404008871f099600944f989eb0c12183448c8b790f921f2c65b8a910ef214b44d18907140e31b40064015803a0e9409e80c9002601cc10081df03b5000e0028001002600741f3842d1122010c0018ae10962001c5e882090e3e006c00a8023004a0dfc303841900420d1c0d781ab01ee13fc60e401b8002001400e889100062b84104871f0026001c216801b0c0e0884012860108510096000887b159a177a00dc005003a2244010801a8047000457087df002a21ec2ef8ad110310086002801d002605dc0ba85a30f7a0b9a00ac0051715000e00e8015024a000a00dc005002600741f38020802b0014000800b00d200740098891008610b4258800704121c7c26589e913e627ac5468919167a154c2b9846908d610ec69985f70012014422386a30bda1494056818d08ea24f454287ed0dc10046002801307ea0324009800b021206ec072824100da09140b9802280170014009801d00161914085802a801700140008013003a00bc25a81b907ce10b400a80031aa221dc22e801113d227c45b98a23137e194c303860d004a00ac08181db0366002c016837f003500b6000800510ee12d440e84c51032179c3bd87791346287448281d304be08bc236402b800a06e41f381af02e605d40bc8a7301ca060c20a4025800a00042168013003a00bc0dc800310ee12d400889f1137e194c30383e701920e9400dc41514e60d140ba801a80230014000801d005e354422e80150e3e06e40088002802b001400e81b900260f9c08480151856212c1ac80cb0696023a00ec1bf0001006e0c884ff03550056002815d02120fd40d7817302ea0162003c001000a175c25a8006802706dc000401190ee1d72001c00517a10006002800303360074449863705ba001400d8013002a000c0cd801d112618dc33586690022000401581a301ba36a439285710ade00941da806280570014001819b003a224c5ee401d836a0072014c05f18d1009643c834100d2019a00ec0050006066c44980010e1e0494545401b800a000c0cd889300021c3c0a28a8a802b0014001819b1126000438781351515004e00280030336224c000870f02562a2a006c219042600340ea400f831a29ec11a826280070014000800f0c6e000c44b80270e3e067c008c0250069000e002800f00021c3c001871f033e042c60384430022004c00a824308ae0b0c0d98077026d0056258859d0aba27a44f58b73167a118c234843b084a01a402a82c9145e0634483861880270014000870f001e000c38f810b033e301c31b80c9026e047c00280010e1e003c001871f0216067c60380c9026e00fc025801103ba110c10a859d049e020403e84690946006c59e86ed13d609d42f083b080230014000870f033e085437e8a970b8a2a7a001c005001e18dc000870f07ea04240d7801111020d04009817702ea167400a84b10aba27a44f58a23167a2de43e4879d0d2a2ab442e888b0fbe200c1c58a9110321b5c37584bf0e5e0a64001806902b90056002863702120fd40d7817502e6004c0d880010e1e03240dd807301ca0d6402c803b00fa0c745a580191632039c5564011800a18dc1fa8109035e0004387888f0caa2ab42ea8afb153e14d42fa8150801f0014000870f036a225c007871f0c66067c5e986691b5215bc2b685bf09ea29d2007c00507ca048400e841d074a2c1c1cb8311062a0a52001c9d502e1000600180110002066c03a4001800600cc00280110006223c5ee802b000a004431b8003111e00041fa81090e46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688615 : (runProg 6 (evenMask 217) (s688615,get4 s688615 0) p688615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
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
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3146,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z969,Z3852,Z969,Z969⟩,(R u16 Z1612 16),(R u78 Z2374 78)⟩,⟨⟨(R Z193 u76 76),Z3282,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1165,Z1874,(R u49 Z2530 49)⟩,⟨⟨Z330,Z3491,Z330,Z330⟩,(R u25 Z1343 25),Z2058,Z2748⟩,⟨⟨(R u78 Z703 78),Z3668,(R u78 Z703 78),(R u78 Z703 78)⟩,Z1502,Z2228,Z2963⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3205 u118 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1024 116),Z3873,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1712,Z2402⟩,⟨⟨(R u65 Z238 65),Z3305,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1230,Z1913,(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3527,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u89 Z1383 89),Z2076,Z2801⟩,⟨⟨Z765,Z3703,Z765,Z765⟩,(R u78 Z1538 78),Z2255,Z3005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3233,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1068 u17 17),Z3893,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1763 u97 97),Z2426⟩,⟨⟨(R u78 Z282 78),Z3326,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1247,(R Z1973 u118 118),(R u116 Z2670 116)⟩,⟨⟨Z479,Z3570,Z479,Z479⟩,(R u12 Z1413 12),(R u41 Z2125 41),Z2823⟩,⟨⟨Z883,Z3763,Z883,Z883⟩,Z1562,Z2300,(R Z3073 u52 52)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3265,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1118 u24 24),Z1827,Z2473⟩,⟨⟨Z305,Z3395,Z305,Z305⟩,(R u25 Z1295 25),Z2011,Z2705⟩,⟨⟨(R u12 Z575 12),Z3637,(R u12 Z575 12),(R u12 Z575 12)⟩,(R u25 Z1454 25),(R u41 Z2181 41),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩,⟨⟨Z928,Z3806,Z928,Z928⟩,Z1586,Z2341,Z3107⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3164,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z986 u81 81),Z3857,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1636,Z2384⟩,⟨⟨(R u1 Z201 1),Z3291,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1173 u24 24),Z1881,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z334,Z3498,Z334,Z334⟩,(R u25 Z1355 25),Z2063,Z2752⟩,⟨⟨(R u78 Z717 78),Z3674,(R u78 Z717 78),(R u78 Z717 78)⟩,Z1513,(R u12 Z2233 12),Z2983⟩⟩,⟨⟨⟨Z87,(R Z3209 u118 118),Z87,Z87⟩,⟨(R u116 Z1035 116),Z3877,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1728,Z2411⟩,⟨⟨Z250,Z3309,Z250,Z250⟩,Z1235,Z1929,(R u113 Z2616 113)⟩,⟨⟨Z386,Z3533,Z386,Z386⟩,(R u12 Z1400 12),(R u41 Z2086 41),Z2805⟩,⟨⟨(R Z771 u80 80),Z3722,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u78 Z1542 78),Z2263,(R Z3023 u57 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3237,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1078,Z3903,Z1078,Z1078⟩,Z1772,Z2434⟩,⟨⟨(R u78 Z287 78),Z3333,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u25 Z1257 25),Z1977,(R u116 Z2674 116)⟩,⟨⟨(R u78 Z504 78),Z3601,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1429,(R u105 Z2146 105),Z2830⟩,⟨⟨Z897,Z3769,Z897,Z897⟩,Z1569,(R u105 Z2309 105),(R Z3077 u52 52)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3269,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1127,(R (R Z1843 u40 40) u52 52),(R Z2485 u80 80)⟩,⟨⟨Z310,Z3417,Z310,Z310⟩,(R u89 Z1315 89),Z2017,(R u113 Z2724 113)⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z3644,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,(R u89 Z1474 89),Z2195,(R u116 Z2873 116)⟩,⟨⟨Z941,Z3827,Z941,Z941⟩,Z1593,Z2358,Z3114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3174,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z3862,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1643,Z2390⟩,⟨⟨(R u65 Z221 65),Z3297,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1194,(R Z1897 u33 33),(R u113 Z2557 113)⟩,⟨⟨Z341,Z3506,Z341,Z341⟩,(R u89 Z1369 89),Z2067,Z2789⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z3680,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(R Z1523 u14 14),Z2237,Z2989⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3219,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1045,Z3882,Z1045,Z1045⟩,(R Z1736 u33 33),Z2415⟩,⟨⟨Z260,Z3317,Z260,Z260⟩,Z1239,(R Z1945 u40 40),(R u116 Z2662 116)⟩,⟨⟨Z395,Z3539,Z395,Z395⟩,(R u12 Z1404 12),(R u105 Z2102 105),Z2815⟩,⟨⟨(R Z775 u80 80),Z3753,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u78 Z1546 78),Z2276,Z3034⟩⟩,⟨⟨⟨Z148,Z3257,Z148,Z148⟩,⟨Z1100,Z3909,Z1100,Z1100⟩,(R Z1791 u33 33),(R u16 Z2448 16)⟩,⟨⟨(R u78 Z291 78),Z3341,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u89 Z1273 89),Z1995,(R u116 Z2678 116)⟩,⟨⟨(R Z538 u9 9),Z3613,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1438,(R u105 Z2151 105),Z2835⟩,⟨⟨Z902,Z3776,Z902,Z902⟩,Z1573,(R u105 Z2319 105),(R u116 Z3086 116)⟩⟩,⟨⟨⟨Z179,Z3273,Z179,Z179⟩,(R Z1144 u118 118),Z1853,(R u49 Z2491 49)⟩,⟨⟨Z317,Z3424,Z317,Z317⟩,(R u89 Z1319 89),Z2022,Z2736⟩,⟨⟨(R (R Z643 u9 9) u14 14),Z3651,(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,(R u89 Z1484 89),(R u105 Z2200 105),(R u116 Z2885 116)⟩,⟨⟨Z946,Z3831,Z946,Z946⟩,Z1597,Z2366,(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3182,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3868,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R Z1655 u80 80),Z2397⟩,⟨⟨(R u65 Z231 65),Z3301,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1198,Z1906,(R u49 Z2590 49)⟩,⟨⟨Z349,Z3515,Z349,Z349⟩,(R u89 Z1379 89),Z2072,Z2794⟩,⟨⟨Z739,Z3688,Z739,Z739⟩,Z1530,(R u12 Z2241 12),(R Z2996 u121 121)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3227,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1056,Z3886,Z1056,Z1056⟩,Z1755,Z2422⟩,⟨⟨(R u78 Z275 78),Z3321,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1243,Z1957,(R u116 Z2666 116)⟩,⟨⟨(R Z403 u80 80),Z3557,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1409,(R u41 Z2119 41),Z2819⟩,⟨⟨(R u16 Z787 16),Z3759,(R u16 Z787 16),(R u16 Z787 16)⟩,Z1557,(R u41 Z2287 41),(R Z3049 u121 121)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3261,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1112,Z3915,Z1112,Z1112⟩,Z1808,Z2466⟩,⟨⟨Z300,Z3386,Z300,Z300⟩,(R u25 Z1289 25),(R Z2000 u40 40),(R u49 Z2686 49)⟩,⟨⟨(R (R Z562 u73 73) u76 76),Z3617,(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,(R Z1446 u76 76),Z2170,Z2839⟩,⟨⟨Z921,Z3787,Z921,Z921⟩,Z1582,Z2331,(R u116 Z3096 116)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3277,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1148,(R u116 Z1864 116),(R u113 Z2511 113)⟩,⟨⟨Z322,Z3445,Z322,Z322⟩,(R u89 Z1323 89),Z2026,Z2744⟩,⟨⟨(R u78 Z653 78),Z3656,(R u78 Z653 78),(R u78 Z653 78)⟩,(R u89 Z1491 89),(R u105 Z2211 105),Z2958⟩,⟨⟨(R Z960 u17 17),Z3847,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1601,(R u78 Z2370 78),Z3139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3156 u121 121),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z3853,Z979,Z979⟩,(R u16 Z1618 16),(R u78 Z2375 78)⟩,⟨⟨Z194,Z3284,Z194,Z194⟩,(R Z1170 u24 24),Z1875,(R u49 Z2531 49)⟩,⟨⟨Z331,Z3493,Z331,Z331⟩,(R u25 Z1345 25),Z2059,Z2749⟩,⟨⟨(R u78 Z705 78),Z3670,(R u78 Z705 78),(R u78 Z705 78)⟩,Z1504,(R u12 Z2230 12),Z2964⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3206 u118 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z3874,Z1029,Z1029⟩,Z1723,Z2404⟩,⟨⟨(R u65 Z239 65),Z3306,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1232,(R Z1922 u97 97),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z382,Z3528,Z382,Z382⟩,Z1392,Z2077,Z2802⟩,⟨⟨Z766,Z3704,Z766,Z766⟩,Z1539,Z2257,Z3006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3234,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,Z3898,Z1070,Z1070⟩,Z1765,Z2427⟩,⟨⟨(R u78 Z284 78),Z3327,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1249,(R Z1974 u118 118),(R u116 Z2671 116)⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3575,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,(R u12 Z1414 12),(R u41 Z2126 41),Z2827⟩,⟨⟨Z894,Z3764,Z894,Z894⟩,Z1563,(R u105 Z2303 105),(R Z3074 u52 52)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3266,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1119 u24 24),(R (R Z1839 u40 40) u52 52),Z2475⟩,⟨⟨Z306,Z3397,Z306,Z306⟩,(R u25 Z1296 25),Z2013,(R u113 Z2718 113)⟩,⟨⟨(R u12 Z580 12),Z3639,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u25 Z1458 25),(R u41 Z2183 41),(R (R Z2864 u24 24) u40 40)⟩,⟨⟨(R Z933 u81 81),Z3821,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1587,Z2343,Z3108⟩⟩⟩,⟨⟨⟨⟨Z35,Z3165,Z35,Z35⟩,⟨(R Z988 u81 81),Z3859,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1637,Z2385⟩,⟨⟨(R u1 Z206 1),Z3293,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1183,Z1885,(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z335,Z3500,Z335,Z335⟩,(R u25 Z1356 25),Z2064,Z2753⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3675,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,Z1515,Z2234,Z2984⟩⟩,⟨⟨⟨Z88,(R Z3210 u118 118),Z88,Z88⟩,⟨Z1036,Z3878,Z1036,Z1036⟩,Z1730,Z2412⟩,⟨⟨Z251,Z3310,Z251,Z251⟩,Z1236,Z1931,(R u116 Z2659 116)⟩,⟨⟨Z389,Z3534,Z389,Z389⟩,Z1401,(R u41 Z2090 41),Z2806⟩,⟨⟨(R Z772 u80 80),Z3735,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u78 Z1543 78),Z2266,(R Z3025 u57 57)⟩⟩,⟨⟨⟨Z141,Z3245,Z141,Z141⟩,⟨(R Z1093 u81 81),Z3904,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1773,Z2435⟩,⟨⟨(R u78 Z288 78),Z3335,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u25 Z1261 25),Z1988,(R u116 Z2675 116)⟩,⟨⟨(R (R Z509 u73 73) u76 76),Z3603,(R (R Z509 u73 73) u76 76),(R (R Z509 u73 73) u76 76)⟩,Z1431,(R u105 Z2147 105),Z2832⟩,⟨⟨Z898,Z3771,Z898,Z898⟩,Z1570,(R u105 Z2313 105),(R Z3078 u52 52)⟩⟩,⟨⟨⟨Z173,Z3270,Z173,Z173⟩,Z1129,(R (R Z1844 u40 40) u52 52),(R Z2486 u80 80)⟩,⟨⟨Z314,Z3418,Z314,Z314⟩,(R u89 Z1316 89),Z2018,(R u113 Z2725 113)⟩,⟨⟨(R u12 Z589 12),Z3645,(R u12 Z589 12),(R u12 Z589 12)⟩,(R u89 Z1478 89),(R u105 Z2197 105),Z2874⟩,⟨⟨Z942,Z3828,Z942,Z942⟩,Z1594,(R u78 Z2359 78),Z3119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3177,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3864,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1647,Z2391⟩,⟨⟨(R u65 Z225 65),Z3298,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1195,Z1899,Z2575⟩,⟨⟨Z343,Z3509,Z343,Z343⟩,(R u89 Z1370 89),Z2069,Z2790⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z3682,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(R Z1525 u14 14),(R u12 Z2238 12),Z2990⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3221,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1046,Z3883,Z1046,Z1046⟩,(R Z1737 u33 33),Z2416⟩,⟨⟨Z263,Z3318,Z263,Z263⟩,Z1240,(R Z1947 u40 40),(R u116 Z2663 116)⟩,⟨⟨Z398,Z3543,Z398,Z398⟩,(R u12 Z1406 12),(R u105 Z2106 105),Z2816⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z3755,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,Z1548,(R u41 Z2277 41),Z3035⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3258,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1101,Z3910,Z1101,Z1101⟩,Z1796,(R Z2456 u40 40)⟩,⟨⟨Z292,Z3375,Z292,Z292⟩,(R u89 Z1277 89),Z1997,(R u116 Z2679 116)⟩,⟨⟨Z555,Z3614,Z555,Z555⟩,(R Z1441 u76 76),(R u105 Z2152 105),Z2836⟩,⟨⟨(R Z907 u17 17),Z3778,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1576,(R u105 Z2320 105),(R u116 Z3092 116)⟩⟩,⟨⟨⟨Z180,Z3274,Z180,Z180⟩,(R Z1145 u118 118),(R u116 Z1854 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z319,Z3427,Z319,Z319⟩,(R u89 Z1320 89),Z2023,Z2737⟩,⟨⟨(R u78 Z646 78),Z3652,(R u78 Z646 78),(R u78 Z646 78)⟩,(R u89 Z1485 89),(R u105 Z2207 105),(R Z2890 u118 118)⟩,⟨⟨Z954,Z3832,Z954,Z954⟩,Z1598,Z2367,Z3133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3183,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3869,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R Z1656 u80 80),Z2399⟩,⟨⟨(R u65 Z232 65),Z3302,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1199,Z1907,(R u49 Z2591 49)⟩,⟨⟨Z352,Z3521,Z352,Z352⟩,(R u89 Z1380 89),Z2073,Z2795⟩,⟨⟨Z750,Z3697,Z750,Z750⟩,(R u78 Z1534 78),(R u12 Z2242 12),(R Z2997 u121 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3230,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1057,Z3887,Z1057,Z1057⟩,Z1756,Z2423⟩,⟨⟨Z276,Z3323,Z276,Z276⟩,Z1244,Z1959,(R u116 Z2667 116)⟩,⟨⟨(R Z404 u80 80),Z3559,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u12 Z1410 12),(R u41 Z2120 41),Z2820⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z3760,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1558,(R u41 Z2288 41),(R Z3051 u121 121)⟩⟩,⟨⟨⟨Z153,Z3262,Z153,Z153⟩,⟨Z1113,Z3916,Z1113,Z1113⟩,(R Z1815 u97 97),Z2467⟩,⟨⟨Z302,Z3392,Z302,Z302⟩,(R u25 Z1290 25),(R Z2001 u40 40),(R u49 Z2698 49)⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z3619,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,Z1447,(R u41 Z2171 41),Z2840⟩,⟨⟨Z922,Z3791,Z922,Z922⟩,Z1583,Z2332,(R u116 Z3098 116)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3278,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1159,Z1866,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z326,Z3467,Z326,Z326⟩,(R u89 Z1324 89),Z2027,Z2745⟩,⟨⟨Z658,Z3660,Z658,Z658⟩,(R u89 Z1492 89),(R u105 Z2212 105),Z2959⟩,⟨⟨(R Z962 u17 17),Z3848,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1605,(R u78 Z2371 78),Z3140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3157 u121 121),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z3854,Z980,Z980⟩,(R Z1628 u24 24),Z2376⟩,⟨⟨(R u1 Z195 1),Z3288,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1171 u24 24),Z1879,(R u49 Z2532 49)⟩,⟨⟨Z332,Z3495,Z332,Z332⟩,(R u25 Z1352 25),Z2060,Z2750⟩,⟨⟨(R u78 Z706 78),Z3671,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1509,Z2231,(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3207,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 Z1031 116),Z3875,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z1724,Z2405⟩,⟨⟨Z244,Z3307,Z244,Z244⟩,Z1233,(R Z1923 u97 97),(R u113 Z2614 113)⟩,⟨⟨Z383,Z3530,Z383,Z383⟩,Z1394,Z2079,Z2803⟩,⟨⟨Z768,Z3706,Z768,Z768⟩,(R u78 Z1540 78),Z2260,Z3007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3235,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,Z3901,Z1071,Z1071⟩,Z1770,Z2428⟩,⟨⟨Z285,Z3328,Z285,Z285⟩,Z1250,(R Z1975 u118 118),(R u116 Z2672 116)⟩,⟨⟨(R u78 Z502 78),Z3591,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1425,(R u105 Z2144 105),Z2828⟩,⟨⟨Z895,Z3765,Z895,Z895⟩,Z1567,(R u105 Z2307 105),Z3075⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3267,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1120,(R Z1840 u40 40),(R Z2483 u80 80)⟩,⟨⟨Z307,Z3399,Z307,Z307⟩,(R u25 Z1297 25),Z2015,(R u113 Z2719 113)⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z3641,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,(R u25 Z1465 25),(R u41 Z2184 41),(R (R (R Z2865 u24 24) u40 40) u52 52)⟩,⟨⟨(R Z934 u81 81),Z3823,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1588,Z2346,Z3109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3168,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z3860,Z989,Z989⟩,Z1639,Z2387⟩,⟨⟨(R u1 Z207 1),Z3294,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1184,Z1891,(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z336,Z3503,Z336,Z336⟩,Z1366,Z2065,Z2754⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z3677,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,Z1518,Z2235,Z2985⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,Z3880,Z1042,Z1042⟩,Z1731,Z2413⟩,⟨⟨Z257,Z3311,Z257,Z257⟩,Z1237,Z1933,(R u116 Z2660 116)⟩,⟨⟨Z391,Z3536,Z391,Z391⟩,(R u12 Z1402 12),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2807⟩,⟨⟨(R Z773 u80 80),Z3738,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1544,(R Z2272 u76 76),Z3031⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3246,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1094 u81 81),Z3907,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1775,(R u16 Z2439 16)⟩,⟨⟨Z289,Z3339,Z289,Z289⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1992,(R u116 Z2676 116)⟩,⟨⟨Z512,Z3608,Z512,Z512⟩,Z1433,(R u105 Z2149 105),Z2833⟩,⟨⟨Z899,Z3773,Z899,Z899⟩,Z1571,(R u105 Z2314 105),(R u116 Z3080 116)⟩⟩,⟨⟨⟨Z174,Z3271,Z174,Z174⟩,Z1142,(R u116 Z1847 116),(R Z2487 u80 80)⟩,⟨⟨Z315,Z3420,Z315,Z315⟩,(R u89 Z1317 89),Z2019,(R u113 Z2726 113)⟩,⟨⟨Z618,Z3647,Z618,Z618⟩,(R u89 Z1479 89),(R u105 Z2198 105),Z2876⟩,⟨⟨Z943,Z3829,Z943,Z943⟩,Z1595,(R u78 Z2364 78),Z3125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3179,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3866,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,(R Z1653 u80 80),Z2392⟩,⟨⟨(R u65 Z226 65),Z3299,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1196,Z1900,(R u49 Z2586 49)⟩,⟨⟨Z344,Z3510,Z344,Z344⟩,(R u89 Z1371 89),Z2070,Z2791⟩,⟨⟨Z724,Z3684,Z724,Z724⟩,Z1528,(R u12 Z2239 12),Z2991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3222,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1050,Z3884,Z1050,Z1050⟩,Z1749,Z2417⟩,⟨⟨Z266,Z3319,Z266,Z266⟩,Z1241,(R Z1948 u40 40),(R u116 Z2664 116)⟩,⟨⟨(R Z400 u80 80),Z3553,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1407,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2817⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z3756,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,Z1553,(R u41 Z2281 41),Z3042⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3259,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1102,Z3911,Z1102,Z1102⟩,Z1797,Z2462⟩,⟨⟨(R u78 Z293 78),Z3384,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1998 u40 40),(R u116 Z2680 116)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,(R Z1443 u76 76),(R u105 Z2153 105),Z2837⟩,⟨⟨(R Z908 u17 17),Z3783,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1579,(R u105 Z2321 105),(R u116 Z3093 116)⟩⟩,⟨⟨⟨Z183,Z3275,Z183,Z183⟩,(R Z1146 u118 118),(R u116 Z1860 116),(R u113 Z2506 113)⟩,⟨⟨Z320,Z3428,Z320,Z320⟩,(R u89 Z1321 89),Z2024,Z2742⟩,⟨⟨(R u78 Z647 78),Z3653,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u89 Z1486 89),(R u105 Z2208 105),Z2946⟩,⟨⟨Z955,Z3842,Z955,Z955⟩,Z1599,(R u78 Z2368 78),Z3134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3184,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z3871,Z1018,Z1018⟩,(R Z1657 u80 80),Z2400⟩,⟨⟨(R u65 Z233 65),Z3303,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1228,Z1911,(R Z2600 u52 52)⟩,⟨⟨Z353,Z3524,Z353,Z353⟩,(R u89 Z1381 89),Z2074,Z2796⟩,⟨⟨Z761,Z3699,Z761,Z761⟩,(R u78 Z1536 78),(R u12 Z2243 12),Z2999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3231,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1058,Z3888,Z1058,Z1058⟩,(R Z1761 u97 97),Z2424⟩,⟨⟨Z277,Z3324,Z277,Z277⟩,Z1245,(R Z1971 u118 118),(R u116 Z2668 116)⟩,⟨⟨(R Z405 u80 80),Z3560,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u12 Z1411 12),(R u41 Z2122 41),Z2821⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z3761,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,Z1560,(R u41 Z2293 41),Z3052⟩⟩,⟨⟨⟨Z154,Z3263,Z154,Z154⟩,(R Z1116 u24 24),Z1818,Z2469⟩,⟨⟨Z303,Z3393,Z303,Z303⟩,(R u25 Z1292 25),(R Z2002 u40 40),(R u49 Z2699 49)⟩,⟨⟨(R u12 Z573 12),Z3620,(R u12 Z573 12),(R u12 Z573 12)⟩,(R u25 Z1448 25),(R u41 Z2172 41),(R (R Z2861 u40 40) u52 52)⟩,⟨⟨Z926,Z3801,Z926,Z926⟩,Z1584,Z2337,Z3101⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3279,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1160,Z1871,Z2522⟩,⟨⟨Z328,Z3488,Z328,Z328⟩,Z1340,Z2028,Z2746⟩,⟨⟨(R Z670 u73 73),Z3665,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1497,Z2221,Z2960⟩,⟨⟨Z967,Z3849,Z967,Z967⟩,Z1606,Z2372,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,Z3856,Z981,Z981⟩,Z1634,Z2382⟩,⟨⟨(R u1 Z200 1),Z3290,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1172 u24 24),Z1880,(R Z2548 u52 52)⟩,⟨⟨Z333,Z3496,Z333,Z333⟩,(R u25 Z1354 25),Z2061,Z2751⟩,⟨⟨(R u78 Z707 78),Z3672,(R u78 Z707 78),(R u78 Z707 78)⟩,Z1511,(R u12 Z2232 12),(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3208 u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1034 116),Z3876,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1725,Z2410⟩,⟨⟨Z247,Z3308,Z247,Z247⟩,Z1234,Z1924,(R u113 Z2615 113)⟩,⟨⟨Z385,Z3531,Z385,Z385⟩,Z1399,(R u41 Z2085 41),Z2804⟩,⟨⟨Z769,Z3716,Z769,Z769⟩,Z1541,Z2261,Z3016⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,Z3902,Z1072,Z1072⟩,Z1771,Z2429⟩,⟨⟨Z286,Z3331,Z286,Z286⟩,(R u25 Z1256 25),(R Z1976 u118 118),(R u116 Z2673 116)⟩,⟨⟨(R u78 Z503 78),Z3598,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1427,(R u105 Z2145 105),Z2829⟩,⟨⟨Z896,Z3767,Z896,Z896⟩,Z1568,(R u105 Z2308 105),(R Z3076 u52 52)⟩⟩,⟨⟨⟨Z160,Z3268,Z160,Z160⟩,(R Z1121 u24 24),(R (R Z1841 u40 40) u52 52),(R Z2484 u80 80)⟩,⟨⟨Z309,Z3412,Z309,Z309⟩,Z1314,Z2016,(R u113 Z2720 113)⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z3642,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,Z1471,(R u41 Z2185 41),(R (R (R Z2866 u24 24) u40 40) u52 52)⟩,⟨⟨Z936,Z3826,Z936,Z936⟩,Z1589,Z2357,Z3113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3170,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,Z3861,Z991,Z991⟩,Z1641,Z2388⟩,⟨⟨(R u1 Z213 1),Z3296,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1187,(R Z1896 u33 33),(R u113 Z2556 113)⟩,⟨⟨Z340,Z3505,Z340,Z340⟩,(R u89 Z1368 89),Z2066,Z2787⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3679,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(R Z1521 u14 14),(R u12 Z2236 12),Z2988⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1044,Z3881,Z1044,Z1044⟩,Z1732,Z2414⟩,⟨⟨Z259,Z3312,Z259,Z259⟩,Z1238,Z1942,(R u116 Z2661 116)⟩,⟨⟨Z392,Z3538,Z392,Z392⟩,Z1403,(R u105 Z2101 105),Z2813⟩,⟨⟨(R Z774 u80 80),Z3752,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u78 Z1545 78),(R Z2273 u76 76),Z3032⟩⟩,⟨⟨⟨Z147,Z3252,Z147,Z147⟩,⟨Z1095,Z3908,Z1095,Z1095⟩,(R Z1789 u33 33),(R u16 Z2442 16)⟩,⟨⟨(R u78 Z290 78),Z3340,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u89 Z1272 89),Z1994,(R u116 Z2677 116)⟩,⟨⟨(R u12 Z519 12),Z3609,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1435,(R u105 Z2150 105),Z2834⟩,⟨⟨Z901,Z3774,Z901,Z901⟩,Z1572,(R u105 Z2315 105),Z3082⟩⟩,⟨⟨⟨Z177,Z3272,Z177,Z177⟩,(R Z1143 u118 118),(R u116 Z1852 116),(R u49 Z2490 49)⟩,⟨⟨Z316,Z3422,Z316,Z316⟩,(R u89 Z1318 89),Z2020,(R Z2731 u118 118)⟩,⟨⟨Z638,Z3649,Z638,Z638⟩,(R u89 Z1480 89),(R u105 Z2199 105),(R u116 Z2884 116)⟩,⟨⟨Z945,Z3830,Z945,Z945⟩,Z1596,(R u78 Z2365 78),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3180,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u52 52),Z3867,(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z1654,Z2396⟩,⟨⟨(R u65 Z227 65),Z3300,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1197,Z1901,(R u49 Z2589 49)⟩,⟨⟨Z346,Z3512,Z346,Z346⟩,(R u89 Z1378 89),Z2071,Z2793⟩,⟨⟨(R u16 Z734 16),Z3686,(R u16 Z734 16),(R u16 Z734 16)⟩,(R u78 Z1529 78),Z2240,(R Z2994 u121 121)⟩⟩,⟨⟨⟨Z113,Z3223,Z113,Z113⟩,⟨Z1052,Z3885,Z1052,Z1052⟩,Z1751,Z2418⟩,⟨⟨(R Z268 u14 14),Z3320,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1242,(R Z1950 u40 40),(R u116 Z2665 116)⟩,⟨⟨(R Z401 u80 80),Z3555,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u12 Z1408 12),Z2117,Z2818⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z3758,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,Z1555,(R u41 Z2282 41),Z3044⟩⟩,⟨⟨⟨Z151,Z3260,Z151,Z151⟩,⟨Z1103,Z3914,Z1103,Z1103⟩,Z1798,Z2463⟩,⟨⟨Z296,Z3385,Z296,Z296⟩,Z1288,(R Z1999 u40 40),Z2681⟩,⟨⟨Z557,Z3616,Z557,Z557⟩,(R Z1444 u76 76),Z2169,Z2838⟩,⟨⟨Z920,Z3784,Z920,Z920⟩,Z1581,Z2329,Z3094⟩⟩,⟨⟨⟨Z186,Z3276,Z186,Z186⟩,(R Z1147 u118 118),(R u116 Z1861 116),(R u113 Z2507 113)⟩,⟨⟨Z321,Z3439,Z321,Z321⟩,(R u89 Z1322 89),Z2025,Z2743⟩,⟨⟨(R u78 Z648 78),Z3654,(R u78 Z648 78),(R u78 Z648 78)⟩,(R u89 Z1490 89),(R u105 Z2209 105),Z2957⟩,⟨⟨(R Z957 u17 17),Z3843,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1600,Z2369,Z3135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1019 116),Z3872,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z1658 u80 80),Z2401⟩,⟨⟨(R u65 Z237 65),Z3304,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1229,Z1912,(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R u16 Z355 16),Z3525,(R u16 Z355 16),(R u16 Z355 16)⟩,(R u89 Z1382 89),Z2075,Z2797⟩,⟨⟨Z764,Z3701,Z764,Z764⟩,Z1537,Z2254,Z3004⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3232,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1067 u17 17),Z3890,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1762 u97 97),Z2425⟩,⟨⟨(R u78 Z281 78),Z3325,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1246,Z1972,(R u116 Z2669 116)⟩,⟨⟨Z459,Z3561,Z459,Z459⟩,Z1412,(R u41 Z2123 41),Z2822⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z3762,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1561,(R u41 Z2295 41),Z3056⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3264,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1117 u24 24),Z1820,Z2472⟩,⟨⟨Z304,Z3394,Z304,Z304⟩,(R u25 Z1293 25),Z2003,(R u49 Z2700 49)⟩,⟨⟨(R u12 Z574 12),Z3632,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u25 Z1452 25),(R u41 Z2173 41),(R (R Z2862 u24 24) u52 52)⟩,⟨⟨Z927,Z3803,Z927,Z927⟩,Z1585,Z2340,Z3105⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3281,(R Z192 u76 76),(R Z192 u76 76)⟩,Z1162,Z1873,(R u49 Z2527 49)⟩,⟨⟨Z329,Z3489,Z329,Z329⟩,Z1341,Z2057,Z2747⟩,⟨⟨(R u78 Z702 78),Z3666,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1500,Z2223,Z2961⟩,⟨⟨Z968,Z3850,Z968,Z968⟩,(R u16 Z1609 16),(R u78 Z2373 78),Z3145⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688615 ok688615)
