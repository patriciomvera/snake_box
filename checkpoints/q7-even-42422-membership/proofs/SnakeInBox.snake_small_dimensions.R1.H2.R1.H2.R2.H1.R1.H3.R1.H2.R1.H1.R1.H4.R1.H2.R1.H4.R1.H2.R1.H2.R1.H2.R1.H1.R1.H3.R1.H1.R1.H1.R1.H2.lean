import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s700083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108807751488355205487820840) (lf 57349) (lf 57349)) (node (lf 31337759301641) (lf 3244315) (lf 31337759301641) (lf 31337759301641)) (lf 97318524526737) (lf 1486246156383641610)) (node (node (lf 40134926016521) (lf 132507191861423) (lf 40134926016521) (lf 40134926016521)) (node (lf 990879889489084556) (lf 3359035) (lf 990879889489084556) (lf 990879889489084556)) (lf 16577454263) (lf 123709085573265)) (node (node (lf 95117487743115) (lf 136905708437688) (lf 95117487743115) (lf 95117487743115)) (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977629) (lf 2056415)) (node (node (lf 1224988445433233416) (lf 8389402689) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 32438747488267) (lf 3244411) (lf 32438747488267) (lf 32438747488267)) (lf 46734412161093) (lf 123709622460577))) (node (node (node (lf 4630683653) (lf 15772246187) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507017) (lf 3178789) (lf 119307280507017) (lf 119307280507017)) (lf 132503030800529) (lf 59929625468997)) (node (node (lf 110512261177481) (lf 16175186128) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960982613777399822) (lf 3506497) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 66524279119913) (lf 22683500628)) (node (node (lf 7526974222789667537028) (lf 68727731888189) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 56628540153895) (lf 3195235) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211759) (lf 68725718491165)) (node (node (lf 6493974569610265067656) (lf 3252619) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1417261) (lf 1179664) (lf 1417261) (lf 1417261)) (lf 125358017388676) (lf 7315726437))) (node (node (node (lf 4764803079) (lf 59930162339885) (lf 4764803079) (lf 4764803079)) (node (lf 32437673615371) (lf 3162411) (lf 32437673615371) (lf 32437673615371)) (lf 3825639461) (lf 1695823)) (node (node (lf 2885902347) (lf 136355885383860) (lf 2885902347) (lf 2885902347)) (node (lf 106113677910169) (lf 3539273) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184565) (lf 103367511432038939215052822)) (node (node (lf 43432789794827) (lf 8523800671) (lf 43432789794827) (lf 43432789794827)) (node (lf 1035927981128999046) (lf 3391851) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691405471) (lf 69825498701911)) (node (node (lf 10182981059645284720644) (lf 3358983) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 792728653582860428) (lf 127007083520135) (lf 7986815079))) (node (node (node (lf 7305658333200028598407) (lf 69826438324271) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33537051025421) (lf 3506479) (lf 33537051025421) (lf 33537051025421)) (lf 1499191) (lf 131406606491847)) (node (node (lf 42332338626571) (lf 136905775440055) (lf 42332338626571) (lf 42332338626571)) (node (lf 8264866511433774596240) (lf 3490127) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 3959775259) (lf 66526963769369)) (node (node (lf 113810124955787) (lf 1148553160883421374) (lf 113810124955787) (lf 113810124955787)) (node (lf 10920940896786378424328) (lf 3228021) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 9371810785588751548590) (lf 123710025097375)) (node (node (lf 30238650327047) (lf 3277077) (lf 30238650327047) (lf 30238650327047)) (lf 11142328850567594819598) (lf 12101460469257547055112) (lf 66528037642343)))) (node (node (node (node (lf 1106053) (lf 7315742795) (lf 1106053) (lf 1106053)) (node (lf 48929945329673) (lf 3375389) (lf 48929945329673) (lf 48929945329673)) (lf 132503030849705) (lf 15772262603)) (node (node (lf 110510650499207) (lf 140203773452495) (lf 110510650499207) (lf 110510650499207)) (node (lf 17044242358287) (lf 3244349) (lf 17044242358287) (lf 17044242358287)) (lf 9076653869361651826838) (lf 114912724066449)) (node (node (lf 112711552835723) (lf 2056315) (lf 112711552835723) (lf 112711552835723)) (node (lf 125905424130181) (lf 3277151) (lf 125905424130181) (lf 125905424130181)) (lf 68723839311901) (lf 2056347)) (node (node (lf 114908697059469) (lf 7584096321) (lf 114908697059469) (lf 114908697059469)) (node (lf 10994736881380318601226) (lf 3391869) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55530236715013) (lf 1013431976714698912))) (node (node (node (lf 10000343173) (lf 62129722712109) (lf 10000343173) (lf 10000343173)) (node (lf 119307817394325) (lf 3309861) (lf 119307817394325) (lf 119307817394325)) (lf 8855301943827497320592) (lf 12249052438445024641036)) (node (node (lf 7379454313395251101828) (lf 16174940336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105014031999119) (lf 3260741) (lf 105014031999119) (lf 105014031999119)) (lf 66524816023577) (lf 6241820741)) (node (node (lf 7527046286980976582788) (lf 68727329366109) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 56628003266567) (lf 3342691) (lf 56628003266567) (lf 56628003266567)) (lf 69823350956079) (lf 16980386013)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538124898317) (lf 1376296) (lf 33538124898317) (lf 33538124898317)) (lf 43435608825863) (lf 7852630117))) (node (node (node (lf 4765048839) (lf 110016824868412175078228012) (lf 4765048839) (lf 4765048839)) (node (lf 102815008792731) (lf 3309867) (lf 102815008792731) (lf 102815008792731)) (lf 4094074901) (lf 52232104534031)) (node (node (lf 9597722763) (lf 69827109511255) (lf 9597722763) (lf 9597722763)) (node (lf 123708011454623) (lf 3293515) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 53332287348761)) (node (node (lf 43433863536647) (lf 115457101795695841518534718) (lf 43433863536647) (lf 43433863536647)) (node (lf 22542605918217) (lf 3260783) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117047) (lf 69825498701855)) (node (node (lf 99516071190661) (lf 3358987) (lf 99516071190661) (lf 99516071190661)) (lf 95119165653132) (lf 126457663250566) (lf 7449927751))) (node (node (node (lf 40133315338247) (lf 61029808201775) (lf 40133315338247) (lf 40133315338247)) (node (lf 51131384569869) (lf 3227955) (lf 51131384569869) (lf 51131384569869)) (lf 7986421815) (lf 8191291231262545068174)) (node (node (lf 15944059559941) (lf 2039929) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351717) (lf 3227987) (lf 1351717) (lf 1351717)) (lf 12819325083) (lf 136904298930377)) (node (node (lf 113811198697607) (lf 8523849793) (lf 113811198697607) (lf 113811198697607)) (node (lf 828759099802173604) (lf 3211639) (lf 828759099802173604) (lf 828759099802173604)) (lf 4362592313) (lf 140202699514015)) (node (node (lf 10256777044239291965446) (lf 3211543) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 131403519221903) (lf 119310502125705) (lf 66527500754985)))) (node (node (node (node (lf 1089541) (lf 8255266891) (lf 1089541) (lf 1089541)) (node (lf 10330573028832560988180) (lf 3490077) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 106114751766697) (lf 1053955576194228362)) (node (node (lf 84122371432581) (lf 9372026984762366017742) (lf 84122371432581) (lf 84122371432581)) (node (lf 52228882915343) (lf 3211583) (lf 52228882915343) (lf 52228882915343)) (lf 66524816023607) (lf 132506252353737)) (node (node (lf 95118293082253) (lf 140204713140459) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436549) (lf 3375457) (lf 125906229436549) (lf 125906229436549)) (lf 68723570745373) (lf 68725987057749)) (node (node (lf 97316510998665) (lf 14167666970339222224960) (lf 97316510998665) (lf 97316510998665)) (node (lf 102815948431499) (lf 3359103) (lf 102815948431499) (lf 102815948431499)) (lf 11953940565910847266820) (lf 876645))) (node (node (node (lf 11074117765) (lf 68727060930661) (lf 11074117765) (lf 11074117765)) (node (lf 7969822190145161576596) (lf 3309863) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 483383) (lf 114912724033677)) (node (node (lf 1138699) (lf 13724936103172250435636) (lf 1138699) (lf 1138699)) (node (lf 8191210140627843104910) (lf 3260743) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115288719529) (lf 102762974726248130400518164)) (node (node (lf 43431850270731) (lf 139105067245789) (lf 43431850270731) (lf 43431850270731)) (node (lf 96218610196615) (lf 3359079) (lf 96218610196615) (lf 96218610196615)) (lf 69823216705567) (lf 16980353181)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 11068316684945203691532) (lf 1638472) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 56630687948871) (lf 6778560549))) (node (node (node (lf 11208302727) (lf 62129856929839) (lf 11208302727) (lf 11208302727)) (node (lf 102815008776331) (lf 3440941) (lf 102815008776331) (lf 102815008776331)) (lf 93091568025198314593222676) (lf 12322848423038629232654)) (node (node (lf 11476787339) (lf 65427854778423) (lf 11476787339) (lf 11476787339)) (node (lf 106113677893777) (lf 3440973) (lf 106113677893777) (lf 106113677893777)) (lf 7084382990303170461848) (lf 53332287332425)) (node (node (lf 113809185431691) (lf 140204310388959) (lf 113809185431691) (lf 113809185431691)) (node (lf 31338833158153) (lf 3408241) (lf 31338833158153) (lf 31338833158153)) (lf 105015911243935) (lf 69825364353055)) (node (node (lf 98966516703364) (lf 3375377) (lf 98966516703364) (lf 98966516703364)) (lf 61026049810471) (lf 40136939708425) (lf 6912794663))) (node (node (node (lf 13745036271621) (lf 140203907735787) (lf 13745036271621) (lf 13745036271621)) (node (lf 10478164998020038606860) (lf 3391797) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 3691307031) (lf 114912858317001)) (node (node (lf 42333143965709) (lf 8121032761) (lf 42333143965709) (lf 42333143965709)) (node (lf 29139809902597) (lf 3391829) (lf 29139809902597) (lf 29139809902597)) (lf 1126004372998013082) (lf 123159866572952)) (node (node (lf 7600842263877932630150) (lf 8523751521) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 828759099802157192) (lf 3309943) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691323553) (lf 6510321753)) (node (node (lf 100615985488007) (lf 3326231) (lf 100615985488007) (lf 100615985488007)) (lf 131403384971407) (lf 972891882211819656) (lf 62129454227497)))) (node (node (node (node (lf 4630585349) (lf 16846282987) (lf 4630585349) (lf 4630585349)) (node (lf 84122774184073) (lf 3440927) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607917) (lf 42336231399437)) (node (node (lf 110511187370117) (lf 7584211049) (lf 110511187370117) (lf 110511187370117)) (node (lf 52231030431767) (lf 3375425) (lf 52231030431767) (lf 52231030431767)) (lf 35737953542185) (lf 8265082710607389065360)) (node (node (lf 112710479093893) (lf 16980598971) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239724216359) (lf 3490145) (lf 30239724216359) (lf 30239724216359)) (lf 1564735) (lf 68725987057693)) (node (node (lf 97317584773257) (lf 3187075) (lf 97317584773257) (lf 97317584773257)) (node (lf 1053944579064430763) (lf 3244417) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571875973) (lf 1925349))) (node (node (node (lf 13221798021) (lf 68727060930605) (lf 13221798021) (lf 13221798021)) (node (lf 1269787) (lf 3424553) (lf 1269787) (lf 1269787)) (lf 1532087) (lf 936861435992506508)) (node (node (lf 5033271307) (lf 139104933028021) (lf 5033271307) (lf 5033271307)) (node (lf 88521357631633) (lf 3408201) (lf 88521357631633) (lf 88521357631633)) (lf 136901614297257) (lf 6376054855)) (node (node (lf 25840603766799) (lf 16980541660) (lf 25840603766799) (lf 25840603766799)) (node (lf 127004935774343) (lf 3228009) (lf 127004935774343) (lf 127004935774343)) (lf 69823216607263) (lf 139103053652125)) (node (node (lf 29139004465157) (lf 3490053) (lf 29139004465157) (lf 29139004465157)) (node (lf 11068532865973856010252) (lf 1966192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027736550504451858438) (lf 15369543845))) (node (node (node (lf 13355835527) (lf 69826572574799) (lf 13355835527) (lf 13355835527)) (node (lf 1286173) (lf 3359023) (lf 1286173) (lf 1286173)) (lf 12148056213) (lf 100949364644899552838074382)) (node (node (lf 7453250302387237781643) (lf 13798705064517816729654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 123705863905425) (lf 3359055) (lf 123705863905425) (lf 123705863905425)) (lf 4094124075) (lf 48933972287513)) (node (node (lf 96217938927759) (lf 1148555360443678942) (lf 96217938927759) (lf 96217938927759)) (node (lf 10920724715757726105608) (lf 3506545) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200551833775) (lf 15101321423)) (node (node (lf 47830836387863) (lf 3490065) (lf 47830836387863) (lf 47830836387863)) (lf 11142112669538808283150) (lf 57730333745221) (lf 16040911015))) (node (node (node (lf 40133852209157) (lf 132507192058063) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572181645) (lf 3424567) (lf 121506572181645) (lf 121506572181645)) (lf 12416639127) (lf 123709085573321)) (node (node (lf 42334217674757) (lf 136905775554745) (lf 42334217674757) (lf 42334217674757)) (node (lf 55528357404677) (lf 3408215) (lf 55528357404677) (lf 55528357404677)) (lf 33539064438813) (lf 1810635)) (node (node (lf 1187857) (lf 8389599329) (lf 1187857) (lf 1187857)) (node (lf 58827026571307) (lf 3162491) (lf 58827026571307) (lf 58827026571307)) (lf 106115624206496) (lf 123710025179345)) (node (node (lf 1253401) (lf 3473689) (lf 1253401) (lf 1253401)) (lf 8781505959783715651726) (lf 43435877294091) (lf 66528037642313))))) (node (node (node (node (node (lf 90117) (lf 108807751456828358694338600) (lf 90117) (lf 90117)) (node (lf 48929945346057) (lf 3277083) (lf 48929945346057) (lf 48929945346057)) (lf 132503030849709) (lf 13893214411)) (node (node (lf 40134926082057) (lf 140203773485263) (lf 40134926082057) (lf 40134926082057)) (node (lf 990878240020267148) (lf 3391803) (lf 990878240020267148) (lf 990878240020267148)) (lf 12282290327) (lf 132505178595473)) (node (node (lf 112709673787531) (lf 1121531563521802424) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119098552453) (lf 3293533) (lf 95119098552453) (lf 95119098552453)) (lf 68723839311925) (lf 1826971)) (node (node (lf 149534722342924) (lf 8121098337) (lf 149534722342924) (lf 149534722342924)) (node (lf 58827831894059) (lf 3277179) (lf 58827831894059) (lf 58827831894059)) (lf 55530505183301) (lf 1013431976714764496))) (node (node (node (lf 4630814725) (lf 1126030764498567338) (lf 4630814725) (lf 4630814725)) (node (lf 119309428007063) (lf 3195173) (lf 119309428007063) (lf 119309428007063)) (lf 132504104607889) (lf 51132458639373)) (node (node (lf 110512261243017) (lf 16175186096) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960982613777367054) (lf 3522881) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524279119897) (lf 5973385285)) (node (node (lf 7527046280383705464964) (lf 8389501021) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 56627600613383) (lf 3228003) (lf 56627600613383) (lf 56627600613383)) (lf 35738356211743) (lf 12839492374438441812044)) (node (node (lf 7674566190327676371080) (lf 3260675) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538124898341) (lf 1245208) (lf 33538124898341) (lf 33538124898341)) (lf 1630279) (lf 7852597349))) (node (node (node (lf 4764852231) (lf 68726792233005) (lf 4764852231) (lf 4764852231)) (node (lf 1270046982634954762) (lf 3195179) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 3825639445) (lf 52232104534087)) (node (node (lf 5033385995) (lf 138554908639412) (lf 5033385995) (lf 5033385995)) (node (lf 123705863954585) (lf 3162443) (lf 123705863954585) (lf 123705863954585)) (lf 101716973658265) (lf 1777753)) (node (node (lf 43433863536651) (lf 8523735135) (lf 43433863536651) (lf 43433863536651)) (node (lf 1035927981531652230) (lf 3244397) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200686117051) (lf 53332690001951)) (node (node (lf 10182981059645553156100) (lf 3383707) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 96768634470564) (lf 126457663258823) (lf 7047274567))) (node (node (node (lf 1122313) (lf 61030076637231) (lf 1122313) (lf 1122313)) (node (lf 51131384569883) (lf 3522863) (lf 51131384569883) (lf 51131384569883)) (lf 4228325431) (lf 122609439662223)) (node (node (lf 24740957888523) (lf 139654621749430) (lf 24740957888523) (lf 24740957888523)) (node (lf 8265006124671624773776) (lf 3539279) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8254873627) (lf 66526426767385)) (node (node (lf 113811198697611) (lf 8523849849) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318121824421) (lf 3277173) (lf 97318121824421) (lf 97318121824421)) (lf 9371806279240076607646) (lf 140202833862815)) (node (node (lf 47830836371463) (lf 3293461) (lf 47830836371463) (lf 47830836371463)) (lf 91277957943849737030778894) (lf 12101532526851584983048) (lf 62129454243913)))) (node (node (node (node (lf 1138821) (lf 7315742763) (lf 1138821) (lf 1138821)) (node (lf 48932092846101) (lf 3391773) (lf 48932092846101) (lf 48932092846101)) (lf 106114751783057) (lf 13758980235)) (node (node (lf 92919001325703) (lf 140203773452463) (lf 92919001325703) (lf 92919001325703)) (node (lf 34636696870935) (lf 3277117) (lf 34636696870935) (lf 34636696870935)) (lf 1515577) (lf 132506252353741)) (node (node (lf 86321394720901) (lf 1702429936701104234) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517413499013) (lf 3293535) (lf 99517413499013) (lf 99517413499013)) (lf 33538661785629) (lf 1126021967398912154)) (node (node (lf 97317584773263) (lf 14167666970339759226976) (lf 97317584773263) (lf 97317584773263)) (node (lf 102816082665643) (lf 3416479) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1013431976446263456))) (node (node (node (lf 11074084997) (lf 68726792478797) (lf 11074084997) (lf 11074084997)) (node (lf 101715631349897) (lf 3326245) (lf 101715631349897) (lf 101715631349897)) (lf 8855301943827363070096) (lf 12249124496039062568972)) (node (node (lf 7379454317793297612932) (lf 2007157) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7010483411371519295630) (lf 3293509) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66524279021593) (lf 7852499029)) (node (node (lf 1171471) (lf 68727329366077) (lf 1171471) (lf 1171471)) (node (lf 10847144912192706764806) (lf 3391845) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823350956063) (lf 15101304989)) (node (node (lf 7674638256168252833928) (lf 3326211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 59927477723179) (lf 1409068) (lf 59927477723179) (lf 59927477723179)) (lf 56630687899719) (lf 7315693637))) (node (node (node (lf 79187223900077411688054791) (lf 1957999) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10671595675) (lf 3326251) (lf 10671595675) (lf 10671595675)) (lf 7852236853) (lf 61028197556239)) (node (node (lf 10403029131) (lf 69827109511223) (lf 10403029131) (lf 10403029131)) (node (lf 88521223381137) (lf 3342667) (lf 88521223381137) (lf 88521223381137)) (lf 136902151184553) (lf 66526426882121)) (node (node (lf 43433863667727) (lf 140204578889967) (lf 43433863667727) (lf 43433863667727)) (node (lf 57727112241189) (lf 3285391) (lf 57727112241189) (lf 57727112241189)) (lf 106115691307167) (lf 69825364418639)) (node (node (lf 85772108734596) (lf 3391755) (lf 85772108734596) (lf 85772108734596)) (lf 96768634421388) (lf 1646665) (lf 7449927719))) (node (node (node (lf 22541666164743) (lf 69826438094895) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478020865789331144716) (lf 3277107) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4228309031) (lf 8781650092566125297806)) (node (node (lf 24740152582149) (lf 66528306077753) (lf 24740152582149) (lf 24740152582149)) (node (lf 29140078370853) (lf 3277139) (lf 29140078370853) (lf 29140078370853)) (lf 16845889723) (lf 123709622395033)) (node (node (lf 113811198828687) (lf 8523817073) (lf 113811198828687) (lf 113811198828687)) (node (lf 792726454291169416) (lf 3228023) (lf 792726454291169416) (lf 792726454291169416)) (lf 4362575929) (lf 1843297)) (node (node (lf 87421443301511) (lf 3227927) (lf 87421443301511) (lf 87421443301511)) (lf 105015105904807) (lf 972891882211819716) (lf 57731273269289)))) (node (node (node (node (lf 872488965) (lf 8255266859) (lf 872488965) (lf 872488965)) (node (lf 10330573028832560988168) (lf 3522845) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 97318390276241) (lf 1679437)) (node (node (lf 92918464454789) (lf 9372022478413690945710) (lf 92918464454789) (lf 92918464454789)) (node (lf 52231030431771) (lf 3244351) (lf 52231030431771) (lf 52231030431771)) (lf 31339772715033) (lf 123709085524113)) (node (node (lf 112710479126669) (lf 17114833147) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682362613892) (lf 3408225) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 95509714830349899919687724) (lf 53332555767837)) (node (node (lf 97317584773261) (lf 14167666968140198969408) (lf 97317584773261) (lf 97317584773261)) (node (lf 129205167038635) (lf 3383707) (lf 129205167038635) (lf 129205167038635)) (lf 11953940565911115702276) (lf 876647))) (node (node (node (lf 13221601413) (lf 62129722662989) (lf 13221601413) (lf 13221601413)) (node (lf 7969822186296669536392) (lf 3326247) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 168229171806260) (lf 121510062301325)) (node (node (lf 1006739467) (lf 13724918087123332661300) (lf 1006739467) (lf 1006739467)) (node (lf 8191210140627843072142) (lf 3293511) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115288719513) (lf 6376071255)) (node (node (lf 17043571204103) (lf 16980590836) (lf 17043571204103) (lf 17043571204103)) (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (lf 34638307647519) (lf 139103322218701)) (node (node (lf 46731190542357) (lf 3424517) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068532865973856059428) (lf 1671244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 47834057990151) (lf 107598678076773038304034852))) (node (node (node (lf 13355786375) (lf 69826572574823) (lf 13355786375) (lf 13355786375)) (node (lf 10671579275) (lf 3457325) (lf 10671579275) (lf 10671579275)) (lf 12416622757) (lf 12322920480632667160590)) (node (node (lf 13624270987) (lf 13798732086666477748310) (lf 13624270987) (lf 13624270987)) (node (lf 123705863938193) (lf 3457357) (lf 123705863938193) (lf 123705863938193)) (lf 9150418326558640242840) (lf 66526963769429)) (node (node (lf 87420906365063) (lf 140204310388927) (lf 87420906365063) (lf 87420906365063)) (node (lf 57728185999397) (lf 3441009) (lf 57728185999397) (lf 57728185999397)) (lf 140200551866543) (lf 12913288357932668993614)) (node (node (lf 1237015) (lf 3408145) (lf 1237015) (lf 1237015)) (lf 61027123585067) (lf 57730333745223) (lf 108203214782563847118569510))) (node (node (node (lf 22541129293829) (lf 132507192090831) (lf 22541129293829) (lf 22541129293829)) (node (lf 10478164998020038557708) (lf 3473717) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 93696104730989123407757334) (lf 123709085573325)) (node (node (lf 42334217707533) (lf 8120901689) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 136354476007576)) (node (node (lf 7600842271574581174410) (lf 8523751489) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1400875) (lf 3342711) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 1585320401457348696)) (node (node (lf 100066162573463) (lf 3375385) (lf 100066162573463) (lf 100066162573463)) (lf 131404458746023) (lf 972891882211803272) (lf 66527500738633)))) (node (node (node (node (lf 1409392645) (lf 16040943819) (lf 1409392645) (lf 1409392645)) (node (lf 119307280507029) (lf 3473695) (lf 119307280507029) (lf 119307280507029)) (lf 132503030833297) (lf 59929625469003)) (node (node (lf 110512261111941) (lf 7584194665) (lf 110512261111941) (lf 110512261111941)) (node (lf 10551816850382935736334) (lf 3408193) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 35737953542169) (lf 8855378520966094717072)) (node (node (lf 112711552835717) (lf 17114816747) (lf 112711552835717) (lf 112711552835717)) (node (lf 25841275035655) (lf 3514795) (lf 25841275035655) (lf 25841275035655)) (lf 35738356244527) (lf 68725718556749)) (node (node (lf 114909770817673) (lf 3195139) (lf 114909770817673) (lf 114909770817673)) (node (lf 1053937981860438154) (lf 3277185) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 125907840311429) (lf 1925351))) (node (node (node (lf 7231862348606289805445) (lf 62129722466349) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 17044376608779) (lf 3457321) (lf 17044376608779) (lf 17044376608779)) (lf 12483739828) (lf 990906280989769868)) (node (node (lf 1812062219) (lf 136905641205941) (lf 1812062219) (lf 1812062219)) (node (lf 106113677910173) (lf 3424585) (lf 106113677910173) (lf 106113677910173)) (lf 136901614297241) (lf 6376054807)) (node (node (lf 43432789811215) (lf 2089087) (lf 43432789811215) (lf 43432789811215)) (node (lf 127005875364007) (lf 3260777) (lf 127005875364007) (lf 127005875364007)) (lf 96114251527134608856891422) (lf 1135030266232406172)) (node (node (lf 46731190509573) (lf 3514795) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390292645) (lf 2031736) (lf 97318390292645) (lf 97318390292645)) (lf 12027736550504854511622) (lf 134155788124324))) (node (node (node (lf 11208417415) (lf 69826572574767) (lf 11208417415) (lf 11208417415)) (node (lf 15944730714125) (lf 3408175) (lf 15944730714125) (lf 15944730714125)) (lf 16443154597) (lf 114912858300559)) (node (node (lf 1155085) (lf 13798732086115580952630) (lf 1155085) (lf 1155085)) (node (lf 123708011454617) (lf 3408207) (lf 123708011454617) (lf 123708011454617)) (lf 4094124059) (lf 66526426865689)) (node (node (lf 113810124972175) (lf 1148555360443678910) (lf 113810124972175) (lf 113810124972175)) (node (lf 10920940896786378440740) (lf 3539313) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 140200551833759) (lf 17114603743)) (node (node (lf 30238247673863) (lf 3522833) (lf 30238247673863) (lf 30238247673863)) (lf 11142328850567594852390) (lf 48933166948361) (lf 16577781927))) (node (node (node (lf 40134925950981) (lf 132507192058031) (lf 40134925950981) (lf 40134925950981)) (node (lf 720662262378037388) (lf 3473719) (lf 720662262378037388) (lf 720662262378037388)) (lf 16577405111) (lf 132505178595529)) (node (node (lf 42334217805837) (lf 136905775325369) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275589) (lf 3424599) (lf 55528894275589) (lf 55528894275589)) (lf 68723570860077) (lf 2056413)) (node (node (lf 9346855575561) (lf 8389599297) (lf 9346855575561) (lf 9346855575561)) (node (lf 32438613270539) (lf 3187075) (lf 32438613270539) (lf 32438613270539)) (lf 869299194036617376) (lf 123709890961617)) (node (node (lf 13745439023113) (lf 3522841) (lf 13745439023113) (lf 13745439023113)) (lf 8781505959783715618958) (lf 58829040082955) (lf 66528037642281))))) (node (node (node (node (node (lf 90119) (lf 7449976939) (lf 90119) (lf 90119)) (node (lf 48932092846103) (lf 3293467) (lf 48932092846103) (lf 48932092846103)) (lf 106114751783081) (lf 129206509478091)) (node (node (lf 84122371432583) (lf 140203773485231) (lf 84122371432583) (lf 84122371432583)) (node (lf 990879889489035404) (lf 3506491) (lf 990879889489035404) (lf 990879889489035404)) (lf 16577388711) (lf 123709085556937)) (node (node (lf 95118293049483) (lf 136905708208312) (lf 95118293049483) (lf 95118293049483)) (node (lf 125905692598437) (lf 3211615) (lf 125905692598437) (lf 125905692598437)) (lf 35738221912093) (lf 2056395)) (node (node (lf 149534722342920) (lf 8121098305) (lf 149534722342920) (lf 149534722342920)) (node (lf 58827026554891) (lf 3309947) (lf 58827026554891) (lf 58827026554891)) (lf 42336097181701) (lf 8302034753247350751392))) (node (node (node (lf 78582687194285503361908741) (lf 68727060930667) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88520954912905) (lf 3227941) (lf 88520954912905) (lf 88520954912905)) (lf 7084346957107568115856) (lf 59928551661581)) (node (node (lf 6198790635083801870468) (lf 132507124760752) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 122606352326799) (lf 3547567) (lf 122606352326799) (lf 122606352326799)) (lf 35737953443865) (lf 7852466261)) (node (node (lf 7527046286980976582794) (lf 8389500989) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 30239724199943) (lf 3260771) (lf 30239724199943) (lf 30239724199943)) (lf 69823350956087) (lf 12839492374438441811996)) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 24741897609229) (lf 1277980) (lf 24741897609229) (lf 24741897609229)) (lf 47834058006599) (lf 7047258181))) (node (node (node (lf 2617434119) (lf 110016824881924623630630988) (lf 2617434119) (lf 2617434119)) (node (lf 1270046982769172490) (lf 3244331) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 7852204085) (lf 61028197556295)) (node (node (lf 5033517067) (lf 2023543) (lf 5033517067) (lf 5033517067)) (node (lf 106113677910161) (lf 3244363) (lf 106113677910161) (lf 106113677910161)) (lf 136901614280873) (lf 53332287348809)) (node (node (lf 25840603750407) (lf 8523735103) (lf 25840603750407) (lf 25840603750407)) (node (lf 1384489) (lf 3342701) (lf 1384489) (lf 1384489)) (lf 106115691372719) (lf 69825498701903)) (node (node (lf 86321931657349) (lf 3424519) (lf 86321931657349) (lf 86321931657349)) (lf 792728653582860428) (lf 113263121064070) (lf 7047274535))) (node (node (node (lf 13745036271623) (lf 69826438291535) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537050976269) (lf 3162419) (lf 33537050976269) (lf 33537050976269)) (lf 3825655847) (lf 131405532684431)) (node (node (lf 42333143932939) (lf 136356019617974) (lf 42333143932939) (lf 42333143932939)) (node (lf 8265006124671624741008) (lf 3162451) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 94905178124558541550600218) (lf 103972048137830297584173080)) (node (node (lf 96217938911367) (lf 8523849841) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716168319113) (lf 3309941) (lf 101716168319113) (lf 101716168319113)) (lf 1581121) (lf 17114587343)) (node (node (lf 47832447049751) (lf 3326229) (lf 47832447049751) (lf 47832447049751)) (lf 105015240155307) (lf 12101532535098123534344) (lf 62129454243881)))) (node (node (node (node (lf 1138823) (lf 7449960523) (lf 1138823) (lf 1138823)) (node (lf 10330428896601853558792) (lf 3440925) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132504104607919) (lf 15772278987)) (node (node (lf 110511187370119) (lf 131407143362735) (lf 110511187370119) (lf 110511187370119)) (node (lf 52228882915351) (lf 3309885) (lf 52228882915351) (lf 52228882915351)) (lf 35737953558569) (lf 123709085556881)) (node (node (lf 95117487743109) (lf 1702428837122228282) (lf 95117487743109) (lf 95117487743109)) (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 1810525)) (node (node (lf 114909770817679) (lf 14167666970339759226944) (lf 114909770817679) (lf 114909770817679)) (node (lf 96218878664843) (lf 3506557) (lf 96218878664843) (lf 96218878664843)) (lf 46734412128261) (lf 1013430876934635680))) (node (node (node (lf 13221568645) (lf 68726792478765) (lf 13221568645) (lf 13221568645)) (node (lf 119307817394313) (lf 3211559) (lf 119307817394313) (lf 119307817394313)) (lf 450613) (lf 12249124504285601153036)) (node (node (lf 7379454317793767399558) (lf 64328208916533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8191075032088930599054) (lf 3342661) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 94300641436780481776877608) (lf 6241820693)) (node (node (lf 17043571204107) (lf 68727329235005) (lf 17043571204107) (lf 17043571204107)) (node (lf 10847144912193109417990) (lf 3457381) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 34638576082975) (lf 16980353229)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 59927477723173) (lf 1425454) (lf 59927477723173) (lf 59927477723173)) (lf 47833655336967) (lf 7315693605))) (node (node (node (lf 9597689991) (lf 69826572574827) (lf 9597689991) (lf 9597689991)) (node (lf 10537361547) (lf 3375405) (lf 10537361547) (lf 10537361547)) (lf 3557072917) (lf 61029271330887)) (node (node (lf 11476770955) (lf 66528440279127) (lf 11476770955) (lf 11476770955)) (node (lf 106113677893785) (lf 3375437) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 48934106505241)) (node (node (lf 87420906365067) (lf 140204578889919) (lf 87420906365067) (lf 87420906365067)) (node (lf 31338833174537) (lf 3342703) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117039) (lf 52232641437727)) (node (node (lf 98966516727957) (lf 3490059) (lf 98966516727957) (lf 98966516727957)) (lf 1433647) (lf 48933166964805) (lf 7986798663))) (node (node (node (lf 40133852209159) (lf 110621361578709332567834702) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164980977407000588) (lf 3309875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 4228309015) (lf 8781650092566125265038)) (node (node (lf 42332338626565) (lf 66528305946681) (lf 42332338626565) (lf 42332338626565)) (node (lf 24741763391493) (lf 3293523) (lf 24741763391493) (lf 24741763391493)) (lf 12550758555) (lf 136904298930329)) (node (node (lf 6420178585566483398790) (lf 8523817057) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 828755251310133384) (lf 3252619) (lf 828755251310133384) (lf 828755251310133384)) (lf 1441187619047702584) (lf 6510338141)) (node (node (lf 100615985504407) (lf 3277079) (lf 100615985504407) (lf 100615985504407)) (lf 131403384971431) (lf 936859236700815496) (lf 66528037642341)))) (node (node (node (node (lf 1409359877) (lf 7181262891) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560971784) (lf 3359007) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 132503030833321) (lf 51132458688581)) (node (node (lf 110510650499205) (lf 1974385) (lf 110510650499205) (lf 110510650499205)) (node (lf 34636696838159) (lf 3326271) (lf 34636696838159) (lf 34636696838159)) (lf 66524279136297) (lf 132505178546321)) (node (node (lf 112711552868493) (lf 140204713140411) (lf 112711552868493) (lf 112711552868493)) (node (lf 1026919682631049348) (lf 3440993) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 95509714830349899919687708) (lf 68725987057741)) (node (node (lf 114909770817677) (lf 14167657960940944228416) (lf 114909770817677) (lf 114909770817677)) (node (lf 129204227498123) (lf 3178881) (lf 129204227498123) (lf 129204227498123)) (lf 125907840344261) (lf 194620672491620))) (node (node (node (lf 11074183301) (lf 62129722662957) (lf 11074183301) (lf 11074183301)) (node (lf 7969822190145161576584) (lf 3375401) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499317) (lf 990906280989769924)) (node (node (lf 1812045835) (lf 13724936101521842143284) (lf 1812045835) (lf 1812045835)) (node (lf 8191210140077751713934) (lf 3342663) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136902151184567) (lf 5973401671)) (node (node (lf 25839664226311) (lf 139105000128732) (lf 25839664226311) (lf 25839664226311)) (node (lf 100616656707719) (lf 3178857) (lf 100616656707719) (lf 100616656707719)) (lf 69823216672815) (lf 123709890863261)) (node (node (lf 29138736029701) (lf 3449251) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068532857727317475340) (lf 1687630) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 56630151012359) (lf 16443547845))) (node (node (node (lf 10134610055) (lf 62129856897103) (lf 10134610055) (lf 10134610055)) (node (lf 12550660251) (lf 3506477) (lf 12550660251) (lf 12550660251)) (lf 12416622741) (lf 12322920488879339945998)) (node (node (lf 11476885643) (lf 13798732086666477748278) (lf 11476885643) (lf 11476885643)) (node (lf 123708011454621) (lf 3490125) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 53332287332377)) (node (node (lf 96216999387271) (lf 140204310257855) (lf 96216999387271) (lf 96216999387271)) (node (lf 57727112224777) (lf 3457393) (lf 57727112224777) (lf 57727112224777)) (lf 140200551866527) (lf 12913288357932668993566)) (node (node (lf 17044108140551) (lf 3440913) (lf 17044108140551) (lf 17044108140551)) (lf 34637770711055) (lf 48933166964745) (lf 16577847527))) (node (node (node (lf 40133315338245) (lf 132507192090799) (lf 40133315338245) (lf 40133315338245)) (node (lf 88521223397517) (lf 3506485) (lf 88521223397517) (lf 88521223397517)) (lf 12819308727) (lf 132505178595533)) (node (node (lf 24740957888517) (lf 113643491687329514818043960) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528088969221) (lf 3473749) (lf 55528088969221) (lf 55528088969221)) (lf 35738222026781) (lf 136354006106264)) (node (node (lf 7600842271574581174406) (lf 8523620417) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32438747504683) (lf 3424633) (lf 32438747504683) (lf 32438747504683)) (lf 106115624272048) (lf 123710025212121)) (node (node (lf 100065759912070) (lf 3408153) (lf 100065759912070) (lf 100065759912070)) (lf 7010555477762724118670) (lf 1663051) (lf 66527500738601)))) (node (node (node (node (lf 4630618117) (lf 16040943787) (lf 4630618117) (lf 4630618117)) (node (lf 119307817394327) (lf 3490079) (lf 119307817394327) (lf 119307817394327)) (lf 106114751733905) (lf 51132458688525)) (node (node (lf 92919001391241) (lf 1657386792662171752) (lf 92919001391241) (lf 92919001391241)) (node (lf 10551960965571011592206) (lf 3440961) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 66524816023605) (lf 8855446076609772716176)) (node (node (lf 112711552966797) (lf 17114816699) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628003282983) (lf 3539297) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 51132995575837)) (node (node (lf 114910844559497) (lf 3219847) (lf 114910844559497) (lf 114910844559497)) (node (lf 1053944578930204810) (lf 3309953) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 112163609419908) (lf 15705358564))) (node (node (node (lf 1105927) (lf 68726792429645) (lf 1105927) (lf 1105927)) (node (lf 32437673631771) (lf 3506473) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 990904631520952460)) (node (node (lf 2885804043) (lf 139104664461493) (lf 2885804043) (lf 2885804043)) (node (lf 123705863954589) (lf 3457353) (lf 123705863954589) (lf 123705863954589)) (lf 106115288703145) (lf 5839052823)) (node (node (lf 43433863553039) (lf 8523833455) (lf 43433863553039) (lf 43433863553039)) (node (lf 819750800968704134) (lf 3342697) (lf 819750800968704134) (lf 819750800968704134)) (lf 96114251522628260181950494) (lf 1826911)) (node (node (lf 46732801187861) (lf 3522821) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292621) (lf 2064508) (lf 97318390292621) (lf 97318390292621)) (lf 127007486189767) (lf 1892455))) (node (node (node (lf 13355901063) (lf 62129856700463) (lf 13355901063) (lf 13355901063)) (node (lf 33537051025429) (lf 3440943) (lf 33537051025429) (lf 33537051025429)) (lf 16443154581) (lf 131405666967695)) (node (node (lf 15944059559947) (lf 140204444672231) (lf 15944059559947) (lf 15944059559947)) (node (lf 123708011454609) (lf 3440975) (lf 123708011454609) (lf 123708011454609)) (lf 4228341803) (lf 66526963769417)) (node (node (lf 113811198713999) (lf 1148555360443547838) (lf 113811198713999) (lf 113811198713999)) (node (lf 10920940888539839889416) (lf 3178869) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 140200551768223) (lf 15101321375)) (node (node (lf 47830433718279) (lf 3178773) (lf 47830433718279) (lf 47830433718279)) (lf 11142328842320922066958) (lf 57729259970569) (lf 15503777959))) (node (node (node (lf 22541666230281) (lf 140203907735759) (lf 22541666230281) (lf 22541666230281)) (node (lf 8117288054694580748428) (lf 3178809) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819292327) (lf 114912858284177)) (node (node (lf 81000834017453136196747268) (lf 136905641107641) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10773348927599102173188) (lf 3211609) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 68723570860061) (lf 1810587)) (node (node (lf 1224988445433233416) (lf 8389533793) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 58827831877675) (lf 3195259) (lf 58827831877675) (lf 58827831877675)) (lf 106115221553312) (lf 123709890961569)) (node (node (lf 31337759301653) (lf 3162395) (lf 31337759301653) (lf 31337759301653)) (lf 97318524526761) (lf 58829174300683) (lf 62129453998121))))) (node (node (node (node (node (lf 141837671120900) (lf 8255283307) (lf 141837671120900) (lf 141837671120900)) (node (lf 31337759285257) (lf 3326235) (lf 31337759285257) (lf 31337759285257)) (lf 97318524493969) (lf 113813212455051)) (node (node (lf 92918464454791) (lf 131407411798191) (lf 92918464454791) (lf 92918464454791)) (node (lf 1302559) (lf 3178813) (lf 1302559) (lf 1302559)) (lf 16577388695) (lf 132505178579145)) (node (node (lf 112710479093899) (lf 136905573990584) (lf 112710479093899) (lf 112710479093899)) (node (lf 125906229469349) (lf 3244383) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311917) (lf 1663131)) (node (node (lf 149534722326536) (lf 8120967233) (lf 149534722326536) (lf 149534722326536)) (node (lf 10994736881380184383498) (lf 3342715) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 46734143692805) (lf 1013431976714764448))) (node (node (node (lf 9463472261) (lf 62129722712141) (lf 9463472261) (lf 9463472261)) (node (lf 101715631349909) (lf 3260709) (lf 101715631349909) (lf 101715631349909)) (lf 8855234388183685070992) (lf 12249124504285601153092)) (node (node (lf 7379382255801213173892) (lf 132507124760752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105014032031895) (lf 3178821) (lf 105014032031895) (lf 105014032031895)) (lf 66524816023593) (lf 5973385237)) (node (node (lf 7527046286980775231620) (lf 8389369917) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 56628540203047) (lf 3309923) (lf 56628540203047) (lf 56628540203047)) (lf 35738356146207) (lf 15101305037)) (node (node (lf 7674638256168252850316) (lf 3293443) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 59926403964965) (lf 1294366) (lf 59926403964965) (lf 59926403964965)) (lf 56630151028807) (lf 7047258149))) (node (node (node (lf 4764917767) (lf 110016824881924623630630956) (lf 4764917767) (lf 4764917767)) (node (lf 87421711769739) (lf 3260715) (lf 87421711769739) (lf 87421711769739)) (lf 4094074917) (lf 61029271330891)) (node (node (lf 80396297311661228071944203) (lf 69827109511271) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 123705863954577) (lf 3260747) (lf 123705863954577) (lf 123705863954577)) (lf 136901614280857) (lf 66526963769431)) (node (node (lf 43432789794823) (lf 8523604031) (lf 43432789794823) (lf 43432789794823)) (node (lf 31338833174565) (lf 3244399) (lf 31338833174565) (lf 31338833174565)) (lf 106115691372703) (lf 53332689936415)) (node (node (lf 99516339658901) (lf 3490055) (lf 99516339658901) (lf 99516339658901)) (lf 96768634470540) (lf 126457260597382) (lf 7986864231))) (node (node (node (lf 22541129293831) (lf 69826438291503) (lf 22541129293831) (lf 22541129293831)) (node (lf 51131384569877) (lf 3195187) (lf 51131384569877) (lf 51131384569877)) (lf 3825655831) (lf 8781650092566125297862)) (node (node (lf 42334217674763) (lf 139654554501302) (lf 42334217674763) (lf 42334217674763)) (node (lf 8265006124671490523280) (lf 3195219) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12819325099) (lf 103972048106303450790821912)) (node (node (lf 113810124955783) (lf 8523849825) (lf 113810124955783) (lf 113810124955783)) (node (lf 6789194545579406164104) (lf 3342709) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4362592317) (lf 17114587295)) (node (node (lf 10256777044238889312262) (lf 3162391) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 131403519221931) (lf 12101532535098123517960) (lf 66527500755017)))) (node (node (node (node (lf 9262121092) (lf 7449960491) (lf 9262121092) (lf 9262121092)) (node (lf 10330573011789929414664) (lf 3473693) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132503030849681) (lf 15772246155)) (node (node (lf 110512261111943) (lf 140203773255855) (lf 110512261111943) (lf 110512261111943)) (node (lf 34636696870927) (lf 3326269) (lf 34636696870927) (lf 34636696870927)) (lf 35737953558553) (lf 132505178579089)) (node (node (lf 112709673787525) (lf 1702429936633856058) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565637) (lf 3342687) (lf 125905692565637) (lf 125905692565637)) (lf 68723570810909) (lf 53332555767885)) (node (node (lf 114910844559503) (lf 14167666970339759095872) (lf 114910844559503) (lf 114910844559503)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150469) (lf 843877))) (node (node (node (lf 10000375941) (lf 59930564993069) (lf 10000375941) (lf 10000375941)) (node (lf 6789122479188201341064) (lf 3260711) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483381) (lf 12249124504285601103884)) (node (node (lf 7379454317793767399556) (lf 13724936103172250566708) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8191210140627843104918) (lf 3211591) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94300641405253634983526424) (lf 5704818709)) (node (node (lf 25839664226315) (lf 114852565098911132447113276) (lf 25839664226315) (lf 25839664226315)) (node (lf 100617059377319) (lf 3539301) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705583) (lf 14832738461)) (node (node (lf 15944596496389) (lf 3391749) (lf 15944596496389) (lf 15944596496389)) (node (lf 59927477723149) (lf 1572928) (lf 59927477723149) (lf 59927477723149)) (lf 56629748359175) (lf 7852564517))) (node (node (node (lf 10134560903) (lf 62129856929871) (lf 10134560903) (lf 10134560903)) (node (lf 12550643867) (lf 3391789) (lf 12550643867) (lf 12550643867)) (lf 7852171285) (lf 12322920488879339946054)) (node (node (lf 10403045515) (lf 69826975031351) (lf 10403045515) (lf 10403045515)) (node (lf 123705863938201) (lf 3391821) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 66526426882073)) (node (node (lf 96216999387275) (lf 140204578824383) (lf 96216999387275) (lf 96216999387275)) (node (lf 57728185999399) (lf 3375473) (lf 57728185999399) (lf 57728185999399)) (lf 140200686117023) (lf 69825364418591)) (node (node (lf 98966248267908) (lf 3178765) (lf 98966248267908) (lf 98966248267908)) (lf 34637770743847) (lf 57729259987013) (lf 7986798631))) (node (node (node (lf 40134925950983) (lf 110621361574202983892762670) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164998020038606868) (lf 3326259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7986470967) (lf 8781650092016033906830)) (node (node (lf 24740957921293) (lf 8121032793) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528357437477) (lf 3342675) (lf 55528357437477) (lf 55528357437477)) (lf 16845856939) (lf 136903761928345)) (node (node (lf 7600770206283894702214) (lf 8523817025) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 828759099802173576) (lf 3277175) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691389089) (lf 6510338137)) (node (node (lf 100615582834823) (lf 3293463) (lf 100615582834823) (lf 100615582834823)) (lf 131404458746027) (lf 972888033719779464) (lf 62129454227529)))) (node (node (node (node (lf 2483101701) (lf 109412288176133265261412394) (lf 2483101701) (lf 2483101701)) (node (lf 88520954929301) (lf 3408159) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766673) (lf 59928551710789)) (node (node (lf 92919001325701) (lf 7584211053) (lf 92919001325701) (lf 92919001325701)) (node (lf 52228882882575) (lf 3350935) (lf 52228882882575) (lf 52228882882575)) (lf 66524279136281) (lf 132506252353681)) (node (node (lf 95118293049477) (lf 16980599019) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 3473761) (lf 1368103) (lf 1368103)) (lf 95509714816837451367415836) (lf 53332555702301)) (node (node (lf 114910844559501) (lf 3162371) (lf 114910844559501) (lf 114910844559501)) (node (lf 102816082649227) (lf 3211649) (lf 102816082649227) (lf 102816082649227)) (lf 112713432342661) (lf 1892581))) (node (node (node (lf 13221666949) (lf 68727060930637) (lf 13221666949) (lf 13221666949)) (node (lf 7969822190145161560200) (lf 3408169) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1532085) (lf 8117504253868195217548)) (node (node (lf 2885787659) (lf 139104933028069) (lf 2885787659) (lf 2885787659)) (node (lf 88521357631641) (lf 3375433) (lf 88521357631641) (lf 88521357631641)) (lf 101717107875993) (lf 5973401623)) (node (node (lf 43431850270727) (lf 16980590812) (lf 43431850270727) (lf 43431850270727)) (node (lf 127005875314855) (lf 3211625) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672799) (lf 139103322218653)) (node (node (lf 46730922074117) (lf 3482023) (lf 46730922074117) (lf 46730922074117)) (node (lf 11068532865973856059404) (lf 1835104) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12027736550504854519879) (lf 16443547813))) (node (node (node (lf 11208351879) (lf 62129856897071) (lf 11208351879) (lf 11208351879)) (node (lf 12550627467) (lf 3522861) (lf 12550627467) (lf 12550627467)) (lf 16443187381) (lf 12322920488879339913230)) (node (node (lf 13624500363) (lf 13798732086666477617206) (lf 13624500363) (lf 13624500363)) (node (lf 106113677861009) (lf 3539277) (lf 106113677861009) (lf 106113677861009)) (lf 4228358203) (lf 66526426865737)) (node (node (lf 113809185431687) (lf 140203773386943) (lf 113809185431687) (lf 113809185431687)) (node (lf 57728185999369) (lf 3482023) (lf 57728185999369) (lf 57728185999369)) (lf 105015642808479) (lf 12913288357382309134366)) (node (node (lf 30238650343447) (lf 3457297) (lf 30238650343447) (lf 30238650343447)) (lf 61027123585063) (lf 57729259986953) (lf 16040911047))) (node (node (node (lf 22541666164741) (lf 140203907735783) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506840682637) (lf 3359031) (lf 121506840682637) (lf 121506840682637)) (lf 12416639143) (lf 114912858316945)) (node (node (lf 42333143932933) (lf 136905775554777) (lf 42333143932933) (lf 42333143932933)) (node (lf 55528894341157) (lf 3359063) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311931) (lf 1827037)) (node (node (lf 7600842271574514024582) (lf 8389599345) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 25841543503883) (lf 3449251) (lf 25841543503883) (lf 25841543503883)) (lf 106115624272032) (lf 123710025212113)) (node (node (lf 100066162565254) (lf 3424537) (lf 100066162565254) (lf 100066162565254)) (lf 8781505959783715651750) (lf 58829174317131) (lf 57731139051561)))) (node (node (node (node (lf 2483200005) (lf 16846250155) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462601) (lf 3522847) (lf 101715094462601) (lf 101715094462601)) (lf 132504104607913) (lf 59928551710733)) (node (node (lf 110511187435657) (lf 132507191877809) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551960982613777399830) (lf 3473729) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 31339638497305) (lf 712789)) (node (node (lf 6346382602072256233604) (lf 2072701) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239321546759) (lf 3162467) (lf 30239321546759) (lf 30239321546759)) (lf 69823350956091) (lf 68725718556701)) (node (node (lf 114910844690577) (lf 3227907) (lf 114910844690577) (lf 114910844690577)) (node (lf 1053944579064422538) (lf 3342721) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125357748953220) (lf 1876069))) (node (node (node (lf 1543577607) (lf 68726792429613) (lf 1543577607) (lf 1543577607)) (node (lf 32437539397643) (lf 3522857) (lf 32437539397643) (lf 32437539397643)) (lf 4094107701) (lf 990906280989720716)) (node (node (lf 5033287691) (lf 138555110105268) (lf 5033287691) (lf 5033287691)) (node (lf 88521357598865) (lf 3490121) (lf 88521357598865) (lf 88521357598865)) (lf 106115288703129) (lf 7986667543)) (node (node (lf 25840603750411) (lf 8523833439) (lf 25840603750411) (lf 25840603750411)) (node (lf 1035927981531660455) (lf 3359083) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691405487) (lf 53332690001999)) (node (node (lf 46732801122309) (lf 3547567) (lf 46732801122309) (lf 46732801122309)) (node (lf 95119232770189) (lf 2080894) (lf 95119232770189) (lf 95119232770189)) (lf 113812943986823) (lf 7449944167))) (node (node (node (lf 13356032135) (lf 69826438324303) (lf 13356032135) (lf 13356032135)) (node (lf 51129237069845) (lf 3457327) (lf 51129237069845) (lf 51129237069845)) (lf 1098979476296204436) (lf 131405532717255)) (node (node (lf 24740152582155) (lf 140204444672183) (lf 24740152582155) (lf 24740152582155)) (node (lf 7084274890716363292816) (lf 3457359) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341787) (lf 53332287234073)) (node (node (lf 96217938911371) (lf 1148555359906676926) (lf 96217938911371) (lf 96217938911371)) (node (lf 10920940896786378440712) (lf 3195253) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 7084410014100092207262) (lf 140202833862863)) (node (node (lf 47832447000599) (lf 3195157) (lf 47832447000599) (lf 47832447000599)) (lf 11142328850567594852366) (lf 12101532535098123534404) (lf 1108016365720617126))) (node (node (node (lf 40133852274697) (lf 140203907735727) (lf 40133852274697) (lf 40133852274697)) (node (lf 990879889489084564) (lf 3211577) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819292311) (lf 132506252353743)) (node (node (lf 86321394720907) (lf 136905708437720) (lf 86321394720907) (lf 86321394720907)) (node (lf 10773348927599370608644) (lf 3244381) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 35738221977645) (lf 1827019)) (node (node (lf 1224988445433233416) (lf 8389533761) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 58826892337163) (lf 3219847) (lf 58826892337163) (lf 58826892337163)) (lf 1613893) (lf 123709890896033)) (node (node (lf 48929945346069) (lf 3195163) (lf 48929945346069) (lf 48929945346069)) (lf 106114751783085) (lf 1486246156249423882) (lf 66527500509225))))))
set_option maxRecDepth 524288 in
private def p700083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27420bdc17b04b62e9411c81ad01b61cac1414ce191522ee2450c8a11771337e4db89d7030928165868a0499bb04ec0c24cdb8d222ec266cc6c30dc61e2c3498bb099932e4c50a417b84b62e9411c81ad01b633240bd4cd193862742657c3050602331a656c48b095615d45d48301198932965b488d898f7090c572cca50d41229e5d4832f1759118e46e879c82f7336412d8ba5195a334463d82cd17462edc5de897d177225e45dd8967177e2b940d6817b05762e9c05a801b08c6319c221854d8a9a06144ea89d7136a26dc4fb8b17042607541468007195e1dca2a6c1330512001c1098caf13ee2ddc66d4463974a2b9405a823901b6075c141870d19b626d44fb82130916118c24984651752107c2ba854d175a04e40c289d11386285452c83d9197a0f84407874710962ed412188a70cea280c5d989a501e6291c1c34cdb93aa2c540c282910ee5336612d8ba5195a334463d82cd17462edc5de897d177225e45dd8967177e2b940bd80b51909332e09c813b175a2ed4206887f0cf6229a572c06300fa01fc5d48bb1083e132c454868706e22ecc0798bab060233142ba417b977a05ec00d825b176e2e9463d8cd1059a2e8c15d8ba715ca137c270842f195a02d4665487d909621f432a8bb49997259c5df897d177206144e889d513ae270c4da89b7142a29644fb8abb162e33640038997133632bc4cc899d0ee6277455787470e86070c5da86af10fa33046658bb099b3259c5df897d1772075415182130e8e122c5da887d19b22eb466b8ba9083e228a66cc54d081a15d20bdc01b04b62edc5d28c7b19a20b345d182bb174e2b94217897d177232b405a8133027204ec0bd8291000e2eb45da8997133632bc2068999133a1dcc4ee8aaf162a070c4da869f0d5e2aec6608bb10cf622a2668ccd1175d335e18d83d899ab121c0fa4cd184b606b411c8cd11749334e4cf800699a32edc4c08bbd01b63322667c87f114533360c28c5998b215b2665c67b114133263988282998f33142ba84cb17ba230448a8932998b150c2a4843a8f5f0f7c3d783d899870c041e54cc18bce17843e185ba95cb1b542178ae4997f0754651c0070486328c4cf487990e621e43ce4a07935a281a65ec1d70546118c1094517950e145a65dcb6d15d132e60ee8212996f070c2218212995b096c5d28239035a036c6568282996b19442f08ab795b22e4c55b4caf8d5a265c657899e9967180c31d4caf933226844ee8a01195d32c65d886958d2a22a2657c243085e070a656cc7b04b62e945d082d1175e32ae5db8c9f9302327a654c0830425329e43b8c6c98732eac61c8ba8990b32141218ca595d2328e5b68a0099431294600cc0117512de65bd8b7895cb070c4ee899915ca321264fc7311779327634a8bb0993729942194c999402090a63dc25b174a08e40d68c7a992f32340e14c9593c2324e5f08006943b26ec50e4c918a46323e0f082a2991b1a844ee8b7b15c9322e5bd8a6490eb21ec43a879c99132dec4fe40a381462ea2643cb7f1609321636486d50d41320e0e982129903061463fcb1718fb2d5c4eb4c5998b2275a63dc0db04f531e64df8aa298ef01ac18d821318eb0d7c639c9f914772d5c51d4c71920a2eea637c99915ca1a82636c8710f39318639e8c61177131ae5c98a5898d3024c0074c67848610cc632ca0118c72db45344b5596ae2d52630c7490e8e2efc5da887d12bd317e5da887d177131761188237009e07da62dcaa116332c6c58c4c5996ae2a7a62bca9d18ab2ddc4fb4a3f937e28fa5c8cb931721314e5c58b88812b02545d84c5192ba2efa627c091001d31361a985e6989702745d44c4993fa2dec4ee4c478b2e17ca622c47b08ea2572268c43708721342621c97f18831ca45de4c3f8af215f42a08547098210ea61ec75d18771ca43c44c3986060f2a61bc75f111e0574340866c87830f045d54c3585b208d2619c1fb03fe179a618c9351172308c2acc5530ab130864898c20985f1a4c39b82d3179930b634986e90be130ae3af8c29911e257a613c50518160bfc5328b7b144130962a9891512b9308e45b888b18431d6c4af4c1f83a606b40fd8c1d845e2e8a60dc8b7120130663bc891312b915662ac843a982f22dc49c4c158a3a15b2609c1af03662f8a608c5850b022f8e0038be30d41303e3c08707050130363ad87889817140427a8432981305540a7800e980f0e0409f83de980b01f45d48c03882a22a2600c42111512ffe47c837091172214445879c97fb283c529cb5714a517062f985f10b2a165c3ce85c1001d2fee2e487590e521e0a5fcc54d17592fde3b9862f16262fd65c58ace97e705740d24bf18d061dcc3a38bb4914b22945dc4bef8e8e1dca5f6cb270f292fae1ba83de97d32dec5ae47af8f960caa3d4c7a90f5e0ee25f3c0071352269a5f2c37507612f465e8800717c72bac5f0cb4b13452f7e4ac8bbe97bb12c425e843a97b72e2c5054bd9942a2e4c5884bd790fe2efa5eac907120a22e4470843a97a7131425c843a8c13182431d4bd18e261a82163c2c71741067e0cf8ba0979f1ba43768bb11746020c10a4bcd8dd21e321e2c101071a0f125e5c48711c92f2622e88c0978f12a45e280a317450cce5d4833317592f1624584a706db0db45d44bc397522eac18283ca8cb718fc32d863c9783179c2ef80410b75) (q (ReplayFast.packedGroup 6 0xd842f385a70c8619343d8862d108620bc1d3879507be2c7c4a38999172a264245acba3174e0b246a1878b0d222ec403f867f176a1e1c5d98c3f17761b8c6a08ba909561ffc2bc857d0a32151c2a5854f09a62eb45df843d027a21ac4b189410e962ef439b8ba501e206044e889d5138626d452c89f714722aec5ba83e1042a084c1b085e711ea0c6418d81b30f6207a445a8be913cd24165d18bb9174e2ebc1648d430f161a445d8807f0cfe2ed43c3870d176635245dd89050a8e15042a5854f08762eb45df813d187e130420f841917522eac48380f3117206045de89d31712210c4d88581159e18ba482cbb9174e2ebc1648d430f0e31046a18bb3174e0b243c587871a922eec6a58bbf17461a445d8807f0cfe2ed4386872b0dfa2e9415782b101e201544828ce903e9352e1648cab113e30fa6a4cba30d222ec403f867f176a1c343718d49081a107c20c8bad17522eac09e84ab0ffe03cc0c089d313aa26c44da8acf14722aec1af85e50bce0c6c2d28729177a210c69c862c9a930b246a3c5790a9e2efc4b18c409a871d745d34d418afa15e42a08bdc9a772c943ca4ce98a8e12d42bd4b89881a10645d68bab027a21ac0798843030227444e989c313622b645278acf0cae19542d485a50bf23044350862f15d6249c4d283b913460bb4003493f96461e52482c40d0832061c5d68bab13a2274c09e886b108634ea3b0c761176908be11782c90992107c2be422f85922ecc1178bbd0eba24143c387890dda2eec4b18bbf0a9e24fc384895f12ba21dc44f88e5096615ea49fc6ed1776258c5df854f0eba0b246a082230aed24163ae822f177a0b24386872b0df61bf45d28d4103da2e2437684cd0f1624fc21d89050a8215ec44f890712be230c3cb88e697132eec4b18bbf0a9e33a249fc22f177a35046a184bf03d62ea41648ba10f1608dc348867f00c602a45d88bb5001624fc158857b081a05c249fc0f10a32152c2a78bad177e04f4435896303022eec4e889d3120e270c4d888ab14b22b645678b890afa0f7c1f0841906362eac421851106ee18bc4978c11127e35162d286569a8712fc164821b08ba15dc2a78907177e258c5dd4d4185920abc2a385410a9e10ec5df84bf12c62eec376823108ba241a69fc4bf087534f62a08249055d34ee4e189b115b22b3c32b86550c5e16a42d28d398bf23042117c2c90e5208bc3ae8788845f1ca411784bf096610ec48c8936845f19fc3488729059234dc69c86ed0ef208bc0f581ed0b8a10ec2bb857d0a96153c44f833d11c624e449b87df117a245c3ce422f9a6e34ec1178d3d08ba24e269ec43b0a8e15ec15782b3081a092c12981d1001205c269dc5770a9624dc38482ad009a05c400580a89a730b24394875d0f0d34de2a085769a6b069c0d5814d18d134ce0468099001d34c64d489e29a5f16ec0038aaf16fe266a696c43b1a47348c5de4cb38ce232ca00dcbb7175e006c4c089751a572ef45df8913126d34a60408184999f04f45d68403199d29be53786a1135a2bba693ca6b0865349621d8d23917224e268dc5930386346c5544d218812333a68fc8a90535347645481849a3726944f04d19826e16a40c285e11a2f33d44ea4d1592c22efa5f0cbe108652fce2038bf29a2722e4180845e99df001c67781c282a705340a94d11910e2eb250fc9bf143d31b618288a30fb231b24d5c007135a26aa687c5e10bca1e942c94d0d83ea0aaa444c889177d26764ce8aae9a171f643ce45578aae10ea684c4330f2a29ac683cb4b164926de4db8abc969326945a44be1800e2f8453543f987f22eb204ec09d080e33fa4adc95b177d34164d38b0d164d0a161428ba49a07195467b8a9897af14ac2938bd69a03286c56fcb5715bd33fe15f81590341021615f808499fb2c5467acb77157533ce3538cfa865f0ff41fd83f9065e0e2c21d4bd797ae2eb233ac67517691cc63988ba499571bec4af4c8b8bce179435785a919291a562578433191629f200dc01b175e32ac0788bb30e5a1a5264acc95038133be67989dc995732ac5d248a99992274234acbb713022ef200dc48b175e2e84677801b03f212a42528bbb17522edc06d898913022ee45de88a917661a5407d8baa88c70564197833108c51a56209869511461bc44838905116e1f541e3881d0f3930a621989ad14dd118e0fa82b4803733bc5d0848b176e2ebc5d1846300362ea404e898912ea2ee45df842111522ecc1b880fb17560c1465388a2942b1d1c5df8bad18522ed2454c42119e9006e5d38ba10e1a110c5db817b0036129c5dd8989130225d42b48bb9177a2efc37b86fb0e5a2ecc07d8bab0836339434a8bb119fa22a45f8868316222ed44e18747142a0a840a58bad10fe15644af4cfd8d4e1b1467dcc8d038133e65888cf797262b6267ac68f1151273e00389cf19e72dec4cb4cf18d76079a675c23118ba121c482446397462e845db8baf1302261c4ba8bbd17762efc15f86f70df61bf46758ce508761554278893312ba257c40e88b708c5339645c8932810b339404281aa99df2edc5d78c9f993e2e921c7c38f175933b65bd8b1e8cd319a45da4a8389ca285c5c58a82989f0214627415382a6003a634c08718d133ae0f6855b0ece0aba674c95d12be1f545e54ce794b22e4c5a74ce5834e06ac0a68c4e99c706141ef825b98d6) (ReplayFast.packedGroup 6 0x1a2c5db468f97722e843478bb28e731ce45d24737974a2ef439b8bb68e532ef43948bb68ef71dec5db472d97661cb45de472797661c9c5db46338c662eca13bc27717491cce5d98bb70e662ef2398c73117791cbe5d9872f17491cd65d98ba50e6a2eda39dc91f04b21dac309873a8eb72efc3ad8bb68eef1ddc5db47798ef22eda3b4cbb5177e1da45d34767977e1d9c5d342a5854a2e9a3b1cbb7177e1d8c5d34761976e1d845d3475d974e1d745db478d8f1a2eda3c2c785176d1e0e3c18bb68f171e2c5db43c5975a2e841e28baa9147228c5dc488d974e2ef461e8bb6881b2eb45d7840d177110162028bae88172ebc5d0840b17590b265d78ba705922eda20fcbaf1772107c5d4442397722e842118bae85bb2e845db82dd175d221e443888d0f390aae1598703055504465d081111755241e45c890692bf2ddc5ba495992be12044ac4d9f907220ec39ccbbd0e722eca6cec187030601f409c84049b371cdc4898c309b33061c0c1807d027a10165d484051759365e040807d17621bae3758ba29b2b01fc0c34d939222220c4af4d918cf21ba43c54d8f889a07026c6c6e90dda2ec403f8ba29b171ccc37582db0f19362609d81829b0f04f42974a6594ca195a6c2c4c1096a10ea655c5b90d4232ac5574d838986071c11b4d7f825a35fa6c0ca0b171627d26bfc0dd047605f406389d117262722531c31d063631024dfc9bf14c535f62958d7b82761d441514d79963627626a4cd490865267e064899e9aef1a1439387889aeb06cc537ca6f086535ce09c853919c535c621d84e70ae935be1c5853f07ed35b61b7836900560c526b5c3b707720dd41bc82eb05de342269fc4b31a7d35a61558ba69acf009c090425182be09442a882b0964b2c945d645798afa2f742a1857893f726fc4fd4d65847a08ec5f04d6383b2268a575caeb0d410ab61568ba6855f0abc5d34d5985921e2a051c0a317452afe0ec86cf042502160428ba695472a8c2f389bf158126ee0058d5891db26ec55f48eb91d623b42f34c65886631941224d618cfe300a117c97b045d321e3508755190e2b9a6afc5a70fce17926aec83d1ab7160c3174d59801a029a4d1c6a115d62d2c0ea89a3000d355e32b8ab70bc935562d385a51a9e265456d8bf50c59354e11d8c109aa32fd455c4d4f8caa2e2432b4d4d8afa12fc66285789a9716945f14935926a2ef2605ca6f181535265368b0d15d9351e2d286b70bc918fe31f8bb287f70fec5d64997932e001a055c00b001a02aa6a1c00b001a02a22abcbad0aa2155a69dc579175d12ee25d84c7087534964df89da8137026c047800e9a0f122c2548d05920e2eea65fc2a3197e0a82676c1d703aa2f824aec76312b926964d28d3a815f22a415040ad815e00240564ce983d2334635089e919572dfc5734c418f2a34140034be9827a14a46664bcb82761d444e14a338dc61fcc2f349a988b60c4a4d3c9a90bc2269c2c28006935b26b45194ad9886607a45338b7f13d1270e0bf89d113862b6432b86550b4e2e262d28994964b0e2c1fa4abb8a4e0a82535c65514cb06044feccd115b1100e2018bb8936b0cb44d8c433145a2dfc5334231846208dc027899f804e003a04bc08b012e003a4ccc231174526562fb89918d421e546838aea92c30b242bd49058ec6257a467c85d113922d64af8bbe8eeb036c07983cb87962eaa348c7d10f8a1792117cba717661dac5dc8ba1175e0b2411788b50eea233c5d686910dd21d745d887890cfe2ed461f8ba3175e2ee444f8991177e153c4af89610e12237c482499180fe04f45dc8baf08322eac079818113aa26d455d89d313622b3c52789d11386296420f8ba911d21b0c435852f14ee2644245849f086629945358999134a2e544d18995133e0d4c1a385e707c216044a38b88933f210c1dc83b5124e0ddc2bb862f0a3216141f0831b000d264609e8baf1772107c5d48419175603cc0c089d1138629644358a770a5e274c4d88a4f11d227f421982eb0a1a2ef44c8899e8a1b210c28683b894ef0c6429a83e093fb21ac09e8bb9175e10645d580f3030227544da8a3913a626c456789d11386296420f8ba914ca29ac4cc89a5172a265442189fd128e2e242c0871b0c5d27f659289a307be0f841bb837906360c74003879505f226863fb83608a5f0dd429783de933f15dc47e89389323151c2a08d248d232ee45d38baf05921a424a0c37707bd233e164854b081a15e2348c75d0dea1a443c44775916a2e8c5d38baf05921dd461f88ce920b0abc158805503e9233e5d382c91a8e2eea3bac775174e2ebc1648bb31772233c5dd8729177a258c5df854f0df61bf44af895d055e21dc5e548cf97722ebc20c8bab01e6107c5d4807d081a2eb43bd870d174e0b243b588e9187a2ef43958843174a14440c389d113a6270c4d88a771416293c1388273076e03042708245035e06c40d989fd140226644d08b95133e29a45748993000e10cc350831b0926076c467853508e522d65d18ba7175e0b245d9876b1772350c3c587870d2219fc3868bb1176a01fc48288b5081a107c20c889f175a2ea45d5813d01e606044e889d313aa270c4d889b514b22b3c51c8abb128226445df894712861d2c1ef83e106ee0de418d831d182218bc4218841132a279e3ca8ced172926462a78caa92831b8c25587ff0bca))) (q (ReplayFast.packedGroup 6 0x41e5d981071749227e44f8bb88cfb2ec45d0867d176919e65db8bb50cf22ec2338cbb3176219c45da4bf197722fc45d0468597662edc3428bb08d272edc5d88693174130265db8cdb177119ee5dc8bb10cf62ed233acbb90cea2eca33fcbb9176e19fc5da469797722edc34b8ba08d032edc5da868117412f265dc8c9d17411a0e5dc8ba10d062ed215dcbaf174e0aec5d242c5974e2e841628bae85832ebc5d382c117450b0e5d38ba305862eda15fcba717420afc5d142bd974e2e9415e8bb685732e945d382b917410ade5d28ba7056e2e8a3bec77d176d0b565d28baf05aa2eda166cba517460b345d742d1974a2e841688bae85af2e845d182d7175d0b6e5d18baf05b62eda163cbb7058e2e9a3c0c781176d089e1138ba2844b08945d1427584ea2e92115c22b17450b3e5d28ba3059e2eda165cba517460b2c5d042d9976e2e8c16c8ba085a72edc5d282d3174106360c68ba0832b06545d0477f8efe2eda0cdc19b1741247e4748bc88deb23a42e581f90de90c561d0831482530e8412c81790c2604a2090c2590c2605e40904895975a30245d0442b87420d140bc88950aca10aa092c2590742184c0bc812485c709643b5828702f2159417142e583f21dac2b28179050e0b92170c2590ed607e4143817905c10b9e12c876b02f207e42b282e69123190444a893b1121239e49d88e68b8f172c2e345c38b9619042e145c98c821722445cbbf11162eb2461c91f1185230647488c091272ef45df8c21176d0fde1fb8bac8b832ec42e08bb2879b0f34320893b112530ae5df8bad176a30ac5db4c19977a2efc60c8bb685070a0c5d2427f84fe2e9213dc27b174909f613e8ba485030a045d2439d87420e721ccc3cd07420e621c9c39317550e3e1c78baa87e30fc45d643e787ce2eb21ddc3bb17550fbe1f78bac87cb0f945d64395872a2eaa1c6cbab071a2eb21cbc39717590e461c88baa87370f341d0839a873f0f341cf493392662ef21f9c3f317590fb61f68bac87d70fac5d64331975a0cc45d44341868a0d021b1c36317510ce619c8ba886870f341a1433b86762eb219bc33717510cd619a8ba88ac70f34143893b0ac50cfe1a283cd067d0cf61e683450679239647488e483ef0a1c0fb41f383f20a1c0f941f583f207d20e6c1f904b207322accbbf0ab22eb245fc91f11d222fa269c8e9068a07e4269438b975a0e2c5d54c25977e2ef46128bac923b24745df491992322ef2127c24f1749095612a8ba68a932ebc2a48bbe8aa72efc2a98bac8a872ebc2a18bbe8a7f2eb429f8bae8a8b2ebc2a28bac85530aa45d345718ae22eba2b7c56f175d15861e68565127615822afc3cd0aca0a1c2af455d977e2e9c2ae8bac8aab2efc2aa8ba68aa32e9c2a88bac8a9f2ebc5d3854f177d2fe65d78bf9177d152e5d78ba70a962eb22a3cbaf0a8e2e9a2a0cbaf0a822e9a16fc2590aca07e40bc828705bd199e3338bb48cdb19b45da466f8cde2ed261bcbb7177e2e845d68c371769166e2cd8bb28b2b2ecc2ca8bb08c6318c45d945979766165c5d845998b322ec22cec6130b9616721b8c371175108de11b8ba2846708cc5d14235846a2e8a61acba3176e30d45d0457b8af62eba481c903177524064808bba91ff23fc5dd45ef8bde2ec25eacbbb17aa2ef22f6c5ed176117ce2f98bb08be317c45d84c2d97762ec45d08c2d176d17ae2f58bb0978f2ec45e38ba8981f2edc6078ba498632eec5df8bad177a30c45db43c387862eaa1e4c3c9175524e649c8bbc926f24dc5de43c7878e2eaa60bcbbb182e2ef22bec57d175d15de2bb8bae8aeb15d45d7469b8c8222542e5861302f21a6a34cc76b02f2184c2e586410d311a763b588950b96184c0bc869c811f2ec40478ba881432ec45d080a117510d961b28ba881332ec404c8ba2844308845d1422d845a2e8a04fcbb11742027c5d14095812a2e82048cba101222e8a0c8c1911741028e0518bb081272ea40498ba0810f2e840438ba8833306645d0419d833a2e82052c34503f205e405240ad868a07e40bc85cb0159029e0bc81f90b96029a213c3cd112a05e41a283a1084d0c4e1a28312979f2edc5e78bba8c23190430986108c17182c5d946079766181c5da40a982f2172c1a280a8824f0e8412c8613024d047e12c83a102f2047a091c3a10c2605e4091416f8c8205e4143816e82db0f34143817902d905c61e6864102f205c20b9c3cd050e05e43208172834306845d042b185622e9a15ac2b5174d0ace1598ba68347068c5d041a983522e82335c66b1769168630985a083a309640e841cf83f2073a0e5c25903f2072a2cfc5cb0b3d0ef61de8baa822f2eac08b8ba4822304445d2411597662e8408a8baa88272eac5d4841317410ff65d68bab07fa2ea220ccbab175e10645dc4417975e2e8420b8baa87ff2eac5d783ff1759046e5d5811b176504365d0810d175510065d58ba108022eb20bbc3cd0c820a1c0bb4175879a0a1c320817902e910a61e688950aca05e41d08428884b0f342b2834502f20e8421241a7834e2e820d2c1a5174106ae0d58ba096eb2eec5d38c3f175d04665d98119174919de5d98ba10cee2ed2339cbb3176e19cc5da4109976604245d541039766040c5d0410f9766043c5d0468997622e843448bb28d1b2ecc5db868d17411a1e5dc8bb10d0e2eca345cbb31772) (q (ReplayFast.packedGroup 6 0x2ede5df8bbb177a2e945db8d9b175930ee6cc8bae9773365c5db4bb3976a2ef46c98bbe97632edc5dd8bb51b222ec25d4cbbb1b1a2eda5d1cbb3177a2ebc5db8ba31b162ec24ddcbbb1b0a2eba4d4cba51746360c5d44879976e30ec5de4345868a26a243acbb910ea2eb225dcba309762eea309cbaf174e35645db409b9762026c5d445cb974a2ebc69e8ba684b32ed443c8bb882f309640bc86131acd08be0bc8613045e2eda0fcc1f902f2172c4dd4ca7977e329c5dc423184622e8a4aecbbf176e25745d34d0d83f234345d345578aae2e9a5d5cbad175e35bc5d54b25964a2eaa2bccbaf177e15e45d44c0397722ea46018baa9a432ee45d58ba9176a35845db4905974e2edc4828bbe9a2735c45d74251975a09445d34d11975e2e9c6a08ba899ff2ec46998ba287430e846b68ba899d72ebc69b8ba692c32ebc5db8961174d33965d18d3f175d025e5d180971751336e5d78bbf1a9a2e8a055c3450b9607e40554cd9868a172c0bc8d4299ab2ecc5db8d771761330e5d58cc317510cbe5d58bad065e2ea2667cba917762ef46898baa99672ee45df8ccf175531a66918bba97af2f5c5dc4ba1974231a45d44c4f9742313c5d1476b97662ec46598bb48acb2e845d48d35174d006e3b585650035332e6968bba810b2e8c0428ba098db2eac5df8bb918da2ea2663c1f919a92fce5da8ba917422fcc5d6409d97462eb45d48ba1013a2e9a662cbb9175a2efc6908ba899632ee46588ba0995f2e8c5d08bad19fe2e9a231cba1175a2e9c5d481f908c50a1e5dd828719d62e8a656cbbb19ca2ef20a9cba102a62e9a62ecba3050e3172650cbaf177e2ef45d48caf175532765dc8ca11741317e5d78bbf195a2eaa623cbb3188e2ec2625cbaf198a2efa622cba119b22eda43ecbbf10fa2ee2621cbbd175e2efc6638ba8987f2ebc5df8bb919962ec261ecc45177d13461a281f90aca1342617cc43176d30165dc8c05175522264448bb490ef2ee443b8bbe90f72ee443d8bac984734445da4883976a220c5df4885975a22145df4873976a21cc5dc4871977e21c45dc491b92362efa48bc9171779253e4a78bbe92232ef44888bbe9297252c5df495192a22efa4a9c953177d25364a68bbe91c323845dd48dd977e23745dd4249974a09245d3424b974a092c5d348f791ee2eea5ffcbbb17fe2ea247cc8f9177522ee45d8bba917b22f45de48b7977622dc5de493192622ef210bc21717450a9e1538ba687eb0fd45d648df9776237c5df41f183e22e9a45ccbbb11722ef20e2cba3038a2e920e3cba5038e2e8a0e4c1c9174507ae5d181eb174d086610c8ba283db2e8c0f68ba6896f2ea425b8ba2843b08745d146658cca2ed2330c661176916f65d885bd1769306e5df8bbd17762edc6118bac92272efc4898bbc911f2ed45d6888f177d255e4ab8bbe92ab25545df4915977e24545de455b977e156c5d348fd91fa2eea47dc8fb177512ce5d784b3174513265d18baf09922ea225ccbbb09722ea2262cbbb098a2ea225fcba3097e2eba261cba309862ea2263cbbb098e2e8a267cbbb1752133c5d1421f843e2e8a260cbbb09822eba25acbbb096a2eba111c223174513365dd8ba3099a2eba600cbbb17622ef45d28ba1185e2eda377cbb117761bbc5d1430f861e2eaa182cbab060a2ea2184c30917510c361868baa860f0c1c5d4430b86162eaa5eecbbd18362eea1b4c36917510dae1b58ba886cf0d9c5d4430197520c045d5430397560c0c5d4436f86de2ea225ecba9097a2eba258cbaf09622ea25e9cba917ba2eba49dcbbb17a62ea2474cba318962e82265cbbb1752132c5d74663977230045d046398c722eca31ec63d176507be0f78ba281132ec40448ba0811b2ec40468ba281172e8c0458ba884a7094c5d34247974a091c5d343e987d22eb232ec6631769053e5d6814f1741196e5da865b176505565d681551741055e5da8157174105465da81511741190632e8bb482d32ed40b48bac82c72eb40b18bb4829b2e840a68ba682bf2eb40af8ba682cb2eb40b28ba682cf2ed40b38ba682c32e9c0b08bb482b32e9c5d681591741171632085cb0b89238e474893b11c51d7e5db8bbf0ebe2ed2306c60d176918165da86051765197e32f8bb48b7f2ec42df8bb482bb2ed45d6815d1741308662f8bbe91032ed45dc8881175905ae5da8bad02d62e9a0adcbb51742056c5d3487f977e2eb443f8bb8831f063c5d0418b83162e82203cbad1752101c5d0441b97562e8420d8bb888232eac5d784111751100e5d58403175910265d68bb908122ea2210cbb9175210845d0440f975a2ee42078ba0883b2ebc5d0841d175110565d58bb9082a2ea22b9c573175d1cae5db872b174918263048bb28c072ecc3018bb497f72edc5fd8bbc8ecb2efc3b28bb48eb32ed43ac8bb6849b09345d2463b8c762eca31ac635176518de31b8bb2979b2edc5dd8bcd176130365df8c0d176d1e1e3c38bb68f131e245db46eb97621bac5db421b84362e8a114c229174517a62f48bb08ddb2eec5db86ed17451ba65d88bb70dd22eea378c76b03f2172c37846f383f21dac47486f2823b2e945d9811d1755044e5d28bb302262e820c4c18917410efe1df8baa820b2eac0828ba482032eac0808ba084f309e45d24197832e2e82085cba502162e820c9c193174103fe5d280ff1741) (ReplayFast.packedGroup 6 0xee271dce3b07bd39e63958e778eba1e2273ac72b1ce71d643c44e718e561e32737cd3b189613042be4e6d8296353a735c5f918f539a637485f29ccf11042864e658d5e00840e144fb89f6398e1ba83b69cc30bac2864a6d94da10ca72fc5eb0be6014c2e44e5d8e8e390c300858d1cb726ac5654b8f9a4a2e3a6f2c0631bc9396612582ae9caf312c2bb4e558dee1c0c13f4e5381e6061a728c28104fe00bc0e74e4f849e0a02726c1b1036622ca6aacd550cad2b3e0138126957b2c4c58b8b8b16ae2b3c55e85e50b4e16946914e4b8a9e22d2724c361149e2e2c51b4e4789260d7a722c1570b8d326e5bd8c9a983f018c60f499796f6265a721c7470e8639063008cbb8d4232ec5624e3f921e2de44ee4e3d8272060a71dc3e106f2371271cc99903a238de11a8029133138d616d878c9c671bb43c64e258a823892631c43318c62a22718c2d10af938be11c870a9c5b23745ef4e2b8c5a1dcc2fa873d0ccd38a63788c709c4f1cc449a4e258a8e10ea711c2bb049612da70dc5eb1c3617c2710c62d0c5e26541778e1f8f4a0d8270ec1d714dd386e01685a09c331d2429c8139054137f647e8729123224d2685c21504261dcc35681d903ae1a845768b0d14da10cc22482eb077112de140827f005e2eb21ccc95b067f22e46254217903e13bc1cc40d58e1a035410b833f12ea12da51cc31709160dba2e1cb77147112de6b883cb12720c141878344867f085c25b870d019a380449b43138be217cc3eb87b90f39085e68587150e1a085c33a863f114a0cfc12c42179bfa342c38a84b70e1a085c3cc88211c3618f210bcdfd1a161c6438a84b70e1a0c4c10b863d067f1ee41e542178f2e035c1cf8437087213b414182810796170c01a81cf042e0c1400782b7044a0cfc0b980608627342c38c8715096e1c343ce83cb1c320e7c21b84ed05060a0401a81cf001e0c4c04b822706720dba70dc3cb0072167a6fec7151bf31a1c6704a5f96ae297a6f4c5f50c7512de38683c3078e00c468584b7068a24e225bc3c301aa0c144ba8d7083e7018c03f84b706dd03563868de9127203541e183c700620d144518dfd07861c3449c83c700620d1449b845b08762f4c2ba8df908fa1c5c1b7899f03e537e65e9843b023a042400783351bf103563868de9126e24e406a8e010016033470ac345079537a638687150e32342c1e383cb01aa385470c839f0f32208431d863d0d0e00e46f44e198016035c31d863d0d0e385e3dc859e9c2b10dc276828105060b3401a81ce9bfb10dc06a870d07860f1c1828d0b127224dc27585751182132a685c7150e32047206ac8a301aa1c5438c811d07960c144b38ca681ab1c346708939126e380400580cd01ae03541e58717060a37f20f9c3c3060a380c40c8ce11a1607ca06ace0101aa04141418281175a0b320f9c3c3078e0c140828dff0f3a09643eb869901360dbc03084b103e61322709c38f06620e2c1f78bd306d20c04182843b009e1e72708c6150bc1383e22d87b70629383629f85450875382e5e985749c13245c49b4e07923e0a0a702c0d1078d380e15d8d109c03207c277839e9bff041408b800e933f01344cf43a187421edc1b44a95952e2a526fec63d0b3e1a1a6fdc0db078d37e62ba857d06de13ac045843b05c2151a6fbcbd30a8a15d26fac1d1183937ce0848df1871a0f1a61cc11b187137be5e98368868b1edc1a24ded8f6e0d1401c87050c7937a6189845905061c1c6f44cd199a2079a6f5cbc310e937a62cf863c809f1f541b7804f0911379e09d86549bcb020403e8ced8dde08d2505c063010201f433d8de293af05f44e989d717162d5c5058a1b04e609c415181b1035e08ec6764d4985420a8c12f823d03b20854350849f1a91378e37785f0802b00543538c949bc31f641a04ddf8e5224d26eec4c1120d37666ec8c169bb71bf449b4dd98df624ca6ebc6a105fe2bb46eacb0d1451374e0e9831700c137464c48ce09b9f30843364dcd8ed219aa6e5c7050cd137265898dc79716293a6e2c37714c5370e36186e305b21e326e0c6ed1a0936fe2bf862e823304640074dbd8afe18d26ddc0cd001d36e655289db030536de18083689b5b10d421b8dad117224ec4808db711ce1f5445149d993b20ee458d8a549b6f22e421b893b1202228c6dac94b126536ce36e86e1014536c628c85270ed234526d7c285019609fa6d6c96f1146329c45e8dab922624ca5c4c5e1171218aa2cec02d0b3936a649c88bd1ae1369e125827e9b4b04f40c14da390f6228a6d0cc7d0305362e1808d8a9b3f0dc46cec0510685366e33d8ce09b33212c4514d9788ae116c1b44d93858e0aca6c8c7011269363607f810b001d362e1c783c29b0b1d9c1594d8384f61bf41424d7788ae34b26b8cca7114535be4a589349adb1bc46824d67929a24d26b0c36b08a60dba6acc45508b20da26a6c0cd0785350e18083709a8322044524d3f8e1a24e2591c79516862db45914d3d90fe228a691c62f0b02348a69bc5a300c134d65078ad396ae2b4a699c10d1742003c198836a9a5b24cc37d893894cf2dfc53384329a4718bc316858313292efe43a88a2977b1f544734bbb994e25625dac25911412eb622e81ce974f34ec2be853f17a5221e5da888717590aae1558ba6920f2eec4838bbc92b325645df4ba59b3e2e925d7cd9d175d)))) (q (q (ReplayFast.packedGroup 6 0x254007465f834e06ac0a88ba08197197c31a80330b2a032a385c6e90f05032e3eb85bf0f3a003c40c80cb0e152d2e07481af02fa2d0674c8272967f1fe43fe8b3b89960dc259cc7591672180c393863b0c6a0324019800e9673016476b4b338c061d643354b318e4e18ea597c7590cda19ac2df8607001e1c9c2cb863e965b042408d800e965700e470b4b298b2a17b2590c16907f6017c3364b1f99860cba183c3071176117a58dc41119412c361ff8e1296170404699422f92ee08ba54bc4051bed2a3e54b8a8e93cb2a5c4f24a2b952e28aa525ca97149527c654b89f096072c347664afb961a2c2a57ccb0d16052b265868ac895672c345594aab961a2aaa4f7cb0d13dd2bde5a58b3a958f2d2c5634ab196962ac2513cb4b144d291e5a58a46945f2d2c517493f96da24fa4e6cb6d139910ce5b6843295eb2db46694af396da2daa578cb6d16c12bbe5b68b38944b2db45124a7b96fe29ea4e5cb7f1395001e5bf800695db2dfc5be4aa596fe2d7a511cb7f144527fe5bf89fe93bf2dfc4ef4a7996f629e2012caa50049284e5528a12818f2c6c063404b9636012a3cdcb1b0f352b5658d8ad495c32c6c5704a1196362842542cb5715091b065bb86c094d32ddc53449c796ee271a4d9cb77136509de5bb8276902f2e2c40b47b397161eca358cb8b0d6111465c58450937b2e2c4de499b9716266a574cb9315d12b9e5c98ae694eb2e4c53a49c9972627224dccb93137126be5c989ae902f2d0440b4ae9967e205a3e9cb330fa52b9e59887d28f672cac3d94a85965a1eca540cb2f0f651e56594879494f72c843ca4a79963e1e52360cafb0d8129d657b86c094e72be436046b195e21ac2538caf50d6129a657986b08d432bbc35049cd95d21a824e5cae70d41139654284e493932a04272447394f611ca4e3ca7908e511465388450938b29d422849c194e61142219ca690865031e4e680c6937b272c06349b99392031a025c9c7009526ce4e2804a935f27040254025937a00924cdc9af00491e6e4dc802484ef26cc01240079336001a0bac41519860c041e180cd086e0e7c3cd84351b5a338470089370c662f4c2be819504ee0484004817906860d9a042c08502020afc6278ed282e705d400681728c3318645764c6d9df2153a62fc4a918bd0d8e1b18c6c9a3301a468c404f866e013a6c3c86b1b0d303e3bd8c0e97e32fc434b4d33880e34ca5e7c6c3179d396e05f8e5a9d5b0ff47564e9d87fa3a72796c2bb0af907ce04081f29bb3142460b4db18a5236c25d1c6851745362e1fe8d8a978f129c5e34c9d979232726e1c8b71bb1365e36e8dc28743365c1d04df7887237da55dc139157531163708c44980f14b46034c27888e309a785c6731e153cae33c8e74974f10145d34f29859a3a7a760c4131d813a4e1ff8e9e9d070ffc7414e7988163a4a104c2bd1cf1005610480149e4f10442bc4f25882234425d5c3ff1755172e15d85ca8c131cb43044f2388063382790c40919c1333e2628cce8803106467043c588020f126c7c01f1b1d3c7e01b81ca9e3b152c1fc4f1b82ca003a08cc10702313c662a5816b07f53c5e1428281038a091c0074f15838e0a120b0c161001d3c4e00285ba9e231ca47844f0f8cd6199c02c85c69df30b3428c8c4b0542071c77c4f0d86320d7a785c7271e130b6c7394f0586320f62593c9151269268e55f89a304252bb638b86dd0b02160c2c287730e861a845768b0d164e28a43ca83790bf620341db83b518220f742858f049cc713e47314f0786ea29b21cec3fb01a20e72782c31b05f93c0e17583609e0307643a182a29dff078c1514efd862a0daa77dc47505020a14274845508753be611c827e9def13242be4ef592262f7a5bcc591121e2de45534a4396fe290a724c07705da3922779c271054233245044ef18e1224d2777c1af04e53bb62d485e49dd718bc6a8cd510bcd3ba60e7827a9dcf084c10a81d703aa06c40d78be09a7318b469c862e9dcb16042f34ee38356069c0a78c4e9dc31bd43c649f793ee2ddc50c4edf8bfe079c56289eb96da27aa561cb7b15853b76045833106dd31fe63f8182933b1e542dc899d16413b6e5598b0d14612aa618e83191a1129665a58aa8949f3a344e989d117162e4c5278a591db329dc6b549db954a276c71e4ed78c06199a72dc13b0266396c3004ed580fa061a769c1a91da606aa760c5651d823b4e08681529da304340074ecf820205440d34ecd95da1a82765cc4b0ae93b263af866c9d8f11d426984370ac53b1631685f90bee3102761c38707b13b060d481a702022e8275fc4971d7b075c1094ebb858215f467285411a753ae61c583c69d6f1cac13f4e9f8afa3a7c6724eb588320b342be8d3b19ca14fc27381391bf6060a759c4c906dd3ac615d8d3a9d5f09245e94dd5980a01fc60449e385fe37544f14ead97a60ccc5d54eab858a2dd2754c62d0c5e17dc2fc8ea78b0616146204e1f8f62387a752c2bb16e93a8e16a857c9d430e2c1fc4e9f8a7e34ea74ec3331b6d3a6e473890094832dec5204e9997b6274a74bc35307713a5663f87729d270b447414e918a9634ea747c67f1a813a3603e817c9d172b5c52bcaa514ad3a261db8e879b8e274a742c2d51d0734ec740c53f137615f273fc31d06bd39f60d581a90192049c00481769cf701340bb4e499c92) (q (ReplayFast.packedGroup 6 0x2c364c38b0c877f0efc1b54df3987237cc0074cd38aaa156c21d4b0d9ed62c3403f80810992018c6698feb18722a5c2ba8df3001e14fc198843b06020d9a7f5cf6b161a01fc0408cd312f213240ba85751fd325b46254c8199863b2a586cf6b19c219d4586813b0dba1d1c4bc8c8112da1dcc4e7c70d1a5503f64e780fc9fc7366432b4fab9f56079a7e9cfb906592c364bc8ce119a619d458680db078e0f2c7e982e91d763dac09e8fe30ffe12ac0c28fe786c23f962e189d49fc705d41828e250aea2f4c27788c112652c3675d8cd30dba3dac7f1854b1d6215d42458b0d0ffe061c4ea8c550b8633d47c582151f2e0d842f381b30f62164c17f8a2b15592c366f98b0d18723c6a7f1c9791d76334c67086750dba3dac06a813d02fe274c4e889d518fa2f6c6358c5519ea2c5c3b987450e7e153c75885751f16122c10a82131f2e06cc4e68c6f0d422a245538d0f0b5219344d58ce9086211b4238851307c63f860608270963f003c04b8f86961b152c58f8b2d06622c347e04fdf860a35c27eec48b0ae92c7e6f58b1e99a7261c6694f17856e3c5a7e7c24b05613ede68b81849a370adc1404cd399c219d436e8f6b1a3603bc669874702763f3c03f82e102fe274c4e889d518fa371c6648c550b8633d458b8cbd1f16357c4b687730af21c4c3ff84ab0bca2afc7cb835f0b523cfc7db89ad06593f3e7e78fd29fb707dc60e4fd392da34f27e7ccd31ed6338433a87471a3603bc36e896d1c7a31f44bc8b170ee61c347e98fce9f0b1e5c6b84cd39ed6346c0778ce10cea1b746698ebb00fe3e143ff81870956275462a85c319ea08541098f9706c20d7c6af85e70bca06cc177804908e23f0e1968593155628c27c2ccd31ef325b46624cd39ed6346c0778ce10cea1b7409e818313aa31542e18cf51d7601fc66987ff0956179c2f2821506be084c7cb8e1f0b4a16a47bc4cd39ed6338433a8d1b0dba03bc09e818318fa2c5c4bc8ebb12da153c4ea8cf500fe357c62a8f8b13a231ac7c287730e1a334a7c2c73d0e7e15d424584bd17a6085410984d5122a06cc62188b516061e7c4258a6d17da11c47e14d338b4a16a47c24d1b9ed6338433a8fdb02761b744b68d33010206144ea8c550b8633d468d82cd19b534ce4bc87391a653f6e15d8e911ed6380c0408ce10cea1b7409e818513aa31542e18cf51a363aea7eccbf91a753f5e03f8ed513aa31542e18cf51a353ede2f285e70b4a3cfc6378c29154e3edc7314da99f4e1db439f8fa904e22c0c63786a114da2a9c11f8d0f0b5226aa699cd331b52312a68dc7ff0956179c10a83611c3e1abc01082eb1a353f5658e8d251b113f4e7a08ce497a3195c1ee85a506ee2f427e8cd9907c13f3e45188771e893f361d88fcb86f226927e4c1eb001d3f1e0d6827a9e33220478c47998f321e5c1e647118e221a827e2c1e9041d3f0e1bc83dc9f830cc40b283fa99f333e43284fbf8afe179a7decd271f77289c17e4e89825e037c1bb8e8903053dce7b9863e9f73001c5164fb78f56164a7dac5a513213ece4528371060a0962594c5bf16513ec616387271ced3ebe39387889f5b07a41968fab945e27b27d4c0f51ddd3de618c81b31ef13e9e0d9871304e51b9e57e86e696532ca412c4fa5878e0dcc1ef4fa3848616e45588a029dc70b647714fa182823e7e11d82a09f3b180c5984f8f8e663e3a7cdc1e711b227c45b94f9983661c7c1394f97835e01e410a4f9586ee038c1db4f938e3214447c8c27104e608ec6094f8f926a3e367a586349f17128c7c4c1b104293e1e181837082ef002400581769f0b324c3888aea9f070ddc05a83b69f030bb41dc4f7f90d20f7a77ec37910c60f7a6b0c7dd1ac23bf27bec7630f113dee5598b709ef3164c0f489f115593dde29382a1054608ec11e8aeb148e0e1c66b83d9063233426e6c15b1b993dd628385050e713dce37c86389ee316546534f6f802238ea0a7c1ab034e053c5d04f6d85da0d827b5c68f19c13da61ba83791a113d9e16a85789ecb15fc2f386c31ec71d6c3c14f6185b630327afc13b01b604746c489d1199231ac67b82a107be379c061823d102a0e1c2ff8f5d959229227adc53f16493d664d58acb0bfd3d5e36186df099a34127aac9bb0ae93d4e46f8c709ea301fc3718f4c961b2c341fa4f4f8dfe1e227a6c7f90bcd3d2e45b859e9e9329841ee4f4790ae21445f64f45927224dc2ba891118963d0e45e879c9e83245449b4f3f8e261a82338c6710b2a18d279ec009001a047a081c10f0206003a79dc16906620fea79cc2eb0362127c4e08a3b06c13cde44e8d6b1113295c5ad48839112220c3ce4f3596062dc446c4025835e0bb40124f339a7624dc2be84eb13753cc61da83b301c613e45f04f2f85420a8c11d823d1df3075c5f04ed385ae336a727ce4f126e24544dd4ecd87c20d7c5a3c5c314b905460ab8151001d21be437893f168d393e2ba833f1271385e3568b029c2719cc6fbc6030c7534ce39c8cd38aea328649b891517a52e4e5fc857497172bac3508c9313e204b411d818313a23324150829d0a6e079a5bfc7ef0fc6269218ac4cb18e237746828b77116e12143ed83431b3a002418a837096fb29e42d7899696f70b340f78e4f08752dde1d08d0496db1d64301866896d71c9c3c64b6198de16ac53c4b5f834e06ac0ab815116af) (ReplayFast.packedGroup 6 0x397c4738f70a1071a1c840c8a112ce308283fc869063a195483ec3dd018a17fa83dc72f0c6941e63b38e58a0ef03240b85075945e0cb2052c027014941ce2428340a0e31d94335506f80ea266a831d06314d941b64338bec99531294654506b90ce2642416c379105a0eda834c2ef0771419e0e990658e7a0aba831c37717cd407e52b901e83e707cc3458ce0a0c30b6c749505f8ec60b0c7d7505d99360c7c4cb505b8b3e18d2687cc5519ea084c2f085a51a1d0e06003838114cd41662ca85eaa0af180c33550558ec21e22829cdc714b541462d48652a09f18d4019859ea09b26ac0ed8c28a097003c04b830906e1412636185e6a08f0dac1b88477068541160d68998a08704f43a885390caa195c1f08d7b0542030c2d385a908e217fc19589ad159541065558592961b04e429c817d161a274462a8c6b1f2e38ea81fc23901b1324657a8c91086540f600485c89f733ee41954b3996722cca81dc6eb0f192ee65dc807d0e4e38d281cc2c90eba335281bc0b1135540d63ab9033939a2c1a818c3f900ae0fda817c00b001a0292816c6f30be540ae2e485ec9d67028c759502986c228fc58e50279b020852812c3b120470ddc649502186c20d7c1778a62a03f26fc1d8834907b1407664d89dd038137e617682eb17c107ce0f98df895cb2b94122501b939a06ec57a501787c23dae52f8a1a843f088c10f85f2961b29744ea8e3b01d605f2422c37907b518c67d38fa917c50c360d7820e83e72c340f9830d0e5a4022186c1f31a7a228c7b5884501aa07cc5868ce10cea32cc6538871202e2604040818513aa31f462a85c319ea2c5c31883cb0f6e0c347ab8bef1d4918c608e81090c620c341e187bb073e38042738575099a23e436f8c5120331cf43b9430d85d21edc1868f5718961dcc69d85750e8e1cfc160848b042a084c1ac81b30632343a80bc30507960f0c084839f09ce260480ac4cb0ae907ce4ba81f2a023155c19741f383e62114586896719c2228c43a83ef0c66305a1f7c3c707de3fbe1e38f5f8aea0e2c4dd41f392ea3dac7af808103e53d7e7f7886b0e8a3dac09e884501aa061463e8b170ee61b7c75d85391ebe35cc1b983c683e72114586896711463fbc43587451ed6132c0ba85750a3238947af83cb078e0c141b9881d09ce1e746b985630fb207ca78bc1191e2d2ef62d385a917da0bbc1b0835d08ca0cb2422cb0d108a2ef44518875201b22dc7f9c72d12712ef64b38d3c908b3dac5de8081201a3fbc09e818513a627444ea8bdb19ee315467a8ff301de141480a88450dbe12947d390110425211680a900d1fe614147b580ef177a02047f7813d030a31f458b89d31b8e2f6c58689751302405c36286d10ee209cc6b8879f1089405e3b9870d1fef35c47fb88b7164e12ea80ad00d1fe614147b580ef177a02047f7813d030a275467a89d118d6274c6e38bdb12ea26043b7876d0e8e1cfc1398271202a12940d88ccd0a4236a280ac5051ed603bc0408d7111461e7c42588450d5e06f40dd85e71c76148428d8c6506ee0f741a583b0908b27346378b4313ba363c1d883b906f22112808cccd0a4e4042809c8b71ae140467b58081027a3f8c2d285211a1d3fce5868ff32019343e6748c6f000216a45538d0e9e0f33445818f0719ad40367b58bbd01022c347f7813d201a4044077818713a2275463e8cf718aa2c5c809898d172e2e6480b86df202a1d1c39f854f139a06cc7ee8214a02f3aec3a390150d8a1b444e550158ee63f8c38985a51395404e5de8f6b161a3fbc8069011010203bc0c38c7d162e275467a8c5513a62f6c09e87190a2209cc13890130dbe3ea47d381b10ee61d1c39f8da915d62734218849314b228041098d0f048a11b4326837719c5404e5de8f6b161a3fbc8069011010203bc0c389d317b6144438c827104e631f458b89d119ee371c09e8ebb0e8e08ec3b986c50da22bac6378ac713ba363c1d883b906f220fc2ff89a50b4e1942808c13d010239bc16682bb030a1b7c3a389d113aa31f46648cf718aa2c5c65e87730e1a3f8c727900f827a02040c289d31b8e248c4938e890b4e34cc0758d6aa01b3dac5868fef027a2ef404089670e8a21ac80680ef030e299453589d113aa31f42d285a9199231ac62a8b171b0e29dc80786df0ee63cfc6148f89893e3e22807cf6b1d7635cc29c837706f23b7c151500d90d61d1409e87391e660aec0c28d7313a20ddc1ba8379199233dc70c86550bfe090c805ca071595402660b8d709fef35c47fb88a2a00f1c3472750058aae057c1fc5003903224da800c97519893ffe60b88749ffb11041d94ffb8b5226ba5decbbd161a25d44c0872d1ae2228c45b8935122a252c7fcc93b12013fde45b8d6f17b93fd66cf8b769fe725d46b889810e5e305a6cfc79718e2367c6824ff18b4e194a7f7c67519c12f4636286d115d52ef65868f6b09963384451867510962ef4031807f06e20dbc18b87d91fde2f446628875114e1edc74d4bd181de01d4034807f027a060c4e88c7d18d633dc58b8ebb0e8e195c5e885d50ee53fbe166857c977b2c345de8fea9fdb08b41b74feb914621d42658a970aea14fc1f9843b06d211641834bbd961a228c67086751ed604f45de4d9f8f6e237c6cf4cbb997617fa5dec84b099615d428c818513a231ac1f08317074224044a984811779))) (q (q (ReplayFast.packedGroup 6 0x21fc09e81f31096041c34580db083e1ffc0408727216140ae083868b2056228285cc75b19a940ae586810703e61d6c66a8193020e1a2c586909110ee329c2ca875b19aa07cc4bd841f05b62db48154b0d820e1a2c0f98963161a064c85a4b0d92de2c3285bc7050c6942d639990b38f122ee6380893697471b0c3c14b0d820e1a2c4b188a110961ccc06d81f30832107c2068b0d027a196404087ff030227444ea8cc918d631546c390b105aa0b2416d87510a720a8425586e31dce03046714659827a2e8c81c8bb909561d4429c817d13a227546648c6b19ee31542e18d7b05420f7c6c38a7707c22afc0ea80c106f20c746fc83610fea24fc4ce8ac50bfe1962586c1f3081a107c20c81070d16258c450884b0e66036c12c8f090f3e12ac03e90b30dc642d416a8b0d059142d63998e72a167041c34588a104b22ca406550b183021e243c689d50e7a1b0c67a8a6b0bce17d46de4b6d88323cf416a4b29820e1a2c59485bf133e2db2854c2eb09420d82815c0a52055429609a909d825e324a338c7591f5d032e08c8b2d0b2a032c013811f0c0e1c9c33840cb8bda198439380ca820f429484e81070d1e2284854900ca15f22dc856c72d2157244c49a50a9820e07cc853c975084532a60e98ca903d5429608381f32147260421150a1847a30a284fc70d126d42760f98107130e108a319cfff043d041e083909d213e21fc319509f820e07cc4c0840ca13b07cc083909b92ea103284cc87f1141425e138823b00fa3e9c7d486e11345425639c8d2aa1272474380843b11be3452848cc21211f19d44504107820e25d44c08987201a18ca844cf41127540368068ca68c6722843198d2aa10f3d2c49c4dd3916e1eea699c2670429165e15181d51e5d087e34388a0820f036c0f9841f020e087c699813d1d1a27446648c6b19ee165c05690870e72046449b8939122604f443587450cae168c71181730a7235ec6e983e0a10f087c2cb86df01b607cc20f84191a6604f47468c7d162e275462a89d119ee31ac03e81071f1235247cd50858ece22d27bdcc17194d352609e886b0e8a361c53b86570ee630a42d28f3e8b2f041c2cb8739126e35244894f719ee222826a4c1070b2e1ce449c89371212046401e868701b6087c0f9841f1a6604f474689d1172233dc6358cc910d61d1453b865712da228440c83cd0f7a388c29c82a303b225242dc8f7b11b1165e10f81f3083e10646998f3d014a165c34390871141165e0f9841f043e106479e80a50d0e036c699813d1d1a31f458b89d518aa274467b8c6b199201f443587451b0e29dc32b85a30bda17c42cb86c3023e1dcc0588713209e1af40238ce90a723522827c213041e110c0d78c2914da1a842d98be68557388c49c421f820e07cc20f84191a66087c1558f9b8e5a34aa786c8b7194e256a76fc4951e1934de2668576855704f406d8081030227445c88c6b199221ac3a28a6514ee169c2d285a905561ce41668937127224244b684cd117215dc71285191af63e6c4a44ced891614642bb42ab827a036c040818113a233dc6358cc91e7a361483b896d05821334675872d18d20b04712843b03da0aaa25fc8a10f32413a10fc107043e1ce449b8913020e087c39c893902320234699813d01b621ac3a284bf02e638f429c89d1199231ac67b8d7b07c2195c0e983171a6d12fe04682cd03d633b434388a10f32247c46084bf1839087e699813d020e07cc20f841901b6060c4e88cc918d633dc10f87471b0a1a1c4508ca710fa16542fa872d0c6936163a3813d10d614e470c8de714ee195c6bd83df04761af402383791dbd087e69981f308323cf483b90850a9e0b0434388a1194e16546c282c1043e15da842cd33027a036c0c189d119ee1a1c083886b0e8a195c2d1896d0dde42146f18ddd00520742699c6751a6608c282cc8a1116e0962699c10712da1cb46994fd78b46199a699c6751142320e60b8258820f07cc20f841901b6416404081070dbe3b544e989d518fa2f6c62a8b1720f6320c3a390890ee6046401e8d329907020436f896701b63b5463e8b1713aa31542a78c8302323f5c01e908f0e7a34cc3b9508f857615dc846c48b1376084c0e985ca9907036c76a8c7d162e275467a8c5513a62f6c36f80810a223cf438c827120ee09cc3b9823903621cf46d482b50926320a844c5110e323e9c13882730ee608f411d81b10e863b9c5818279892629b2118cc211141041e0f9841f20b2020420c80db20f604f40c089d313a231f45ed8dc7199231ac67b8b17211225e43a384cd20fe046408382cd007a259c69987730d8608c413c908c9a67020409e818113a233dc4e98dc71246249c1dc8e89105a0bb46998f590ca142366368576a0ff1d1c2888719105a09cc3b986c50da21a8457589e5158e363c83f83b9107e2692844c979099a4204841c9670a9d42061608576a0f719d484050598d0e036c450884b211204e484187471c7a274463e8cf7162e195c32a85a30bea41644b38ca70b2a41ea82cc6870e32259c3b98ca70d864162844c979210604f484482bb0232259c2a787670496396402a82b0a1170c741ac4ced899a07ac0468ceca11307cc06d818313a62f6c34388a1083e10642888f3d0e3209cc0d69085014a259c843cca710ee165481550858d0e228416084cd0dde31c44cc87d503da) (ReplayFast.packedGroup 6 0x2c5c4bc84cd13a233dc63589d31b8e2f6c077907f0a9e420231cc2eb08860d82305c13d01021c3431c86df030a31f458b87730e7a1d1c30546398e5e04f4040818518fa2c5c4e88cf718d6274c6e38bdb01de1bdc83f860b8df6392a237c1f321462604237459b8da22c0a237c21f10fe308409e8d85194e1e7c0f9889f1096023c20c841f0102166c36f818513a2275467b8c5512f2182c31d863f0bea1ed443e873d0e8e11bc8468d6c88df1c64237460b8e1a1cbc237c081027a061463e8b170dbe1dcc39f89d519ea31544e88c6b13a6371c5ed8d790a2203bc7d48fa71f1220b471d8b031b522fb418c846f0b4e1fac3e9459b9b0a07cc20f80810832087c43f8c21027a329c44f884b011e25e426686390c7618fc2fa87b50b36240430586ff0e0e254c0078fcd0e8e379c4fe81849f9b0b040f582ae8c731cbc3868081027a1e7c28880ef0dee061437e86f913a627444ea8c7d0c722f6c6e38c6b19ee33d458b857f0f6a166c139907f105a3d5c2a782c1055e179c3b98d1903d61fac39f800f0f2a2fb405889ab03762c0a6f1c6ff1bc53dce04f8f6f8dde17ca711c8691349378e3828bde9b0b087c343c687011e228465385951ee5087e0f9821f2135352612582809037052418d83e0843f07cc853897503e6107c10f8081083225b44b390b7027a21ac3a2808f030a27444ea8c6b19ee33d432a85f5208218f42bf8d490dbe179c3fb881b1272388c7a585391edd3526435813d0e8a02040c289d119ee19542fa863d1a920b3449c8285038a3d2a6a4c4cd0afe020409e818513a233dc6358cc91b0a0b04675881b0d863d5c6ee8f4b087607b471b481b81de1d1409e886b010206144e88cf70cae169c2d28c7d162e275467a8c6b13a6371c3b985e71a921c4c3fb82eb0a163f34575421f83e6107c4b690b7027a21ac3a2808f0d0e087c820863b0bea206c32a83cd15c61f5c692818500c601f46f150cd836229ba865c4f314d943266728576a18f24dc382863aa17f33dc85f50c5859a3c52861c8c31a0943061248280a17f168c32b50bd80d204d40c250b7a08219d604786751bed4146177836096af02245ab504192ce1cb223dc47b11cd40ae5648beca01b26943f583609fff054c0f582bf05592db629a83191d992c361b0835f063637e2494c5a50d9a1792319c23d0a5a0a8225fc511105a2642083c5a714c9032e20c841f081a0b5416482db010221ac09e8c3b0ea214e437184ab14d6338c4ea80c506ea3154773408f820e1a2c450808f161a041c34581f301961ccc4948633032612fc8064633823624dc49c8f4b216d12fe0838b0d01961ccc7ff8b6d0c66023c083868b161a07cc06589290e66212c06d813d0a5210940c189d113aa33246358cf719ea361c1ef83e106f2410c10482c30a0a01fc5f4849b091e349c51784bf1f1f1d743c144bf820e032c39986331096023c34586c30d2212fc19585f520a12db6319808f020e1a2c58681f3019624a4399884b01b6107c20682c9010204f43a88a6b0bea12fa494c7331e9e1e2431a80330e023e3a065c6331096023c58681070d16036c0f989290326032c43f8ca7027a1e7c0c189d518fa2a7c5b684150832047428490bd1a1f020462a86c30dda3e2425282df0ada2f3c7cb85210a3606cc53690411a1d2db649481f30c66023c0c980db1096032c43f813d030631f454f89d519ea31544e88cf718d6274c6e38ca70f3e2c34083868b16da141c416902b217b2dac245856d0a4e1d8c83ec7270f052dae3938b6aa05704f436186ed1752400c290851b2056126c10a852703620822815ca6d1a4e2b244d285a70d2241f43295003999a338c1f0849b091e0dd43488d0896db24a40f98633011e064c06d884b019621fc09e818313aa33d462a89d118d6274c6e38ca70f3e2c34083868b083e0b5416482db0ae61444416872716521b0c5b5c78312a231c2594c081027a3e2441f852d0a6630a43ca85a70fd6179241fcce307c20dd455440cb83e6064c08380db103225a420f840d05aa0b6c065813d0a221e3c41f8a4e9253041c345892913831c9c606492992d218cc04781f3020e1a2c2068b6d1e9e12fa319cb0d020e09643198733182d18ce0f98c210c6620664b484188c6707cc083868b0ce2064c12c879f11023084425808f01b625a406545c18eb21e0a065c41f05aa0b2416d80810a2214e409c817d13a6274463e8bdb1b8e31ac416852f14ee0f8471d831d05da06bc7d48a4f0f2a24a4614849f1381023e58681070d1607cc37480cb1652064c4508b6b217a40ac39986330f06023c08e8109126e20642e0875d05be33fa047c73303261ba421290bf001a023c80185c0a17f1ba43998783023242fc16f875ca17f1ba40518de30fae2fea85ec1070d162c34374875b16da1e0a847c23b1eb140ae083868b161a07cc0658b2912d22daa5b6c1070e4d2dae0c986e9083e0b6c2b98b6d18e202943ea85c90be12ca608386e90d162daa065c1070d16423c12c8b290196040a586c107161a40ac84850bb8dea1e0a848c7331a5540ae81581f312f6108a815d02b161a041c34590bb2122228408380db03e621fc653879f12f604f40c189d519ea31544e98dc70832107c16a82c905b61ffc04084ab0a222afc37185e7042a20b46af86af132142ee8158b0d020e1a2c84888a112f6)) (q (ReplayFast.packedGroup 6 0x11456c49b584261a442388045136937f6266908087e30fc42a58dfd137615dc16490db0a9626ec2bb90d105910fc62a58dfd13760fc42bb4dfd9232152c6fe90d921ae15da86cc2a50a960b2486c90db92e2421286cc3e71ef709542784dfd9ef637f44b882c89bfb37f47bd50bd84aa0ac27bdc767184937f64b8854b0aee37f478ec75d1d231ca43c343f1859225c448942a58a963d9474890bd1ef63d5478e82a521aa13bc1f889711169435648c84f09e3b152c7bd8f55202a3d942ba90bd21aa3c74277897112b6435e47c8932a1ab435c86a84f107ea016c38082b4a1af10e46f083f521ab13bc868c9712193222c802c8b712650e5e21c8437001a057c1cb90051bc20fd27bdc54b1ef5431e472895aa16f12ac85b50c18e5a24da85ec54b1eca09544c18f54a16f01f43708187042631544ea509d85d20f0a83fc5c305d20d6283dc4ab00fa0d7c7f28186a0bf1edc696503d8916339403e8360a0070c141e14fe78e7e1dca7dbc07d03093dee4c18f65859234ea78dc84b1125376644788929a1f40f42d04d03a17a03cc72984f3030601d484e8d2696d71ffc04085e6965336741b44b07860a0f0c1f6836a9547100c45248cb806204823cdc15f1e351d5606490770012048a37fc07305da3f9c0c0468b8c0218b233acedf1619087e555859083e7125418c88cb138d032e3748f62811f087c34588a1043e1a2c065907b0eaa42dc0f984210dfe020c7d8840f0cea052c047863f0afe106c2118c0d05a6141429384a50ada2a646358aa11096329c40d83df08de1e7c1bb83751c7637e407a81af0f351d5610f868b01963ec40f9840f20fe052c435907b1f6e108c29384210836023c31d85f51e9e417c16984a50a0a340c2b6468799ee1952065c0cb043e1a2c55190988ae712941b040cb843e1a2c450907f0d0e087c345907b15461d5409d80cb00fe06144ea8cf513a233dc047863b0bea18fc2b985271096329c3298ce30f3e3d943da87b906e6174c85683c900fe338c0c289d519ea274463583790a0e400a065c21f0d1641ec0658aa315df1bb47b145738d0e07cc20f808120fe1d5410f868b019641ec5518c0d05aa33744ea8cf518aa274463589d31b8e106407785731ec222844258ca71ef62dac3cf85110d8620b4594468795461a1a3aacaa3043e1a2c84c80cb043e1a2c83d8aa30ec61e0c5d48c0d20fe1ba409e818518fa2a7c4ea8cf513a233dc36182090592023c31d863f0bea15fc2f085e7114216942d38ca710fa1e7c6ec87551a1e2c1c57788008dff087c065868b20f61ba43c1808f0dfe18ea551caa3043e1a2c83d808f12d2431a551d07f20f6087c345808f03e6106420f840d027a21ac31d85f51e9e0b5416482db01de1d4403e8a6a8c6f180c55186369b2f03a47774aa38b3e19ac004800b02d9032e10f868b011e07cc06584230836103c21084a721921ffc83d8d97218242dc041863f0afe303416382d30a4e1414551856ca16f0b64606505f85b23d3a7dbc73d0ea20b1c3c44f7185b239ca071c0e3047609c2065c21f0d1607cc065907b20fe3dc482f8fb70812105409e90d1216e303415e82cf0a4e12a403f8ccd0a0e228449c90d38f6a329a7dbd05f1ee2087c345907f20f6023c3ff808121a218fc2bf8c0d057a0b3c09d8fb6a1a325bc065505fa0fe3dc410f868b019641ec04781f320be102420a813d0a0a03bc0c189d313aa31f45ed8c5519ea2a7c4b7863f0afe3034868852705be15b447888f3093a124468c85e70bbe01d42d28d6504e209ac3568cfaa1a304f416184a900fe1b8c66685e11a323e2c10985210a36169456c505fa0fe3dc410f868b019641ec04781f30ffe02044b790d1080618fc09e863b0afe06142fa89d113aa33246358cf719ea179c36186e30d961b5c3c1905f0e7a379c4318f76a1a307cc065821f0d1625bc2129098a19f0cac1218a051461432634390c1843e1a2c83d808f12c6431a81dc2cf207542de10f868b20f6023c31f4f71819641ec4b7808f043e1a2c7b8863ea163015400750a7857a3522851ce010791426e42588a082c3059c0b04f7d83d227bc51440cb843e1a2c04781f3083e103483d80cb1ec201f433a813d0c7e15fc7be87ff1f6f1b8c7db85e69efb087c345808f0c7e18ec0f990b90b2a15c43ad8705194e22d232cc2c91ef9032e83d821f0d16023c31d80cb05aa3d3a065c21f0d1641ec0f9840d20fe04f4435841f083203bc32c87ff0102032c858465981de21ac4b18658a0ff41ec33a50558592415283dc21f0e4d2a0e2938505091a12645818b8514da242c1ba823d150618ca820c35f06c20c741778beca01f3594536858716053f3646e879c9e2b387c2c9446f8a420c641f0421f843e11bc7cd468f926e182e48a90c888df11bc305868f114136a632685de8c1726043054d8599a63452383d0c108760adc78a460ba0f63614237821f011e07cc20c841f081a020409e860b0e0e1b7c0c289d113aa31f46648cf718aa33d458b89791b523f343a38cbd0ee6403c2f086510afe17d431e4fcd8a9e0aec2bb82811c9709244dd4da9827a02040c28c7d162e275467a8c5513a231ac4e98bdb0dbe1c6428880ef1f523e243b98fa71b521cfc218849306321a84109904d08da0ddc1ec47078c1625e42668707059a35b68628e568e0f04f4040818518fa) (ReplayFast.packedGroup 6 0x5416b848b0aee25c4673c98312fa312c464c8b91b5511fe0418081002a0b5c2458ce6869b020c040801505ae0d5c1a6835100c6122c23f82350dda125425088c919cf108c2be48c98106020416b91250106018c04082d7046a01bc03d88c90d021a343bc883b22522d445ad8dc7137e339c89590eb0a9e418c798907899cf1a3441d868105ae339c8759063222e3cc428c8e589193020c7ed86ec88ff020c00a8357069a0d4424588c90dda1254250808304361bb404082d700c6449423f90eb225a1a5c2118961055206a2896c07b00de020c376808105ae44b47edc96b1fb544b683186810d1a1dec42e883b113a2d446e38f311b4d11fe040808305ae4494037807b00c611fc4b58fdb0d021a3441d912916b626fc895d12b08162fe42bd512ba0c6052c42e83dca2530b5c4678ffe9fb7020c04082d7181a25dc394447f85ae1a5c211857b035211fc02a8fdaa24f1c6c5f15125882e15f2673c2d719ce3ffe2058e9e9193020c040801505ae0d5c1a8806f00f6018c2458237119207140e4857d0816108c20b91230d021a3442e883b01f622745a88dc707720ed4285857720c6312c7ff8e2499cf216c29c86810d1a052c41d8ce69193020c040801505ae122c46481eb02a6003c3ae82530562153c2be8787084644864b28728a03f1d7415848c98106020400a82d709160d5c1a6901f119210f48909123a23238d2890c2d70d2e1a0434691210a32312c23f8859087614fc0a5857d07c2105c635883b169e2272890c2d70aed407e0418081002a0b5c031848b046e0d5c24a911f203d339e44e8ce707c1407e16b857d0aee102c2118417189607447388fff90b61a04346814b107629dc673889c911303ec4678889077123260418081002a0b5c031848b046e0d5c4648437086a071c041808105ae01bc03d8fff0e521c9c37b878b0afa15dc34b86810816105c28c8837119e052c831851101f6407c5ad4fff8e7615f42bb8563081536466c887869193020c040801505ae018c24588c90e5607bc1408e35032e38c2464c2d70916074411b418b8d9616944648a74802b129c0c58015010602047ff911ca23f11746e0511d8dda446e34b8b0922331bdc3c54fff810625fc37687578e521d5a7fbcad516b13b464bf824e9b533594137424f8e5238ca0f7c24d049e07ba584c6970f19294639582808eaf25cc39dc75b0f0d00564c480148037040476840158036062c24c84a7091a0d44040806f00f6020c7ff9119002a08e42b5897513021cec20d86fd1fed1cee04780fb04e2283c52983b106e6418c207815910fe15741fc40158ad2005205dcbdb17ea09cc314858103810056041807b00de02041a8834d091a129c24c818b003644647ff808f06ae1cec28280fb2236418c1d88a4d14a229546358cf514222c641ec83db04e609c44ba80bb1926325400a8b090d3e1abc3b98da90ead446e0ac89750aba1d9c158473b8836021439d898108360214634897512261d9c88d473b811e1bec39d86f7195a25d488dc41b19a60ac445a81530312329c18783caa233327c4ba8d1aa22f21ac83183da9fff023c38687170e2a092c5dc8fff0501346e12587671a363ffe6c6810b1ffd418e1ba9062a22b22dc49a51138b4a194200dc08300f601bc2468499031602041ab801a8e5f1cbc41b8730a21f3d0466541ef801e07bc21d401b803625d44c08c1f8e6234aa1bdca67000e0dec07383b097c313840608be09393149c4acc14b0541201e39889368037262404787171aca018c245801b142e2ae45898807035a307c11b8c1d12ea26042b486c3053e0a6c5f8873d0e8e442c095891312b2373c02e8fda900f262404787171aca201c36885810ee62fc42b585df0e7a1d1c885826f0b462294507866708362b4c2fa80fb0c51006e04787171aca2f6c00d856b04dd006e5ed808f0e2e359400d856b04e1062e24c848d06ae0204037807b01060b644c489c905b2023c1658717057e35942b5801b04e2283c5ed8ad31626444467d808f0da21abc3b98bf10c521cf43a3910b114a17d40c5866a93930b6416582bf1312023c38b8d65100e1b442c0856b04de28345ed8cf51626177c3b98bf10b461cf43a3910b114a062c33648078e2e35942b58975130215a41378a09141e2f6c6648ad3162644445818b8514da1a8466889ab221e0a6c05f80bd0c5a2724403890aa2231d0c3628772a21f0a7c14d874301662f8a886ca111541442e3a48747184144263e4836106ba119402485bb10ba0cb2883c6a90d4144163468c0ca20720543008f5d07112f5e6108bd702761d1c15151018cfe21e287fc12d192543f63ad90fb9226314287cc75d055943de20f88a2a1eb2fe42028574a1e7244c45a50eb8a96102c162857a977b018c60e447992522c0c1f8ca3117790a96875875d08f20a9487582c90a960fc415983e912d6224a23cd0eb0592152c2bb847921e600243ae81f504463a42879d0eb07e243cc4b58762a1e743ac164854b0aee11e4152840507e243cc006825103ea3392879c479001e05940f582b109a61ca422b8ef0a1e31d7415950ef84961cdc25b8938a1db1cc413f50eb93060fc2874c919126d439e3568214a1cb1b2436a8b02a1c71214870c7db11cd437e25b8934a1bb0b243b082b0a1b71a6c3b08786a1b31d743c350d1909a20a444e4ad988e2))))) (q (q (q (ReplayFast.packedGroup 6 0x24cc0668e008c331b7c03f821503623e5c10981d703aa359407887171fd210dc25e87ff030e25b44e989d113aa31f483d8bf917b6371c63585c319ea2c5c09c831d20c6425c81e829596d613e46fc83ad0c3226f2012c02512da0a52456c06d1dcd1ac60d986b08f9b24cc3e3c45b0f471edc46045b5884632c2017c237046a032401790b0811306a40d380891b19055e5af8d8d0112055c0d443e38a3225645fc42958846228c2118ed3194e1e7c331868310fe052c4258025084632c436e85b507c6023c3d18b1d162e2c544fd8adf136e0a5432a8d4f0bf217dc38785810f2a26ac0db807914d223ac10a47a392f21dcc386871705a234ec4a789368cc7108c67045b5884616d21f1c3e305ae108c66d896d004916d63a3910b0d0622921f1c02512f200944b68423004a0f8c89d87470dc216d465887a30fce24cc49b88ab0e1a1dcc58b8b15136e257c6af88f50106317c79387c70cc51e8e2118025227632c42d386e108d21fa46cc87a28f8f06541e547a38e8e1e8a2dac423004a44ec3a386e1118a1f1c2da43e3804a1b84211913b0e8e0f8c46287c7118e16d63e687c10b6a11a43d1cce111462f2443f80830296355a2dac747126e1c343b98b1715be195c0a58bf910fe256a1f1c02512da0f8c211802522761d1c04786e10af2198c1688bc90e2e03ec3f3877316262c5c58a8bdb136e0a544af8d5f00f211a449988ab11ea081c25184971aca09b2234c91517a615d44a788a287c7108c012913b0e8e023c37087bd12da0f8c3b9870d0e2e24e47a282d108ae312c69d43e3804a108c89d87e9095625b43708b1d162a28fc4df895f11ea22ac49988a3004a12ac3f48423011e212c43f894f02960c7469d83dd06b60f8416883a30a660f8a1f9c90912650f8e07d87170dc21d1c3b98b1316222f6c7d38fa904e209cc11e81b11852359435081d50b6a233453a40258846023c8a58cb10e8e0fcc0128f2f0dbe0f8c3b98b1715be26dc6ba402588463cbc047842307e632c48a588ad0e8e453c3b98b1d143e27ec58b8bd907c60a5428c80250916132c4dd82131f2e3e2426a81d72286349a012cbd90a32108c8a58cb10e8e023c1f988ad08d21e8c8a78773162e0a541f18025136e2b7c58e8a1f162615f45f0814b1e020a8411d8d531826179c3d08ce11146065442583cb0caa0ba42fb861f133631025f0c5450a7e10ec59ac8b91a590096047842307e632c48a588ad0e8e1e8c8a78773162e26dc56f882f108229e459a8be107c60a5401290f71002212c2f385811cda3faa5f0c4231e5d1e8e2118cb1229e22b4047842307e6452c3a3877316262c5c58a8bf515be26dc3d183e31e5d1e8e2118cb12296023c8a28ea901b603dc07d80e51356324c79987a31e5d11a6456808f08460fcc8a5874719623cbc36f83e30ee62c4c58b8b1517ea2b7c4db829517c235d423480db01ee03944d58c93107a3ccc3d1c5830bc2179c2d287a3182629a45754f33811e1e542fb8627114616044258e6d07dd20f641e882b0f2911a6211914b19621d1c04783f3115a3cbc36f83e30ee62c5c56f89b7052a2f846ba8b1d143e27ec5898bf516222f6428c8ea91e6611a26bac5a71fc617940a587eb1fd511a604784231962452c6ba85a503b21784107821314ea0a7c2c281b104ba11a489c4f3397b61b7c2c081b31f4e24ac3584d75907a20ac4c84be18e8e1b7c3b98b1317ea2f6c58880fb10863e4c55e8ea90b4a07643e08a74915b108c1688e6f12ce0b443988f3287e71c3438a871705a23cca1f1cbd90a32108c658914b011e018c04184cb21ee0dbc425831707e60f8c38b8e3087c7052c03680790dbe1d1c3b98b1d162e2c5450f89bf15be0a8478082a307c6195c32a81fb03ae03042e885a70bee2f8464989ab0f2a2bac4568a6897b3108c6588bd90106108c144914b19621d1c36f808f0e2e1dcc5ec8b1d13f63e242ba848b1376084c10a84d503ae07646ba4bd98846405214acadf22890a261688d3a804b108c65886df22961d1c04787170ee62c5c58e80fb0512020c5ec858500490a268a58747084632c438b82890a32452436f877316262c5c5fa8adf05290a268a58747084632c438b82890ee6453e36f8f2e8513452c2118cb105123cbe16b84cd0af90a2658e8a1f13f62c4c5ed87470e2e03ec04186df1f123e5c1098f2f2286075c1448d27229b13e41384295a2961d1c2118cb10e2e14648a486df052a1dca8a4c2d7099a15ea14acb1d13f62c4c5ed87470e2e03ec04186df1f12084c236828b052a07641388fe31a7213e42d3882f108234225ecc74709162f647ffc5190ae92f668a48bd91ffd452e211913aa2931c5c07d848b1ffe2c4c5ed857d05ae124c24f834d228613e46934fff94be2b4c38b80fb22221dcc69c86df10823ffc769886b228f052c71d434d84e20d3413951458b52051c7f151439e5e05046495141825a03840bf513d8272061289cc419011e122c89c8715227a259c2be82d1058a0b5c6b287470dbe1dcc5898b1d17b6287c13781fd053a052c69e513f8a6229b289ec41922771a0c6705139883244de34b8ce0a26b106466d51338a7610cc549513186e60f0a897cc4b225b22e47f9512ba02e0a8a444c83b111144a63988280a22f153c2bb4fff85ae3ffa7edc9710a9d0d362218d64802b11fc1a680830102) (q (ReplayFast.packedGroup 6 0x25b417689d313a231f4266899b17ea31ac58b81bb037218bc3b99111105e210436181731d6710342a2c5750a7e15146ee843a907f097457583b10bdf291c1c44173827214e4835883e81b338fc345802500e6004423f8749052a023c07887171d66274463e8cc919ee2c5c3b986c312da13346388d05068a22dc2d08feb025217bc45188a1081a19ec09c85391c3221ac0b98ce30cae08e46f383730b4617d406c45ef8e92212c12c88751bce04ec70c8d7302e617d432b823906e6168c06cc0d919fe17ba7f5c419114615d41e1887509023d5e27385629d673d140bf813b1b3538fe4b3847e9b6716142f34d8b83ca062a345c47f12ce1a2a4a7c23b01e2354c575906f19251ee622c81d08d170a54264841f08fe1ee487b868b1d661bbc3ec8c71090a239a345c41f0f72338487b847f0e92009404780f10e2e1a6412c868b116e31f47ab8fea923715d46c58a970a7e10ea3dcc96d08fd1a2e71e888088ff0a54012808f01e211fc361868b083e1324670891b119a1b746d9867b129e30fc1b88cc5114635c43dc8e3d109617bc85f89d09237107c3618a8f1b662e4a466c41f21ee35c47fa887e8d1711fc3618295004a023c0788717119a13348a4914d1f261d1c09d8d891a0a31c44e989d111be2f6c6e38bf518a633dc25085711236379c3168651100a210c42087c90d15246e36184cd18e2237c68288ab011e1c5c2fa85f7123610ec71f8915116e329c8a7cd2b0dee22d271fc8430a2218bc13983b9125e1a8c71f8d8e923723740478ddd1176210c2888ca70f3a0edc48d8373104515c6625895308ba228c2b88c5ca29b00948a4808f01e202040c389d31b8e2f6c23f86d10d8a233414a87170d422c0c4f28b9d131a210c28882731b1e0ee2881c0c52205452614a88cd099a11fc3618a8ea28b16ec2c185e293e327c40f38c29228308f414d509d86e64272547c419114631c44a98574919b11fc012808f01e21b7436386d3119a338433d813b0306274c3508bdb2282009423f86dd119a338433d813b0e8e1b4c14a808f01e21c5c0c1897913a2275466485c311de23cc54784d5047a33941f18574951f2a3c8a2836100ce01cc4d5823b04e209b42248512a28b2a3c4f28d8f04e6111c2895141804a11fc36e88cd19c219ec09d86d30d8e0a5404780f10e2e060c4e989d517b6170c25088ef11e61bfc350913900ce42a41af831f1851233623f86d30d8e0a54012808f01e21c5c20c840d1e8a274c4ea8bdb0b8623bc466806700e61a8489cc9e5135608ec138826d0a160702466c4a10da61b1c76f90a914dd128611e914c88ff0a54012808f01e21c5c23f88cd2272107c20c840d1e8a274c4ea8c7d17b6371c5fa85c319ea2c5c3b991110e8e12843ff8b6b0b0232348a044a18102023c07884a0a27344e48a1cc21114545062c0808101e20d841af8d8f0636354c1365139919a00947eac08f0d323382466c025011e03c438b88cd19c219ec3a38fd50ee52336012808f01e21c5c7a28c7d162e12563b987471f2511fe14a8025011e03c438b88cd0ee61d0c3a39139083e10642068f4513a627545ed8dc717ea33d47c9808f01e211fc24a84a18942160431785e71086210441787eb0d17279c4c644a1811e03c458189cd173a2b144c688430a2220b4744868a892b03c4250849516d616042c286a1207a30a411e826ca273023c38b88cd21631dcc84bd10b114540f62218cfa919b009404780f1163a34944668f459c7a1032466cb1d1a4a009404780f11c7a23325c9c8a306e20c1465348cd89162e4a30cc0f100ea01a44cb8af513ba2b1430080ba852b18643a4829509160094170808f01e23d144668a0f18fa2ebc2be4f4589562f62466c6190e921d1c6ba910b0e860a54012808f01e21c5c87b849300fa127c7c988cd1c3a06cc3508b0318522e7411e898d09fa09c270ec26d051a083a6bac6df1f25186614a8025011e03c438b8619083e10345d78493093e04e44e88c7d19922c5c319877321ca29b230cc29509160094170857c852b0094170808f01e21c5c14a8d751e8a25b43a48e1d114629a469d857d19c218644258519137619ec11e853f027a44f453289d713a2275412e8cc918d63154780881b07c2085418e86d519553d166ba802505c2023c38b8f451c3a34ec2be8c4b17f2130489e86e11d293fae58b87729c3b35d4012808f01e21c5c20c840d175e04e44e989d113aa31f45ed8cc918aa2c5c31987730daa1b247f58273041a142c70e4feb8c6606c40ff82a31fd314cc5374f9398423b4a7a2c2951e671d1c8858ed38cf62282736c67b1a8135d601282e100fa317e20f8a6897b3107c2bc4a698afa15e44acc96d0995253e20f87471b350a56012808f052a233636f807f01e21c5c4fa89f918aa2f6c63e8b15228205fc3b9911102660a44609826c852b009436f807f042a06c47cb821303ae07546b281d905c2023c0788717052a186420c840d175e274c4e88bdb199209c47c98e1909f22634454cc29173d186669d857d1376150c29f913d1152386214ac025011e0a544bc8618852b009436f807f042a06c47cb821303ae07546b2808f01e21c5c20f8419081a2ebc3ff813920c6274c4e889d518fa41ec5ed8dc718d6170c67a8b17063a425c14a83608c330b8469d857d0c3225b46258bf908a6115c463c3c30796) (ReplayFast.packedGroup 6 0x1642636c2cd0ee61c3438a8c6d0d1d1c46218842f0a5a1c4478382a28e2314b41ba83d907be1f2c2178431011e1d1c5758f0716920a6c43684db105e0eda1f1c17301b20f8c1668bd91aea31ec01283e302e6036416691351c7a27542e189d118d633243888e190a3223bc6f24e1981b20b344bc87310d1d379614d8f0719a200fc8544d7598f600941f1817301b20b3489a8e3d13a231ac66487110a660a6c5ec81e108ce11c457588ef07b21bfc8114c7b811e00941f1817301b20b3489a8e3d13aa170c4e88cc913a62fd46e387110d86133475388cd0e2a210c73084fb0c5e31ec7c980810bb229bc29983190536119c1af4c7b804a0f8c0b980d9059a44d40478e3d13a6371c3618ea7108613ec26688cd1cc2274466487110e8e3fa415043e38e221b0c0b980d9004a023c3708d750e8e38f44e989d113aa371c6648cf70b860a8414e83e30a6614b410182050d4230a463d8419114635c480a884b10fa1e7c32b89950f8639fa63dc08f18f6132c4dd8e6118be245478688fe990b22dc6534c7b811e23346388c5f1cc229ba388c6c302e60364012808f1bca386463d8d750e8e38f44e889d5199233dc7a285c3054643dc451853309be01f420c8e6b0ca2379c3e483d710c641bc245849f18e230a462f8711190941be1af83590f4e0bac6844f45811e332467b82a310fa137c7354c85811e10645d7884313a6371c5fa8c8498f70364012808f059a39bc89a8f4513a6371c5fa8ea70e2a210c27d862d018631ea753c4cd059a317c2bb833f12053866361817301b21b8470c89791d4d386606c82cd0aee152462581c718b93796361817301b2074c6f286e1059a25e47538e18a0d7071c6254ea799ca38fe3988f409bcb009406c817309c60a340478de5099626ec266807d227a13540ea8d750dbe274c4e88e6b17ea33dc31686290ca2379c40287ab0f9226726f2c1d30d8637941668e199332071c72b4de58d86023c6ba820302fe31c454789d31b8e2fd462f8843190b13ec735862c98bf237c373c731221d138e047870d0e2a34aa0b9c96d0dce1d240128539011e138c0c189d119920a8c0e98e190472275467a8b9113a6371c0b980d9190a0b346f28c5f0e1a1c5406a8e3f126e0a0413f81e30d6e1af435f8909038a2524091886110ce02c44ac8ea70bc1317e3738749004a14e404784e30306274466482a303a6036464282cd1bca386463e8b1718d6274c6e381730ee61adc2be84191cda335c1ec8c5f06323ace4f681e69cdb03042708c7a990b0094271818313a2332470c8c7d162e31ac4e98dc702e614e43a480d91e0201f471f87730dbe25641ef84e10182321271fc0d9004a023c57586a1140e035462f84e10182090a62fcd7310c2219c4d28bd185de21041da40d588320352534c0c107611b9e4b680d912ce1cc43734959909621ac76946e7a1d226ea271c1730a721d2401286e713a231f46648c6b19ee2e4458b8e190546256420f853901b2138c87b884b07c20c5c1d0896713b71cc449c44e3883e14e43a480d9004a023c06a87730d861adc4b68a6921ee0b344258c710dbe23146cd89491bce138c73546e79c7a00920b9c749004a023c38781730daa1a2e3b989db16390a562708cbe82e7023c387869f0a721d2406c8025059a05cc14a818313a6274463e8bf5199231ac58b8e1905461dcc0e986a70d461b4c314862f099a030c4048de50afa3acc4cd82ed08310a5606c82cd011e1c3c29c8749004a132414a8e3c88ff19ec7d9417381b20b340b98c5e852b274463e8cc9162e0a8c3b981d30d861b44051823482e7023c38785390e92009418d818313a231f46358b1707c21dcc425886b0da23b4a06cc025011e1c5c078829508fe1d2434580d902e61b9c34f8e6d17a238fc29c8e1903060a8c11d89d313a231f45ed8bf518d62c5c3b986a70d4609cc314862f10123acc18d8cd707c20eac4358feb8832366a759cc93135627b45658feb03cd38fe736847f0e920a54012808f01e21c5c71f4e6d82e6009409c813b081a39b271fcc7f0ee61b0c4b68967099a3aca647c8b70c7114de0e08d310a6e27845df82a3054208ec64a81e319f52f46012808f01e2368450d45378a6e44fa5dfc13321fd1b9e0b9847f052a009404780f10e2e1b9c4b6817308fe0a5426686ef1a0a18e44b388b68dcf1d2409c85390306274463e8cc9162e0a8c3b986b712da272c3734639881a2efa0b9c0d90d1611fc3a48295004a023c0788717010205cc0c389d313a2275463e8bdb1b8e33242e18b1709421dcc88886d117a233ec28582eb088618e413883b906b21fdc11d882f14c620fa5e8c6d109421d24139826d0a1608ec5e886a1026630a429b8c8e82e71a2c012808101b211fc3a48295011e03c438b81731c7e2c74692817f0276220420c88a29feb1a7c2c08cc097a3324c5e84e3f8832023c38b87730dba259c2668be10ae905ce0408749027244f429c89d118fa33246358b170c6638643b9911104761b445c58aeb0636335c52383e110c20e1a06cc68b08fe1d2414a8025011e03c438b8001000601cc71f80d90b0a05cc20c896d099a15d428c8be1027244f44e989d118fa2fd46648c6b162e18a431782a30ee6444440486d115d633445638feb94ee21ac3004173811e03642c28e3f0d160094039847f0e920a540788717030e))) (q (q (ReplayFast.packedGroup 6 0x141407786ad1c2e169c53285e50bc61d3435189cb15fa1b9270bcbed134a349c11e84a1054209ac3a68e168d5b215444b8bed134a0edc1dc8d311a4e138417684a104d61ab40e04f0d85863b4e3b187869d7b169c7da4ea7847a403a6f2c7490e8e223a6c1c2b71f9d35d637e8709222922fe38a88430c5d086610c827a88ff1d6423f48198ec23792188c4191da6308412c896912de370a04dc3111b36106440c809a8623026c01583110e6222fa67fc4ff21952fee20f8e02917f19ec4508f9304b225b460b487395d629642c84565857210842b2481992ea3e4a2ccc1d70421012e0ea806b06360514025402b8136166433d82310056025433d815b013625d421182c5035117a67ca8e630489166663d8f92805700ac0058cff013619ec4508f9304b225b42cc8f6e8057026c04780fb0e2e004433d831111423e4c670884b11020964439896d12ea1e7c2cc88b7004a107c3dd8ed500560c4c4e989d118fa1b0c5ed8c6b162e1dcc4a387411c7604d40978c930c62304c50184f9048a09b2188c09b0613259c7c941cd9302009204dcd75001619ec0478ed31842220412c86610f3e166418883090a722fec6c1809b1cd217a409289630e5207322f4cd8317f60c2433d800b1da609642cc83111aea19842f4887905be10022f4ced304b20c3c2cc8d750f7619ec44088730cc21e7c00583110612308429c8bfb1b06026c73488bf086e0e7c40c83c28137023c0788139109600440058063013600ac01385e902fa27446358e3b0796106416f878a9b073b4c33d8d750cc2360c2f48e198e561e0a6c1ced30cf609642cc8c211cd23cac4b782d497f73b4c12c85990cf602547348d750cc230845fd896f05b907360e687b712710c2633d8ed304b216646ba866118420c2404a82c71cd22fee4b18878861319ec0058ed304b216641888309057a3caa23fc72b0f090c4667f86eb0be50c267698d750cc230842de867b17f60c244b48fea861319ec6ba85bd1da63084440866117f60c2418886e90c26109467043118cf635d42de8ed3184209643308bfb0a22002c0478125061201f439080f10b321994255896f0c260b2482a85e90dfa11fc15883111c4911fe2f9803b0d8606b4813827286133b4c12c8599001619ec047809b061239a423f81251b0511fe20a847f0f76115c45f4bfb801221e41648bfb12de1ba20e6c7bb007622f40e64e078e521e0a6f2c2c30f15372e805860084fb1cac125827c9b731d6433d8bb10f060b7c3954d8380761eec22e88be9aeb19ec4508d750cf635cc3748c21110209642cc85ed012a258c3ac88790e5225bc3ac800b00120b240b68dcb126d35d633d8ed3184209642cc85ed0056259c3dd896d116d09f615e827c9ae717c401685ea994b1c2449b4c8f8f6e381a63dc975004931b60e280091b1a0b2c6c14c6183ae07645338ca4969316042c1899093b704441e349a380de3bb2459c64f0caa010c2dc47a9847a2c0c5c2890e8f3339843d488b28da729b46fc8be701f20ee2363c0e117cd15c603980ed030d00962b88025027204ec345c8810c171034451457181aa03640b9c40d02e634f224ac40d1a7905ce4b68967191e276a06ac025011e05cc079841901aa12542b886df00fe44f463e8b17216115c624a8025011e05cc07980db08320f1c1e580d501c203b42b88d9b0e8e182c3b98b1d1a4a138c7ef460b88321b0c36a86c90dc235c4547830f13760e44007803d17c515c624a8025011e05cc07980db08320f1c1b980d50e9214e47f5886b12da228c3cc881d0f3a1f542b88b1d0ee61b0c63884cb00fa35ca2b8c9bf07bd138e03e913c892b0094047817301e6036406d8419078e0b3489a83e39a7615f423a8f5682e70364012808f02e6138c1f1870f092a1b442c08571010201fc1668bd88ae305fc4e989d518fa2fd467a8b170c5218bc2f085e70ee620243d087c30e8e2fb45648ab31e26180224ac08f09c60f8c3878173004a125436a8f330d151256047870f01b2009416691351c7a274c63e8bf5162e125438786c30d461b4c31788431d4d138e0b980d90e86138c30587730d861b2436382cd099a31c468288df0ae215da305cc7f00490f8e0b98025011e182c5a483e300fa01fc0328071083e338433d88a315d6324c2fc887d1b722b8a1f1cb490c160f8c0b98025011e05fc4e989d113aa31f46e38cc918d6315458b8cbd0ee61c5406a8aeb0d42272c5178b97131a268c614852d06ea0a8415183df07b2136c12081d50f960cac1d882ed1925268e2518215089206d422683b106ee268a5a4c60b07c605cc06c80250e7a1d1c8858aeb0d4243dc4f28ab1011e01f489e89d313a227546e38c6b18aa170c67a8711169230a42968c611f2631b42f285e71cca161410781d5192616ec3e48c0698db0d3c45183d906ea1062630c215042639940ea8cc11f252d26047843d093e312c10a8d15089a0d847c988a30ffe10647308c5e8e23124c75e460b87c605cc06c8025011e0b3489a8bd91c7a274c4e88c7d1b8e33246358b170e2231b4350860b185214cc5a4460b81b20b345ec9135011e10f47308c4b0c1631825a4c17309c6023c01280d907c60b3489a8e3d13a2332463e8b1718da2bac5a48a590e8e31ac4e98bf517b20c641f083d906ee0de47368e4310da0a6c314878f0f7e07842338c110dfe) (ReplayFast.packedGroup 6 0x23407480ef01ba1cf41f788210e7a122c13287a300fa124c24f8a8514ce29b45828be703aa035c4ea8afb063643a257dc9b30d7216a43a94a8589161cf43d1823d21d214b45428d2904c92a164e989d117b6332414d81d503b207f44d58afa87df03c407790230e7a1e8c07480dd07de135411e89bb150a2cbc0ea80d713a2332414d85190a5a432a597c73d0f462a1403e823d085e10c40478997000e288451682651a521ff44ea85c306be0d8417f878f065a14b403e8d290ffa27444ea8d791992170c67a8b5905360d7c1b081d905fe20c470f88cf1a5e178a57dc6a10e3e09ba542c42f0e7a023c16d8f0b20c233543a683bb0a5a34a43fe80811eae3b344e88383063633246358e9687df03c4811873d07de208616d86ed0d671c9c3c343ef81e2408c39e87a301d203741f789ab0d651e8e095813b20d219cc82b46b38e7a099403e8d2913aa315477386b30db21a821f7c07d01e2023c81180e901ba075406b89d518aa170c67a820d036606c41f787fd06be012482e85e3154e3c521f7c73d04cb1a1445e40d782663eda046d02301e203a4077826104ca023409983ef00ca075441080d707fe1e8c5fc85750916083466f89f88f4707540998a850536251c14e459f8f46167a542c06502663472352c6a50d462a122cfc59f1bd9035e04781d502660c6c06b853910b6405c14d40d786360754032813309c627444ea8d79199226bc62a85c316b20a74106820f087e0a6c36186b90e7a14b42998a6d0866326c6938afb1512288428980d70b5219cc83e40d78e7a023c3428b2f01ae233c3a94b2f811e1fec45ec7270e15208604680f101de408c13083ef03aa01940998265082206144e889d51992315414d820d0a323f721f7c3ef05b622f21f7c2db0266023c0338f0b1d26217418d913d13a2275463585c307c214642bb848b099a1fec1af40d79062209487f832313490236130902301e203a407780dd01b62bd45f38a45011a37b427e915107de0c2c16d8139165e29846bc8a1d22161cf406b8820965f14cc16d8459063222f62088ef687df03740748be701b603c40779023011a37b48a884fd15ea291413081d707de04e4299829b1436297c22c8319104310441e3445987b20f84407838687df036c077808d06170ffc1e3408d81b603c4077902301ba03a45f3915504ca09842cf808d22a1035e6948cd4811b023c04680d7061641841b981390a660eec67180810822330c68943bb811e2174785430b80fe075c18581390a66347c89e430b80fe0ffc1c583cb08760ba418087fd09260d84639820c81af122c06b807f03ae08344fc8c7d227a0ffc1c583cb08a610ea06bc4c919ca13343fe8081071644f47f28ede811b035c1b9808d08760e2c27381390a660c2c1e5841106320f645308a1d0536442c0eb873d05b63352185c53306e6023c17483bb0aea122c18584c9099a0c643fd83d9168e0d6a185c5330d0a023c0eb829b1436297c1ef884b10ba2ce2046c685011e10dc799882107fe0f2c174830b08b2114c0078fff117a023403e8493041a27e44f98a3b19920d8414d87fb025604ec1f78b2e811b023416d86eb046d22f60eb86eb03a6075c046823290431a141cf88211661035e1b9838d01ae0e4409c853308763ccc18c83d914c235e469486851661167e3998939126e13bc21d845b117a0f2c1ff8e010016035c31d863d0b3e1a128aac46122a21ccc3d19153927224dc6f68e010016035c31d863d0d0a1ed42cf4ded8e6624dc49c83c7079237b4208515189fa143c53647a3886a38341ff84390e663d541e587a31271453627a850114d945264c4808ea27f25f40474df387fa0cc46f9510b854211b414e50ff86be0d7422082fea1d32fe4865c3ff0ae942fe04790b192e23e6a811c0f1011e25c48115069827604e44475027808e195a811c0f1011e25f47cd500f916e23fa805c2a108da079a7f5c3ff17f23fba7f4ca271a4d3ed61fe8df29a5f1f440248d2e9903132c2088c809edf304c1074f578272061467189d110a233246358cd71d2d3cce2088cc29d2f2bd40038a4513d23a5c6b28ec383ce0a6a74bc43106323b0a70bcbf907fe34ea67dc8590ea2195a551c87f15452016357802119f51ab625384a50dd90d4609d850501de0d442528c591d190d46077850502760d440c1898913a631f46bc8dc7153e2d6457e856d0d5a20a474b8f1286a303bc282813b011e060c4e989d118fa2f6c6e38bf519922a7c2b684a706a23ccc15082a3047608f46148d2714da291c4f78f5703c61af46fc86d314ca0ec44208805071221a470b4f57811e060c63e8b1713aa33d44e98bdb0d42079c38e804704e6299435786a710961dcc2f08f4598122282799c08f0e8e1d443a6837b047a30a45cf86a113161c74421862f0d5e09ca1bdc271053609ac38e8cd1000233ea1a8c0ef0276060c4e88cc913a6371c039806706a235941bd82a1053627a4372c74d03cd1ab607785050276060c4bf898513a6274463e8d790dda2f6c6e38cc9153e2d643568e170ada1f9444e883b0e661b9400a807300ce1a146b287830e7a0a82372c13b12fe03bc0c18d7916b2274c5ed85051b8e1ab44e88cc91c2e1f9444e883b0e66261437689730dca1a147b14f139052213c44e4afd906a41a2372c13b030a275467a89d11992274c6e38bdb0ffa)) (q (ReplayFast.packedGroup 6 0x14e409c80af03061cf43a889d118d60f843e28a430fde1ff457cca7b15f5290e33c83e58e521c2a046c97112ca247c000885b0a7204e4046889d12e6209c41d883307ca060c4e989d117b6332463583df07c22e1405780c1180e1cf43a787510536290c238867917621c2c16a8af9177306cc8664b858a720f841ef8a63168e132c20884e109b23a8c14d82710e3a358a521c07f10b604e429c818313a231ac1f083df13aa33d466489d317b620cc4138971000a02bc060873d0e9e0a6c52186c30db207fc57589a515f21e1c3e882d50bc618841364af98e1a09b439b4a438d22179453d8aaf0b7502364b88965123e216c29c81390e66023403f889d227a338c4e8880b199231ac67b8a430ce637dc30186350066421a521c00110b614e409c875120863a5c057881b1eb102364b889650e66247c000885b0a7204e43748685179a1e0c39e89ff113a25cc16a808d1b1227446648c6b19ee35ec15083df1d2e075411d880b1eb127fe39986850dd21702401ca7b166e200a48fc96512e204e448f9017030627444b984cd05b633243768ddd1c7225c429c813903a60a8c39e89b1a2421e1a48fc96512e20b3c39b86ed17721e1a3e3c96b12ca1bb439b87868d57090c14d43e785aa3caa009c46508e20832000c97110b614e409c801313a627444ea8d7917b62fd46648c6b18aa33d45ac83df07c20f9c39e874f0ea21f1c14d84710d5622744b9896b12ca27fc07487c50006000448f87330ce63c2c385878300e2304c3fe86c304d6085419584d9087e26c248fc003123e271440a8e4093ff1f14000873705aa2ec473987870ffa01d433986c30656161476d8cc08d5711c467a880b12e625ac4b2889b0d5603b441d89ff0e6e0b545d8878700ea161482449ff800600044e289cd19a22914609838709b209aa4e2c1bb0e3a09b23e3c3e7051a14e409c885b0026274463583df09c21d443a7873d13aa33d462a89d317ea000c4b8897312d625943e389c501d60de44ff891f0c022b1456589cd140e1634121871d0c5d27fe00180010e663c2c33980710f0639cc3618f6f05a92716001890d00220f9448f87330ce6180c49c8f8d0e15247e315862d0b0a1c3433c870a921b20541c38f5d0c011f1e27080031136202c35580ed10760e1c5228a49139a2b24502858d0c02090c38e86288d571ccc78586730c0601c438587830c6a1b0c7df43e790b604e429c801313a231ac1f083df1af22d645c88cf71992274c5ed89d5000625c415182a108e213844b9896b12ca0f9c44e880b0f8e03a448f8949121a2e045c18b850866291c5638af903720e1c41d83ab074e17fc1398e970e461aa43558f0b04ee08044e2491f901611c435f87cf11b22da45218a7b106a0e1a3e3c2390006000439b824305aa24dc49c8a01121212dc4f589490d7e079a1f3c5390026274409c8cc9054225944b58973054625c444d885b13a231ac1f087c507be138423889d518aa2e44001800107ce204c4a486bf1e6a23645b48b7116de27fc53389ef145e090c0dc81e7065603a403e8f8906961a8c13b43e790b6274463583e10f8a0f7c2708b9113a6371c00083e70fde1fc4374832b099628b46388aed118a24344a443e789c2000c000885b134a29ec49f8a031a4e28b4522824306560e1c074850b1db1004e09c8183002644f2057c0b7018202bc0c143e5a02e1cc4113cca5044d0f2609d8cfa844f0f2406d901705060a043e38c69182e24dc49c83e5044e08a45ea43e585ca2eb47f7800b006a428a1e4d01701b60a0414187c7212a0b3c16a8c69126e24e45d6800b006a1dd41e48e0107ce0f944b990928f8f432c80b80db123e1f1c141491f923e432a3e3c7090f8d432e6529017212a1dd406d83c905020a0c49b8939130a0b341ff90cb1759454e5708656a1d326fc57147c78f8e24d248fc9390f6e247a7a5c8ed14c118f639c8939126e1c2414187050c7a00dc7a550cb801638027f7c3ff1c1a3fba84ad01701b6425486589710b3d432e80b897321294176384828097ab2f5448b879c97ab24645ea40cb8d0a032a7e9c5a90b4e3f4a811c57f0c79405e0789023011e02347ffc97f12e642427f2cf5308753d5e3ad8c509e671ba4342808f0c7617d47b18e9790b23a5a6fbc7331bed384e3998e129e2b14742918d269d2f1d446f34e938dae1b2c5814ded8e3e2c0a68fc1d50545347655b86529a271d342d28d5699bf132c6f9841106d20c0466ace0d2029320618288c2968f0f7c1f08387148a24fc1948af4950b292c350408d81e2408c06d80ef0b3e023454242658eb6099259cc965011d2cc66b1829a965f07547dc4afb945a0caa542c08f0b3e20844b28c80904325dc04747a385b63bda2cfc73322a6167a046c0f1011e25dc04646378e1a1e0a1e0c2ff077728ac3ca40d7957e2c0a046c0f1011e259481180e901de037407880db011a1d6c13287a3011e34a43fe808113aa35e42e18b5901ae122c26689bb06be0d8426a82e907820c6c18c83bb17ce324c693889d05e63d1a1e0c3ff07160f0206bd0e9011e1e8c6948d7916b227542e189d119ee332404087fd0c66035c1dd889d119e212c42b88510ce60fbc3cf87270c6d0fbe53c8a63144243fa1ddc831104a298c1af90ff0926127c7f440d7811e3c2c1dd8657119e16a42d38831104a3102046d02301e2) (ReplayFast.packedGroup 6 0xf8422c886110ce18043ca8d098b0621043154b37808a0cac0f386b70d210bee09c85390d560234039818513a23324635875110d635ec15083e105f611c459b4ca3827214e4355808d00e606144e88cc9085a328c3a8886b1af62cdc17d82a0994714e404683110272061463e8a9f1a42328c623841f0f45328e0468311085a2cdc33f87a3083e25bc4b484cf20b2370259bc073027206144e88cf718d6332429c875110d635ec32b83e1008e169c19585a51f551e8e33f8ce08f43107c3d146ab811a023c0398539027206144e889d518fa33246358c5519ea2a7c3d083110cfe18dc6018b37188e328c39e874f1a121aac536848f03ae084c4b486c30e6e1e0a355ca0515662c0c2c086d90bc2330400280470d5534264a1852e994714e415181d503ae07646028a3114da0dd429783d910ce0caa623c49b09fe15b2602cab316061b647fa4b858cfe2cde1678e7495ff0a6c27086aa94871f143e885e2929f138440a8dcb04851e86046808f00e604e40c289d119ee31ac66485390ea221ac6bd8de70cae0a8467183e10bf216a42d384e108e2433a17dc08f202e05fc4e88cf70cae16942d4823b1822169c6f385f713aa33d462a89d303ae304c52187a10bce1b644e1894f1ac62c0c17d8a6c8f432fd480b808f149e1e9c3d0894f0e3a3aa2527ca7b166e2002521c6e314663e2c68449fd97ce292231ecc090c6d0f963908272852b142c5334073827214e414a9017030627446648cf718d6274c5fa8311011a023c1f282a1054618cc11d8073044e21ac6f3865707be0f842fb80470d7a18f2039c2950272405c0c189d1199214e4046831113a62fd463583e5054208ec31982a319ee371c047807310d6379c32b83e10bee011c35e87d108e226742dc8841155e001c53382f9123f142c1dc4073852a04e480b818313a2332429c808d0622274c5fa8c6b07ca0a8411d86330546371c5ed89d51812023c48f86371142256453b825907be0f843cf8379008a0c7471d87951bf201cc61481b90a1609cc13b86211db1247e14a90170272060c63e8a9f011a0c44604853912de25a428286e90ada122c3b5d0591a090f96604873d0ea2089c3b5896f12d20f923b5c7510e9e302404785390c6e22844ac825907be0f843cf837706f20c745318bed15922c0c300871d0b1a18a21e8c31907a237e41d8463d8fa20e1c2dc8ab314910c460468c7a852b023463d808d011e14e409c8c09052a1d4443583110c6e18f437489690e6e40ec3b5818513a233246358cf705460f846f38657008e1af43e885f70b4626743cf8e1a8ed7023c0318c050be203cc2d1818313fa195a31ec08d18120c444b78637883e3382188c29510d61d4404685390c6e30241884637827244f467189d1015e33246358cf705420a8c40d83e10cae138418e86bd1f450c4603e872b20750a561f3896f1e560b3c04683e70dd236e2113c3111b3503f614d817b0419037e5308d79030502de3998938811b25ac000c00110b614e409c891f011a2d6c69289bf18f20f7c1f0831701be07540eb80b70306138c89e80e101e63ee403182010f1e1e4c5a384d509b224ec2b6841106dd02de48f80df03ae075442d81390a7202345ad89bf07c20f7c5a78cf71a4a00044b8818301b6405c05b873509c644f47dc807f0fa233ec3b540df90b604e429c808d16b626fc1ef8a1f1a4a247c000829b09c2030409c8183227a405c0328ca2811b247c000885b0a7204e44b2808d01be03f40c189d313a22fd46648c6b07be0f8411382950c7a0a6c151874f0c6d18f66b18a4f0e3a202c40a862c8c6f14e409c885b12e2259448f80fd0306274463583df09c20f8404680df044e0a5466487c513aa31544e98bf5000235ec151873d0c6e18f44058815148618ac316807f0bb2236612f820e8c7b24fc5f68b47158a2c0c41d86010e3a18b231bc8330fde1e9437486790c6e18ba14ac85b027214e40c189d118d60f843e283df1992274c5fa800112e218f414a874f11b2293c14d84e104862804501893f158e20cc3d286010c55293e3e281d503ae2f9c7dc89ff8fe22fb246cc80b102a18ac31686a9139a2bfc392463d800214e409c8751052b0a54150422792e2259409c80fd0306274467b8733044e236408e863d1e66384a46cc965044e25c4399808d10b604e429c891f01fa060c4e88c6b07c21f145c88cc901be00044b9859f182e24dc08d8b2d121200f45f38b7111b21d444ff86730c06416a46cc5970546252421681d911b1089e046885b027214e44b88965123e03f40c189d118d60f843e283df13aa315466480df00020de41138b850b2e0a8c216850b03aa226c5278fb8970b1ccc3e2873d0e9e1d444ff867300fe1fbc5bf878317da2bac3618be70366011410742278a7204e442d897112ca247c07e818313a231ac29787331992037c0008cbf0b2a25cc16a40fd92e2259429c813901b6405c39b80fd13a2332411380f312e60b5414082390542165639e87510ce61e22113c971202e1cdc11340fd92e2259480b873701be247c00084e3227a018c03f8ba900ca03f4079822681fb1cdc06d80fd0d0a18243c685f1188e17cc16a8595085235843ce40df92ca216c29c8139170a0f7c5308d790306038406f9094970b247c09c80c10a7202dc6d08a1b0536075c05b8385000a02344b2897110b6)))) (q (q (ReplayFast.packedGroup 6 0x31ac4e98dc7084a1e8c3a8886b1036379c32b8d8701be29dc6fc85f70b4a169c60881bf0fee2104586856b1db1186609c8539011a01cc0f0808106220bd4047818513a233dc6358cc9170a1d444358d7b1036195c6c382a101be29dc2d2824303ce27ac50042f58c3201cc0f08081011a023c09c818518fa2a7c4ea8cf513a231ac66489d317ea2f6c188853905ea2e1480b87a114922cdc433800519ae0c6c4d38459085e1364270837a966f2e1433f85390e9e0a8c31981e51745219e29c808f170a1e84524867f10ce269c59b823d174729b45d18401186712642b64ba38a0245447884b378536079c66889e9138a001a4d3c43106321162433c5390f42000c11d82a105361cf44d38b37139633445578a7719822184433858317d92cde2c0871d1fea179c3148aaf0fd61fdc2fd8a7a934f1b0c3c5878305b61c34138826d0a0233ca3d0cab30f42269c6d08b0304761c747fa86a704d9269e3a782a1054608ec35b86bd134d1e860028da10e9e3bfa17ac61900e60784040808d011e04e40c289d519ea31544e88c6b199214e43d0874f166e0bd45028c051606335c0ea86d915fe26860d9820e85eb2cdc3d0874f0e7a023403981e101020c4430c867f011e04e40c289d519ea170c4e88c6b1992274c5fa85391342338c1f0831b063a304417a880b102a189c315870d01da1e0c6978b8b8d86178217aca4917da0e1c48687f705ea13842f38361040a0a6a59bc7a10e9e186403981e1010202340478139030a275467a85c313a231ac29c8005180a268467183e1180e0e1418e8bed0fee0bcc53b8a6c85e7127c17983609343250c3d0c61900e60784040808d011e04e40c289d519ea170c4e88cc90a720a8415181d703aa07643d0886110ce2b1c4868241180a29b45f6849f05e62682563c1d903aa33d404080ed0b0a30145f687f705ea30cc13b490d97ce26ac5f68ab50fee45123d0c539027201cc0f08081011a023c0c289d1199218644ea8cf513a62fd467180df05421aac27082a303b207546028c1114920e1c405862b202e03b465f46ab89c2243230cc07303c20204046808f027206144e88cf718d633244ea85390ea221ac6bd881b1bce195c1508ce301be29dc2fb85a509c230441c38a4513d627342198af503ce06dc17880ed04ed14de435808101e606045358a6513a627444ea8d250bf217dc2d485a50b4e371c5fa8c6b19ee30446c38a771bf206fc3fb88411db2348c540850d8e1a22ac4968938837f38ec6a7879504ee06fc61441e1811a31ec286807303c201fc04685370ea22e1229bc08d00e6078403f86190a1a2e14039806900ea02340478539027221ac06f8be70a6e292450d8c7d15be297c0c18de707be03cc2fb84d9070d037e09c80af01c2037c1ef46198a1a01cc0f0807f011a14e409c8b850ea221ac30c818313a2332463582a10a6e03041ef461990d61d44286807303c201a403f8075011a023c29c813901c203cc29b8a1b199231f456f8a5f15323ad432b83e10ada169c2328fb88a6f01cc03480751926280c4f6886b0ea201fc29c81391af60a84121843109c2079c1ef85a522a62982286c07303c201a403f8075011a14e409c90170622060c4e989d117b62fd46648c6b19ee1e8415082a304762f9c51885370d56143229bc86b0cae0f842d384710655143604680730622078403f850d0eb237da286c08d062219fc03981e100d201d409c808f202e060c4e88cc90a7201fc4e98bdb17ea31f454f87a1054208ec64989e10546371c13986190d3e079429b8d8f069a15b4690850d1e21186680b808d011e01cc09c818313a62f6c13989d1199214e4150823b17ea01a403f80751716354c0de862f0c52202430c47a1811e1cf43a787511bee1aac138823b1aa626ac317862915963582355c7a10a0a34820f0c08d011e01cc29c81390d56405c188818513a627444ea8bdb199231ac67a81e1086210bc11e863305361d3c3a88ac706f613d43d04ac78cfe08f404781d5180a0a345758ab1158e33040ff826b09ea18da563c5831822301c17dc86120d90a3638e81b304d9078609c85390d5602340478073030a274466489d519ea31ac4e98bf517b60c4480b8ca305f60784563874f051a0a6c0ea81d7180a29b2146c74f0e7a19fc62a808f0a7208ec1468da114da2cdc5d185831aa60c944d983e10b5e21845f64ba3811e36e43174b378e1a097c5d1820e958f0a84151823b03ae07646d08a6c83c30234355831105f619fc65181390a72023c039818513a2332463e8a9f13aa33d463589d317ea2f6c80b8b37158e0a84151823b08ce07940f084711b4230441f083d914922184433838717da2104317870d04c615b47844ac7811e33d459b85390e7a1d3c6fb8ac7051a11c4138826d07b220143178629075603144864ac7811e33d459b8539053608ec709862d0c5e16046a98aeb064a2b1c1f088610c01384e047823b1b4229246dc8d53100a0c9413983d9075611626dcc08f0c5220246dc4df78cfe023c38687211e221e0c4b786ec9b7319fc04785f50c02186c5628db9064a0f844d9884b1fad36e657a901b04e609dc1d68d209b432b24581871d0b0218bc3148d619012180259bc53914da30a46938ac913de28bc5238b370e9e2c0c38e85810c5e18a44048601000a08ec7614b378a720a84151823b166e) (q (ReplayFast.packedGroup 6 0xd82798d0631e613d6648a854312b53cd62658d049e671d8c6c24f11883e15ea787c0f103053c2674c81829dff0acc15881ed04aa10ea77bc237046a07247e44edb804a269a761d08f053937de64985fd134932fe099806502fd08b618083051c1a08b250ac73d1429246e26590f4844b0ed41db844705f907860f082db004a260c112466f84e20c1e5fe83b884af396c300858f205508b6443832e84530e245258794844b078416d802512fa08a40398405044a07842648a970aea383445c890121c23fb45bb4229844a078416d8025099219bc48d891321ea38f44e98c7d1b8e2c5c11688b9126a1c3437b8d050d8608a43778773060e37dc3a38882845b244c2648c4b19a232fc04b822d18e2341446e88df116e10ec3ce82571b6f20742784cd19226453a65fc913197e24dc62886fd0e5a237c41d843b09e20dcc1b682e9076932fe48986f7126d246e0f08cf305b519be33781e105b6009465f897d195919be0f082db004a1324625866f13a231ac87a8139123632fe4be8912923732fc37b891a997f0c5c62888b511be212c21d83dd06e613c437e891b92fa24da337ce3d1b12223c3b28cd0844b132420882250cde04e471e89d118d6246c76583170822132418085750a3244c41ec4a8b80120034090491b882213246db8eca8cdf132487a422580e6078420884c90aea383448d82248a1b10142a24225880a13241808e9d06e21e74112830683c3132454581e1197e14340128e3d18fa2c5c3378ec31db325f46974ec38e7a00940f084c90d861dcc4be870d0e02384e2bb833f126919be0f084c90cde1bbc6798e129d6b237c6284e13804a37dc2bb8953189622e44804df792261b0c5ef88dd11ee24d438686f90e5a1dcc34e87471e1d36e64898bdf1b1723dc4994d6180ba07da337c4c919e634ba02ec05d00aa19ba697cddd1cad33ce4be802499a3424c45a450d9516078465f8f2709921bb471e89d317b633443c3870d0e520a1c286872a99a32a2c0f0875a997f2a2c0f08bd9151607845d1897719471ca46954c998e521cea63dc6790f152e8e4c18024966f212c1fb4ac78ff22acc5f385850bc63d3436585ba9517101477b4a8181460dc24f5c4050af51e163398784929f1d643c34865906e34aa42fce0d0aed1866395873a8a1b06b4288827281bf19fc06f43f389421c342e040af81e604ec057818313a62fd41f940af98f61d4409d80f300e602bc20689a7010206044e989d11a4a371c5fa8cf703ce253c2868bed134a186473088431a4e3aa438d87211606362c742461981e602bc0398c7b134e04ec04081811a4a274c6e38bf503ce274467b850d17da253c20687510c320bb45f385f91b32379a30cc0f3027602040c08d2513a6371c5fa81e7081a366449f8a45134a2a2c5f680f3027602040c089d119ee274c6e389d51a9e379c2fc838917ce0ec413b844903761452286c75110be17dc6f341e78fee160c1778841150218bc28683b8815f31ec09d80f3030625a44e98bf503ce04ec079818313a233246be89d31b8e31ec4b4852b0ea201cc60486190f220bbc4208bd1077202bc27f850507121cdc522903b03ae10ca30cc13b01e6060c4e88cc91afa33dc4e98bf50ea2253c30c884b1bce195c2fb86bd13390fce63d8751027603cc0398865020e269c2958619030625bc4b4887513a21ba480788b7172223141f98948820f020408349a7881a269a4a7cc7b027603cc0398067030227444a780f30276019c0c089d119ee33243a886191afa212c813494f881a253c4d3cc0919c1253e2068cf70ea216a47f14867863e26ba30ccc7b12d23d140f3c13b0ea214ac079818313a233241508d7b18fa2a7c4ea8c550102079c2b684ff0a0a1cdc30c81d703b210cc6148a0104861a842fc85810db2439c3144619810204ec3a8852b01e6060c4e88cc9054208e44ea82cf04fe0a040d681c5024602c413b8c91193109de176858504ed079e0e9813b01e6060c4e88cc9054233dc2458499091a12943568351086629b41678a0113de38dc11a80a9007a079c2d282430bf2194229bcc330ada123453642fb98f601cc17ac881037f19fc45040df881a2292039c139011a01cc0f08081030a0c444e88c6b05ea06fc33f82fb01be426c53b42fb8cfe426c29740df811a01cc0f08081062206fc33f81390a720bd406f83772136338a06fc08d00e607840408311037e19fc06f808f027214e417a80f3030a275467a8c5513a231ac66489d317ea2f6c29b873d0e9e186468482fb0c5618a4421870d1e221e0c3c486c305aa3e243d08a6c8c3314dc3a7873d011a01cc0f08081062206fc33f80df011e04e429c82f501e606144ea8cf50b86274463589d30bea186417d88670fd622844258ce306f240ac300486790ce2c3217dc5850b0238ec58182fa90cf178c2f385a30d86199c3c5884b05b60f8471d820b068e266a30cc08f0f3e1fdc2c182591fae178a29bc08d062206fc33f909b0a7204e403981e101020234047818513a2332415182a1037e0bd407989d519ea31ac4e98bf517b6338c1f0837906360c746fc85371a1238ec5f68ac70f42186229bcbf517b6253c30087a1158a29b45f68af50b0606e44cd41bf811a023c09c853900e6078417a87510a6d037e046808f027214e403981e101020c4417a80f3030a27542e189d119ee) (ReplayFast.packedGroup 6 0x28746fa5153899e350a8a7cf871b0604040078111099e23a420982bf03d630743dc8370a147262416c4d839f0e133c4748413214606840a98d830dda08d402a836f0907120c0fb4f87899e23a42098f86a147428c16c514584e609c40618c12a2470b742be4d5b9066356a538c5810db206cc53851218d020b74874c7291ce543864b88fcd8eca262469688b9116e312c5d94fbd8a660c647de84729767220c68a8bb31f993f962c185811fc92ff67318bfd0941417648a8c509deb23dc77a4d519aa2189a7a4c7312155012e0a2804b06363d2282bc06b028a075418d89ae9c6b142c599c1b104e5247e70f85908e5b0bac48f44738a66124c0eb831908e519de7ac89bb1205043e5998e3520ba19dc396810f02a2415a867c6d9036608527cec75f20ad2cce33b8b331f393bbe3af8eee88fb11f42428d14a19b057420381a8a197418c7dc83d8a18707541094b338cee1cb40878151166526a63f789a88fbb1f741b550ad89960dba851cd83057d197e20e865ea11f023c5d2863e9ddf1ccc3c4401d803a3bba021c04900860f827e5c3e107be0c747e55087865a40ce4d6879487830d7c1b0831d089a007c1e04fafa0661d4a334c8b71105014e02680530cd11cb63968faf210e220c047897f130a42ba843c72d0eb2421a7d7c7590cee3eba843c677011e25cc7d7c2dd1f5d1cb639686030cee37c484388828e5b023c4be872ca10f023c31a87b512fa42b2836c8ed16b141763018677011e18ec396897d0e4d416e1a1847d09060ad282cc21313f62d6a824c7f10fca264273fc7e51cfd3cc607a850b1e6131de0ea8c76a0870bb407a83071f5140ee14f902b84ba08427f2cb031e8d3bf66b28efc9f7b297c1ed4efd84de0ebc1364e358eca37c64b8808e9b931cf43a3888317bd26a63f18bec8f2f133c4d4823518e2121c47387972185360e4c485629623417449b4ab78bbe2adc32b4563899a0b5c5888563122615dc5fbccad1895158e797842312e2158a5bdc90312ab2534499456396223cbc20584cd05ae1bb46c1819d032e08d46e484870e5207dc3c3857712aa158c21b8bf716f5372626686ed18e1360e37687291c692c46797842312fa2c4262dc81506ee17fa588cb1118b61bb479784cd05ae1cac3c6819d032e30d46388b7b090e07da62dc6ed1622133416b8c711c72121c5fbc2d71c722fdc0e8800903ed2fde16b8c5c96233cbc21182d7162206744be86ed22452c4626682d717ee1bb45884bf79e5e25f42114b11846e2a0e22e8d04943b016c1b748898bea180c0a586548d6f313c0808df08d4f1b3458145b187723a2c3174537838e334c6c143d1920e3f921a8c35308823ef2145c60115923d1a103c021089a1ec47de41bb8812228a06cc74701f61c5c0dd85270a5a036441d85b1040e09cc5078bdb15a62c4c31786a30ee5081e35386af17ed06ee0a5874701f61c5c779823d03761adc1518a1719922f6c58882730d4e1dca0ddc71701f61d1c0a58ef3047a06ec29b8efd0e2e03ec1a88273037628743a3814b1de608ec11e828b063637e418e8889004a316c42083b914aa371c6bc8b191536081c3b9435183760a2c18e8a1d1112009438b80fb0e8e052c779823d1412283c67b8a53204e35ac4208c5a83770a2c18d831d143a222438b80fb0e8e052c779823b047a1a7c0dd82731412283c5ed8cf714a62c4c8138d6b07a21dcc42086570da22672145ca1d1112009438b80fb0e8e052c779823d20560a2c0dd82731412283c5ed8c6b14a62a6c1f08c3310d2349c6b58841134906ee01287470e2e06f435386af03760d443b98d65163a2c5c023803f137e26dc2f0881b1792426a50ec889004a1c5c07d874702963bcc11e83191fc640ac54d8a9915422f6c6648b1904e60a8c3b986a70515222638b80fb0e8e052c779823b047a20ec42e888906320f8452d8a6117b62fd450e82730c5e0a8c35785369113217441d814b01f62a0c6648c6b19ee0a8c40d83e1204e195c6fc831d0d7a22243fe87f1133916c60a5874701f61c5c299852701b220ec42e8a8319ee195432b903b0d6a16c43b98dc91ad540ee3508c2905d622243f887e513292a0e5268b4f1ad61f9446746b782961d1c07d87170546285c50d8cc917b6371c63e8adf16aa297c54c8b1104e6409c3b982071076217446783b906960f82103c0fb1b4a052c3a3802512ea15b44c38c331fc626042528a83203a1b140088207179222dc2d08f728517052c3a380fb0e2e0a2c29b83e110d621a442e802518b60bbc42083b914aa371c58c8a9b13021dcc2b686b71505316e4d2879515d6079435b8c290ee6316c619453781f61c5c52d8a6118d62f6c6e38b19153209cc3b986b703fe1a8458189e50a6e363c06c883b077140ae1bc902721d20f62813c5f710c6195280dc9130ece2f7a7fcc42111453fbe2c08ebc9fcf1b147f34fed8a4215b423283e09fc71234290856c9faf04ac0a582b5056207d415f4fbf8fd61e526dfc27304e209146328a01037a273264ec2e9074e36fc3dd42078916341437782071ca632721beca7906fa326a539c74d14e53eae11e8a6e9f47398c1bc8b7f1a4d345e03f8e531a2e179202fc5c700a6017c1b6439d873a0fda7c6c7fd1ff13dbe42e85a50e7e195a7aec52d14d931ce1758c7298eb0c642498c750e2131ce24f8f8918e6))) (q (q (ReplayFast.packedGroup 6 0x1fc5e5817f03662d0259bc317166d3bde3ac8eef8cf21e0a768c70904fd0ebe31483af0c4d00fe1088215007e07a21d2c3a5074e18ba54ac3750a360f7a259c8b71a0906d60478c21194e1e7c43b887f1096108c20c8025083e3b445ed8dc717ea3bbc4e889d518fa31ac62a85c3162e3bdc0da854f05821a3c6fe857719ca12cc48a8a94993b1bf42784a958dee1fa64728c5089af0c743f4835e836b308443f808f004a329c42589cf00fa2fd46e3813d01e61e7c78c8f5b036a0dd467183dd09ae137c18d831d07621e5417689ab0bf226f20dac07d0f3e06d41f083dd1e1e127c64e41b586360c7418c8aa917da1e5424f89ef152a07a429d820d036a38ea7adc82f0bee18b2787c3e107ba32742499132993b01f4079835906be0e8c64e83a7116e42dc3f4846d1ad53bde635813d01e6153c421871509f63984317862d0bee17e455483e11dee01f478782bb1e32279435086d50d5e3ce610a8f2f891615da4f2c9e518523994249846d04193c6639f86c90ee53c3e28882711f4e3194122849308da280410986c913993bde2a789791bf93bbe04780f31b493b4604780f313a636924d7c5a900de26ba752c8b71e9138566a7874d1605381620d8cb09beb10647524de18a3214a43b48c5f184234526dac8b71b6a403a6e4c72b1e19367e63e8f0e903319fc40c4d9d8e6e43626c8c72b21b136261b48371090a367241fc4cf082a016c0478ce1114635c4610830506d220fc6cf86990dd935a61c583c29a370af47e74a8183d2084a41fc4cf150104a60bd883e824b09b40d98271089229ba005c125001604a250ec1411439079e56b81e693af405c4eb4d0389fe340a12bc13b04ad2f5e45c909296bf42342664a71859e09ea3abc4390ead294620188a290cb142c79c472f8e5e219213bc07b04ed271616d8618919b132c46649598e5236421dfcbd700490ef61de83be92a71a1485a48bb884244da3e3c71d14e11ee63fc8f8c8e931d246e446b790b625622cac7490b291aae07b89c48a6b25c43e3418b8e96062a0f9c53503e519c63988d1a8c7b1ccc882460fa02e36222b0c4191d7515463398eee886b0b5430c43518f4e0d421cbc989200100be4cf802e82af19f40ab4395a12a023a1c8c551072d0c3e3468fb0849b1a047b8422f881a3c62115c3ff1eb508863398670829f101c0a742198cfa2d7a0d0c979045d066e06086aa8203009431e409192fa0c2201ac0350f7102162c187f70bcd016e0cd841b226e066c20d805b0c1e158a02dc1a10336106c1158c4f0202024402d82bf010a054c75d86970432093418781ed04420f1c1c88395087631c468288bb0f3a25d446e430f84a635a2126cebb049a0f1c1c8843b09023854480424d886e10d42b08d71114622ec4a989008433066c20d86b70341066e0cd81a1061e06744c48f2e83370684187819b033a08ac62781010dda093410c8a51078e0e44483843b03da38e2528c30f034208ac0cd819d12fe15f2126c30f0342066c1158c4f020202442b1824d12e625fc3768c710dda237c3948c5d18d20742126c24d14a130d639e878684330b2c62781010122054c123821921f10c3e18790a31869360e41b8726993f1d8c3c54c998d860f42636c6ed0f1530d6636830e84570684266822b186a106c0ce8c6d93123b4261ac1a1189e12ec1c88101078d1d5e5928de107f106860d084bb099a1d5c20d8c3512ea260448a9013126530d63ab86ed05b2446a3abc1a1099a25fc3ab4a1d81ca17e43298fef0c511d5e0d08a1d05b21bb43ab84cc943b06844c484cc9363435c62841ef849244a20d0c1a10ac607bc4c489b0872731c446e879d122631c41e883931c121be437e882312a613c24edc76517bd26c60f781a10ac6106c307c9751302120e6e18d70879b106c89d436390fe21ec47343398a4e052c15141ef85b207bc88e42a98eb61e2a0f7c1a10ac625cc0d0856312fe0b643768c9883430afc0d086ed186a07ac00d81ef08361a5c0d541ef834207bc37682bf0eba26c20f7c1a10dda0afc3b191250f0e1e2c394897f0d2d06860f782bf0552054c0d083cd1be906861548153057e0ce41b18c1d03d6003c08081a112e2106a1b1c45d1a5a259c19cc2a902a60afc1b183391ded0d8e1548153057e0d8c60e83cd83d6003c19cc101067206821b1c76704360acc15687090dfa11742a7898112690c3e20b8f2e85530434154841b1d7625d41e5830f1ae10aa608682bf06c606844c4857b1c4a0aa40e48c1c86c7262420b433584e609bc05a824483df31b4088833505961bb461a8a51046e071c0f74335866a0ce620b898908350cd61658111034231b40a98563066a015411a86ed193e26244ba898120110cd663682cb0222068400780d113b5016e20988e9099e0dbc1b8830300b6044416581a100ae3814007405b882623a42678a1d226e0dc4180830300b60afc0a981a11bea04047e4405b91d2133c2098a1d06de0dc418183011f0e3ecc6c18747011e1c5c2b1830503a2016c60e8233032a1b0c3b98b1d143e0d8c19a833908761e741c983c686c71d1c1828303001e120c18283631ff221d43ec83cd13920e5481f44838c1e1e743ec8ff880b7016c2414fb3831a015c2418df49f0f28742098ce09b07104c3418fb2943b453c2b190a31b0604447c38101001e133c474841322a6) (ReplayFast.packedGroup 6 0x27542e189d118d604ec1dc82ed105a3a2455490211506146471d88691ad61e5423389af1355360e3ff86ed08692a0e7979020928310347944917819a072409d8081202e05fc4e989d51af22f6c6e38cf516b2019c8308bf90b0e0d1428883b9076e0bb417783730faa21fc20683f9206205ba3eac511068a1ff4789889d10aa29e449f8aa7148a1f5425080e307111f56390871f1d7a164c2f1458780ce41845fc80cd0276020480b817f1af22d644ea8cf50b86274c5ed82db19b610343fe8f13122e1b0c37690fd16d6268c2f290a911261f542d283f1109623944028b03113a118435485871df9245e03382db19b610343ad878b0f0e1a6c399406780ce34ac03382db122e25dc376873a922f033409d8081202e05fc4e98bf51b8e2f6c69289d1011e44d439081e7068a14442508f5b1cc218bc7448273155216142c08c951892078c4d74067819a04ec040901702fe275467a89d317ea0b6c38680670d861bb46af87ff0e4e1ca44d189771d520d1489a40678e521c34066813b0102405c0bf89d317ea2f6c16d8917150614cc4a0808f226a0d14288862f0b02019a4a0c97712812a0e066813b0102405c0bf89d11992274c5fa8dc717b60b6c6c182a104da2a0c3a684cd12ee31226c1c0cd0276020480b817f13aa170c16d823d0476360c24584cd0ffe25dc33a91349b070b6c2bb4c49811e44d41a28e611891245e38680cd0276020480b817f1af22d644e98bdb05b6150c2a48ce5122e44d42888273035a317248bc7fd1b06233a0e4c08105b603343af8f0b01be04e489e89d313a235e45ed8bf519922d6448b85190a86312c67289eb0f0e1e2c386867f0ffa34dc4bb8837113a10d414390170392356c541862f001e3d1c11d8585007a2f9a69bc2db0ebe27ac7484a83853609b40e9904493d727ac6514a0b8e5224da4f5cf0b0102033406f913d13aa33d437686c316d616042e187ff1dbe274c5ed82db12ee2e1489a87210a220d1403349178ebe27ac3768a0b12ee19fc61089171169282e16d87290d1d27ae04080cd01be44f46bc8b5913aa170c4e98bf517b63c2c3af82db0f0e1e2c386867f0ffa25044bb8cdb0e6e109c80b85771ab6122c672835f06c2135448a8839113a209c1e08aa9088e09ca4a0c2db1a6d037e3af82db17f2223c61580df127a1bec3c3493d8dda25dc44949178df63d823c2c5a715cd1d5e13684fd0489158638687210f090b062a589ea854f01d401185e68317008c07583b8819b1d5c0c589410199086e3ae8e590496086c75b40cd9416023c0c581a103161d5c2a789170eae38940668ce515060b040668ce50eae153c5ba841f0ac2282c2a585190316266411b8d05054e018c455893d12ce3ada49ec08f01e60d142888721030e274c4e88dc717ea314c63583b90c5e24bc01182ef12ce24f471d813d103137f637690d89417282c3ab4c49900a18ba505c18b189225064b2854e922f259c37648e38d7240d243cc8e906e200d460e4843991217a205fc0bf12811a1e3a2813d1b4a1a1c4e8418b819a3394160818b0aed1f7e3b38c508b8b1c2438082ae831738940c585c50df632b44b6854e8b8b062c2a7896d067b31a471241c78496071c8764027804e048a0f9c13d0301062e0f9818b0a9e1d5a0f9c33d019a3394891418b819a339419e90eb05821d7443c86810d2e21743468693083a105c0c78197033a1ff441d8757119e1464712872916a22d6c5a78b53087a43143c38dc717ea26fc07d86ed1cc6206c2e281d3031607cc69c8a6d0e3a2c0a2e2cc1d055a1174778433d8eba0b040668ce50aee0cf4688841f0b8a0b0474845c59b961bb219ec0cd19ca0b0488b85c5019a339416085771c4a152c19e8eb50fbe117439489388fbf266460e91011bfa1baa2e2c2c10eae0cf4156872919490cf67128ebb0a96151c16081eb0e520cf43c387890dda1bac4718eb52202227c2e2893712721f7c48b8f428eaf0334672908084470e2c3ab40cd819a1d745058255019a1d74066854105820abc42182229bfb336402642238aee088c3c348438a820b0415780cd0e521c9c42181a11bf9210e0668541058234ec0c7857704461e2a066c0cd108631262118eba9417150416090bc9087150442140cd819a1504421808e8cc325f415240cd8a820b04066857712f213320e2c2ed10e50336160854104aa3dc433090ed038a44a409180cd21a919862a088430a8237f44b685410cc23aec48a81b5210919862a082c10cc2132478846619ee20d14288871701e609542a084d5058225e4266857b081a3a2433089d317b6371c5fa827304e239841dc862f05da1abc0e08c49048919860c381831b4a0204095867b14160ac433088a09ee315041608f711a752f8e2fc8be29f0f298c57a83dd148a0e1a7b8c5410832210e4c18dfc9073212c42d88b4868b210c41c808e8237046c1a248cb811e0f1c46583c29edb1c3438c89369e1f109c152404d809a05c275ac75d1d6a25ac3764eb585b63a424fec9fd0711372e4b5854e95ab18b46e585e88c271d743094aad8ff63db22b8c2bb0aed095e3b9873d13063ad2033c0ef094209cc03389d31b8e0ee439682ed2039019e07180ef04e6128472981830ae20204033901d227237e43968aad0b6229542c88ad50f1e1e4412b862c977312845dc82729d3f0b6c74f4b418276)) (q (ReplayFast.packedGroup 6 0x21740a584ab0dc642a476f84d7155a02140d18f4c82ef015c34b885d0d261a340a582d100ce132441d852f01061ff44678b5301be33d473786e3010a05da297c69709d33d9c4b584cc897b019c7518d3b17a612f42748ee8899b132c89144c982220b447518d3b0e563bea02bc2d100ae105c08881aa80af0b4406680570cc61cac3c4896b0eb50e4e1778aa88347160471d8e151eb905de03384ab16b628fc4df836105da34ec28c8e3a819b042c0bb81a280af015c16880cd0846078419dc6e91ce107860f082898e5630320f0c7fd00ce037c4678965174a24dc49c8bad1da1037e29c87fd010621740a58b5b16a6287c51f89bf19ea14bc53b881b07c20f7c2c38377161a127c554906314da162450285e7040a2bfa066d12305a20a2403389bb098213a43958e5080af0b4420e81a90356363402b90ad083a3d9c4b5841d19c1019e066806703c2037c066806712ee158a10ec21d07110bee3a68d4485af012419542cd818a0e1a10eca4b170d037e06f80cd00ce158c4b580cd00ce078601281c9884644da06fc91300ce0b5c66d84231416033403389830ac5019e0668067004a0b3480b81e10392087426480df12e22fe417d86c30dde0204489818718fa2c5c50a877285f7132406f84cd0966087403380cd004a25c45fc80df04af222c668421d819a019c0128983043a13340668067004a0b3480b8e3d18fa2c5c03981c912fa0cec17d82571b56245445b83930d8623dc3a48772872722dc1c9425788760f44361891304ad0cee0668067004a01cc17d8c4a843b13340668067004a0b3480b8e3d18fa2c5c4e88c6b1992274c5fa8dc717b601cc09c81c903c225f4213821d107618b4317872d0aea14642a18c4b11720c2c19d826d0476161c2b08c990ee5161e1bc885107bd15863a386011c862b242c5858d1e8e38ea19dc25d05421d0c402430b9b8e2f6c13983b9035a0ba422f421d819a019c01282cd202e0784213897d099a01cc89785748393019c16687190992133438681c9061624dc49c8e09117222dc3ce8e0d123210ec19d88e1091208745ea45359f3601cc48c83ff1c1a3d52264c06717460332185c067019a0b3438c807312263db20e4c0cd00ce00944c181c8850f08f413541c98616133414381c888bb04cc0968be686170c2c0668067004a15dc4c184cc86170334033802500e6339a17dc98311910b6e1c5830a859b019c066802513060b340668067004a1334143897d05171cc44898e12850f019c06681f792e200920e4cbf90aed037e0668cf300cd02661fd80d107ed019e06682db00ce13240f080db202e02640398f2701e61cd46b6409980ce0b6c5d3406785b6019c37580df01321d7c63d409981be0b6c03386eb013207244bb8c0922323d820e4c0df039233940e8c9151415072606682db01be07243078d7916b227446358cc9013204ec03390b90dd615dc28c8bf9189610f40e88c091142255c3c541d18ff62174467881b07c220cc413831d06322aa43ca89f10e9a18ca04cc0df099a019c37582db0392026411b8f53046a03340fb800903a1026626686eb05b6033404c828703a3447c0e841c981be019c375843481bf033403380731db60b6c375896b12ca13346ee885e80cf0334033807301be250406f80cd00ce0b6c0e4813b0eb214d20e4c0cd1a5235e45ac87fd01be019c03982db03920a2c44e853510b21d62145c83b20c1072606f8735019a019c03982db12d613344b289390aee22e470640df819a019c039808105b6405c06f8e9f20c210340c387fd13a227546bc8cc919ee170c5ac90d103920a2c3998f0b0b2a3a5c1e485a50b520fc456489ef0bfe000c11d900b1d850a2e3fe90170102061c6bc8b5921a2275467a89d11992274c5fa8dc717b601cc41d889d12862514429885905421e8411e823b14922fb41c48bd08393033403380731d3e418420687fd202e02040c38d7916b243444e98bf517b60b6c09d81331e1620ec44e885312d61bb40e4870d129d072641d862f1ab616042c291390f29037e0338965019a405c0338073011e1c8483082fb0a2202bc09d8751047a14c4779406781020b6c06681c90162117480b858700ce023c89a87210a22061c1a289d313a22f6c6e38bf5094209cc730862f189200843578c9503c6407409985ad10cd019e2c380cd08ba405c0e480b101020b6c3fe818713a635e45fa8b5900ce1d7c78580df13d6158441b8d5b0c5a2274406828a80cf0204066845d202e061c6bc8b5913aa33d44e98dc717b6161c03390610a220d1448bc3b9076e2bf417687d48b0f11742c38d3688bb0b6c0668d8308ba41845fc80df1e52103409d8d291af22d6449e873719d9117622e89eb1389117604080cd227a35e45ac8d8308ba2ba4347c7371a5511766c181c905b62a0c39b8daf20d61a3a0e4c2db122e072439b89370d1e24e4768845d189533b65fc868e8393245c6c180cd039204ec16d8a831a5235e45ac8ae920c22fe449ec345113a212c49e843495d30b6c4bb88cf0dda20dc39a873a9507033409d8081011e44d40798187068a274c4e889d51a4a371c5fa85c303ce39844a084fb15062ba41d1837915520d72574c34509f6398463583b519da0c7418c831b15523aa46fc88630bf624845744ced87b233b41af4a8381e60204066818713a6371c1a284fb1cc2) (ReplayFast.packedGroup 6 0x9436486c308fa1adc4b38ddd096638942b88717090a04f46c3868714ee17e40928dbf0a163192242c67b176911f636f85b5011e1064079841f1daa274c5fa8dc7004a153c0da8cd10ae2115638b86df0daa1b241a2851120860ee417783368727106404787170dc21b7c2da80f11876274c5fa8f5b13aa170c4e88cf7083e01f4206813d004a1b0c6ee8e250daa1b2424589bb09aa0bcc19d81b519a10cee3a2886b0cae19543e18e211082265219bc8730c5d0bce297827b86c20e4c1af427980ce394c4ea85c30a5e274c5fa8dc701e60aec1a287150c5e09ec33d8f5b04fa439469d840d09f609e4820427d8e2a31f458b89d518aa0aec4bc87730e7a2d7c2bb427b8e2a31f458b89d519ea1b7c34c85810bca1dcc4b388e283171064758402980520d1404780f30a0e04f40c189d313a231f45ed8dc717ea31ac54f882d077213ec0c5872104e6073c6ae844d003e3fb417e88690775062e014808f01e60d1409e818313a6371c27d827b0e1a1c6c38a82bd0316146429487631a361d546a4418b857a141c07983450306274c6e383b918fa2a7c4ea8cf50ada25a473381a50ec601fc247878714da1b0c58189290b4a0d440c585e084f700a4283808f01e60d1409e818313a62fd463e8a9f1b8e0ee427d8d5d0c5e161413d856d130225a473381a505fa123c7f4427b811e00a41a280f3027a060c4e98bf50c5e16042c28d5d0a0e275462a8dc7077213ec1db8cf513a233dc294852107a6081c6aa8981034a321c03f89290d9a0d4410a41cf8e4209cc103862e805304f404784150052142407887210306274c63e8bdb17ea2a7c139827112d208e46708699107e06c40e7848b098a24ec2b684d50a4209ec47c8d71060a1eec2bf8c650bf218a213dccd3082a3ccc4ae8ca709de400a0e7c08f082a338434c876303c20da41b8805103f200e40268c7120b61e0419b81f5055900a601482b7099e073c6ff81eb011608d44c086ec805304f403f818513aa31544c08969057a01fc20a876304f60784014836906e201446ff427b8916131449d8cd304920abc15881d300aa41dc7e3820c84331cac3c34029882a07841b4837100a2029c014827c83c310547ef41cf9302133c15b84150dda370463881a50f2e025c0458247007229c41b48d59190106963768dc882ef05dc0d241c9955629220bbc97d05ba05da0d2c67d0cc505de4b289770ebe2ec20abc0f901ce2f9a0a8c2d102ae108c0a88f2b21c20b440ab842312fa3caa0a8c2d11e560b440ab8983084500ae20e802b05a2055a015c41d014219f40158151021a06a467082dd02ee069426590ad16760ccc4538e0f12fa3a6c7e641a5930633820bbc10f021a107433e80a1005605440d48ce1034a049c00682dd1306132c8568b3b1c1e240401cc4850fb60d0a015c0a1083a043433e8067001200ac0bb80390062197c5f981a505ba17cc2f685bd0cca197437990ad068625c423e41778012028420e867d02ee0b7410c90cd0066411c2de85ec82ef019c20e80a1167619f40bb8bf30066019c8168b3a82ef002482385bd0de635ca086c417021a0b7433e8ce11306105c33e810d19c20b740bb897d0339068e1828370833b393c0ce8543122a15d437b89b0833b393c7aa8c4b0df632b20bbc17712e20b720c8c1d9053d05de4b88177032225c4890419192fa1d62086c2190cfa3b3c0868b5702a206a20bbc96b176103fe033857713761304124827b1a1a00240e740df8fca1fc43ca40d187c213741ee40cf896e2c9a04ac8b71c4d00b6016802512fa25c44c182d1051626ec48a8937005a0094049c97d0e61015e016841d004a260c2658e30805b072402b82d100ce024c04a8417033a064406787fd02ee1cd460680df119e0784016908e819f015c04a819d082e024c068885d00c6052c16880670b2a2d6c51f89bf0ac61fec19d40958126015c168806703462d5c3498095011203fc067827b039e1154891409380ae021c0498d8d083a0b4425e40d181a2162c27440d18b16015c16881a316ae1a4c04480ff019e034439a828081a30b442c5805703462d5c07f8693011203441e380b110ba018c0a580670b1e2d445ad8dc7147e26fc2c482f30a2a39ba0d1c2d10bfe1a3426487fd00ce20ec0d188cf01be39ba2ffc05700ce02ac73d82d1034e04440bb81128b17217402b82d1083a105c0ce81910b162b8c5ad859502ee1cd4606863b0ea222222cac057033a105c20e82d10b1e1cd45e6897712a5163e168883b119e1fec14489651801162e02b819d082e107442e806302960b4452b8a3f137e162c5ab80b10b2a0bcc144451589561fec33a42f39076052c42e858900ce14e453b881b0b0e0f841ef8df9063a1e543f882f3119e326c83186d316a22a1c07c858f0a2a2fd43d9892d0c5d16562c480670e6a42e429c8a770b0e0f8418e87950fe22c342558bcc8b172174031814b00ce1ff40bb87350f121e3439e86c31aae169c606853901be161c46788350f2905de3fe80671076233c06f828880af052c03380570d2e1a34349885d02ee107420b80830ffa20ec4678b5b169e2d4c51f89bf19ee33d417d85630d421b6477245638b1214bc2b18493185116262968bea8ac70d841af82ef05da0c6471d85618a5a30a2297c49f1e05068e41d87fd119e2d4c67a8b4f19ee2d6c4df8a3f0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x367c50748238f022a3a3eec34507711f1616a8f270f770d1407987b787723a1c0c140578e1a1c5439082d5174e015c0398e5680af0b545d380570d0239ca3d9d0db1ced1e5e2c187b28e930b245ba47198b52178a379c6d921cd1b863768b088dbf33d42e187eb14860d7213bc0f904ed1b565ed824504e11b262118eaa8d8f01e46d94687930e009232ec19d131206744ba865c837721d40dd465d8cba244c32e86e10d861a1c47f88b9201e329c638819d12b62f7c2ac8cd308ea157c37b8f408d0f197437086c311ba237c34388b7117223e43ce8ca708762f5435bcf4119a21be4273c4e710451a1e32e89130cba24ca33bc8a10ceb401465346659116252c807466392b640c41fb88dd11be0d0232fc00906061f74823465d93020672304c0ed0d8d17fe2018d3c8bdb126c2478c288b2b03ac17c89d9030d162e65d86508a8b21741ef453d94ce2a4429e432f8ab20cba28bc855109e2692276cc9b0a2d13261828dd288f7278c0e1445592760f42228c8b71b550e6e45c88b719a62eca1cccbdb1b8e2fd47d483b90c5e1ec44394311814217ca184c5bd1f261214259847b201d085e07c8f80833f25d44c48f92833b13240ce411b878e046c1e1419d8dc2067c4dd80931232430204ac2e106223a0a049c6e1033e132c04a807d04f2024c36a86c90d8613240ce41c5902a07141da420397da29b41bc831907b9067626580f1030e35e45ac89d50b8626ec260848b040625c46258915033a26c44a8873d0eca403c4458e7f027a29ac4ca87f110662272101c84b12e206764dd891521ae0c2204ac27912fa025420b86e104f225c40ce40958dc2067c4dd84c108aa312c48a8cd12192080c370819f0982025410b8455189626ec668884b09961d1c04984d50296036428590e514da075c18c85332255080e1cc86e1033e130404a821708aa312c668884b099609e43a380930daa1b248578ff3111622ac0a5820306f20e6c56d8ae319ee371c4df8b4f07ba0c6c18c845106962272228c3b31e620ed21cdc3790f26085c04a814b0dc2067c2658747012626ec26a848b0dbe1b54364865721ca272c5b88aaf11a616e47de831b14da0f740d882eb0a16114452d4203a092080c44e43998dc2067c22a89bb122a09e441d90c0842f1b8413c86df02ee438204ac27912fa1b8413c819f096a26ec2608e25058a11545ba840b082e025448a8f7a812b085c2768095073620744ad88f912fa24ca04ac00d029a3432049c6e1033e130404a82bb13760924728809304f1025622a827912fa1b840cf84c1189626ec265848b04f21b7c36a86c90d8624542a280950732212c44588830e9200b40a5807d09c627444ea8cc918d633dc2e186570b1613c411c829d008e39fc655458b86e60f7418e831b195515164dd891506120e6647c8e2686130e6433b420382962d6c5a78a1f147e33dc32a863304060a7411d8cba8407081410182f2833f09e437086c3033e132418445158576445a0cfc27912fa067a19dc855109e2fb20cfc19f0dc21b0c6ee84b308aa383412b419f8a2a0cec13c86e10d8613246ee819f011a109c765419f8d861b8426482790dbe25c463884b31bba34bc62588dd1f9a15d43ce819f0332064c72f85f11a1e182228ac27912e21b0c37082790a2a1514638858b12fa09522c7c7e513fd095625982548b171b84170897d18bd151620b89710aea312c4be89068a2b09e428a85450b160234892458b84f21b843618ed88a8b15dc7ed82788a2b1b0c37084bd099325f413c44bd87fe151223ec05120e50cee36186e10676115422dc4110aea31c45fc8c4b11ba0c046c4445592e209e219dc27912fa0cea1c9c45b0f6e230a19dc6e104f21b0c2868c71062a1074184808d1a5e0b8462f4309896625c412acddd1c4a2f5463888dd07a21e7412a8db719a109e637086c304f211f4184833b119a259c18a850c86130094547896706110cee36f86e10b6a01f413c847d011e009479680f10d86061c4e98dc717ea1154184cddd1c4a15d213cc6df06760c2419d896704f10e461c8838b119509e613c879f011e0cec38a86df0dc216d4265807d09161b54364839301e212f4451884b10fe04f46d289d313a227546e38bf518d633dc2e18455099220ac274831d063626544ce865289d30d6484e83dc899318bc3168337132a008c84544bd811e1b7c37085b501e209e43cf833b0e2a132c36a86c9083230ec1a2851113a6410c5fa8336872709e43cf808f06761c5437089bb09aa009436f85b5099601f424586d50d920aec6fa8e6f01e63b541a2840d13a627546e38bf50b8639847ad862f066e2aa4011835884f3023c19d87150dc226ec26a80250982389436f85b5099601f424586d50d9218e409e818513a627444ea8dc717ea31ac62a85c312ce329c6b888a1083203cc1a28e6108aa18bc71082790d421f1443489e507c10cee37086df1b86121437089bb09aa1b7c2da84cb00fa009404786d50d9218e409e818513a627445ed8c6b06762dd44518d710576212c38b80f10d0e29dc2fc8ae502490cee37089bb07260cec0da8c5f1eb10cee36f86e10b6a023c20c80f30726132c03e813d030a27542e189d119ee274c5fa89bb09aa122c01286d50d921d1481382f306761c34155447d8dbe1b842da808f083203cc20f8ed513a231ac4e98bdb081a) (q (ReplayFast.packedGroup 6 0x6b475b46b387d2023c89f806701061ff474182d5202e36544e989d51af22f6c62a85c319ea2d6435987111f12179c2f285a312ca2a4c4d1892915ca227451886a90d5e3a9c1364a31909e1ff45818aeb1d7a28c455887b122112b9649289231f212a4e339875f111e3b5a359c06707d244fc74182d5202e023c6ca8d7916b227542e189d317b60ffc04187fd0d9a1b644b28bf90d6622744258fdd15252ab65d58f5495270d7c2ba8317175626ea359c92512463e4413984fd160629cc0d88a6c87d3208489f82c900ce020c04787fd1d06088418783450d6625941f480ef0a22061c4e989d51af22f6c6e385c319ea2d641dc83b70bca268c4948f13054e0fc46f68fe117cd0fa63b1854b0592019c7428d1b07d2059483c8cc71a291ace047913f05921b0c4b287630d652a4618c8e46950704746a44813855e0acc11c812b1e1209c20bed01704e208ec13984fd1f2206cc099806516062d941a2817d13a6371c62983b70712204c4bb879114eb39344974a7389260c7c1af484d909a214c4d245c791ba171a538c0f11b29292632e80fb0e2e14143b98b13163a2f6c4fd80e309423b9a50acc21116a27fe48a89eb89760f4205ac27304de02d426f8c6493cb06c422082148cc3262433049e3931225c44be898313b344bc4e2c765215e2eca4abc44d003e325a4a0ce650d5e3232496c31b00d60d7a42dc07d202e05f23a9c2a1053607643a945bf90b6217442580670e0a23843af88e300fa405c09c817d13a627545fa8cf5125a250445e88370e4218b431785f50afe255c33c86e90cd6199c2df816d205e17ca4abc7051096217442d88e111c6405c496806700fa04e40be89d317b6275462a8cf5128222f439084fd17ea20dc31789d110ae21443fe8d5d0f2a3d1c4a885cd12a73e243888c2892a3415c2f286cd180924f633586670b46016482b903702d922f642d885d0ebe019c33988bd127a41f245ec673117925064bb892c927b1b0c42e867300fa216c3af884b0ffa17942d18ed6925b216c4708ca288c71d7c23148e38ebe0b74340878b0f121ca403381770df61be437a8bdf0cd6199c46e8e4491c325f442d885d13063f32465c9151ea91c1642d885d0a9e1da441c87051225232642d885d0ed2153c48988388e0b019c42d854f00ba25f4164405d90b621743b4884b107234542e28cc70e0a017227ec4fd118708f413848738dd21cd434282d50f19139e48984a713b6237446f8873116e22e43ce843b0eca183427388b490e7129c2458d0488c71ca477742538e621d944898ef5126907d607d883b0dd21fbc3f187fd0dda1b0c1298bdb1b8e2224146826b076e28840d78a7906fa31bc1bf85f7091e077c2d28997007a01b40fa821313f227cc63e8adf14ea3654329874d0256364a129c0fb10761fbc3f187fd13a627d450b8d95080e0dc41b48063174202c412988730bee118c0d7858504d634d4315446388c609ac1078a0f03b2230c6b144638366358c10985690536232414f425384a6118a464c1470e9a304a439c0fb17da29e45108b5d115e22244e989f515723654203837100c6232417e8be7077207544398212919306bc2c2826b041e178450781d91d7a230e569871d1a4522265ed8dc704d60ee40d782fc90e729546e38a5314221f1c1358ebd160607f453946698e521d7c48988730cd223dc49a4669920219a45ef487391fa24d2436c75f0d02381a433c5010362126c1088c570ad9217e3a68654907f0b0c3768f1c90230f6c32583d88fbb0f6c1ec861990d2052462040bb94da319469885f90175159627080c118c914ee00182ed17ca319213ec08f0d32228213cc975130e1da40f0c39b1b55022e0338025011603cc1a2871503c236944e98c7d17b6371c5fa8b1709f618b478c85f904f2107c70186370a221a647d3839884f30094033827918fa2c5c4b3854f0e2a3c644e98bdb003201f4249827d18ca04920f0c067004a09e404580f3068a1c5400c81e1083e3b5424989d313a231f469289670122371c5fa8c6b162e13ec0f3862d0c5e1dcc6148d27086616142c08b4d214a2a4c81a853b0d7238ec68b87bf101a21b20f0c02521063f72045c48b039a260420c89670a9e15d202bcb2906e100e620a81e100ae31c41b4808b0071015e20a8b92803300644c08056888b0ff476e8b1e80af00644bf8056860f0b3c376861880af015c00c8499093a126c220843f11760c1c5c2813b0f761592183c019093222ec02b8441087e110c07883e5141e31f452987dd093222ec3078d2080af006424c849d0936110421f844300ae111440883070acb25a441f85fe860f0d142b2830707c920464b481a48acb036c07980fb0d2e1592222c97f0031035604581eb0469015e4c08019887e110c21e848b00ce127c00c8e2500ae1c544be841f21ee380c2bd82c501e209cc5078c7d12ce21fc6d28c2080af38941648f1112ca0b2472b401980ce127c2518445087e110c217843d0916015c67980d51c1a10142bd8e8505ba03c41398a0f142231f45698b8d10be20dc4978cbf0c5e18b44b28909102230ac487813b0bf22e0c0bf80191925217e2028e8501e2019c87b81011d1e33144258d5d1681035603384a319e6127c06a87c5883a133206ac48b087a10fc2208067093e015c22181390f8a25f406a47c580e604e43e280f104e6) (ReplayFast.packedGroup 6 0x27148a482c10e72037615e80dc858325fc047411380020b0408983a9883a0b146884113858200048a4868d058e3b042828f750572044a160c001011e117c57482c905820ea43998dcb0aee2f4c4b58f4087532084160c45f15d20b24033854700fe000404784cb04420b047928577027a2174288850b01de146471281850752338c45c89d313a227545ad83ab1b8e31ac62a88cf12b23e8c1f086c308ca11c41094ae9811e25f485841cb80ce104480a8c391c4a072c667454788be0004047854715d225ac08cc7350576153c3b1857717a60aec2a082490b960a04158805502312ba604789830a8f117c15d8001011e132c28a89710e6a15dc2a3854112ca332a1d4c13d1a4a26fc0c083a90a892b962bb8ceb0a8e332a22fc45f0a122a0e8a48733011e24dc4b9891288bf023c4c2845e9463092c51849c5a2920af439a808f00023c5c4c280d5899e1bb406a49c18aae2c92383c2b70e0d248e42888570f29245e62f8e2881d328bc6718135214a0cac07483db04b6061a45ed06307b9044e0898d4890cb15744494001811e00044bf897313124242424cb23109120c6857912d104b222c2ac8cd08f5b159c2b5836106be111c67187ad1016136455447138ab218f644588928b8b22e42ac8bd68ac7136c537453583a6416222fc08f12fe25cc4c482090e7244b43b182bd18be334c60c8786823b0adc6d340f5858637f205ecbe71bf203d41dc40b3817a02cc1db40b9817203141db40b78dda3c3202cc5c319ea43fc1ae80230bc500060338059000202dc22f87330d1a0b7477040b7823a019c00084ab0dc6020c04787fd016e31dc2718c7513a227546358c550b8633d410a83611ea20a9c2268e1f0d5e164c5538aab132e326c7a38c06816f04740478067000212ac37180830ffa02dc09d818513aa31542e18cf50e2208541b0835f1ea2357c4d182a71c3e1abc7e140b788be02dc02c873300ce0004339875f217504760008059011e04744c1896b0e661a3432c411d80b2023c152800108be0b2405b854f023a109c69d411d85921ccc03389390b3e24dc2bb8457165a17140f884d2816f023c4b5800180b2019c041808f0ffa0474000810f016e14d401687131fe622ac432856305ba18f22b1c0670296217404187fd033a1d1c63a8d131aae169c2b18f13113a20d44d28d270fab18cc7b585888ac72d6c5ac8a3f137e2c642b18f3f0ee51c4e04789710e661a3416e90b28a6b000402c82c50a6a153c7f987670aee14fe4dd88f920b914d60008df1061d02de000810f011e016403380830ffa045420b859f079606741748eab12e21d1c8978e4f0aea1c3424590290ee50006047811d00b2019c04187fd016e109c22f87490002138c09c912f13a227544e28c6b0b8621742b18b9f131d11e62d389a4816f016422f8733016e31a449b8535059238943ae878711fa15da22fc059217d047602c8067023a102c73c82570e661a3416e8f4f0c6a2cac78f8d3b07d314fc70689bb1172117a08ec059011e0a9403380830ffa047480b818713a227546bc8cc918aa170c67a8b5907d21ccc08d852f0b1604ec78985c110b21d4423c889d020e32f42f387ab134a349c359c23d0a620a822e0d0af11160fc223cc6d9011e1ff40419017030e35e45ac8f1313aa33d409d85c313a233dc23c8cfa8b171ccc339858b0d86179c3018dbc8b1719cc39985c087e32fe4449411b92720ffc634811b1c1a3d7a1f4c08f00b20a940338083023a405c0c38d7916b231f458b89d519ea170c3fe819d05c2179474189e30e8e24a478983f10ee61c4c581411d80b2019c1f482d502390fa602c8257811e25c45fc90af04ad047639c80dd927224dc38484b680b3023c4bb808f227e0fa489f808f00b2019c3fe80dd084e0d143a484e313aa35e467a8b59117a227206ed13f011e016403380830ffa037427189d313aa35e45ed85c319ea2d6454888bd113a249449188251062047416a90171b2e09c4139823b07820fbc105834d0b5e179208ec08f00b244fc03380dd09c6275467a88bd1af22d643fe889d124624944e889d317b6000404182211252047480b8f910b52415a08ec9c10e6a047439d86c3181e408c2f340dda27e023c02c806701061ff41648221027a162c0c289d313aa35e44b28bdb0b8633d45ac8763119e249449188251062365c39387870d86179c2f285a71d7a0fbc35780dd04e5162e1648735150501660478977227e023c02c83e98d1a0b744b289c080b344fc1f480670106023c3fe86b3068a25945fc858b05aa405c2888d9513a627546bc8bdb1b8e33d45ac83b707722bf444e82ed10961f54339875f15263e7468a80590b8d162e359834507d2023c89f80670106088409d818513a627546bc8bdb1b8e33d45ac858b202e144448b458b811e1acc1a287fd07d2019c041913f044204ec0c28d7916b23c4c4ea85c30a5e33d462a896517f2162c2f385e507e234c47328f388b171cd404782210ffa019c041813b030a35e45ac889d10aa3c4c4ea85c318aa27446648bf90d8630d4572858b0b523cbc1af8361065a0bbc819458b80ce023c3fe8083027606146bc8b59113a215478989d519ea170c2f18ae9000a162a574cbf91e5e0d7c70f90868b171b6404780830ffa04ec0c289d519ea24a44e88cf70b152b9603381d70926442c10682391463))) (q (ReplayFast.packedGroup 6 0x40c371808f0ff201440538733021200cc077810f0ce6154403f813905aa44f44e889d51af231ac62a8cf516b23e2c7a885e50afe053c2c4889d106a20a431a863f0c0e047c0088ebf02fb30a43ca85af0fa222f20a7c08f0582019c087807f02061b8c3fc80ef006644f44ea8cf50bca168c7a8857f014e0144075855105aa1d7c33987330212212c33686670c0e05b479e865a81d7040c01982c100ce03bc03986f501d5040e16080a7006603bc000810300e61f12081c051014e4242075c2c100a2029c399868d05ba1e32053c08f13060b040288df10002132c4ec912f014e10742ba40a781de1d1c019808f10ba052c1608067033a0424000807f227a274c4e889d518fa35e46e38cc918d633dc62a8cf5162e2d6465e85891bce195c3b985a70b52029c44d810306f217f41ee8fb9065603ac51683b5076e111c5334103811e1fbc08480330582019c4d48b7f1d7a2b2469386f318b610fc7fe40a78bce1aa42a34033858200042028033029e040a019c00105820144047814f0e6600cc4b58958806703bc019813b00020b040a7805102aa019c04790171b2a27445c88cf719921ccc20285c110b21d441e485a7202a019c28c8e0d05460a8421e88b9047a24d46308909129100ce0a7867300020b04028815500ce03bc80b8d9513aa33d4399807f080a162c30181090582019c047863b0c6a3cf40198b2b014e2cfa0aac2d5174d053e04782c1000225c44c1891a82071a3416e814f0206021c0aa81a880a32084160800100a2107489f84cc80a304241a282c100ce03bc047807f00a204e489e89d313a235e45ed8dc719ee2d640be88cf10ba1fbc3f182fb0442405c2888f99097d0886084808f01de0b04033807f00a244f44e88c6b02720d144bb817d10ba35e45ac88cf0002132c59c913f13aa315467b82d50e6a0884116c5770457162403385191896161c1f0843d16fe349c0eb84650425088636185d3186a195a0becb39227e1d7c33982c1011e03bc033807f00a244f46bc8b5913aa31544e98dc702120d14000822105aa405c2888f951cc60edc41683b902fa22743f787e30e4e1e543c18a2b0d8627947738fa305fa119c186417d80fe44f44ea8cf518aa04e444c83d302fa179c15387b1124628ac4f282fc82fb1d7c03f86c30d9a1b643c18faf0e1a275a028cb39011e0424160806700fe03bc1a28001080a2fe44be8f67202e14440c389d313a227546bc8bdb1b8e33dc62a8b59076e0ee41748977099608ac09d822d113a0bec3f78b3f06d201440538011061e279417e8a21145229046f6817c861f1b642e98b030ca620544d4422d82760d14288901700fe061c4e98dc7076e0dcc1dc8bdb13aa33d44e88cc91096226481883f9125205bc058822d0db21c7c0898f90845b213c4e68b03148a0cec1c482f9047a1374598422b85822fe40008405111e1d7c5498f3b0b8e345208ac8a7073904261608001011e104408481150456167c5e18cc312e2310a115c109011e0b040008977082225f4266410985820004208806701de023c03f822b011a04e489e89d113aa31f46bc8c6b19ea2c5c5ac822d02121f643998e4f19421fe43718d5f0aea233c28c830f0a890426160808f01de08ac046822d00021044033807f227a274463581390e461ccc339875f194224dc2ba89150a322c6c084422d8582000404780ef00ce01fc115913d045a25dc4e88c6b0272023420890150a32312c2a28301226108b63918821011e03bc115808d0ebe19cc160806700fe44f44e88c6b0272000420884cb202a14642a18c4b060204261e583c3165a04241b9839f07b2181418b805306cd08ae160806700fe03bc0008411011e08b41ca822b027605fc63e8b170fb21ccc4188959994243d2418c08f12d60b040008cde8fb3019c0ce87470ee625c44c19006845700041608fb5082237cc0b4822a845b0b040008411011e0b04000896517f225dc80a422b845a08aa39cc23d053607f4135422b845637ba23fc6f508fd1c8e4f1808e85830b045414593858220c42adc973011d0ea64d0904e850f2bac69381b3050d0c3e047889b10161ce42f342338d8608ca077c30f000203bc1d4430f81de452418741cb91ba1f6468a411991ee43ea089c06d1dd903be000808f0232072c2ad8067059201fc4ac8f2501de36544ea8d7918aa33d45ac87230ff225dc4b586e31ea215446af88cf1e2620d45f68aab0226125c7cb90cf0b25044e04780010396156c1648f2500ce04644ac80ef1b2a35e45ac87230ff225ac4bb8551119e20d403f89d519ea1b8c6af8f130f2a26b44d285e50b52217409e8c5513a231ac4e98bdb02260cac06847238ab6072c16480010e461ccc2658ae48e47156c0e582c90002132c0478965222d044e5808a0313da04642ad806700fe072c0898d27036209ac1398723048a1a7c36c80051f8925662ad81cb0002023c424c2a512ee1eae202854b0996258239cc7ab1091156e0e58fff011d072e0478983011e117c8a4806700fe067408c8113000225f44f181cb027a2174077818513a627444ea8d7917b6371c67b8cf516b23e9c7b78aeb0a8e226c5bf8379076d151e44e85e51e2620d475e445f8cc2023a08cc45f0a8e1cd408c80dd00cd04662a3845f00022ce408c454788be00040478df10a2a260c26542b7856e07b42ad907888bf) (q (ReplayFast.packedGroup 6 0x1424354868d8ec61a32074c00101e236546bc8b5913aa33d462a89d317ea140427a856b00fe45346938c290ce61f8c44c8b7f01d22054315862d0bb234ca354c00101e236546bc8b5913aa31544e88c6b13a62fd403f885d027a233c1f087ef0fc6196c6148013064a099c754466d92fe25cc3b1866d05861bb4748466d800225cc3b1897f0cda225c419883b104e226c346800101e2365463e8a9f0ada275467a89d119ee31ac4e98bdb00fe25cc09e854512521a9c270828d09451a9e247849b0bda349c3ca8a470b4e0b34329466d800203c46ca8c7d153e15b4247849b12e61d8c4bf866d0d1b0e6c4898dde8d131d8c4898cd310711a16247849b0bda29b4339c001113a248c6ad85830e3a1a9c2f3466d800203c46ca8d7916b2275467a89d119ee31ac4e98bf517b601fc42e813d0a8a233c1f087ef0fc6196c4d68c290656135427085a908aa09c414686530d8618545c4465b8002274467b89d317ea1e542fb90270c5618b432986b9220d17f64bf838e8b5f26142a3c04f0a8e17f42d7867f0aa22234104865b0a5208c232dcd2103e231f454f85050ada122c32d877d190606fa32dc67f0ed516be2a3804f0b5e14a4651463b8e52244c4499115194d18d603f90cf13162e5c5ce8a6703621a9c10a45af809e16bc2fe85470c7620fc00080f11b4a31f454f85050ada122c4ea8cf513a231ac03f8c47091e18f445587c71946369463e8a9f188e01fc4ea8cf513a231ac6c386350c7f1a9c536463d9a0a1b0c3948635215518ee000804f0b5e03c46d289d118d604f420a88a310963e9231ac001027a21ac6c383df07c2299c6938379145a1a444d2832b0b063462308c7370c0f0af486c460585862232301c2bd0e6e1e222fec54712de328a2cec4a90b3917060008d5f0bce17942c285a50b520e0443183f48b5f151c1c7459f9f0a156a2cec9d518aa04f403f86e31f16433c1098c290d42000437189d519ea357c4e88cf712521aec3f990270f29164e394858b8dea1e1a2adcbc3078e0f2c3ce881f0f99151e000804f034200a433f8d21041203cc1a285070e423a242a38e5313a62f6c6e38bf504e220b456a45518dda20622a3c07f17522062251cc871385121e00083451b8e2fd41db8d3906ee449a1c0c3df07c20e0457d43f596920002027c04f0742198442483a1880a344416484050002228c44086991e4106860d0800084a30b2468841f58aba18f2030c72b214d013e000804f081225fc4c28973131215742278893111e222c34d88b709662f74446877d1add013e03081f5009e26144c4815f80020b0c37687290f65013e0fa8061009e0e5c0af84cf114625bc43f415f9dba36b42ab82c31146223443a904b02be0e841fa877704a10e8621d83a11a590fd649b8709203d07d60008061009e0fd44c28973131215743b1844f1126212c447888511161a6c2598bdd111a08243be88c51296141400081f11af22d644c286c3107622744ea8c5513a6371c03f80f307720ba41b48371114e07e430889e51c5e07d2227c0010ec6157449d8913184a30ac47d87290d3601421d0c8a707410fd60308dad0aae0fd41cb88a310fe21d443d896f09662f7479087810ef2239c6ba8487055d0fd600080611b5a155c02781f118fa2a7c4ea8c5500fe03cc24588a3109621fc43a88810f3e0e5c4b78f21116e0e3c86783f50a0a04ac2b6894713850fd649c89330eee1dfc38482b0871f1cdc15e8b1080c325fc030436581720e22030c061114507c6000807f1ca501864b4887e809f113c1fe8cc31d7210ec1e588a70aae0ff418283030f3640441fa888b110e0e341c78891001e1f5c0f8804f06ca018222fc17f0002274c4ea8bf518aa348c65c8ea8889f0ff46f588a2811f1674000cae900021ccc0478d2a80032084000443f80d601dc5f343c98d9e2c0a1cec23b072a358c4d94395847a08ec4fe433389ea1404533430d825a3e7a160c2d51a91023e047896b00010996039875a84b7340432a4257880a15e2110ca05048505a615a82750565053e19883330b91047e3198c2880832ac44d285b910160104024818504b60f7208dc16900e6059a019c13910b6275462a89d118d6332403e901714ca29ac31982cd07ba0c6c554899d0d6a3e22000c0330002099489f80331f350426208901481d71a5423284672255029e0508c2c806700cc6f887268067000401986891be2156c16e8bcc806700cc04780730ab625c405340cb97ce163a019c0eb0e4e03ac00080330195040e265845a806703ac000859310e600cc08f901700ce1ba4342808f16721ccc385873d0236042403e87590276216453285a302063cf405285f08207164c033811f1672046c084807d006603ac0008873011e1a14399870b0eb2405c39e8102823703ac399859307fe046c6348cd4823f164c00080eb0d0a0b743938bcc821303ac2c980010dd2132c2028c7121c62dda081c13b10b237a453540ef948a0e22075d149011e25f412b403388be00cc053c001207101463b187828067023c000845f0dd21a144bf87331f1d0006047800101de0b0403381090066029c08180eb00a2047c20e82dd0af1047e42e814b0dc61fe403f913d1a2627444ea8d7918d6315467a895f16b216246af88cf1e2620d43ca8a7b16d23afc087cc2911b6128c10a844f11e9014607582c100ce) (ReplayFast.packedGroup 6 0x254400047b38f66000219bc3370001265673e80008d8f1b1c000496194e2000210bc217000125666a88000874b0e940004085810a00024a5cd5b0001009e0138000926b3f9400043af875e00023e3c7c7000124465f18000921b385400048f59eb6000246dca8b0001002e00580009183287400048bd96820002448cbd100011cbe3978000851b0a340004885980a000243dcd09000121ce486800090b7409c00047a18f420002424cda10001079e0f380008b6316c400040d981b20002421cac70001210668b8000815f02bc00047998f320002369c6d3000120f67fa800090773574000437b86f60002355c6ab000120e641e80008eab1d5400048379cba000241acabd000120ce567800090633984000482f9ca60002415ce2b000120a669c8000904f39ac00048219d8a000240fce1b0001206675480008fe73bac000412182420002093c127000105e60bc80008d3b1a74000469b8d36000234cc69900011f6669180008247048c00047d79aa600023e8c99500011f166a780008eeb1dd400047af938600023d3cbcb00011896312800081e303c400040f381e60002310c6210001185630a80008c3b187400046238c46000238ec71d00011c6e38d80008b031604000470f8e1e000230dc61b0001185e30b80008c3f187c00040e781ce0002072c0e5000117e62fc800081c3038400045838b0600022fdc5fb000117de2fb800081f303e400040f781ee0002076c0ed000116162c280008b1b163400040fb81f6000238ac71500011c5e38b80008f1b2104000477d906600023bcc82b00011dde41780008ed7209c000475990760002313c627000118a631480008c5718ac000462f8c5e0002390c721000118b631680008e97304400045a18b42000238fc8370001130e1618efe877b0004005841511460004005841510ea400c1c683ed02f20ef2222c2c3114e07b438f899f21e1086e20a901107f2130c1c68444838f0af410d81c719a51cd620a8175020a24e449b8e012006230208ac40910fe15746d689051f8224544888dff022a10ea38fc41506dd086e39b82bd0eba086c3c34281800206044ea8cf513a233dc53286530e7a18545c5878684b300040c089d113aa33dc67a8e110ca1024e0008a9b15322fd44de8cf71a120dfc75e865280bb16943a58a64809f0004027806100ce0174049828101e21c5c12c898312fa25c46ca84cb0a9e274c4e88c7d1af22fd467b8b1716b21dcc39e8109107618bc2a3889d0fc61cd438f8bb28e6b000409e8f6f1a450eee1dc83b713ca0bf41bc83ba8a8f000444c8fe50d72345a12cc00100c2019c02e841f0a8e43dc2658ce10d32308412c89670e3f1bc425945478002018420f805d12da151a140c2bb17f6260c4b884cb222d0176000806100ce013c1648f2501e61c7c41d8d951af22d6402e84cb05020b242bb82b7966a3892140c00100c20b2479280f300ce013c1408d9513a62fd46e38bdb0e3e20ec3908511056d1cce17e8a251401017603387f912d6017444e42818e3e0184164873312ee25ac39b82811d5e1452399c71f00c2132c28a8965071d01762a7805c8e3f0184164841f1a210ade6cb827304e20ee46ae81b105fa210c510406180c2262415b44af80fe197410a42b780c2013c15b89750e0e141413cc0010e3e31f454f89d513a231ac4e98bf51b8e2f6c4c08975130e1c1c38b80f104e609c439985690e6a12bc2328279027a0f84425827c84f3260413c44af8002110c34a84af0aca398c53f83b11082288c00f82fc8e6b0004078871704e6110c1388cf500fe19746cb81fd091e1c8c2c18565076e0ec4417820705fa08fc510899716fa29e409a832913651cce2b685190ece244c33a88b48e4f000438b807f0cba0b9c10990670ee51c7e000898101e2369413c4707800210542a3cce111461a6461042b78002018402785470e0e26044ba856b02be03cc27f82b700fe197402381f108c2274c4ea8bf518aa33d410a821303be1c7c4a08723800218bc2f385e1105e21043e18a4e8e3f1c348874047800201fc27984ff1a06326c53389d513ba27a462a8cf50cba0854109870b1cca07a402385e08e1708541098e650d7a1782383c98700c11a3600084f309fe340c5338d2720c6274451690a518d61eba2a3c061009e151c4c389810b5f00042948de118be1a644508ca717ba12e4373454780c2151c4c08975056f0adc39887068a8f0004030807f130e26044ba815f1ca631f454f856d0916245a1a8c0011a4e289c1dc83b706f20d442f386c70b060bf21a8c0010f4e0d4452785850f8617820afc415178635c2030c04f0a8e16bc030815f0ace1a262948689185e02da344c0010a521d8c28d85210a3203c403f8d9513a627545ed8c5519ea25fc2b490cf0d12226c3468c2903c21b3e03f89290d411a360d88913213e09ca344c00101e236546bc8b5913aa33d44e98bf500fe1a246148a6d0ce61fbc3f188990d1a1ad609e865a8d13000403f80f11b2a275462a90cf1af22d644e88cf713a62f6c3b1843d0362244c344826b04e608541068905113a08e438686c30d9a074c67485d3056a321c02881350cae19020afc00100c203c42d78547009e19b4284815f00fe36544ea89730ad6315467a8763219e1aa444b88331136128e0f0800100fe04f449484a28d5319b428084f512e6)))) (q (q (ReplayFast.packedGroup 6 0x259402089710dd21ca477b40a592e62594152804112e21ba44f1806700fa061c4e88cf71992274c5ed89ff014a1d4409d8e970bf2288c28c8e0d1af60a8421e81d703aa076411e843314de304c544871d0a2609ca511c96512e225cc05283ff008227fc37489e3054a088e7aa80c99d72236c11180c902dd02960208e8313fe1ba433c80a4943b03cc2018a510eea417c43a41ef8a2a0aec0f789ba867f042419f8f4893ff0ffc7424037806e16824fec6e91e8a36d465349e58dde27fa4d0c88b0cca4012441c4c7120d17264d085c88c1b23743ce88830eca18341cd8c5f1ac20b8c71c46a39c7e26ea33dc2e104ad15164898c30806701f40c389d110ba04f463589d317b600cc3a68b03051a08f4149823b070e15122f8c29d0546098c26f823b07120eda011c75911ea1284316862f0b1e037c4a985f90d462aac11480230b21118e3748462861319ec18485f0837712cc0dd43c782ea389480a42b7856e15c2189c2c90dd23c7208dcbe1202902961ff804113c6019c25e84b5137615bc1c5811b18460f1c1e188db014a0c4a08dc38b07fe2eac1fc903102360d042de8d7293c7132c28649d98dd210d242fc5070771213e1c98bfe90071d7c70c47c38e563b4a3d2caf11489196e1618c9e897f302479143e788123a3a19bc33713a5080e3e187a510050406138865b04e50106020897b12f206844bb80671db6302408084ab00fa04e420080f3068a3a344e989d51b8e31542e1883109f6135c3fa84bf04060f9a25fcabf11ce12fa3abc1d7024916e600187570b21058e37d87828237058c08d800e80e31e4c427813b0bee18b456b8acd1a4a284c67b8cbf02fe275c42f80710b722abc00389cb0eaf08ec146401d80421d5c00e402380460ed24ebc84f0bee194a4e2c91106461f424e1c2c91e4927060398eda81df0d146e38bf510620edc3158433017217dc077414f829e0dba4dec13b0ea214ac6648cf71afa0a8432881d70bf2319a304c60914d9269e31685f904852576604865980ce0b2432c854f0ec61bf437d82b1055e257402ac055198d23be20c8d3d1b3603c46d246db9812300a32dc1b11ac9080e84d84ab13aa170c26b8c55157e1fd44e88c6b0cb6080c6148b030db61c420b9c2ff06b104de20a8ca710ee0c148234041808205cc4c3896f0d1d04c6098813719251fee32e807d04291fb632e82128f770ec43bb8388823b1cc408e472f81b60e3a0c5c77d0ed62fb20b9c1730f76019c020872f0fda009415d896d0a9e062c07990b703a641e23fac7f520a11fb639b82d51812082413287888e5f260c39747e187820852397c7bb0ff605cc033807d00820f9c09e885d030a35e44b58b590e5e22723ddc0410f76260c4de47bb82e601041f3873700ca0a160808bfa80cb04f416a806710ba25ac79380f30eb2060c4e989d51af2371c62a8b59113a1f843f688f111de1ad45158065042a084c0d681d3050a36bc3aa8123002208941bb89ab03aa153c3b1816880cb28ac079806500e226ac1bb822482e701043dd898302e51eee03387bb00fa01041f382d5134e1fec1528cdd1af22d644b58bf91c2e1d6478d889c8f7701040aa87bb137b00945fd47bb808213be4c1815480831eec4c38040866f2fd431740a38ed618b2020c7bb0e2e13bc05180f100ce0674255807d130626f4012854f216e061c4e989d113aa31f45fa8cf718aa170c58b88e7042a135c3b981af0d7627044258c21194e04f43cf8aeb066e1f44020865293831cf487949bd89de1eec4c18494934300242d0499f8e521962473c1b30db608521e4c06700fa12ac07887fb0b7e061c83d89d51af20c7462a85c316b222743be87590ed60f045f682150db60f22438c27101c623d46fc839507611fa628c889286771d64177833b11391eee65184ef92da25bc3dd80730146019c27782c912d6302420087e90e1a39da3f4c0f11b4a27446358d8700fa12ac4ea85c309ae04f44358a7713a62fd45ed88f50fd241bc17982730fea06c455447e980fa12ac0788da513aa170c26b813d10d627446358a7713a62fd447a8d870a1641bc17987f515511eee4b6896b12de269a3cdc40d0aaf152c7b240a38f76261c3cd87bb0aae03c4604896f18063e4c2828da513a6028c29385210a3618147a28ca70f3e273c6e38bdb01e209cc1388d970362349c2198a2714020bf453487e881473e4c6d28c7d153e2744635813d181215b425486eb01462284425887106260f8418b8bc68fd3371c5ed827303620bf41d883750da91eee2ab8101083e3444164896d0a9e43dc43b87670963107c2ba846909621fa23cdc5570f36261c6048f208f37155c20481011a223de41644445888a15d22abc96b1306328a240c98512d6260c24043ed87fa0fb480143eb87fa0fac1e144ef8cf21ca482a4481a1ea11160e88bd286c72a5c2028bf921ea2f4c1c589152006222c75690c68663104466183cb078e312c3e684ef1c15086e2088c4b0ade350a0fcc2c3099e1bb4638802f03f212042ab8e9d11cd07e62228363043505e60fc8178822f102408b8dff0f360cc45288875060a0da426289c1127500063dd800080330064000499d949200021f2c3e50001022e04580008c131824000415782ae00020e7c1cf000102ee05d800087330e6400048bf917e000213bc27700011e5e3cb800092a3) (q (ReplayFast.packedGroup 6 0x3e4c72f860f0afe0cda028cc7111ba3414604876300a21be404d8e5f0f6a172440f409b813630840b0866a836b089c72f90d31141058e04889810a12122c020805300e2003c60481630cb606d41a284bb09aa133c39080f10392274c63e8bdb1b8e2fd454f8273042e20c4317856d0d5e148c80e41c9812226040298071001e30240b1865b0c1e3e4a0dac00f044e12fc307852718b1058e3908091130214242458163068a03c40da89d318fa2f6c6e38bf5153e3ea4139827107720edc316862f0ada06c40d987b10182138440a8591154e29645208c891e2a17a41c441b5812226040078c0901e2014c76a818319c2102409e8f9282c7003c0788227097e375436d81f3027a33344e989d51696146c293852117b6170c13981b1036610cc64d8a01154e247c081cbf50daa17e4314409181220104029800f00ce01c439080f102c622ac0ce890902062a3c1a28511036a2332081c72100e202440b1819d121222ac020806701e2122c26589bb09aa040c1a28511036b3b545c7892e833b014c00780250a9e019c0ce804101e21f7c47c8a8f0aea233476a81b518fa22d458b901882c702440208053001e3e4c03380710e4203c479a8d05091626ec26a8103068a144476a89d318fa2f6c58b8fa71e320e62081c06700fa0674007802500a63e4c20c88ef1966228c4e889d518fa212c43f8c6b18aa170c58b8f89042613a478c8ad881230104029800f00ce1c840788993181225745cc8401114218dc76d8c3f1c7a0d14288884b194e27443db904317fa1e7c63582eb1c7614cc219407180a6010400786e9130200943b3854f01221bbc39080f100e224744dd8575083206d461d83450a22345484989d311ee0c2a038c0250a9e314445a88fb036a15d2029c00f00a6259c4ba802500e202960338731055501c602989670082370c029871701e225d4033819d001e121431c8745027a31fc3b9405380a625a4007804100e21ca460486e90e021e0a038c05312d21ca40298969126d014e0078c0900821ba44e08612801f02940078c1f00a62624007872902c5014e00780a50082072410f825500e21d640338041014a003c080819d0e2e014c078848b099601f476a89d313aa31f46e38bf518aa170c58b862d0c5e1fec1098e7f0ee6387c0d986bb038a2642038c0a5043e153c020800f039201c40338101033a1c5c078810300fa061c63e8b170ee61cf44d88254843f0104052800f00a604040e48067033a1c5c0788e3d18fa2c5c3b981010e8e1cf4038900517ee2eca08cc1191265072602080a5001e058c37b89131b162fdc6284163814a003c69541018dd2282c038c91513760f42029c00f014a010402986610aba1ba44d0889280a7003c052804100a62624065807105be279461840cb93121ca2038c041014a014c4c486e90e75014e02980f1001e0294020806700fa061c4e989d518fa2f6c62a8b1700e21c5c0ce82e10ee638747418743036612844a986a080e31ca43748c310cca171449c4053814a014c4c486610cf6019a029c041001e02943748455122a154c60d8dde806709cc103862e801f0294020897f12fa1ba40078434803b1fc442e85f701be298c52583dd01a20b32007c07112fe019c38f80f10e42003c288801d0b7e3b5482189d31af22f6c6e38bf516b209cc4168afd0c5e22740d9821f0b1d0076020897d0dd225fc05284cb1e6a22ac00e854f059215da00ec00f0a2225fc033872101e201c438f80a5027238f45fe87b713a62f6c6e38bf518a609cc6cb882d0c5e24bc0d987b116f1003e4bf80670e4203c4038804112fa1ba438f80a5020601f42df818713a627446bc8bdb17ea31ac5ac862d0c5e22743f287f1001e1d8c1648bb1027a17dc2fc86b50b1e281c555801d0b22298c14680d10489003e020897d0dd202944bf810300e2019c2df871f01e201f40c38d7916b222743f887e50e42274c5fa862d001e17dc35a858f149600ca007c97f00e2019c2df871f01e201f40c38d7916b222743f8872113a62fd4317857f0c5a17d44e8804112fa1ba4052875f0cf239a42f5902f00a6168c00790570022040440a80c50195040639080f100fa061c4e98bdb09fa04e44e88c6b19c60f7429981010a1e454455485fb17cd01c64bf897d00e2010405289d880e3088c079897f00ce1c7c390851102c601c476a904313a62f6c6e38bf504e609c41db8afd0c5e23d40d984e101820e240e4859080e3058c111851112fe019c39080f3008225f4374871f014a132c3d584051e6a31c45bb860f027601c4455831713a627544278bdb1b8e314c0318d9704e609c41db892f03660e741ca85b30f51058e4bf80a517f201044be86e90ebe19e40b18c2a84470104052897f12fa27fc078871f0e421ba4081806700fa061c4e98bf50c5a17d414e8e8305920ffc5fc8222819303244dd429d8dd2040c1ff8bf9111e1d7c33c86671a2a2c842de88df06822ab2052c0a5008225944b8897300e60c4a052c97312e2010405280f301e227fa052c97300ce01044b289710dd2278c03e82a5030e274c4e889d51af22f6c6e38bf5199233dc62a8b59014a1d6451188590ea204ec74b889d0bee17e43f287f101be37745038e0d0be20b542bb89bb09aa090c114829d22160ed40ea8df88be3037c52587f10fca26943ac80230e3a2bac0ec85f09447) (ReplayFast.packedGroup 6 0x27542e1836105d21dd2003c0ed01c2001c007409981ae019c4c380d700ce25bc12880990d1d05be2c2862e8133035c033898701ae019c032800f04aa02043ff84a7030e274c4ea8c7d17b6371c5fa85c319ea2a7c1b0897b12de0a1404c850521520bb42b6851d0a4629b40b78e93134505be033850510e2359438e901d04d5026603280d700ce09540078081030e31f454f896f10fe129c4bd82850ffe27542e1835f062e0d8467a89d11992100c14e856d0a32148c04c83fb02de00f4155858505e2290c83a8f148557019406b806704aa003c040818718fa2a7c4b7887f08061ffc25389d50b860d7c18b89d1199233d41b0897b050a0a742b6851901320fec0b7803d07ee0dcc291813b13a62f6c155844d04d609cc11d871d13563f4c35086cb0bc90aae2918f151aca324c2fc89b8853b0194201831705d2003c3ff808101ae019c1e583c311b60e34090816f00220fec28c829d0666309c516878f0b061c64196429d8276003c238831f05360a8c11d874d13561a843a586d716d50a1603388810cfe2a8c28287e90ad9095603284091a7a035c4b7806684a3035c4bd80668437003c2c0858500ce1424536901d08ba0f9474c817e81af0194343806501ae03cc20180f101b6086c39b8939126e1dd43848c8e8437086c06b806501e6100c4bd80f105aa1dd47518d3b08a611d4269421b81ae03c410d8154844f16044e6421b80ca035c079896f0bfd001e0038aaf0e96330206bc0650d0e086c255800f0ffe1b8c03f80d7030e41ec4ea8c550b8633d4388821504260d845b5869103aa11341968e6513be28b2112c40d1fb1035e10d84ab001e1ffc371807f01ae061c83d89d518fa31542e18cf5153e1c447c58f9706c202144da8c271829035e10d84ab001e01fc032840d1d1e04ec0bf89d113aa332462a8d3d001e1b8c7cb807f1f1604ec3a880d70a62165a10dc0650d0e019410d822502a9086e032821b044b25bc662421b80ca3314007807f00ca10243d1813b02fe274466487510d66086a111c23d0541086e007807f00ca10243d1813b02fe275462a86e313a233243a88cbd1f1633d463e8a6d01ae086c28c8d7b061a07540ec8b030e9623ac3e3421b80ca10243d1800f00fe04ec0bf89d11992275462a8fdd01af003c371813b00fe1d4465e8f8b14da433c06b41c98e42003c371807f027605fc4e989d517b62fd462a8cf509fa20ec7c58d5f1d7e06d66938c29134a20e4087c5f70c5901964c2898300ca03c44bb872f00ce06d4255810f001e1b8c03f806501e203b407087f9227a31dc4ea8c9318aa170c67a89e1042a0d847a6844d1cc906d6087806501e203cc06d800f009e104403989831ecd043e03280f112ee03cc06d83ff13061cdc16a8ea31df634ea032c985130625dc08780650576019c00787370eba162a08fc00f00fe061c4ea8d7918aa170c67a8b59042a021444e88510781043e4bb8065054a003c1e4804f001610444c1825080cb003c03386e300fe1fe40c389d518aa170c67a8f510b02047c0da8977039201cc08f800f00ce01fc0c389d519ea3d442c187f90dc617943638d7916b2257c62a89d31b8e260c16a87371e4e01943ac889d10ae21447a38923134a28ac5b7822506ee0dd442181d50b5a084c24b810e8393047c007806700fe061c4ea8cf51ea216042e18c550dc61fe427781b589562afc10a895706c1047e007806700fe061c4ea8cf51ea2160c3fc86e30bca1b1c6bc8b5918aa047c1e4907b0e221a440249087065a1dac516889d000e203c4068d7e823f003c0338977036a01cc08f87590662104479381791306086c222411f827201cc007807f0dc6061c4ea8c551f1633d47a885810b061fe42f28d7916b22744664889d1306233c49181c9197a047a0e4c6b91f5d06d64bb8480833b019c0078e0d0ade0c0466183eb02f20d9a03ec30107d60da2038c7c910dd014e10781d503b216ea028c6010c5501063b38d84801f0144029891300a2201c02880530082003c038807d096631c41e88bd502c7329c46e86b70f3901f6020800f00a2014c7c9807d0ece026a02ac2b100aa0aba08cc901190a406a04dc913195a334c08c407d80821b0c029800f00a227f438b809a80e301440298041001e06d40ce8041001e014c0288163036a122c4fe871701e201c432e82e703921414111891508aa01f476a89d313aa31f45ed8c55153e2c5c13882130ada1dcc11c81d30a324192111c04100a6003c02881630cea1d9c10fd0d717bd0726038804100a6003c02889fd0cba067c38b80f10bfe369463e8b170ee61cf42288d71082a13444898cad187a10ea0dac8fd1b55058e0208053001e01444fe871700e2058c0cf87470c1e31f458b87730cba06764f289eb200a329c7a089330dee23e45ef41638082014c007805113fa1c5c36188fb1226024404dc7471d2a183a048cc2113b501c60208053001e01444fe8025012212d403886e68123153c12a876712260462038c04100a6003c02889fd0e2e26ec48a893311fa0672028c0530082003c028807113021ba4604872b1ec501c60288053001e010403382851f2601f44ec8715004a37d415d80f3030e39bc4e989d518fa10346e38bf518aa2c5c0458831117e1fec78c894080a3014c020800f01e21c840388091130230240b18c711a0a23740da834500a2))) (q (q (ReplayFast.packedGroup 6 0x1d4079800f0ffe0204034806500ce0b242558049034205a439b875d0f1219fc09e886b0302274c4e889d51b8e31ac2e18a771b0e135c17987771ad505a60d0802700ce12ac082807501e6003c3ff8081068a39240b4813d10d6060402e89d313aa121c2e1892c82d3019c02481688343019c0248027095601a4032810500ea03cc00787ff0102035c3ae86030cfe04f4435818113a2275463585c314ee361c1b0852f0fea135c61483ad0d6905a60338069059201940b4800e8093009c255800f0dc6041403a80f30ffe0204034882f13aa210483d8c5500920c64473821302db1af4674410592de0194034879a81af01a40d04075820a01a403a816d048e01d40b680d7004e0414034809705861ca40e44247857a1cdc0e4ced30ef634aa0e3c00f0ffe020436585a50bc901d64bd807482db0414034876301ae009c30280970c0505a633f847e82471d8c43f855d022b34541258054820b25bc03a40d780ca01d4034897b12de026643f886480eb009c034806500ce0b2420c857d00ea025c7588e250a82114c1e583c3020a0e7c40e88a2812f12ac00786e30ffe020403480f11b2a41ec4ea8319063631542e18cf51f16084c7cb8361010a179417f86bd1ef901d6032841900d2155a013c06900ca003c027807512f625bc3b1809700160af408a8737038e180c03f86e3095207c433f89d113aa31f43aa813d18d6315467a8a9f0426357c0e98169055a14646698247199a311c091802709e60044018893908ae0db418b83d906f20ddc82687950b0628ca04bc06900ea003c032896f0ec625ec02780db082a34846d68cd3198a04f404c88db012e369483b89d50986315403f86e30952084c666846d0a36167204cc7370e69025e032807500d2003c4bd896f082a36b46698cc51a42013c06d8da513aa31542b58c030ec6236c83b84c300fe1b8c10981d30b260ad43bf8ca480eb01a4007804f00ca0b245fd800b1e4901a60328687001e01a40408099227a27542e189d118d61ffc09c806500ea03cc854809700ce035c29384a7170a333437f835f0fea13cc71d88631551025e00780690ffe020404c913d13aa170c85480f31dbe33d462a89d31b8e2f6c37184ab0d8e24b455f82150bce135c2c089411aca025c13886211ad5025e27c8a6e80eb0264039807512f6025c34780d780d2026400780810ffe44f44ea85c3094e0d7c18d83610272149c66684471dbe33d44e88cc9229a27bc0698d651d260a9a069c52702722aec678829a812f0264034800f010244f44ea85c30ffe129c1b081390a4e33342238edf19ea315437186c7042a179c0428581184e11ea03ac09900d2003c04087ff227a27542e18cf518aa019c37184ab0d8e179c0428abf042a0d842c0844d1bad01a60328687012e026409c8065001e035c0798e3d13a2275463e8c6b19ea2a7c0e4852705e215b44798491093a23c40698b850b82026404b81c9001e035c0798e3d18fa2a7c293856d093a12444e88c6b13a6371c09c806300d201d483183b107b20ba418b8bc481a7026400780d701e638f463e8a9f012e0724293856d11e2127424888f305e2275467a89d11992274c6e38bdb00e60194155867f0ebe308412a85e50bce168c2c28ec90cce034c0b6803d069a418c31083b684ab149c09c800f00d201d46b28abb0536094635d837a8393026406b80f300e60194033841f053a1e8c31b81c904a9035e04c807300ca094406b80db05090bc604c85270272003c03f84a91999035e04c825100ca01cc690897b05561cdc39a80d68557026400780970a4e369463e8a9f0ada23c424e849111e612a44ea8cf513a231ac66481390556357c2f285e70b4a16a42c1858513e20e0443187948557149c6d289d11992274c5ed8139001e01a403a8d6515761d341bd425180ca02640398d21082a019c7b38f270c6e03c40e48250812f0194343809701e203cc06d809900e6019414e828592f6035e20a859e812f0194343809900e6019406b8067012e0a14283868e812f035c04c807300ca04e4033818313a2332463589d519ea348404b897b0d1d025e03284150132019c293813900e6003c284850109ea05d47c2855b11b60c3404b843b08c245341998d27185227bc5168a4705560bc4001858508b20c2e521832a855702642938139001e16a415583390e9a1a842c086d70bc10bc60338527027235941854097882a3e142ad891505e21f346a68096861b019420a80670a1202640398f850ab6236c0ba85010a4e04e4007806300d201d4178843b08c245346b289ef06172aec372829a85e310547c289150f9a411a155c005008a116206bc099027201cc032800f00fe1b8c0bf89d113aa33dc62a8cf501ae0a1414e84a90a4e13cc27f8215157e084c0eb81d51a4e29b4614868d1562161436381b7146633043f3879510c6243214ec2d517b10a162828511083e338412ac57904a311a43bf893681af003c04c813900fe05fc4ea8c550dc601cc032841501ae3d9c2548527042a084c4bd844903ae13b426c8d9919c5035e032809900e6348420a800f027201fc0bf89d518aa274c5ed86e3039233840ba80d7095213d47738215157e084c11d82670ead035e2bc8c4b0aea1dfc650409981ae019c032809901e209444c38b8484a3019406b806704aa129c00787ff01020264079840319ba) (ReplayFast.packedGroup 6 0x2f6c6648c6b19ea179c2f280c91e02010c3eb419d80ce0114170871701e2009432e800f00fe009c04a8e831b2a3c9c4e989d50ffa2fd462a85c3023e252c0b3c4af0ed60f02032ccf3008b003c013804505922dd420c806504121a6c04b819d008a003c01382c916ea106403282090d361d841c787371bfe0cf40b38d1a812f1d8410480670a9e145404b84c11376059c32085cb198e3cca0cec027008a0b245ba89650831025e16485771c964372032c0f100ca009c02282c91d06019c0078d951af22d644ea85c318aa01fc38287fd113a1c7c02c848b0aee1ca419e40598ed61df43fe8a911cfe24b41e0818b042a08344f786cd03d10116032802700ce0114039805905aa39bc20c809709163cbc28c828b001e1ff42718d7916b2275467a85c313a233244e98bf500e601fc38f889d119e215c428875f033605b407080ed07de160c04286270db21b34720419b8272003c03f870d0f0e1b0c2f385e5126a076435c82a282db003c3fe84e31af22d6444e885110ae233c4ea85c313a233244e98bf5027201cc03f894b0c5a18bc53d8585160a0fbc0618752812f003c032804500e6016401382d51cde10643fe806709c627542e18c5500fe0d7c18b80970efa1c7c3b58c5f07821cdc106910f03a6152425a8488812f003c3fe84e313aa170c496807f1cfe35e45ac8cf5113a233c428809701c203b41f788730d9a021204bc073001e138c6bc8b590ffa233c3af889d13aa33d44e98bf513a201fc08f86c30f0e1c344a5862f1e8e17344a8405980ce003c032804509c635e45ac89d50b86274463589d317ea2f6c09c807300fe009c07880970832338433f816d0e4220ec06b84fd0926127c69381b5144e1fac18e85a700b105b620c8ce120121dfc73740d7801e138c4ea8c5500fe433c0788cf513a2274c5fa8bdb02721c8427e80d702d206c4287827282d3003c41d8c29036a04163f586ce81af1c8466481d70a660c6438889af041a0a6c366825d1f21025e007806700fe009c2df87fd113a2a443be871f0ed6263c5cb8a7b1cfe0c7424f80d114cd01160328027001e019c03f83ff13fe03c4022848b093e025c747849502761d440bf89d313a227546648cf50aea14646bd82a10b2e07540ec81fd040a1f5c626899a80d3003c033807f01e204ec0bf89d317ea2f6c63e872100d216040d987c70c5e24ac139409780ce0194022849f0926122c01389ff01e20ffc007807f0ffa36544e989d113aa35e45ed8bf51992170c67a8b59012e15d428c8bf91c1a22e469f80f1001e019c03f80d7026604b4082823d04da082c0fe85e50bce0a7c35c874a820b019c6938c9b177e2a1c2898d9681af003c078894b00ce01fc064823d1a4e29b464d884d0f422a1c28988bc819309b40fe829a812f003c3fe80f10e4220ec38f84fd0c5a18bc44e8d27185216144068a270f2a1f2c87f4045804e27fc0788e8307fe0194007806700fe0114747813b02fe27444ea8cc918aa433c24a8751012e15d428c8e0d1af60a8421e81d703b23eaa04bc3ff004e15bc0644069801e03c4033807f027605fc4e98bf50e4220ec3d3884b0c15011601389ff01e20ffc032800f00ce01fc3fe8d9513aa31542e1836105d20114034857507d206b45e784bc80d30ffc0138d6913750116007807f0ffa03c46ca89d50b860d7c62a90cf1af22d644e98bf50e4220ec38f80450c5a18bc44e89650d9a16143e5880d138a21ba032c0270996104403489c300e63c9c082800f0822009c2658ea300ce01fc0788069138604e40bf89d118d6274c5ed8073012e035c0848519189610f445c8ccf035a34fc139826d047608f4032851308ca2a1c520845881af003c033807f01e204e40bf89d118d633244e98bf517b6009c39080190e3e13f4316806503ae14cc232829b07b20f8442e819a812f01a4208802709963a8c078800f00ce01fc03981391e4e05fc4ea8c5501ae025c082c82319c1035e26580670212312c45c8ccf035a08543618a0b129a240a04bc00f00fe03c409c817f1af22d644e98bf50e421c7c022862f0d9a176403ac935113901a60138411099601247514065993629f42564049804e3a0c208819d2029011639080f1001e01fc4e989d517b6315427e8215219e084c0d881d703b229ba013c027130e009c00786dd00ea011402480f3030e275467a85c300d2019c03287ff09562dac85b8a91108224b42c0816c80cb003c024806900ca013c0058bfa80930124022802700d20194033841901ae025c4b6854f1d61035e0328419004e01a4007897912da18dc2a78f850d321da42584075804e003c03f898700cd01160138987008901264c38026808b003c01386dd00d20194033807f009203cc1d08ed50ffe275442090b720f633d435e80450d2211c47d6404980ca01a42a5840d004e003c2ba804910fe2a8c34c8769045e345423b87db11c901264b6802780d20194007802701021ffc03a80f300921d8c0828169094e035c0d082bd0e6e180c769867f0d8604f40f989d113aa33dc2e18cf50fea071c5b585e50b02321c42d8ebc8343009c0b484a7020a01d4079800f0ffe0204417850513a6275463e8dc70b862a7c3fa8edf09ae42a41af856d1ad6146c3bb8aa882d3019c06b800f009201a416487630b250416032804900d221fc2ae80d7112501264b78105004e)) (q (ReplayFast.packedGroup 6 0x216486889d519ea274466489d317ea2f6c079894b0c5e2fb42c2845d0f410116046803b004e101408d403b808603cc007806700fe00ec022806500ea197438a8025057608945ec808b030e274c4ea8c7d1b8e2fd462a8b17106222fc3f684af0ee61aec4a0407580ca009c022803b00ce0b5473780750a9e1d8c104889f022901d6013803b008a019403a829d00920b547378043068a03cc007806700fe2ebc09c89d313aa34946e38c5503ce13ec41880970e1a1c6c0648ebd015a21a414040c99b8e0d141bc882d10c617dc4908816815b2fb43ca8b0318521b343884097808603cc022803b00ca0a74013804900ce003c16a8e6f175e274c6e38831068a13ec69281e713aa33d462a89d117ea04e403a807f0c5e18b447a85850b0217e455481691ac63fec38886cd105101d616a867f051101964be8027008a00ec007806504121a6c04b4065808a00ec01382d51cde010c1a280f300ce003c5d789d31af234946e38b5900ca1ff421381e7113a02b43868927181a0edc34d880f00e902b60078043068a019c07980450076009c16a8e6f175e35e45ac80650ffa227469289d31b8e079c21389d519ea2fd403f862f0c5a16044068075125221543e84075808a00ec16a804300ce003c3af886f0e561f243c386c310810196033800f008603cc022803b004e0b547378baf1af22d644e88cf713a62fd41a281550272019434d885d119e0bec60687e300d31c343ec4065804e011401d815500ce010c07982d51cde2ebc6bc8b5913aa33d44e88cc913a6371c1a2875f00ca1c343c386c3124e0edc034889d07a6066a034c139004e132c033800f008603cc0228e6f175e275462a89d118d601fc44c822c80cb009c01d815509960b540078043068a019c07980450076009c7378baf13a62fd431785810b0a20ec6bc8b5913aa315403f8065113a24d47a386cd03b234c465b820e80cb019c007804301e601140138e6f175e0d144e98bf50c5e04e44ea8c5513a231ac03f88990bb208b2022c967004e259401d8043068a03cc007806700fe01140248073041219fc09e886b030201744e989d113aa34946e38c6b19ea079c41884fb14ee29b46148b030d6a160436c85a70bc101262068e84808b05540398bfa8077010c1a280f3001e019c03f800b0a221c84022804900ca061c82189d313aa2f6c6e38bf518aa09cc13883b7106218b40d980c309c200ec0128c65048a124c50087ed139a077457a403b8086002c1a2800f0e4203cc033807f0a2201140248065030e274c5fa862f0afe02b45ed8273035a371c1dc82e900760edc316881504e213840618239036634940f389d519ea01a416482450a9e1d8c5008a07056224fc082816080d3010c07983450016019c288804500920194007807f030e274c6e383b70e422fd4316881517b609c427080c304e606cc4188d2503ce275467a89d12086358c72d806900ea035c249816880eb17d433f875f1842180449e8aca80d3205427080c3220608a41ca8ebd064626ca032c027008603cc00784cb119a013c87b8637083e0094662887720d21e043db857b05d2152402b4049808a1c84021851100ce0d14079800f00fe009c41789d313aa35e45ed8dc717ea314c67a8b591f5209cc13883b9076e20ec31681b30362030c2708815009228845ae82fd0f321ff4497889d121e16fc10e4049801e01fc5618a7918de18043f18928808b259439080430a22019c1a280f3001e01fc02281872086274c4ea8d2517b6371c5fa85c303ce09c441883b70c5a030c2708815009231941228a01127e2bd43f58a72809302bc0399102808b2594021800b001e013c87b807300d22202021c067004e0114021807500920aec6fa8f251d0625c42a781ef1e5e036c0b3404980ea009c0218067008a1974007807f01e21c5c024854f019204241528d950ffa1c144e989d51af22fd467a8b591296179c2f2889d0b021dac75e800f0092032401380430a9e04243fe804501e2019c6ca865d00fe275467a85e50e2e31f458b87730d72179c2c090348093011438b80f100ea019c32e800f00fe068420c804900ca36544e989d113aa31f45ed8bf518d6315467a8b171f1202143b9894712861d143a081c7039204bc09a884918262a34139826d09b6144a0e4c00f00fe0f7c1f0880b063a0c6c4428bec838f003c317862d0b0a160457590a507be0f84062881514c5012620c8075004e010c1e38048834325c40224075808a01d44be80c9808a003c20c8ce10d32450a03ac96700890196021854b004e15d41c889ba8087019c022865d001e01fc013802500860194064833f0ffa01d40d084e313aa31f46bc8cf5162e2d642f386250c4622748888934834301d406d802701923faa03ac00f008a0094013804300ca032419f87fd00ce197403f818713aa31f462a85c319ea2c5c38880850bce1b1c2c081a102ce127c03a876b0c42444457583f5144e0c7487f40758272003c32e807f030e275467a85e71af22d644e88cc9113a01d449185611e0101d603a800e82cf003c03f818713aa33d432e80850b8631543fe8167023d06861ff8e8317f23d541c5891509e209d416d419d91723d22064c1f7008902561f58d588087011401280670cba003c03f802701e21c5c170819d0916025474185771b2a3c9c09c88e10a32274c4e889d50ffa) (ReplayFast.packedGroup 6 0x9c0278049012d02963948e08812f1bb40e889ea80d31bb448384b30e25013e02280490d1e0114024803b001e01fc0c38c7d153e275467a89d118d633244e98bdb004e0b7c034877d0ed6225c045804f0272149c1f083df012e29ec3ca8a2d014a3fb4666832b0bda07548a040a58a0213d404a40978076149c09c800f00fe1a4452183290d9a18843eb826d03fe0a6a04ac93f134a2914693838703ae08ec14d408b801e1a6c3948c0c80d300ec16f80450092003c03f81871af22d644ea8cf518aa274466489d317ea2f6c013808b113a01a402781390a4e025466687390d09025601d85270272003c03f80e90ad6075c14d825d041901a6007807f0d36215449480691819022e01d82df008a0124007807f030e009c3f18899011602363af86691d21013e0278dd88117274467b89d317ea003c34d813b181a0bec034404f87fa15646678301012901264bf803a808b25cc01d4043859e253a01dc02700760124045854f00861a8c2b84043808603cc007806700fe011402781871a4a009c046803b13a6371c0f38c7d13aa3154024865d1f1226345cb8b9517362a9445787c7012e1ddc4d287eb16c2210204bc04301e6003c033807f008a013c0c38c7d1a4a009c046803b13a6371c0f3865d13aa31547c48049162e1c5c4c68b97154a22bc3e38b950ee6272c35d86b90fda210424983530fd60df41da408d809e022c01d8043001e019c03f8759054a20bc6bc8b590ffa232444e404f8092022c2a780270086003c265804f001615c2045c04900ce011432e803b008603cc007807f004a1d6434e882f13a631f46bc8bf5162e2d6404587fd113a210442585a3139e1dcc3a3882a8117009c265803b011601140248067122e003a045c043001e0114033807f004a20bc6bc8b5918fa2c5c4ea8c5513a231ac4e98bf517b61d64024865d004e03cc38b82e109421dcc31791110b0a16043508aeb12a62efc26582570aee151c115889c809300ec02480a50092019c022865d008603cc007807f00161c5c027818713a627444ea8c7d1a4a2f6c6e38bf518d633d458b81e70ee6251c4a187450e82022c0e38777039204bc09a88490c621d2c5f683ad0dbd022e02280670e2e1974007804301e601fc0c38c7d162e1dcc3a2868b12e20112024c1f7008b009c01d804500920294045854f0c75022e013803b00921d2402180f3001e019c03f8045081a0b24446867f027a0604692841f13a6371c0f389d50b86022c24f872d05d6142c0d8877707620d6413b8dc481170114013803b00921d2420682c9111a19fc09e800f00ce01fc02180f310d6017420f818113a231ac53b8d871a4a274c6e381e718fa30a45b380658d4222bc3e34049804e00ec024806505aa1cdc03ad10f0a9212d42bb4065804e00ec022804900ea04e402180f3001e019c03f8065030e34944e98dc703ce275467a85c313a231ac5ed808d0eee022c3f5831d15220d7c1ae82ed075a0e9c1ee87c920ae178c310834c8117010c079800f00ce01fc0c389d518aa35e401d8bed0f2a26945c1808b0e3a2c0c48586cd12a614b41ba823d09f21392045c04301e6003c033807f030e275462a89d317b631f42508e3501150236013803b008a012403a8139008603cc007806700fe01940c38d2513a6371c0f389d118d6398c0468379076a0bb404b8e3b07ba14cc18d8df90bf635fa04bc84b10c606fa046c04301e6003c033807f030e274c6e38e630e5a04e44ea85c318aa27446358c7d0076009c554808b0fd62a441ae8c9b05da2d7445787c7011a1f240be408d80ce010c079800f00fe061c4ea85c31522274c6e38e630e5a18fc420408b801e01fc0138795134a30a44a98b6f08e61b34469407590fe0fc2032c8cd0c6e107c3c085788093009c022803b008603cc007806700fe01cc20680491d1e04ec3a8817f13a2332403286b3015d01962658f21174e1e042864045804e00ec021800f008a1d2478784cb009e002c15b404580861d6401d800f00ce01fc013882f1af22d6402280650ffa227442583f10b7e109c16a8e6e80cb0114013803b0996019416a828a80cb009c01d8045123604e4021800f00ce01fc41789d118d6274c6e3875901e6398c03283790b0e263c1db8533052a2e5a032c0270076011448d8043001e019c03f882f13aa33d462a89d31b8e03cc03a871d011601944c78583172e179c36689ca81171c743ac87ef0fc626a458186cd03b2083c0d78267077501d6021800f00ce01fc41789d301e6009c01d804512362fd44a5806516fe2e6c4c74065808a010c007806700fe20bc6bc8b590eb200ec013889d131e215c4f340458086003c033807f105e35e45ac8759011a01140aa87fd21a222744298943128a019400780430eb235e45ac81550ffa227442c90d113aa33d44e98bf51b8e03cc03a8afd112221ec26c910280eb214c42c803b00ce003c4268bed16022acc392869f0b021b645e040658086003c033807f105e274466489d317ea1d64079894b0c5e18b45f685850b02117415082a30186358a022c00f011a010c033807f105e35e45ac89d518aa274466489d317ea371c3ac80f3008a1ff439690d1113a21644a1894500ca1c7403a8afd112221ec27c910280eb214c42680ad15d608f40c840658086003c033807f105e35e45ac8759008a1ff444e894510a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4e471e85270002274c4e88c7d12fe2f6c6e38bf518d62a7c1db856d0032017c0408fe305da0bbc6b5808f1c7621a45c2405f8076007c29380070a0e003c0798e3d18fa2a7c2b6801909160d144e98dc709f627446358cc917ea04e400082e912fe009c039804f0dda1a541838c7108ce3fb439088dd0546212c316805f0e7a17d4323867f0ccd007e00f800701e6003c0408187004e045463e8a9f0076141c076856d009e274c5ed8bf5068a371c42f83b710621234183808f800e03cc39084fd011d03b600f800701e6003c0408187009200ec283834513a6371c10b883113a233dc5fa8027009e1bb428e85231e2a30a45238bbf01da2e1416780ef0b02041c3868615186a444c3504107876e18b447a836481db00ec291851d000e03cc0078081030e274c6e38831068a141c1db885f17ea1c84047c21b0749007e013804f099e1bb401d80070a0e0d14079800f01da01242048e8f16ee04ec18b800103060ba44e989d106e22f6c6e38bf500c60edc08a83070e42023c1f2827111ea119c00f8ffb072903b6013804f0076001c283834501e601242048e8f027600040c189d318fa2f6c5fa8a9f0ada045428e8523039e0c1a027c03b000e141c1a280f3004e003c03f897f03e2274c4ea8c7d1b8e33d454f804f0272149c27d8ccd188e17b424784a506a21b6436686a0809f013c01d8007068a03cc00781f113a6371c42f8c7d153e275462a89d119ee01fc28384a51062085c177856d0a3a148c78a8c9b08662efc4ee8b5d170203b40778581020e3994106821503aa076414c85cd12221942083c00f022a001c01d81f113a6314c5fa8bdb0a0e0d14079872101d223d448740ed800e03cc007803b03e2274c6e3883118fa2a7c28384a50ada148c28e8c9b16ba27745368519068a217c177897f00fe04544ea8cf518aa314c5ed867f1856242407488030d86084c38581d5110903a6013872114ea0f92047c72109fa00ca027c03b12fe04546624007800e013c0478107023603c407480e1804e003c75281350073329c13e4007801e00e4040804f011e17fc89e89d519ea31544e88cc9023603c407680e10076149c09c80e9094a197425787ed1e0215340ea8abb0e8e001a0aac84914d9046e0aa811b009e023c083813501d10556027810701d2023c013800f0d3222840aa8ea5194d05560078039010200ec0c389d119ee013c04785ff027203a43a3885b023631f458b8c6b19921c5c88887730da23dda09ac03b004e30843b28db913d610dc21c891512662f7c10f88b70c19046e0078039010200ec0c38c7d153e275462a89d11992274c5ed8027009e023c08385ff0a4e04e407484a505ca19742578f010ada1c440d684490236317c27684d509b2136c6718abb10961cf468a8bdf0abe11d476889311201046e01d871704ba13d4092410781d203f64c0803a81d3023c08d80f10d1e046c07880e9004e023c18340e9823600ec01c800f010203a466e89d518aa2744664813b094a041c29380fc8237023c013811b012e00ec01c8135093212342458107004e046c376800f010203a466e89d317ea2f6c6bc808f060e31c439084fd118a20ec0da87eb063a21a42d387d2826b00ec0838527004e046c3768039001e0204074813b199a142416782650431046e074808f004e013c08d810713162e5c5cc8b9f15e61a3c09d800f007600e404084a50a4e333466e89d518aa27446358c7d011e009c27a833312a611bc23986cd10d2234a08dc03b00721294007808101d233744e88c6b13a62fd409d81070a4e3334492892709ee055441d862d0c5e1e4c43485f90b0a2d1a083c08f009e17fa07ecccd0a0613dc07e40e9809e023c06bc67f0461023e039804f011e045450e408f822a013c01c800f0102035c66e89d317ea1d4409d8073004e29444258875020e0174535879f116e17dc49f893907ea2d0c38688470c5d00e6027800f082a03a47ea8027011e133c02786ed023600e42ff411b809e009c04784cf0dda01cc08a81ba81fb046c07e408f8076013c074808f0bfe149c007807f0276105409a88a282ab003c03f817f13a62fd401d8ccd124e1f64366845e826b10544258ca719c60c14898411b83ae0754304408f80e6003c0278027082a0454528887507da0c14264808f06d504564b4803a820b1c842848f9081d3013c20a914301af013c039888114a102b64ba803a809f00ec4c4804e814b075c597404f808a013c07880490d1d013e01d8989009e00ec0078081030e35e45ac8049015a31f454f89d50b8627446358cc9008a035c29380d310ba0292069c03b0a4e04e400787fd010211bc44e83df07c21df43b587ad063a0c6c4d28c3313da349c27080d2814b009c052875f0dda003c3fe80810076212c42884e706be0d842b6844701d21e7c60b8aa909ea1cda074c9131c5a1e7206bc027015a011402480d7001e1a6c02480270e522bba06bcdd901871bb42ac84c711722dea056c03b131200ec007804f0102061c4ea85c30ffa15cc2528d7916b231f454f8c5513a2332402280ad0272149c548856d088e030c0b6811f0de61b342b18abb119e3eba061c00f0ffa020401d88970f5902b60228027009202b40618bb68193003c31586450bc5030e024803b05be022a056c045004e01245db8045004e012401d82df0119013e01d8989008a) (q (ReplayFast.packedGroup 6 0x6b42218695100a1184233862918ba0efc15185f50d861cf43a38d61177a1c8a045c007003e00ec03980438a0e141460f403d800e003c079801f1c7a31f454f89d11992274c5ed803b0a4e04e40398001004e3c0401e856d1302122c24789170e2e2ee201ec03b000e003c079801f1c7a31f454f8527188e000409c89d119923c0403f89d518aa13cc2b584af0fda075c0ea868d185206dc350401f8086013c00f8007007a0004079800f0102061c021804f011631f458b8a9f13a62fd45ed803b0e2e12840719111015e15b4619848d14da2c0c42486d117dd02be00380f3007a003c040818713a62f6c0008043009e02bc045871704e231f458b911104e6038c2508dc70076148c14987730da231bc35089dd1852363c39687770251022e045803a815f001c01e80f3001e02040c38c7d162e2a7c4ea8cf518aa274c6e38001007619742528085042608540ec80af0ada147414c87731a16267438787770c42255c57586df134902be007803d010200ec252800701e6061c4ea8c550002197410981d903aa085467a80850e22170c4e98bf50a0a13cc27f8cff1a4e26d46988ab306be0d6473287eb075a0bb46608df70c55022e282801e80bf21fc489895a809f03f40004043815a000201ec001072e00ea00fc0271226389c45b88b9104900060138001007a010c376801f0e6e0b3c1328786803f013c00f800701e600f471e8c7d153e274c6e38d790076149c0398001004e14147f18c3313162e5c576805f14cd013e01380430dda007c003800f01e600f471e8d7916b231f454f89d50b8627446358cc90076149c03980010eb21ff4069808b119e212c28284e70ad9010e01e80070076007c212800f010203cc71e8c7d153e27542e189d118d6149c09c80730002009c252856d0a0a13cc39b90090ffa161c179401f807a01cc0008027009e023c00f8042811f1cdc62f910f0972244c5ee875b1775007e01d8007001e03cc01e8e3d18fa2a7c2938c471af22d644e88c6b13a62fd46e381390eb2161c00f856d076e3a2424783750866349c2f68ac516fe233c44e89230c0221ea027c00701e600f471e8c7d153e274c6e38d790076149c0398027000214142b6848b009e262c5cb8b9f15da017c2f686ed13d631c4259891302c5017e1ba8e63047a13943bb890a809f001c079803d1c7a31f454f803b0a4e14142b6848b1af22d644ea8cf513a62fd46e3813900e6009c3ac84290f6e398c1748441009e1bb434a846118e2237402b404f81e600ec3ac8e630a0a0edc007807f091e3e8c342403d804e000402786ed00be023c06480bd0e6e0b3c5c28787186a1d6c09d800701e6003c040818718fa2a7c4ea8cf513a233244e98dc7007614ac0578d7d0ada0a84218824103a6122c27082351c6e0ec405482ed06a600f46498d471d6502f6064800700be03cc0078081030e274466489d317b6013c01d80bd0276030c218842f0a3a08f414d82510541030e013800100be023c05e80c30192001c079800f0102061c63e8a9f0076046c619856d091a22a44c5411b804e000402f808f017a030c00380f3001e02040c389d50b86274c6e3804f0076148c077848b00d103be007808101e6009c4c58b971736299c39682eb0eee1e3480640ed8fd62692061c13b000e03cc0078081030e2744664803b0a5602bc3a88222817b023c013804f0dda000405e875f0186285205ec08f0cfe0324003805f01e6003c040818713a62f6c013804f0dda0fcc01d800701e6003c040818718fa2a7c295856d091a30cc4ea8cf513a233244e98bf51b8e2f6c2198a6d148a1e84099812d017a37e43dd40c9811e017c013804f0dda0004003803b0a0a13cc39b82cf170a1e1c057875a811f001c02f80f3001e02040c38d7916b231f454f89d519ea170c4e98bf51b8e2f6c013804f0dda000401d8759008a1ff444e808b0a0a1cb41dc83b715fa203c047833b10aa032428b8d310f2a160478a8d8f0ada09ac24690a0811f212c273886f0f960d7a045c0270dda1cdc167878701161d7a02fc027009e1bb400084cf037601140344043804e003c39b82cf00861a6c71940438e6e1bb4021404f804e000401d8007001e01fc0f889d313aa31f46bc8dc70b862a7c5ac804f094a017c2b685190a5618ec046c03b01e6003c3ac87fd08560edc1af889d06e62cda02fc04f004e0004003803b0a0a13cc39b801f00be02bc2a2405f803e0bd2027c00f000e00ec0f88c7d153e274466489d31b8e0004079804f00be023466284091b5a0f9c2958751027615b4150848b011e1354270843b0762229c1748368811f00ec295800f000e07c44e88cc902761d441508d7d040a07640eb8c7d153e311c4ea8cf513a62fd403f80f3004e17b44de8433167a169c50082430d4217e42c0887b1002179a046c03b00be009c0008973176d017e027800f000e00ec0f88c7d153e275467a89d11992274c5ed807f01e6009c16f805f198a0f9c2958d7d0ea204ec2b68c4703ae07540ec820503fa0a842cb8bb9050e1f5c12c86c713360be457b85a71001017e01d8027000225cc045808c809f00ec2b5800f000e00ec0f889d519ea31544e88cc913a62fd403f80f3004e007c66283e71afa075c0ec8cff1606160436c86f30e45007e003803b0a0a0004022868e800300ec00380f3001e0d14283804f003e) (ReplayFast.packedGroup 6 0xec282800f03e231f454f800100160184252856d0a3201fc4e98dc713aa170c6bc8b59011a0bd2003c02700921bb400082c31b2201240008027107e001c045803b001e0204078818718fa2a7c04b8fe313a231ac4e98bf517b6000401c80270092154409e86ed05861c844b483e504e220ec3b181ad0472036c2458019133208dc0f58cd90152013400882b10a3202ec2b2823f19c60f644318a6281b703c401d800f0102061c4e98bdb0e4209c411c8bf510760f9463e8a9f1fc627542e180010ada146428d82af056207ac0b880b101ae11340dc836106b2298c3f5831b0ef2206206bc00118c9025e0008039004e01242a8808b000e00ec2848097007613d4280800f010203c40c389d118d6274c5fa8bdb027a0004294886b08de017440d8ce3229a30a435085650b021c74355862900b317e45f340498092000415e8007011600e4104867f027a3edc4ea8c55009e01646ce40498076001c252808b0072009c00780f11b2a275463e8c55153e036c024856d1fc6146c2948634809300e401d8007094a003c04080f11b2a275462a90cf19ea022c28084f50092035c65980e3229a349c4f780fd12522c0a07ec9d518aa274467b803b094a003c04080010fd61fdc4d2886310b617dc32986b90b52174c54040e3804e036c01c80d7196603c401d8007001e36544ea85c313a231ac0458081152211bc3f587f710c6279c4c54049807613d42808007094a003c04080f11b2a275462a90cf13a231ac0458049027a21ac237805d14dd0126024803901b600043b0867f1c0d0126045803b0a5213d428080db01e2001c0078d9513aa33d462a89d11722274c5ed84a5004e02043618bcf00920214109872904ba099c3de893718d2242448c843b08c2349c09289a50d761afc430894881b700ec00384a5001e02040788d9513aa31548678c7d153e33d42e189d318a62fd45ed808b004e00e400085090e4225a41f2856d1fc6365c41d81b10a32146c0b48d27185230845138b67120a0bfc726890906b224bc3bc8aa881ab281408180d38b0a160480e40c980020af409140c3809e3b4a05ec0f10076003c6ca89d50102129462a90cf0c7e0242051c00f0fd61fdc2e987d10c9d024601d84a5001e02040788d9513aa31548678cf5010a3e5c7c487af0262349a045c0390806009c0458da30091022e01c8403022a34f202cc1150f85013e00082bd007612940138a31179d01263948dc31c121e7201cc039003f003c000801e807300ec003800f0102000401c8049009e25840c380db0bf9013e01d84a5001e1ff4040800113aa31f46bc8c550b862a7c5ac805906be15b41eb889c809300e401d8007094a003c3fe80810002012402782bd0e6e0e3c10480db0d36061c3b089d50f0e31542e186c300b2047a027c03b094a003c3fe8081000203c46ca850109ea274c4ea8d7917ea31542e18cf516b20164548914d185219ca01cc001001e00e415e8049111a1a6c3b0816b008a157468d403d80020af401d800f0092223434d876102d6346c4b9855c807300ec00384a5001e1ff4040800101e225fc6ca89d313aa31f45ed8c550b8633d454f90cf06be15cc01c80450ada1d8c235803d0d36013c3c1870d04e209cc26f844d0a79013e007892900021b0c109811319d100f6000855d0ec6009c5d98729182d00e600787fd007602040788d9513aa170c2b984a506be33d462a89d317ea000428084f5136a1b3456c820d035e099c4a582ff184e28845158a730642265c3ca85fb0145001e000803b004e003c00380390aa200f4014883e807b00040038027007200ec007806103f217fa01cc00f0002001c00fc02705861bb402487290f65001e000803b004e003c0038d21003e0af40458038803f001c69084150076003c03f801f0002018406d817911b600f409e81f313a2228c635884b026e14a45f48a3907c100f620a8a51160e21d2003c03b008a001c4bf868e800f00ec007800100c2007c022802702f2012400386890cd9007e01d800f00020184013801f058603546ff8509107d007e000803b004e003c00f803d057a013c690808b80521cdc0ba807384963942027c001007a0af402490ee807b00ec007800100c2036c03f801f030e275462a89d118d614040bc88db09ea00f420a8d21027a228c425813700ba14a467183e106e60c5c56c83c306de0c0c2458121219e083405886a118260c94614403d804e00ec284800f0002018406d807f003e061c4ea8cf518aa25cc2b585670ec6433c354877d1136225c251401f8076003c0008061004e007c15e8dff02ca00e40248737111a305c34d888718d2404201cc03b001e00040308027022d007e01d800f000201842848179077a00ec4b98007804e0ff4000800f03ea113c0d140018076009c007800701e6000400f80731c7a149c63e8a9f00721094027803d011615b46e8848b0d320244000800f003e001c01d8039084a03cc0458dd10d32149c71e8c7d153e30cc7f18b1713a62fd45ed87170942038c8888154815f1b44783409198be30841298c70807b00044c4803a8073003c00f803b00e60004013803d099e26044c48913015e317c5ee8039012102be013803d099e000401d800701e6003c00f808b131201cc71e8c7d153e149c2b68b1713aa33d44e88cc913a62fd45ed81390e2e0b8c25082732222))) (q (q (ReplayFast.packedGroup 6 0x12642b48565100a0f641a785e6808b001c01d8039001e02044ba801f003204f40c289d317b603c438b804104e609c463e8b171fce262434c89d118d627542e18029153e33dc5fa800b000215b428d8dbf000617e405d8629089a0d641b083d70b9e194a020c00f0072001c01d808112ea007c00c813d030a275467a803d0ede021463e8b170e2e3f9c078898913021a644e88c6b0052274c5fa850109ea45346148b03168a160431786291012211a01ec00f000e006401d8039010225d400f813d030a31f458b87171302002c01387730d8600f426a89ea807b00ec01c80410932001c007808112ea007c00c813d030a274c5ed80f10e2e01141398c7d162e1dcc368803c80830114003803b0072003c0408975003e006409e818518fa2a7c020856c808b001c007803b007202044ba801f003204f40c28c7d162e1c5c3b986d113a23f9c4c4869918d600a46054041800e003c01d8039010225d400f8019027a061463e8b170e2e1dcc3688fe701e227542e189d119ee274c5ed856704e60104226835906c20f5c0514041800e00ec01c800f010225d400f8019027a06144e98bdb01e21c5c2b382730a3600f64c4869913a231ac014800b000229b480e8a050b0a040a014d09b08dd0066003803b12ea260400080270eca026c003803b12ea002c4c08765131200040138a151106334a005c0070076009c0078019005201040f88c7d153e00f40058045094a109402389890ada374462f8699184236c2023c00f00fe001c01d804103e2275462a8045094a1fb42578029084a002c67a85c313a231ac32e800109e613fc02385210632076c1ac8dd105da0e8c34c83d9025e429482689e1156a20f40e14045801e01040f889d119ee274c5fa80f30052001c32e807f008a1c3c3b6804f009204f412c885b0b4a16a475e878d10f616544884049809e001c01d8989003200043b48048809f001c022870d0016003c01d8041007a00a400c8001004e15ac023804d88c2443a022c00b000e1974007803b008207c463e8b17007a275467a89d118d6274c5fa80f3005201fc00080270ee6262439e8723008a01247f388f5027a0fd443486910b5e0f82024c02700160064007803b008207c463e803d18be2a7c014800118420e6c6d88901091615b2022c00f001600ec02081f113aa3154014807f000e000427f856b008e12bc3f681df1281002e007803b008207c463e8b17153e275462a89d317b603cc00380010016141438b806104e21294024404180760064003803d13120114398802718be000460b8c69194e0102022c03b007212940038001001e03c438b896113a6275463e8bdb18aa2a7c58b804504e201262b682390a321c9a022c0070cba1c5c007803b12c231f458b877300fe00e425289d518aa1fb435d8cf5010a3e5c8678f890b86000427a8ad91bae0d6201cc03b0032001c00789890e0d00a600c80070002009c01e80290cc221fc62f901a8053003c03f8007007600a40f889d518aa00e425287ed03a631f458b80f3003200042ae865d0a0a0b9c38b87730e7a204a01ec03b1302001a01cc03b072e001a014c019003f001c00086610bfd0066056800680270d1442f4007804e000400380130dda181c3958007804e004c3768001058600a43b18e910076001c0078019010220bc63e8a9f0a0a007c7f180f313a62f6c0138001002600a405b870d04e2371c1a2883109f63e0c06b401f800e03cc01d800f0032020441789d317b614140138001002600a405b870d04e2314c5fa8dc7003e15442ae887f013224141a28909076e18bc49784e10b021e643d281068053045439480130002009c07a401f8026007a00cc02700260004003803b001e018400581a5000e00ec007800100c2002c01380130dda04543084013800e000400781f113aa315400c82bd007a004c01480450076129400781f118fa2a7c4ea85c313a6371c03f80f3068a141c27d8fe30071011639b80c2805300ec00984a5007a000400c82bd001e001c0f88c7d153e274463589d500fe03cc2948115008a311c2b6888d0cfe04f4435805d19c611bc40d8cff20c62c0c0db8276802700f400c80010076009c00780130412012433f8029011d012600c8001004e004c10482bd0076003c4bf869b0e6e19a47694013800200ec003800f03e231f454f803d0a52311c4e88c6b00320af40138115111a011433f8d8701e621ac03f813d00ba0f8456c824b0e6e275467a8c55096e09fc0d68013041a122c31e403d8032012401e80c88093000400c82bd0076001c00781f1009225a439b89d518aa013c86c4049803200ec0138049019225fc5db40498002006415e803b008a102408a87371b5a01ca00cc00f000e00ec0f88c7d153e27542e189d31b8e01fc07980010016141403084a50ada00647f1851b0a5200e407787591cfe35aa01cc345105a35ac3f582f2803300ec0038505001e07c463e8a9f0002002c03084a50ada14646bc8b5913aa170c4e98dc700fe023400c887f120a2424449803b0a0a003c0f88c7d153e00040058061094a15b44e98c5317ea371c5ed80f3068a1c8441d83b701d209c431680c109ba2d7440a8a410711006601d800f000e07c44ea8c5500fe00040058061094a433c2828c7d153e15b42e189d119ee149428f8947128a006404880bd0d9a028c2974019800e) (ReplayFast.packedGroup 6 0x25cc4b481850a561d4406e809b026603f40d4818502ce048c39b87890e061c0486f4167894a141407d856d15362a6454e8dc71992170c0d281c703e9026e055897312d2066c04d81338262059a04dc0dd015625a40cd8973030a001c07e81a9029605a404d87510faa03ec282852b094a15b454d8a9917b6371c6648c6b19ee06540c882a314ee0f846fc81d9063a0ee45dc878d0e3a063206ec0ab12e603f40be40ab82d2066c00380c103b6037404680fd02e20574055819281bb086c0cd81db00ce05a400381330eb2077404187fd113a2d445ad8b531b8e28fc67a852f152224a401381ef0e6e00b406e41dd8336086c0f341338336076c0b480070436030403380c302662dd469d815b07c61d4429c814b091626ec26a84eb03ba020c3fe800f16da3b3418d831d0446427c6fd8155182609cc5048a0d141e33dc62a8ad30caa433c4a587d084471ff403380830346111c2258361146a170c51d8cf716a61f1c467877d0f89086e4b2808882d305a44b9816282d305a40cdc96f01db25ac04440078436088c003821d12e625a40bf813b05ea00640cd850501f61294294856d15362a6454e8dc7199231542e181c70236020c86781a503ea1d3c5818aeb20821fdc07641f5810606540c881f5204106960d7827682371e8c37481a502360c22003c21b12d625bc4b18225018202341118d3b02b6001c6bb8e24844b02347474223843608744b980d70f45087610d813d12ca06da10dc97512e204f210cccfd03e508361d983b10eee082e3c6815717d908163fb87eb069e3da41ed41ff8b9e18aa0fcca3f137e0d641d183da83ef195c32781430bee31020fac7f70fd631020f9c5a50d8a17920b3c72902cd07c605e80c316e907be07d8e6314dd07a60408cad126e38347aa838b1939079e06081dc8327030c0c941dd822e1ca45e641db81820204740810a83a30ec41ba83770489073e07980971a8107263f58990838f0de43bb83b683870464098824e837f140459941bb89ea230a0dbc0c1023243a20dac143192504ee394813a83571e3c3c68d6a8353025c670410f8ed6043a0d3cf891b02061a0d2c11721d104ce08880990186042c39b8efb0265053e0a78a6c8347318c289418581fa061201cc0a301ea00e20d0c1b3007d066e09481191119066606b80f319c1065e0c88f97032a40ec27a85011df1065609f8f9e832703f46704191828a347a0c7c005115906363e88aeb156222ca0c4c0330771061e07d8e3480fb036c265901500fa38320c1c5f903050616094888c82cb07642d281551a4e29b44d2801f0bee193c56d8ae317b627ec50f820f05460a7c0d7825f02f6051c1a640e18b4a1b340ec86c0805300a407041558bf23e840a0825a829f007c77389f9136e044c3638be6826f17dc4d44107820e18bc1138a448217030469d403b96a633d4089402f8142036c245802f0952053c000402f81b6045c09886eb026e00bc01d40c98b060bbc2d840ab80ce00b40b280ab1cf620cc064408981fa0234670404f81ce0ddc1db40398112013c0968155021600e201dc117014200ea0c1c1410ca906060a28cd682ff048c08c8e74818b0edc31680c50451001e0468067000e3b1c0ad4169823a05a20bec08f19c1029e82b823b17cd000600080a682f300044714177800205da086c001021905d6000886c82e30004364416d80020c42015c001005505ae0008e04819b00040664169800213320a8c00102a1059e00086e0805b00040164165800226520b1c0011175006e000801a80b7000402d4161800221e20aec0010b69056e000912282b300047eb4089800202220aac00116ad054e0008670829b00047b9413d8002452a09dc001049904e60008dcc826f00047714135800239e2099c0011c6104c600082d8825f00040ad412d8002054a094c001058d048e00082d28217000408541218002313a088c0010221047e0008412823b000420e40878002021a04fc001013d028600080a0823700040cc411980021a0208bc0010d250456000867c81fb000434b40f580022f22079c0010d0503c6000819481df000461b40e980020afa04ec0010139038e00088e881c300045d040db8002101a06bc0010841032600081a68187000420b40c180020b7205ec001058902de0008894815b000465840a980020b2a051c0010571026e0008c008133000416840978002103a048c00117e1023e000841a811b0004211408b80022c2a040c001081501fe000815c80e700040ac4061800232ba02ec0011889013e000814c809300040c7404780020622022c001032d01060008192807b00040c6403b800206a201cc001035500a600083c4804f160436c85e6803f01e40368be6803300041e6400f8d9a344a005c00105ba105c5ba40078002009416e8d3a8003003c013803b0002001c005801f00321a644c0898912ea37440148039084a133c13c8c5f023100a6003800f00321a6401d8dd112ea260400f800b0002009c2828c5f007a1094030875500521d9c29b403d800e00ec4ba8989130200042ae805e807300ec00389751312003c00c8699213100a6000800b0239007e0058007007626044c4897501c200ec01c800f0102001c4c48975003e006434c813d030a274463589d5005231f458b8cf513a62f6c005800101e21c5c7f3803d0ede01041388273008a)) (q (ReplayFast.packedGroup 6 0x33d4319829b07c2301c3a680888167186c30f81ba814f001c0a58bed134a2d8c5b788af11aa024c56e8adf01c21f1c581409397da0bec48683f50db21c74358405d8296285c52d8ab915b6017414d83e1180e0bec044c1d504021d2c52140878296016c24d85270bda2d9c3ca88af0b4e021c044871d0c36347409d40898936123c536814b0a4e022456e8adf19ea1f1c09d408985f6194c58186170db21ac2043ca5b15b61a9c1ef4069801615ac001814b0016003c02d848f0936149c03488cf16a22d6c5a78b5317b6287c4df8cf719ea0f8417d808702761a8411e8c07135a0a6c0ea82010e960c2a043c6d90e3a06cc08986c71b5101a600380030296002c007805b091e149c08087e30fde00bc26a823d08aa1b0c02e8bdb00d209ac13780f701ca1c7430e8d630536286c50c8adf18aa194c2eb820e80d308f43f787e3029606cc0fe829b14362b7c52f890d07be0e0c4d4405d942e296c14d83df01a207541c18af8805f1fbc3f1814b091e126c29385ed1a4e1e5451785f7005e2fd402e871d014d01763f787e30bda1e542fb85270c4e1604053402f94b62b6c1f082d70ca5000e0808003000b001c3474003800e003c08080050006133c0344005800e003c080800b0dd2115448a80cb1861000e003802f001e040401480fb001614143ac80db0006376407785190ab2154c2b688b9098a2a6c54f8dc716aa0ee444e82e90f720dc404385c6800714143ac805d0e3a000c44e8b5116b62d3c6e38bf518f233dc2b6808901660014149828f0b4e195a044c50501f60edc26e83b90f220bdc43d8f15017217ba002c0c70165000e07d85050eb21f8c3f78003086210bc28e823d0ada2a6c6e38889076e0df451040038fde1f8c07d85050eb2024c2b6852301ba2f6c6e38bf507720edc0448003000a08ec0a0837f01662b8c0244089811208a44fc85f715be18ac063820704d503763f787e301f61d644fa8adb018e02cc56b80dd000600140a085f9009207fc4eb40dd818e148c07d850501120edc52a8a1104d606c40d78f1514da324c0a3890c816703ec2828a1314ae09ac1dc81b1035e3eec78a409381f62a6c54e8dc717ea31541db8089047602e40598092811308a42fb80890c55017607d85050eb2046406e889d16a22d6c5a78bdb1b8e2fd463c8cf704e2041c02e856c823303ec282851d094244342b640dd8fde1f8c07d85050eb204644fa8a9b0ada148c08d8c290362061c06e8a0f15a603fa08ccdc717ea23d4062402f800e003c080848b005e0464034402f800e003c005802f08c50466003800f020204dc3af8dd9023201fc447866b0ab222e44aa8de28277123c24d85ed14da1a843a6892902aa007a09bc0070016003c080802902661c342a240a7891e126c2f686a10d9a029a099c48f01f614143ac8133113a2d445ed8dc717ea12840c44133891e126c07d85050eb21f8c3f7811b145617b411e84a10cde283c17e8ad302dd046e00380fb16e61e5446a88f515ae2b4450980e1177100a600380291276154c1c589151bb613c2080c97f001503fe3f787e301fe177400f81370c4d03fe77386cd0fb203948678ee70fa2176431340e18e9a038206ec00501ca09cc69a8818818f0a4c14787c4816f001c06340298156036c01483708157001c1818305060202dc445832e814f1d340b2409b841e09cc13781d501ee3592044c5dd0bb23b9a02ec28f05f5005e773801717ce0bf40ea8866801f003c022c7290089012617d8ebd1222194a022c0071a55003e4bd800b800e019c060805d001606dc0ed810102d2020c02480c3011a1ff43ac889d16a22d6c5a98dc7147e33d45488027001e14bc494888d03de011439b82c0801f019c041814b005a03ec007872d03dd0126003809a8017001c02e80c100ce0224005854f023604cc1a280dd01fa046408b80830ffa22745a88b5b16a6371c51f8cf5152214bc494802703de39bc0248045058203fc3bd84b51ea50226033808901fa046408b80ab0186020408e802d0e42029a044c0070182019c606870d011202ac061808d0102047439580a781061ff41a2889d16b628fc2978a9116a22f6c5a98b4f01f614440d28bfd1e6e09c45dc8a6d0b56029a085c0071cdd031e47d8f568157001c02e809b818239ba044c00700ba030437482a880bb001c06080c70ec603740448169027603f403380ab01061ffc04d805d0a9e12ac08580c300921d641598535119d042e003854f021504ee003899e8157045c05540c780ce03040b484ab013604ec07e81170ff21b8c04180ed005a052c0078c75018e030c3ac8c73119e2d445ad8dc713f6239c0f740c7800e0304044816900ce026c09d80fd022e03b401687f901061b8c63a814b0956056c085851918963b3421e845708a60c7446380fb0eb23cdc46784f916b2053c1bb823b0bf2031a0b4c007023a15e209dc08901571ca405541338182047468840dd800e153c06e411b800e196202ac0070dfa1bec02a8c50811325dc04440ed800e2fe406ec0811a7502ae00380c11819026e00380c10ebe04643c48729000e030408c875f0f16019c37a8176800f026c003884b12862514055896f12e625a407e8185114a06a404780d710d605fc08d8167027502ae04d80070156087443581da815703b404dc97512da25c40128170800f001c0cd81690156) (ReplayFast.packedGroup 6 0xa600080070006020c3fe80330186003c38b865d0e8e1dcc5898b1d162e2f6c4fd8a1f136e3e2438886c713463594014851917f2052c2cb40298002000c32e87110186003c7c4871700263d542ba84d50916068c77380e504e1004e000801319e5007e000865d00d6430a001c0010006007c0128983000e00a408f8109189622e418088c68053001c1b1807c803f00044c3801f0066066200fc007003e0444019815e803f00043a380290296047c293865d0e2e1dcc58e8b17143e2b7c4db81911e02216c0198c03003e03d2019c989000100a60008003130e00a2001c00112f2000a00fc8a3002f0004003865d1096329c32b81830f3e1d2c2d38bed149e007c2f3400f800e026473740038006003c009c9810001003e00380010996047c22d800f12020e4c1b886f10141003e00384cb023e237c46e8057202a0c0462540038156047c04583ca8003000c07e909b0001002e30a86508007011400380011096000c4bf81788007000442e897f018203b2000c0070016003c000800302521d8c00b80fd030a082464f817d181a0d1428487210d861bb437486ad035203ec82180550106069c28c856d15362a745ed8dc718aa09c47ca8e630426433c63281df209a1a82001c007001e005c07e80330ebe000c0988c6c8007001c005800f002e00cc17a85270ebe03f40be80030a0a0004252856d153a315400984630106059c8678e07000e1b0c10981d91f5d004e28280fb094a149c2b68a9b1b8e071c54c8c6b17b62a741a28721002620c427d82171f2a09cc1778a63036638ec6b18145020a2f9c3698bed11a2271a019c007001e005c07e803302621bb41544033800e003c00b80fd02fa002c001850501f60004252804913fa06a40418527029615b454d8a99153a371c63585c3034a071c01985890fee0bca001c007000501260be8507068a129439080fb208606a4293814b0ada2a6c54c8bdb18d6061c138881b08de3592019c527228d00be6358cf707c2194c2fc8a62802f002c4bf8044800b22747fb88288003058c0058001001e25fc00280070ec604a449d89150aaa02dc7484005800e003c000800b12fe04a4446800519a622e448389010ef6359a002c007001e0004005897f025222343b180050e523a4447b8938800b001c60c8c70800300040b1400382460a22000c001001625fc0024001801e0004005897f000e045c374875b1c0d0006003800101f6002c28287590006149c007897f005e15b454d8a99153a2a7c6e38bf519ee31545aa804f038e0ee4731889d13521f8c3f78a79144200cc0e181750d86005a019c14b05f61f6438e890c805f002c00080030eb225fc07d85050a4e003c01781c3091e00cc11e83751cc601245268a551b8e04fc0a28c6b14222d441ed826b113a06bc3f18fb88067002c007800100061d644bf802f0386123c24d80fb0a0a149c2f68a6d1a4e2b2c019813f028a2f9c2c2805d1b8e2fd40e3805080bb28bc3ac8a5b16a222743f18b7f06562112019c007001e002c00080030eb225fc01781c30bda2c3c247849b1a4e29b407d85050a4e01745bf889d16a22d6c5a98bdb1b8e2fd44fd8a1f19ea013c1dc801f0066009c35087530d9a076446c402f8916002c00080030eb225fc07d85050a4e003c0a58049005e04c437680e3046e08d40d681d300ca2f6c6e3827307721c342208c3501d5019600786ed0262002c50b83390e7a3a4202ec58720a6071a017c7590296012428281330e3a00ba024c0fb1cc6414c2c4402f8a4e00bc467906d027500060038003001e047c08080490dd2045c00080a102da197c22885a08093003c001800b0202019402e804880cb001c034404980b6149c0a580490efa1dac0328431085e13d42b68a9b15322f6c0538cf701663fc2032c0490ed61df40a5805b0a4e021c280807915c62b7456f8a1f137e0f7c1f08095064e1f3c64d8c2901c22d7403240798ed61df40a5805b05f6022404987e30b4e194c30b80a514ba33d42ef85e30db201e40368910814b0f7c05c83e08127269404940898296285c52d83df07c202e404a40878296149c2b68a9b15322a745ed8cc918d633dc62a83df07c20bec04385a70652194c30d861f2289021e3b5877d0316025453d8b03085a28b436c818f065501260a5805b0a4e0124218842f047a13d42b68a99153a2a7c6648c6b19ee31545aa829b07be0bec44e81d5061e1f8c7cb83808093052c02d852701122fd402488cf16b62d3c50f89bf18f233dc1ef83e10ada0bec280808701720fd4052862f0c561c7454282cc814b03dc0728261014a0a6a05cc3270b4e349c3298a470599021e2fb89d7070a16a43a580868093016c0448bf50296149c3f187ef009215b428080b915c627ec50f89bf07be0f8404a83850bee03fc1318269053618ac2c280a481731fbc3f18bf501722dfc049c09316c622ba05cc5f713ae173c043c62704d218aa024c7ef02962a6454e8c6b19ee31541ef82fb061e063c7cb8087168e012438e88c0810f052c04340898296149c4fa8a1714b62a6c56d8b5107be15b417d889d0a021f8c3f7830f012a021e4eb83850bae3b9a02ec0070202003c02e80698cd205d202ec00b001e016c247849b00060404034877d0ed601746938b7f010d01760a5848f0936149c11e805d17b6029c2d380b30ca62b8c56e8a1f137e)))) (q (q (ReplayFast.packedGroup 6 0x28646648c551532007c1088c4719dd00a6000802302961d1c0078025002e129400185270cba1dcc5898b1d162e2fd44fd8a1f137e31e456f801f05420a8c623856d10b6075c28284f319fe28140ab89a70f1a0eac55483d8804f0004011814b0e8e003c0128017094a000c293865d0106009c387802900a22c0c0258c7519fe15b454d8a9d1b8e170c0e3904080971fdc3f5804a80a300040078025002e129401185270cba076478089f70425012e000870f16062bac5f6885b10c6011657189bf1f95009e00080170106008c0a58747001e009425280030a4e19743b98b13163a2c5c5fa89fb143e28fc63c8adf136e007c10a82a11e02311c2b6885b010a05ec41484f3075a2aa41ac4017800e003c06b91430002001c00780d7000619740258027068a338400b80910e1a011200bc0010006012c013800f01ae228c3bb80230296425c0128527163a2c5c50f8adf136e064478080168097003c06b80ac804f001c0008023001e035c84b80270e1a1c54022c71718be4224016ce29000100a6000870f0296003c012800301ce03e430e8d630672286c56f86510b52352a013c0010296003c01280030a4e19743b98b13163a2fd450f89bf18f20a8c0c88f01188e075c41480e701f2432c8318f7e8047001c007801d90fe025c451401380020734007c001130600cc0098023001e00b40a8400f8002008c001800f0eb2197438b80fb11c22ff400e8773163a2c5c4fd8b55113a009c1bb83790b1e037c21f8952803b0004001800f00461d6438b80fb17fa23840098743003a22745a88b5b17b6371c5fa89fb137e18bc3168029008a01ac41b823b017e14cc092404580021d0c00180fb0e2e19744a98e1d005706cc35040298002000c38b81870e8603ec5fe87930f220de42fd81c5076a00a414683490055007600080070e861d1c001800f00461d6438b80fb17fa238400987e50fe200743ca858f14f62b245558b6911a60114317862d0c020ddc2dc8fbd141e30a4529872c808b000438b800315ae2b4c5098473030e30a200ec001001e1fc43f287430006008c3ac871701f62ff447080130cba0de400e850b004e2b5c317862d0bf60114014807700d60d5c6498c130b32349a022c00100060de43a180fb13ea27e45ed8dc714be0ed40e2834b051a00ae14983da805300043a187470cba1c444a98a6d156a1a842db858d00962f9a013c00100061c5c07d8bfd0cba27ec52b89bf076a0d2c1a9835507ba04fc77340238002001c009803300061d6409a871701f6009c5898bf50c5a17d4011811500fe223c83840238002001c01981350e2e000c3ac80fb004e2c4c5fa862d17b612840c38b1716aa2c7450f89fb1b8e2fe4040800f0e8e043c011897d113a212c42a864b005222441b988cb0cc500a6000800301f61c5c3ac865d0f2a0314614849303ae40ac8854023800200cc09a871700061d6407d802716262fd431685f9021e2c744fd8dc717b6004c00787e50fe2008c21f858e804f00040038033026a1c5c5fc80810cba1dcc4be873d1bca00a2009c0010006003c01987590cba1ff4041802b002601140248027163a2c5c4fd8a3f16aa26dc297889d010a17942f388571e8e34c45598e6500a50126000800701321c3438a8074804f000402287fd010619740018c750eb21dcc88880270fe6160449a86a1113a2d6c4fd8a3f137e14bc4a08c29041e0a5c2c44027800201143fe8083002619740018c750eb2039c07c8027113a214449a85e712b22b043008a3f137e2b14297843315ea14b41ba8180804f000400180f901ce020c32e8b5b16a627ec51f8cf50a5e009c2f389411ac6083a022c0010ffa020c32e800318ea1d6438b80fb18e623843f98bfd113a16045368b591632444458140138066004c016402b8002001c00780830ffa000c01987590cba02045fc81350e2e03ec4be87f30b06004c44780290e7a1dcc5898b1717ea2d544db862d113a179440680708053001c46588b48027000400180fb0e2e1d6432e8747106a1dca007c007000200cc00187590cba132c08e800f0e2e03ec009802b0e8e43d43b9814b10ba2c4c58b8bf515be2d54317810f0cae080c44e4013800200cc08e84cb12fa004c00186f10629007600080fb0e2e071c5268a5518d6284413882930522161a009c00721e9000e00080030d0e00044c180038002001c00980030cba0074012808f19c200640b585ff094a1d1c0418527029600a408883cb20120ba43868091163a2c5c4fd8a1f147e31e456f89b7042a27241ac856d10b6021422484db155100a600085270cba1c5c3b98b1d13f6287c63c81970ad9007600080130006197401980c3001e1c5c014810d0e8e1dcc5898b1d162e2f6c4fd8a1f137e2b7c5aa8045029616fc42d86330cae19540c1801d119e1df4024807700d63e1a024c0010e2e004c001865d1f121c4477381a3075207f404d401d8002197438b87470ee62c7450f814b0c662c5c56f885b000626fc4fd80df003a01dc4a94045800e030c5fc8f55122a07a2014c0010066030c0078013000619743fe8083005201142df8051163a2c5c4fd8a3f16aa26dc44e80850ed61f8424586f10091014600080130066030c00787170cba1dcc39e86f1000e030c0858049137615bc48a89b08093001c2ba854307a1011600380c317f201fc4478ea11ea9) (q (ReplayFast.packedGroup 6 0x400180170a0a036407187470e2e28245ed8cc916260ce43b981d30465006e003800f0039006600089810009005e00280010006261c02d401190b6388c00b400f80022624002c0670007001c0088005000602348a140038002260c00080070022001409e80030ed225f40f04005800e000c008854f017a00140468d3a800b00044c1800700061d9c0008007002200140ae800312fa153c05e85771376245429f8932800b004400181710002003c0418011000607c432e87590ffa00140248135119e2d445a98bf519ea17942f386c7022602140f985a71042039c3a540058002003c3fe87590106000c32e871701f620d43f986611e3224d4467803b0009004600089870002001c00880031302317c3b38019033a334a00cc00721f5004e1e7820c8023000400880130a0a262400c4013800e000400880030e2e00cc61080f3027217d409787691b9e168c007801901f6129432e89810026073c041801b0a3215b454d8a9d1542371c5fa8c5519ea2c640e38629042617943b986bb0fd60fd200dc00721e5004600089870002001c4c080330022141404784828023000400780230e2e1294001801101f6006c00f8b13163a2f6c6e38c791f52061c7d3856d1fc6146c5368aab140a040c0d58590803f000407d800f0e2e1294001865d1e32007c4fa8a9b00523f8c0d8818705d6069c01f8a0f00ee01ac4f68a532049007e00087171e3219743b9801b01f6003c252800317b6371c5fa8fa91f4e071c1cc86a116062bac3c68a0717da29644348591020618a428d86430c9215b40178a988037000407d800f0e2e129432e8083034e006c5898b1d162e371c51f8c79136e071c2b68fe3010a146c6148fbf05e5006e000800f0e2e197404181a701f612940018f1900522f6c6e38fa704e2071c3508b0315d6281c2f4878d134a3af43f590410bca23b451e40118002001c4c08033000605ac0088cd3195a22e4378894d11fd004600087170cba008c019816b003e1dcc39e8f19001e020c0be808f094a000c00d812b025a00f40238011004e0094217851b0ada2a7462a85c319ea00e2012c001001e020c38b80030cba00940d88f8913ea27cc5ed81bf04de0cd407282391406324c157831b0055007e000800f0106129432e8b13163a2c5c5ed89fb147e31e456f89b71f2e3e242b68fe3010a146c6938a2705fe0d641eb83d5003d006e000800f006605ac041817d011e008c38b84a5000619743b9873d005a3f8c0138a9d003603c462a8ca9056500b600087171e3219740078083094a000c016842f0a3615b454e8c550b8633d47cb8039a19e084c0428ce90d420c6c5158172805b000438b865d0ee61cf478c800f0106000c01281b11f1227d44f98bdb037e09bc19a80f701ca08e45018c93056a0c6c0a4802b83a63fea012c00f094a00a45368bdb0049009e18c8fe3153a41fc1e5402580021c5c0018a05160606cc19a40238066001c00e400f8006003c05e8168801f00044c3800e803f000438b8003185229b400f873f0045007e32b86550b52016200bc65710b611e2007c001001e26240cc400f8002005c012873d001e14142838989003d003e00080250e7a00cc0078981003f001c06b8003007236b462f8cd3005a314448a893a801f000400780170066035c012873f0006197438b80fb1302374407a801f004e10b40d88187141a283c62a8ad31f2e0854108803f00da27b46498ce90bf216043144027800203ec38b800300522f6c6e38bf51f523e9c1388b030d42009c5148a070f1a0bf40e840298002000c32e89f5153615b428d852114ce30a44f481a10d41007e003800101ae404c00f4025800e005c0218001000e00cc06b8003004a028c01c898118be00b449d82490e62033a012c001001e005c01980d71ba203d4000871701f619743b98b1317b609c41398fa9030e2c5c4db8adf17ea371c58a80d7000600942d280270f1a228c425864f0cae185c0a487230bbe07dc0fd87c10d81009e00080fb0e2e0ee431785e90f621cca012c00101f6197438b87731626371c0e38bdb04e23e9c58b8adf01ae000c3508a070bd21e344518ebd1096195c32781492289008e01580b4803f1bc468340178002003c0198981000e047c8098d71060a231a007c3970001000e000800f004a261c003800f0006308407988a08027067c00040038002001c00b800f004a008c29380030e8e052c01380f500521c3c0098aeb003e1e3430d88a11096011443e40138002001c013800f002e004c014871718be1c3401280230a4e03d46e8814b094a19740ec8f011432244c62a91150422329c0d68bdf0e0639540208282803f000400380230cba003c0128003002e129400f8c7700521c3c0a587470a4e272c5758b0316d2014c67f81d706320ce48958a1910d2015200fc001003e00a438b870f0046052c0078025002e129400185270cba015c0ec8f0100a2285c50c8cc900ee01ac1aa8dc718aa2a641da8211188e0ddc6774057800200a43878747001e009400b84a50006008c2938aeb1606015c67f856d00a62a64664819080af000400380290e1e272c5b4802302961d1c0078025002e129429381d706320ce48958a190f7e015646989c680a715b454d8dc7009e085c649401f800200a438b870f0e8e003c0128017094a000c01185270cba039c07c8d630672) (ReplayFast.packedGroup 6 0x1d1c00b8d27185200445b3878d0fee0bbc04286a511621e5a010c001000a000c00d80170e8e0064006801317ea149c0a580091fce1dcc3688021153233246358cf70672272442d8023104e10c42178f068047005c32885cd0b52169c314820b0c4d00860008005000e1d1c3b986c3003600640048c5f0a4e15b42458c70803f335c1ec8869068e083200ec001000a149c0a58747002e1a8457589ab0636335c52e8a610b862b841ae82ef0021004e00280010006149c0a58747002e285c52d8a9b16260ce47f18c331fce02bc3b9400d800e000c007800918be133c06b8bdd1ae100260028001130e000c003800f003200a400280010006005c07d85050e2e004c5ed827304e22fd46e380090046003c00e8019001a007c0128021086210bc28d8375047e15b429d8a6315322a846358b1910223f9c4028628804300140008025002e03ec282871700262f6c1398dc70012008c007801d0032003400f8021085a0bac0dc83b106ee298c0138a3d16323f9c6df402786b60d643f5806f1881008600080050006005c07d85050e2e004c5ed827300120074010852101aa29b2010c001000a0024011802500422694434800f003a006400687eb1552007c00b85050e2e15b454c8a9d154231ac2e18b191fce009c1ad846f10360bb40da402180020014001801701f6141438b801317b609cc00e89e11406040c2c080210381004e00180070032003c009802981ea279433b4013800a0004004801f002e141454d856d0a36003c00e8019001a3f8c5898a37004603ec38b8fe7004a004c5048a0f14a6009c17583b106ee0f3c1ad83590fd601bc03d8c40804f001c6938a67155226945b487eb10d2169c46b8ae680270004002802516261c5c7f380090046003c00e8019001a005c07d850504e6004c0de8027063a2642013c0050002005c07d85050e2e09cc00981bd001e00740048019001a0bac0128b131fce28dc011801f03920d6a009c005004a002400f80170a0a2a6c2b6851b0046003c00e8019001a2aa4009402580020014007801d00120064006801701f6141438b878d0191004e00280010006004c0128009003e005c2828a9b0ada146c007801d003200347f18a6d1a6203ec38b827316263f9c51b80270da240746c7807b06b1009e00280030002001c00c84bb122a1c5c00b850501f609c4004801f153615b428d800f003a00347f18b1314b61dcc6df85650e7a050c10f884b07b9009600280030002001c00e80e9003e005c2828009153615b428c871701f609c411c8273035a146c0078019001a3f8c52d8023183a07ac0f687671226159445a81591096329c1ee879f1551008e0008005002e03ec282871711ea3a2c0e34013800200140018b130e2e3f9c004801f002e141454d856d0a36003c00e8019001a3f8c51b80fb00c604840588b0d0fd6008c5078ad314a623d4837831b0696004a011c001000a000c09080b10a361c5c6df400d8006133c006401f800a000c0008019002e002400e80e901f6141438b800f091600342468499003e00a400a802317b6371c5fa827104e606b411b86c30a76159405d83b10a3608fc1a983471916009c67a903d162a3f9a011c00100060014007801d01d20064245801f00520024006801701f6141438b8a5b0046146c1ba802504e62834507827715a6294c47a83b111220d1c1ec83db02861862014c0030dde03d42598237006e17ca011c001000e0014007801d00120064245800d093212345338b691a4e2c4c00b80fb0a0a1c5c7f388d70ad200941398a09141e2b4c52988f5004607bc3c68aa9134a1fac43487848047000400a86d10b02008a012c0050002000c58987171fce003c00e80090032122c0068015003e126407481ad046e1b0c4028022803f00140018001001e007400480190916003424c801701f6141438b8063013e0484058801f0a360dd40128bdb1b8e2fd413983b105da0d4c1a38027207a08647f340278002000c00b80fb0e2e1b442c08c8b0c522b044df8810804b000400180050012005c00f83750a360484058800f003a0064245800d01f6141438b8a5b004a283c5698a5311ea0ec444882ed068e1f72012c0050002001c001809f0e2e2c4c7f38009003e146c26a8063001e007400c848b001a126400b80fb0a0a09cc40280230d8627aa011c00500022c4c55c8a5b0932123400b87170ee6179c2f0864d0409007e00080050006027c007801d00120064245800d0932123400b80fb0a0a1c5c5368a05003e2f6c08180d304e5007e00080050006027c38b8b131fce003c00e80090032122c0068499091a29b42cd8003000a000438b800f003a002400c848b001a12642468a6d013e2c4c2b48fe71572296c09080b100c6005c07d85050ee636fc5818a0f0b022b4c2f386290c8e0812006c005000e000c07480e301ae36b41b7816119a61d9c0e581eb03da0d0a004c007000600740078017012e21fc2ae807307f6007c00c805f11be237423e834100c200240068126803f000c26780070006157443f809700e60fe4071809d1f820dc40188dba803b00040018005002e1414007801b0296149c06c80e3099e035c1b78317003a15b454c8c6b1fa100760008003000a005c07d85050e2e006c06c84cf001e035c0718371006a007413985270e8e052c779823d08863664075401d800a))) (q (q (ReplayFast.packedGroup 4 0x40a58747002e002450b8a3715b62c4c4e4885b1fce1dcc36888270ca2174c2ea827a802b15ac002400b800e000c00d800f001202a400c8c5f0016004e04f86ef01ea403c0a680cd0b41002e00080050036005c3a38019001a052c009870f0016371c00e8a99153a2a7c6648c6b19ee33d419c89c9002a007c2d282fb03ca1944434861b0c3a35aa00fc001000a149c0a58747002e00245758e6d0022335c3c68052802b00140018001001a006c293814b002e0054246849900463c1c1ba81f3069e0f6200ec0050002006c00b874700320034009800b1b8e149c0a5856d0ee200540108375003a169400f83b1068e0d4c1ec8f4b03e5007e30e86231969007600280010e1e149c0a58747002e2bac025801d038e0edc4488621134a3af400f401d802e039c07c801c80430004002801b002e1d1c00c800d0a4e15b400a80130ee230cc7f1800b1b8e1c3c0a5800914da349c0118a051606286c2d283391392078c121815706ee013c0e383b1112218841a989a5003f21a455b400b800a000c000870f0a4e052c3a38017142e296c54d8ab915b60ce47f1856d18663c1c3b880150b4a002c2f04013800a006c00b8019001a149c0a580131b8e008458e8b17137e31e47f1856d186600540118375003e2a52011c001136e2b7c006801b0296) (ReplayFast.packedGroup 3 0x296c56d8339139200742d28018803b000438785631cda3c1200ac001000a005c00584f30036052c3a38009002a44442d28b1d162e287c56f83391392006632881e50bf2088467f4015800a000400d800b002e141c00684f309fe005400c8bf5003a052c3a3802100de01ec48883af0bb6174467c877280430004002801b0016005c283800d09e613fc00a801917ea0074293814b0e8e2bac6378b0316ba33fc4588319003e004457181f910c621a44c8401f8f1a1fdc1778796803b0004002801709fe13cc0a5874700121b442c08773075e2c7458b85f9143e2b7c4db89c9048628045018c91002201ec0424019800a)) (q (ReplayFast.packedGroup 2 0x261c00280010012002c4c08003000e054a005c005000e000c00d800f001202a400b800b0a0e317c0098001000a001c00b800b0a0e003427f84f30036149c0a58747002a1c343878019009a006c00b8c291a4e2d9c458801f00222b8c4df8fcb10c6388a00cc001000a005c27f84f30a4e052c3a38009142e) (ReplayFast.packedGroup 0 0x1e000400188a0800300040038c20800703cc000c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700083 : (runProg 6 (evenMask 217) (s700083,get4 s700083 0) p700083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  intro h16 h24 h40 h64 h94 h109 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u106 := (R u109 (R u105 Z2102 105) 109)
  have u107 := (R u109 (R u105 Z2106 105) 109)
  have u45 := (R u109 Z2276 109)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2650,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z573,Z3445,Z573,Z573⟩,Z1230,(R (R Z1897 u33 33) u45 45)⟩,⟨⟨Z160,Z2823,Z160,Z160⟩,⟨(R Z721 u94 94),Z3589,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u89 Z1380 89),Z2065⟩,⟨⟨Z276,(R (R Z3100 u116 116) u128 128),Z276,Z276⟩,⟨Z920,Z3746,Z920,Z920⟩,Z1512,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u64 Z3280 64),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1056,Z3869,Z1056,Z1056⟩,Z1723,Z2479⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 Z2726 113),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z600,Z3488,Z600,Z600⟩,Z1246,Z1941⟩,⟨⟨Z186,(R (R (R Z2887 u116 116) u118 118) u128 128),Z186,Z186⟩,⟨(R Z748 u16 16),Z3618,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1409,(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z295,Z3168,Z295,Z295⟩,⟨Z945,Z3767,Z945,Z945⟩,Z1558,Z2349⟩,⟨⟨Z400,Z3322,Z400,Z400⟩,⟨Z1095,Z3893,Z1095,Z1095⟩,(R (R Z1763 u97 97) u106 106),(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2753,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z632,Z3517,Z632,Z632⟩,(R u25 Z1290 25),Z1977⟩,⟨⟨(R u1 Z211 1),(R (R Z2996 u106 106) u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z809,Z3660,Z809,Z809⟩,Z1433,Z2195⟩,⟨⟨Z315,(R u64 Z3217 64),Z315,Z315⟩,⟨(R Z986 u81 81),Z3803,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1582,Z2388⟩,⟨⟨(R Z483 u9 9),Z3340,(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z1142 u94 94),Z1801,(R u49 Z2577 49)⟩⟩,⟨⟨⟨Z139,Z2802,Z139,Z139⟩,⟨Z679,Z3542,Z679,Z679⟩,Z1341,Z2020⟩,⟨⟨Z251,Z3034,Z251,Z251⟩,⟨Z825,Z3686,Z825,Z825⟩,(R u25 Z1464 25),Z2242⟩,⟨⟨Z341,(R Z3262 u128 128),Z341,Z341⟩,⟨(R Z1015 u24 24),Z3845,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1601,Z2417⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,(R Z1173 u24 24),(R Z1840 u40 40),Z2633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2687 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z580,Z3451,Z580,Z580⟩,Z1234,(R u109 Z1905 109)⟩,⟨⟨Z174,Z2830,Z174,Z174⟩,⟨Z735,Z3601,Z735,Z735⟩,Z1392,Z2069⟩,⟨⟨Z283,Z3105,Z283,Z283⟩,⟨Z925,Z3754,Z925,Z925⟩,Z1516,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨Z383,(R u64 Z3284 64),Z383,Z383⟩,⟨(R Z1068 u17 17),Z3874,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1728,(R Z2485 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z604,Z3495,Z604,Z604⟩,Z1251,(R Z1946 u40 40)⟩,⟨⟨Z190,(R (R (R Z2892 u116 116) u118 118) u128 128),Z190,Z190⟩,⟨Z767,Z3637,Z767,Z767⟩,Z1413,(R u41 Z2122 41)⟩,⟨⟨Z299,Z3175,Z299,Z299⟩,⟨Z955,Z3774,Z955,Z955⟩,Z1562,(R u109 Z2358 109)⟩,⟨⟨Z404,Z3326,Z404,Z404⟩,⟨Z1103,Z3901,Z1103,Z1103⟩,Z1772,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z647,Z3524,Z647,Z647⟩,(R u25 Z1294 25),Z1992⟩,⟨⟨(R u65 Z221 65),Z3005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z813,Z3668,Z813,Z813⟩,Z1437,Z2230⟩,⟨⟨Z319,Z3237,Z319,Z319⟩,⟨Z992,Z3822,Z992,Z992⟩,Z1586,Z2392⟩,⟨⟨Z499,Z3361,Z499,Z499⟩,(R (R Z1146 u94 94) u118 118),(R (R Z1817 u97 97) u107 107),(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z148,Z2806,Z148,Z148⟩,⟨Z691,Z3557,Z691,Z691⟩,(R u25 Z1345 25),Z2025⟩,⟨⟨Z258,Z3052,Z258,Z258⟩,⟨Z883,Z3701,Z883,Z883⟩,(R u89 Z1485 89),Z2266⟩,⟨⟨Z345,(R u64 Z3268 64),Z345,Z345⟩,⟨(R Z1037 u116 116),Z3852,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u64 Z1613 64),Z2428⟩,⟨⟨(R Z538 u9 9),Z3424,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1184,Z1853,Z2637⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2698 49),Z35,Z35⟩,⟨(R Z588 u16 16),Z3456,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1238,(R Z1920 u97 97)⟩,⟨⟨Z178,Z2834,Z178,Z178⟩,⟨Z739,Z3608,Z739,Z739⟩,Z1401,Z2073⟩,⟨⟨Z287,Z3133,Z287,Z287⟩,⟨Z929,Z3758,Z929,Z929⟩,Z1520,Z2341⟩,⟨⟨Z391,(R u64 Z3288 64),Z391,Z391⟩,⟨Z1076,Z3880,Z1076,Z1076⟩,(R Z1736 u33 33),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2745,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z614,Z3505,Z614,Z614⟩,(R u25 Z1261 25),Z1963⟩,⟨⟨Z194,(R Z2969 u57 57),Z194,Z194⟩,⟨Z774,Z3647,Z774,Z774⟩,Z1425,Z2143⟩,⟨⟨Z304,Z3190,Z304,Z304⟩,⟨Z968,Z3784,Z968,Z968⟩,Z1569,(R u109 Z2365 109)⟩,⟨⟨Z471,Z3331,Z471,Z471⟩,⟨(R Z1116 u24 24),Z3907,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1782,(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2791,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z658,Z3530,Z658,Z658⟩,Z1314,(R Z1999 u40 40)⟩,⟨⟨(R u65 Z232 65),Z3019,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z817,Z3674,Z817,Z817⟩,Z1441,Z2234⟩,⟨⟨Z330,Z3254,Z330,Z330⟩,⟨Z1003,Z3827,Z1003,Z1003⟩,Z1593,Z2402⟩,⟨⟨(R (R Z510 u73 73) u106 106),Z3392,(R (R Z510 u73 73) u106 106),(R (R Z510 u73 73) u106 106)⟩,Z1161,Z1822,(R u49 Z2591 49)⟩⟩,⟨⟨⟨Z152,Z2815,Z152,Z152⟩,⟨(R Z695 u16 16),Z3564,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u25 Z1355 25),Z2057⟩,⟨⟨Z262,(R u64 Z3070 64),Z262,Z262⟩,⟨Z897,Z3708,Z897,Z897⟩,(R Z1497 u94 94),(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z349,(R u64 Z3272 64),Z349,Z349⟩,⟨(R Z1041 u116 116),Z3856,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1640,(R u64 Z2447 64)⟩,⟨⟨Z555,Z3430,Z555,Z555⟩,Z1190,(R Z1869 u116 116),Z2641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2718 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z593,Z3463,Z593,Z593⟩,Z1242,Z1931⟩,⟨⟨Z182,(R u64 Z2845 64),Z182,Z182⟩,⟨Z743,Z3614,Z743,Z743⟩,Z1405,Z2078⟩,⟨⟨Z291,(R u109 Z3141 109),Z291,Z291⟩,⟨Z941,Z3762,Z941,Z941⟩,Z1553,Z2345⟩,⟨⟨Z396,Z3318,Z396,Z396⟩,⟨(R Z1090 u81 81),Z3889,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1754,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z618,Z3510,Z618,Z618⟩,(R u89 Z1277 89),(R Z1973 u118 118)⟩,⟨⟨(R u1 Z201 1),Z2985,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z805,Z3653,Z805,Z805⟩,Z1429,(R u41 Z2181 41)⟩,⟨⟨Z308,(R (R (R Z3210 u94 94) u118 118) u128 128),Z308,Z308⟩,⟨Z972,Z3795,Z972,Z972⟩,Z1573,Z2375⟩,⟨⟨Z476,Z3336,Z476,Z476⟩,⟨(R Z1121 u24 24),Z3911,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1789 u33 33),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z671,Z3536,Z671,Z671⟩,(R u89 Z1322 89),Z2003⟩,⟨⟨Z244,(R Z3023 u57 57),Z244,Z244⟩,⟨Z821,Z3680,Z821,Z821⟩,(R u25 Z1452 25),Z2238⟩,⟨⟨Z334,(R Z3258 u128 128),Z334,Z334⟩,⟨(R Z1010 u24 24),Z3831,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1597,(R u109 Z2410 109)⟩,⟨⟨Z519,Z3397,Z519,Z519⟩,(R Z1169 u24 24),Z1832,(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z156,Z2819,Z156,Z156⟩,⟨Z715,Z3575,Z715,Z715⟩,(R u89 Z1370 89),Z2061⟩,⟨⟨Z266,Z3082,Z266,Z266⟩,⟨Z902,Z3718,Z902,Z902⟩,Z1508,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z353,(R u64 Z3276 64),Z353,Z353⟩,⟨Z1046,Z3865,Z1046,Z1046⟩,(R (R Z1656 u94 94) u128 128),Z2466⟩,⟨⟨Z565,Z3436,Z565,Z565⟩,Z1198,Z1875,Z2645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2652,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z574,Z3446,Z574,Z574⟩,Z1231,(R u109 Z1899 109)⟩,⟨⟨Z161,Z2827,Z161,Z161⟩,⟨(R Z722 u94 94),Z3591,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u89 Z1381 89),Z2066⟩,⟨⟨Z277,(R Z3102 u116 116),Z277,Z277⟩,⟨Z921,Z3747,Z921,Z921⟩,Z1513,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u64 Z3281 64),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1057,Z3870,Z1057,Z1057⟩,Z1724,(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2731 u118 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z601,Z3489,Z601,Z601⟩,Z1247,Z1942⟩,⟨⟨Z187,(R (R (R Z2888 u116 116) u118 118) u128 128),Z187,Z187⟩,⟨(R Z749 u16 16),Z3619,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1410,(R u41 Z2119 41)⟩,⟨⟨Z296,(R u64 Z3172 64),Z296,Z296⟩,⟨Z946,Z3769,Z946,Z946⟩,Z1559,(R Z2350 u45 45)⟩,⟨⟨Z401,Z3323,Z401,Z401⟩,⟨Z1100,Z3896,Z1100,Z1100⟩,Z1765,(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z643 u9 9) u45 45),Z3519,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R u25 Z1291 25),Z1988⟩,⟨⟨(R u1 Z212 1),(R (R Z2997 u106 106) u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z810,Z3661,Z810,Z810⟩,Z1434,Z2223⟩,⟨⟨Z316,(R u64 Z3219 64),Z316,Z316⟩,⟨(R Z988 u81 81),Z3813,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1583,Z2389⟩,⟨⟨(R Z484 u9 9),Z3341,(R Z484 u9 9),(R Z484 u9 9)⟩,(R (R Z1143 u94 94) u118 118),(R (R Z1812 u97 97) u107 107),(R u49 Z2578 49)⟩⟩,⟨⟨⟨Z141,Z2803,Z141,Z141⟩,⟨Z681,Z3543,Z681,Z681⟩,(R u25 Z1342 25),Z2021⟩,⟨⟨Z255,(R (R Z3048 u107 107) u121 121),Z255,Z255⟩,⟨Z827,Z3688,Z827,Z827⟩,(R u25 Z1466 25),Z2243⟩,⟨⟨Z342,(R u64 Z3265 64),Z342,Z342⟩,⟨Z1016,Z3847,Z1016,Z1016⟩,Z1605,Z2418⟩,⟨⟨Z530,Z3418,Z530,Z530⟩,Z1174,(R Z1841 u40 40),Z2634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2688 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z581,Z3452,Z581,Z581⟩,Z1235,(R u109 Z1906 109)⟩,⟨⟨Z175,Z2831,Z175,Z175⟩,⟨Z736,Z3602,Z736,Z736⟩,Z1394,Z2070⟩,⟨⟨Z284,(R (R Z3126 u45 45) u57 57),Z284,Z284⟩,⟨Z926,Z3755,Z926,Z926⟩,Z1517,(R u109 Z2326 109)⟩,⟨⟨Z387,(R u64 Z3285 64),Z387,Z387⟩,⟨Z1070,Z3875,Z1070,Z1070⟩,Z1729,(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z608,Z3496,Z608,Z608⟩,Z1253,(R Z1947 u40 40)⟩,⟨⟨Z191,Z2946,Z191,Z191⟩,⟨Z771,Z3639,Z771,Z771⟩,Z1414,(R u41 Z2123 41)⟩,⟨⟨Z300,Z3176,Z300,Z300⟩,⟨(R Z960 u17 17),Z3776,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1563,(R u109 Z2359 109)⟩,⟨⟨Z405,Z3327,Z405,Z405⟩,⟨Z1104,Z3902,Z1104,Z1104⟩,Z1773,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z113,Z2787,Z113,Z113⟩,⟨(R u109 Z648 109),Z3525,(R u109 Z648 109),(R u109 Z648 109)⟩,(R u25 Z1295 25),Z1993⟩,⟨⟨(R u65 Z225 65),Z3006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z814,Z3670,Z814,Z814⟩,Z1438,Z2231⟩,⟨⟨Z320,Z3248,Z320,Z320⟩,⟨Z993,Z3823,Z993,Z993⟩,Z1587,Z2399⟩,⟨⟨(R (R Z507 u73 73) u106 106),Z3363,(R (R Z507 u73 73) u106 106),(R (R Z507 u73 73) u106 106)⟩,(R (R Z1147 u94 94) u118 118),Z1818,(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z149,Z2807,Z149,Z149⟩,⟨(R Z692 u16 16),Z3559,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u25 Z1352 25),Z2027⟩,⟨⟨Z259,Z3067,Z259,Z259⟩,⟨Z894,Z3703,Z894,Z894⟩,(R u89 Z1486 89),Z2267⟩,⟨⟨Z346,(R u64 Z3269 64),Z346,Z346⟩,⟨(R Z1038 u116 116),Z3853,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u64 Z1619 64),Z2435⟩,⟨⟨Z543,Z3425,Z543,Z543⟩,Z1185,(R Z1865 u116 116),Z2638⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2699 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z590 u16 16),Z3458,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1239,Z1924⟩,⟨⟨Z179,Z2839,Z179,Z179⟩,⟨Z740,Z3609,Z740,Z740⟩,Z1402,Z2074⟩,⟨⟨Z288,(R u109 Z3134 109),Z288,Z288⟩,⟨(R Z933 u81 81),Z3759,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1522,Z2342⟩,⟨⟨Z393,(R u64 Z3289 64),Z393,Z393⟩,⟨Z1077,Z3881,Z1077,Z1077⟩,(R Z1737 u33 33),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z615,Z3506,Z615,Z615⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1965⟩,⟨⟨(R u1 Z195 1),(R Z2970 u57 57),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z775,Z3649,Z775,Z775⟩,Z1426,(R u41 Z2171 41)⟩,⟨⟨Z305,(R (R (R Z3206 u94 94) u118 118) u128 128),Z305,Z305⟩,⟨Z969,Z3791,Z969,Z969⟩,Z1570,Z2369⟩,⟨⟨Z472,Z3332,Z472,Z472⟩,⟨(R Z1117 u24 24),Z3908,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1783,Z2548⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2792,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u109 Z659 109),Z3531,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u89 Z1316 89),(R Z2000 u40 40)⟩,⟨⟨(R u65 Z233 65),(R Z3020 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z818,Z3675,Z818,Z818⟩,Z1444,Z2235⟩,⟨⟨Z331,Z3255,Z331,Z331⟩,⟨Z1004,Z3828,Z1004,Z1004⟩,Z1594,(R Z2403 u45 45)⟩,⟨⟨Z512,Z3393,Z512,Z512⟩,Z1163,Z1826,Z2600⟩⟩,⟨⟨⟨Z153,Z2816,Z153,Z153⟩,⟨(R Z697 u16 16),Z3568,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1366,Z2058⟩,⟨⟨Z263,(R u64 Z3071 64),Z263,Z263⟩,⟨Z898,Z3710,Z898,Z898⟩,Z1502,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z350,(R u64 Z3273 64),Z350,Z350⟩,⟨Z1042,Z3857,Z1042,Z1042⟩,Z1649,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨(R (R Z561 u73 73) u107 107),Z3432,(R (R Z561 u73 73) u107 107),(R (R Z561 u73 73) u107 107)⟩,Z1192,(R Z1870 u116 116),Z2642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2719 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z595,Z3464,Z595,Z595⟩,Z1243,Z1932⟩,⟨⟨Z183,(R u64 Z2851 64),Z183,Z183⟩,⟨(R Z745 u16 16),Z3615,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1406,Z2079⟩,⟨⟨Z292,(R u109 Z3145 109),Z292,Z292⟩,⟨Z942,Z3763,Z942,Z942⟩,Z1555,Z2346⟩,⟨⟨Z397,Z3319,Z397,Z397⟩,⟨(R Z1091 u81 81),Z3890,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1757,(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z87,Z2750,Z87,Z87⟩,⟨Z620,Z3512,Z620,Z620⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1974 u118 118)⟩,⟨⟨(R u1 Z205 1),Z2987,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z806,Z3654,Z806,Z806⟩,Z1430,(R u41 Z2183 41)⟩,⟨⟨Z309,Z3211,Z309,Z309⟩,⟨Z980,Z3797,Z980,Z980⟩,Z1576,(R Z2381 u106 106)⟩,⟨⟨Z477,Z3337,Z477,Z477⟩,⟨Z1122,Z3914,Z1122,Z1122⟩,(R Z1791 u33 33),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2796,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z676,Z3538,Z676,Z676⟩,(R u89 Z1323 89),Z2007⟩,⟨⟨Z247,(R Z3025 u57 57),Z247,Z247⟩,⟨Z822,Z3682,Z822,Z822⟩,(R u25 Z1453 25),Z2239⟩,⟨⟨Z335,(R Z3259 u128 128),Z335,Z335⟩,⟨(R Z1011 u24 24),Z3832,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1598,(R u109 Z2411 109)⟩,⟨⟨Z520,Z3399,Z520,Z520⟩,(R Z1170 u24 24),Z1833,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z157,Z2820,Z157,Z157⟩,⟨(R Z718 u94 94),Z3577,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u89 Z1371 89),Z2062⟩,⟨⟨Z267,Z3088,Z267,Z267⟩,⟨Z903,Z3719,Z903,Z903⟩,Z1509,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z354,(R u64 Z3277 64),Z354,Z354⟩,⟨Z1050,Z3866,Z1050,Z1050⟩,(R Z1657 u128 128),Z2472⟩,⟨⟨Z567,Z3439,Z567,Z567⟩,Z1199,Z1881,Z2646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2682 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z575,Z3447,Z575,Z575⟩,Z1232,Z1900⟩,⟨⟨Z172,Z2828,Z172,Z172⟩,⟨(R Z723 u94 94),Z3595,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u89 Z1382 89),Z2067⟩,⟨⟨Z281,(R (R Z3103 u116 116) u128 128),Z281,Z281⟩,⟨Z922,Z3752,Z922,Z922⟩,Z1514,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u64 Z3282 64),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1058,Z3871,Z1058,Z1058⟩,Z1725,Z2483⟩⟩,⟨⟨⟨Z61,Z2736,Z61,Z61⟩,⟨Z602,Z3491,Z602,Z602⟩,Z1248,Z1943⟩,⟨⟨Z188,(R (R Z2890 u118 118) u128 128),Z188,Z188⟩,⟨Z759,Z3620,Z759,Z759⟩,Z1411,(R u41 Z2120 41)⟩,⟨⟨Z297,(R u64 Z3173 64),Z297,Z297⟩,⟨Z953,Z3771,Z953,Z953⟩,Z1560,(R Z2352 u45 45)⟩,⟨⟨Z402,Z3324,Z402,Z402⟩,⟨Z1101,Z3897,Z1101,Z1101⟩,Z1770,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2755,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3521,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u25 Z1292 25),Z1989⟩,⟨⟨(R u1 Z213 1),Z2999,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z811,Z3665,Z811,Z811⟩,Z1435,Z2228⟩,⟨⟨Z317,(R u64 Z3220 64),Z317,Z317⟩,⟨Z989,Z3817,Z989,Z989⟩,Z1584,Z2390⟩,⟨⟨Z496,Z3343,Z496,Z496⟩,(R Z1144 u118 118),(R (R Z1813 u97 97) u107 107),(R u49 Z2579 49)⟩⟩,⟨⟨⟨Z146,Z2804,Z146,Z146⟩,⟨Z688,Z3553,Z688,Z688⟩,(R u25 Z1343 25),Z2022⟩,⟨⟨Z256,(R (R Z3049 u107 107) u121 121),Z256,Z256⟩,⟨Z828,Z3697,Z828,Z828⟩,Z1471,Z2246⟩,⟨⟨Z343,(R u64 Z3266 64),Z343,Z343⟩,⟨Z1029,Z3848,Z1029,Z1029⟩,Z1606,(R u109 Z2422 109)⟩,⟨⟨Z531,Z3420,Z531,Z531⟩,Z1176,(R Z1843 u40 40),Z2635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2693 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z586 u16 16),Z3454,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1236,(R u109 Z1911 109)⟩,⟨⟨Z176,Z2832,Z176,Z176⟩,⟨Z737,Z3603,Z737,Z737⟩,Z1399,Z2071⟩,⟨⟨Z285,(R (R Z3130 u45 45) u57 57),Z285,Z285⟩,⟨Z927,Z3756,Z927,Z927⟩,Z1518,Z2329⟩,⟨⟨Z388,(R u64 Z3286 64),Z388,Z388⟩,⟨Z1071,Z3878,Z1071,Z1071⟩,Z1730,(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z609,Z3500,Z609,Z609⟩,(R u25 Z1256 25),(R Z1948 u40 40)⟩,⟨⟨Z192,Z2966,Z192,Z192⟩,⟨Z772,Z3641,Z772,Z772⟩,Z1416,(R u41 Z2124 41)⟩,⟨⟨Z302,Z3177,Z302,Z302⟩,⟨(R Z962 u17 17),Z3780,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1567,(R u109 Z2363 109)⟩,⟨⟨Z459,Z3328,Z459,Z459⟩,⟨Z1113,Z3903,Z1113,Z1113⟩,Z1774,(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2789,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u109 Z653 109),Z3527,(R u109 Z653 109),(R u109 Z653 109)⟩,(R u25 Z1296 25),Z1994⟩,⟨⟨(R u65 Z226 65),Z3007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z815,Z3671,Z815,Z815⟩,Z1439,Z2232⟩,⟨⟨Z328,Z3250,Z328,Z328⟩,⟨Z997,Z3825,Z997,Z997⟩,Z1588,Z2400⟩,⟨⟨(R (R Z508 u73 73) u106 106),Z3368,(R (R Z508 u73 73) u106 106),(R (R Z508 u73 73) u106 106)⟩,Z1148,Z1820,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z150,Z2808,Z150,Z150⟩,⟨(R Z693 u16 16),Z3560,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u25 Z1353 25),Z2028⟩,⟨⟨Z260,Z3068,Z260,Z260⟩,⟨Z895,Z3704,Z895,Z895⟩,(R u89 Z1490 89),Z2268⟩,⟨⟨Z347,(R u64 Z3270 64),Z347,Z347⟩,⟨(R Z1039 u116 116),Z3854,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z1627 u16 16) u24 24),(R u64 Z2438 64)⟩,⟨⟨Z544,Z3427,Z544,Z544⟩,Z1187,(R Z1867 u116 116),Z2639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2700 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z591 u16 16),Z3460,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1240,Z1929⟩,⟨⟨Z180,Z2840,Z180,Z180⟩,⟨Z741,Z3612,Z741,Z741⟩,Z1403,Z2075⟩,⟨⟨Z289,Z3135,Z289,Z289⟩,⟨(R Z934 u81 81),Z3760,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1523,Z2343⟩,⟨⟨Z394,(R u64 Z3290 64),Z394,Z394⟩,⟨Z1078,Z3887,Z1078,Z1078⟩,Z1750,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2747,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z616,Z3508,Z616,Z616⟩,(R u89 Z1272 89),(R Z1971 u118 118)⟩,⟨⟨(R u1 Z199 1),(R Z2971 u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z776,Z3651,Z776,Z776⟩,Z1427,(R u41 Z2172 41)⟩,⟨⟨Z306,(R (R Z3207 u94 94) u128 128),Z306,Z306⟩,⟨Z970,Z3793,Z970,Z970⟩,Z1571,Z2370⟩,⟨⟨Z473,Z3333,Z473,Z473⟩,⟨(R Z1118 u24 24),Z3909,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1784,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u109 Z660 109),Z3533,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u89 Z1317 89),(R Z2001 u40 40)⟩,⟨⟨(R u65 Z237 65),(R Z3021 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z819,Z3677,Z819,Z819⟩,Z1447,Z2236⟩,⟨⟨Z332,Z3256,Z332,Z332⟩,⟨Z1005,Z3829,Z1005,Z1005⟩,Z1595,(R Z2405 u45 45)⟩,⟨⟨Z517,Z3394,Z517,Z517⟩,Z1165,Z1827,(R u113 Z2612 113)⟩⟩,⟨⟨⟨Z154,Z2817,Z154,Z154⟩,⟨Z699,Z3569,Z699,Z699⟩,(R u89 Z1368 89),Z2059⟩,⟨⟨Z264,Z3076,Z264,Z264⟩,⟨Z899,Z3712,Z899,Z899⟩,Z1503,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z351,(R u64 Z3274 64),Z351,Z351⟩,⟨Z1044,Z3860,Z1044,Z1044⟩,(R (R Z1654 u94 94) u128 128),Z2462⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3433,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1195,Z1871,Z2643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2720 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z598,Z3465,Z598,Z598⟩,Z1244,Z1933⟩,⟨⟨Z184,(R (R Z2863 u24 24) u40 40),Z184,Z184⟩,⟨(R Z746 u16 16),Z3616,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1407,Z2082⟩,⟨⟨Z293,(R u109 Z3147 109),Z293,Z293⟩,⟨Z943,Z3764,Z943,Z943⟩,Z1556,Z2347⟩,⟨⟨Z398,Z3320,Z398,Z398⟩,⟨(R Z1093 u81 81),Z3891,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1760 u97 97) u106 106),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z88,Z2751,Z88,Z88⟩,⟨Z621,Z3514,Z621,Z621⟩,Z1288,(R Z1975 u118 118)⟩,⟨⟨(R u1 Z206 1),Z2990,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z807,Z3656,Z807,Z807⟩,Z1431,(R u41 Z2185 41)⟩,⟨⟨Z310,(R u64 Z3213 64),Z310,Z310⟩,⟨(R Z983 u81 81),Z3800,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1579,Z2382⟩,⟨⟨Z478,Z3338,Z478,Z478⟩,⟨Z1124,Z3915,Z1124,Z1124⟩,Z1797,Z2575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z677,Z3539,Z677,Z677⟩,(R u89 Z1324 89),Z2013⟩,⟨⟨Z249,Z3030,Z249,Z249⟩,⟨Z823,Z3683,Z823,Z823⟩,(R u25 Z1458 25),Z2240⟩,⟨⟨Z336,(R Z3260 u128 128),Z336,Z336⟩,⟨(R Z1012 u24 24),Z3842,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1599,(R u109 Z2412 109)⟩,⟨⟨Z521,Z3412,Z521,Z521⟩,(R Z1171 u24 24),Z1834,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z158,Z2821,Z158,Z158⟩,⟨Z719,Z3581,Z719,Z719⟩,(R u89 Z1378 89),Z2063⟩,⟨⟨Z272,Z3094,Z272,Z272⟩,⟨(R Z907 u17 17),Z3726,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1510,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u64 Z3278 64),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1051,Z3867,Z1051,Z1051⟩,(R (R Z1658 u94 94) u128 128),Z2474⟩,⟨⟨Z568,Z3441,Z568,Z568⟩,Z1228,Z1887,Z2647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2686 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z579,Z3449,Z579,Z579⟩,Z1233,Z1901⟩,⟨⟨Z173,Z2829,Z173,Z173⟩,⟨Z724,Z3598,Z724,Z724⟩,(R u89 Z1383 89),Z2068⟩,⟨⟨Z282,(R (R Z3104 u116 116) u128 128),Z282,Z282⟩,⟨Z924,Z3753,Z924,Z924⟩,Z1515,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u64 Z3283 64),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1067 u17 17),Z3872,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1727,(R Z2484 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z603,Z3493,Z603,Z603⟩,Z1250,(R Z1945 u40 40)⟩,⟨⟨Z189,(R (R Z2891 u116 116) u128 128),Z189,Z189⟩,⟨Z762,Z3632,Z762,Z762⟩,Z1412,(R u41 Z2121 41)⟩,⟨⟨Z298,(R u64 Z3174 64),Z298,Z298⟩,⟨Z954,Z3773,Z954,Z954⟩,Z1561,(R u109 Z2357 109)⟩,⟨⟨Z403,Z3325,Z403,Z403⟩,⟨Z1102,Z3898,Z1102,Z1102⟩,Z1771,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z646,Z3522,Z646,Z646⟩,(R u25 Z1293 25),Z1991⟩,⟨⟨Z218,Z3004,Z218,Z218⟩,⟨Z812,Z3666,Z812,Z812⟩,Z1436,Z2229⟩,⟨⟨Z318,(R u64 Z3221 64),Z318,Z318⟩,⟨Z991,Z3821,Z991,Z991⟩,Z1585,Z2391⟩,⟨⟨Z497,Z3347,Z497,Z497⟩,(R (R Z1145 u94 94) u118 118),(R (R Z1815 u97 97) u107 107),(R u49 Z2586 49)⟩⟩,⟨⟨⟨Z147,Z2805,Z147,Z147⟩,⟨Z690,Z3555,Z690,Z690⟩,(R u25 Z1344 25),Z2024⟩,⟨⟨Z257,(R (R Z3051 u107 107) u121 121),Z257,Z257⟩,⟨Z829,Z3699,Z829,Z829⟩,(R u89 Z1484 89),Z2247⟩,⟨⟨Z344,(R u64 Z3267 64),Z344,Z344⟩,⟨Z1036,Z3849,Z1036,Z1036⟩,(R u64 Z1610 64),(R u109 Z2424 109)⟩,⟨⟨(R Z536 u9 9),Z3422,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1178,(R Z1844 u40 40),Z2636⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u49 Z2694 49),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z587 u16 16),Z3455,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1237,(R u109 Z1917 109)⟩,⟨⟨Z177,Z2833,Z177,Z177⟩,⟨Z738,Z3604,Z738,Z738⟩,Z1400,Z2072⟩,⟨⟨Z286,(R (R Z3131 u45 45) u57 57),Z286,Z286⟩,⟨Z928,Z3757,Z928,Z928⟩,Z1519,Z2340⟩,⟨⟨Z389,(R u64 Z3287 64),Z389,Z389⟩,⟨Z1072,Z3879,Z1072,Z1072⟩,Z1731,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z612,Z3503,Z612,Z612⟩,(R u25 Z1257 25),(R Z1950 u40 40)⟩,⟨⟨Z193,(R Z2968 u57 57),Z193,Z193⟩,⟨Z773,Z3644,Z773,Z773⟩,Z1418,(R u41 Z2126 41)⟩,⟨⟨Z303,Z3183,Z303,Z303⟩,⟨Z967,Z3783,Z967,Z967⟩,Z1568,(R u109 Z2364 109)⟩,⟨⟨Z470,Z3330,Z470,Z470⟩,⟨Z1115,Z3904,Z1115,Z1115⟩,Z1775,(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2790,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u109 Z654 109),Z3528,(R u109 Z654 109),(R u109 Z654 109)⟩,(R u25 Z1298 25),(R Z1998 u40 40)⟩,⟨⟨(R u65 Z231 65),Z3018,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z816,Z3672,Z816,Z816⟩,Z1440,Z2233⟩,⟨⟨Z329,Z3252,Z329,Z329⟩,⟨Z998,Z3826,Z998,Z998⟩,Z1589,Z2401⟩,⟨⟨(R (R Z509 u73 73) u106 106),Z3372,(R (R Z509 u73 73) u106 106),(R (R Z509 u73 73) u106 106)⟩,Z1159,Z1821,(R u49 Z2590 49)⟩⟩,⟨⟨⟨Z151,Z2813,Z151,Z151⟩,⟨(R Z694 u16 16),Z3561,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u25 Z1354 25),Z2029⟩,⟨⟨Z261,(R u64 Z3069 64),Z261,Z261⟩,⟨Z896,Z3706,Z896,Z896⟩,(R u89 Z1491 89),Z2269⟩,⟨⟨Z348,(R u64 Z3271 64),Z348,Z348⟩,⟨(R Z1040 u116 116),Z3855,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1638,(R u64 Z2441 64)⟩,⟨⟨Z546,Z3428,Z546,Z546⟩,Z1189,(R Z1868 u116 116),Z2640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2705,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z592,Z3462,Z592,Z592⟩,Z1241,Z1930⟩,⟨⟨Z181,(R u64 Z2842 64),Z181,Z181⟩,⟨Z742,Z3613,Z742,Z742⟩,Z1404,Z2076⟩,⟨⟨Z290,(R u109 Z3139 109),Z290,Z290⟩,⟨Z936,Z3761,Z936,Z936⟩,Z1525,Z2344⟩,⟨⟨Z395,Z3317,Z395,Z395⟩,⟨Z1082,Z3888,Z1082,Z1082⟩,Z1751,(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2748,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z617,Z3509,Z617,Z617⟩,(R u89 Z1273 89),Z1972⟩,⟨⟨(R u1 Z200 1),Z2983,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z804,Z3652,Z804,Z804⟩,Z1428,(R u41 Z2174 41)⟩,⟨⟨Z307,(R (R (R Z3208 u94 94) u118 118) u128 128),Z307,Z307⟩,⟨Z971,Z3794,Z971,Z971⟩,Z1572,Z2371⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,⟨(R Z1119 u24 24),Z3910,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z1786 u33 33),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u109 Z664 109),Z3534,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u89 Z1318 89),(R Z2002 u40 40)⟩,⟨⟨(R u65 Z239 65),(R Z3022 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z820,Z3679,Z820,Z820⟩,(R u25 Z1448 25),Z2237⟩,⟨⟨Z333,Z3257,Z333,Z333⟩,⟨Z1009,Z3830,Z1009,Z1009⟩,Z1596,(R Z2408 u45 45)⟩,⟨⟨Z518,Z3395,Z518,Z518⟩,Z1166,Z1828,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z155,Z2818,Z155,Z155⟩,⟨Z712,Z3572,Z712,Z712⟩,(R u89 Z1369 89),Z2060⟩,⟨⟨Z265,Z3081,Z265,Z265⟩,⟨Z901,Z3716,Z901,Z901⟩,Z1504,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z352,(R u64 Z3275 64),Z352,Z352⟩,⟨Z1045,Z3861,Z1045,Z1045⟩,(R (R Z1655 u94 94) u128 128),Z2463⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3434,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1196,Z1874,Z2644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u113 Z2725 113),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z599,Z3467,Z599,Z599⟩,Z1245,Z1934⟩,⟨⟨Z185,Z2876,Z185,Z185⟩,⟨(R Z747 u16 16),Z3617,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1408,(R u41 Z2085 41)⟩,⟨⟨Z294,Z3158,Z294,Z294⟩,⟨Z944,Z3765,Z944,Z944⟩,Z1557,Z2348⟩,⟨⟨Z399,Z3321,Z399,Z399⟩,⟨(R Z1094 u81 81),Z3892,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1762 u97 97) u106 106),Z2522⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2752,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z626,Z3515,Z626,Z626⟩,(R u25 Z1289 25),(R Z1976 u118 118)⟩,⟨⟨(R u1 Z207 1),(R (R Z2995 u106 106) u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z808,Z3658,Z808,Z808⟩,Z1432,(R u41 Z2186 41)⟩,⟨⟨Z314,(R u64 Z3214 64),Z314,Z314⟩,⟨(R Z984 u81 81),Z3801,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1581,Z2387⟩,⟨⟨Z479,Z3339,Z479,Z479⟩,⟨Z1127,Z3916,Z1127,Z1127⟩,Z1798,(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2801,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z678,Z3540,Z678,Z678⟩,(R Z1340 u94 94),Z2015⟩,⟨⟨Z250,Z3032,Z250,Z250⟩,⟨Z824,Z3684,Z824,Z824⟩,(R u25 Z1459 25),Z2241⟩,⟨⟨Z340,(R Z3261 u128 128),Z340,Z340⟩,⟨(R Z1014 u24 24),Z3843,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1600,Z2416⟩,⟨⟨Z522,Z3413,Z522,Z522⟩,(R Z1172 u24 24),(R Z1839 u40 40),(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z159,Z2822,Z159,Z159⟩,⟨(R Z720 u94 94),Z3582,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u89 Z1379 89),Z2064⟩,⟨⟨Z275,(R (R Z3099 u116 116) u128 128),Z275,Z275⟩,⟨(R Z908 u17 17),Z3745,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1511,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R u64 Z3279 64),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1052,Z3868,Z1052,Z1052⟩,Z1712,Z2476⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,Z1229,(R (R Z1896 u33 33) u45 45),Z2648⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700083 ok700083)
